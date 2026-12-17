#!/usr/bin/env python3
"""Aggregate measured first failures without treating unreached stages as rejections."""

from collections import Counter
from html import escape
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
STAGES = ("frontend", "typedFrontend", "typechecker", "generator", "verify")
CATEGORIES = json.loads((HERE / "categories.json").read_text())


def category(stage, result, features):
    if result["status"] == "resource-limit":
        return "resource-limit"
    reason = result["diagnostic"]["reason"]
    lower = reason.lower()
    if stage == "verify":
        return "proof-obligations"
    if "importdeclaration" in lower or "only local named value exports" in lower or lower in ("an import or re-export", "an import", "a re-export") or any(s in lower for s in ("is not verified: verify it", "namespace imports are unsupported", "re-exports are unsupported", "is not a function of a verified module", "exports no function declaration")):
        return "module-linking"
    if lower.startswith("verification requires named function declarations"):
        return "declaration-shape"
    if "class" in lower or re.search(r"unsupported modifier (abstract|public|private|protected)", lower):
        return "classes"
    if "a function must have a body" in lower:
        return "declaration-shape"
    if any(s in lower for s in ("cannot find module", "cannot find name", "is not assignable", "implicitly has an", "refers to a type", "does not exist on type", "no overload matches", "expected ", "used before", "circularly references", "is not generic", "not all code paths", "is not exported", "return type annotation", "cannot be used", "argument of type", "must have", "is not defined")) and stage == "frontend":
        return "strict-typescript"
    if "map<" in lower or "set<" in lower or "'map'" in lower or "'set'" in lower:
        return "map-set"
    if re.search(r"(?:uint|int|float|bigint|biguint)\d+(?:clamped)?array|arraybuffer|textencoder|textdecoder|dataview", lower):
        return "typed-arrays"
    if "type parameter" in lower or "type argument" in lower or "ordinary first-order" in lower and "generics" in features:
        return "generics"
    if "out of bounds" in lower or "may be absent" in lower or "undefined" in lower and ("assignable" in lower or "operator cannot" in lower or "has no method" in lower) or "invariant" in lower and stage == "typechecker" or "shadow" in lower or "before" in lower and "initialized" in lower:
        return "bounds-refinement"
    if "loose equality" in lower or "unreachable code must lie" in lower:
        return "type-features"
    if any(s in lower for s in ("safe integer", "numeric operand", "arithmetic", "operator ", "nonnegative", "math.floor(n / 2)", "exponentiation", "prefixunaryexpression")):
        return "numeric-model"
    if any(s in lower for s in ("loop", "for-of", "for loops", "for update", "counter", "decreasing", "termination", "block-local")):
        return "loop-invariants"
    if any(s in lower for s in ("fresh", "effect", "assignment", "write", "mutable scalar", "unshared", "alias", "push requires")):
        return "heap-effects"
    if any(s in lower for s in ("builtin", "built-in", "standard library", "cannot find name", "method", "property", "has no field", "slice", "push, and math.floor", "'new' is unsupported")) and not any(s in lower for s in ("type assertions", "record", "computed")):
        return "builtins"
    if any(s in lower for s in ("'any'", "type assertion", "non-null", "type predicate", "conditional type", "mapped type", "index signature", "indexed access", "keyof", "typeof", "template literal type", "overload", "recursive type", "construct signature", "record", "primitive array", "primitive values", "number, boolean, string", "constrained", "intersections", "optional and rest tuple", "type 'object'", "incompatible operands")):
        return "type-features"
    if "ordinary first-order" in lower or "function" in lower and any(s in lower for s in ("closure", "callback", "arrow", "captur")):
        return "higher-order"
    if stage == "typedFrontend":
        return "type-features"
    if stage == "frontend":
        # The frontend formats TypeScript diagnostics without numeric diagnostic codes.
        return "frontend-syntax" if "unsupported" in lower else "strict-typescript"
    return "declaration-shape"


def failures(stages, features):
    return [(s, category(s, stages[s], features)) for s in STAGES if stages[s]["status"] in ("rejected", "resource-limit")]


def table(headers, rows):
    return "\n".join(["| " + " | ".join(headers) + " |", "| " + " | ".join("---" for _ in headers) + " |"] + ["| " + " | ".join(str(x).replace("|", "\\|").replace("\n", " ") for x in row) + " |" for row in rows])


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 typescript/survey/report.py REPORT_DIRECTORY")
    output = Path(sys.argv[1])
    modules = [json.loads(s) for s in (output / "modules.jsonl").read_text().splitlines()]
    functions = [json.loads(s) for s in (output / "functions.jsonl").read_text().splitlines()]
    metadata = json.loads((output / "run.json").read_text())
    corpora = [s["name"] for s in metadata["corpora"]]
    metrics = {}
    for corpus in corpora:
        ms = [m for m in modules if m["corpus"] == corpus]
        fs = [f for f in functions if f["corpus"] == corpus]
        metrics[corpus] = dict(modules=len(ms), callables=len(fs), kinds=dict(Counter(f["kind"] for f in fs)),
            modules_by_stage={s: dict(Counter(m["stages"][s]["status"] for m in ms)) for s in STAGES},
            callables_by_stage={s: dict(Counter(f["stages"][s]["status"] for f in fs)) for s in STAGES},
            probes_by_stage={s: dict(Counter(f["isolated"][s]["status"] for f in fs)) for s in STAGES})
    first = {name: Counter() for name in corpora}
    module_first = {name: Counter() for name in corpora}
    stage_failures = {stage: Counter() for stage in STAGES}
    exposure = {name: Counter() for name in corpora}
    examples = {cat: [] for cat in CATEGORIES}
    reason_counts = {}
    stage_reasons = {stage: Counter() for stage in STAGES}
    for m in modules:
        fs = failures(m["stages"], m["features"]["categories"])
        if fs: module_first[m["corpus"]][fs[0][1]] += 1
    for f in functions:
        fs = failures(f["isolated"], f["dependencies"]["categories"])
        if fs:
            stage, cat = fs[0]
            first[f["corpus"]][cat] += 1
            reason = f["isolated"][stage]["diagnostic"]["reason"]
            reason_counts.setdefault((stage, reason), Counter())[f["corpus"]] += 1
            if sum(e['corpus'] == f['corpus'] for e in examples[cat]) < 2:
                examples[cat].append(dict(corpus=f["corpus"], file=f["file"], name=f["name"], line=f["line"], stage=stage, reason=f["isolated"][stage]["diagnostic"]["reason"]))
        for stage, cat in fs:
            stage_failures[stage][cat] += 1
            stage_reasons[stage][f["isolated"][stage]["diagnostic"]["reason"]] += 1
        observed = set(f["dependencies"]["categories"]) | {cat for _, cat in fs}
        for cat in observed:
            exposure[f["corpus"]][cat] += 1
    for cat, es in examples.items():
        groups = [[e for e in es if e['corpus'] == c] for c in corpora]
        examples[cat] = [group[i] for i in range(2) for group in groups if len(group) > i]
    ranking = sorted(CATEGORIES, key=lambda cat: (-sum(first[c][cat] for c in corpora), -sum(stage_failures[s][cat] for s in STAGES), cat))
    summary = dict(metrics=metrics, ranked_categories=[dict(category=cat, label=CATEGORIES[cat]["label"], first_function_blockers={c: first[c][cat] for c in corpora}, first_module_blockers={c: module_first[c][cat] for c in corpora}, stage_failures={s: stage_failures[s][cat] for s in STAGES}, observed_exposure={c: exposure[c][cat] for c in corpora}, examples=examples[cat]) for cat in ranking])
    (output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    totals = {stage: sum(metrics[c]["probes_by_stage"][stage].get("accepted", 0) for c in corpora) for stage in STAGES}
    overview = ["# Survey summary", "", f"The pinned corpora contain {len(functions)} exported callables. Counts below measure callable dependency probes; typing and generation run independently. [Coverage](coverage.md) explains the inventory and [run.json](run.json) records provenance.", "", table(["Stage", "Accepted callables"], [[stage, totals[stage]] for stage in STAGES]), "", "## Ranked first blockers per stage", "", "The five most frequent first diagnostics are ranked per stage. Each callable contributes its first diagnostic at that stage, including independent generator failures after a typing rejection. Unreached stages contribute no diagnostic.", ""]
    for stage in STAGES:
        reasons = sorted(stage_reasons[stage].items(), key=lambda p: (-p[1], p[0]))[:5]
        overview += [f"### {stage}", "", table(["Rank", "Callables", "First diagnostic"], [[i, count, reason[:240]] for i, (reason, count) in enumerate(reasons, 1)]) if reasons else "No first diagnostics.", ""]
    (output / "README.md").write_text("\n".join(overview))
    lines = ["# TypeScript verification coverage survey", "", "This report measures the pinned corpora in `corpora.json` against the pipeline recorded in `run.json`. `functions.jsonl` records every callable's original module result and its separate dependency-closure probe. A checked link establishes semantic equivalence to a shallow model; functional correctness remains a separate theorem.", "", "## Corpus pins and scope", ""]
    lines.append(table(["Corpus", "Pinned commit", "Modules", "Direct functions", "Callable members / instance methods"], [[s["name"], f"[{s['commit'][:12]}]({s['url']}/tree/{s['commit']})", metrics[s["name"]]["modules"], metrics[s["name"]]["kinds"].get("function", 0), metrics[s["name"]]["callables"] - metrics[s["name"]]["kinds"].get("function", 0)] for s in metadata["corpora"]]))
    lines += ["", "Tests, declarations, benchmarks and package-manager directories are excluded. es-toolkit includes all of `src/`, including compat, internal, iterator, fp and server modules. Re-export barrels count as modules; their function exports are counted at the defining module, avoiding multiplication through barrels. Callable members include codec methods and instance methods visible in an exported class type, including inherited and TypeScript-private members; these member records are separated by `kind`. Static class methods and nested callable members beyond one level are outside the member inventory.", "", "scure-base supplies a production, pure TypeScript byte/text encoding workload whose round-trip, canonicality and checksum properties differ from the sorting and collection workloads. Its exported `__TESTS` helpers remain in scope because they are exports of `index.ts`.", "", "## Measured stage reach", "", "Every cell gives accepted original modules / accepted exported callables in their original module / accepted callable dependency probes. A probe retaining every statement reuses the identical module measurement. Probe counts are callable-weighted; multiple methods of the same exported object can share one measurement. Blocked stages are not failures and have not run. The typed frontend is shown separately so its rejection is not attributed to `jstypecheck`. Generator and Lean link checking run independently of sound-typing acceptance, because `verify_ts` does not call `jstypecheck`.", ""]
    lines.append(table(["Corpus", "Frontend", "Typed frontend", "jstypecheck", "Link generated", "verify_ts checked"], [[c] + [" / ".join(str(metrics[c][k][s].get("accepted", 0)) for k in ("modules_by_stage", "callables_by_stage", "probes_by_stage")) for s in STAGES] for c in corpora]))
    lines += ["", "## Ranked first blockers", "", "Ranking uses the first measured failure per callable dependency probe, in frontend → typed frontend → jstypecheck → generator → Lean order. Each callable contributes once. Independent generator failures after a typing failure appear in the stage-specific table. Counts describe the pinned source and the classifier in `report.py`; the raw positioned diagnostics are the evidence.", ""]
    lines.append(table(["Rank", "Category", *corpora, "Total", "Example"], [[i, CATEGORIES[cat]["label"], *[first[c][cat] for c in corpora], sum(first[c][cat] for c in corpora), ", ".join(f"{e['corpus']}:{e['name']}" for e in examples[cat][:2])] for i, cat in enumerate(ranking, 1)]))
    lines += ["", "### Most frequent first diagnostics", "", "These are the actual first reasons before grouping into categories. Long messages are abbreviated here; the JSONL records preserve the diagnostic text.", ""]
    reasons = sorted(reason_counts, key=lambda pair: (-sum(reason_counts[pair].values()), pair))
    lines.append(table(["Stage", "First reason", *corpora], [[stage, reason[:220], *[reason_counts[(stage, reason)][c] for c in corpora]] for stage, reason in reasons[:20]]))
    lines += ["", "### Original-module first blockers", "", "These count complete original modules, including barrels and modules without exported callables. They are independent of the callable-weighted dependency-probe ranking.", ""]
    lines.append(table(["Category", *corpora], [[CATEGORIES[cat]["label"], *[module_first[c][cat] for c in corpora]] for cat in sorted(CATEGORIES, key=lambda cat: (-sum(module_first[c][cat] for c in corpora), cat)) if any(module_first[c][cat] for c in corpora)]))
    lines += ["", "## Stage-specific rejection counts", "", "Counts are callable-weighted dependency probes. A callable can contribute at both a typing stage and the independent generator stage; columns must not be added to estimate additional verifiable functions.", ""]
    lines.append(table(["Category", *STAGES], [[CATEGORIES[cat]["label"], *[stage_failures[s][cat] for s in STAGES]] for cat in ranking if any(stage_failures[s][cat] for s in STAGES)]))
    lines += ["", "## Estimated unlock and implementation work", "", "For every category and corpus, `next / exposure` means measured functions whose first blocker is this category / functions whose declaration closure contains this feature or an observed rejection in the category. `next` estimates opportunities to reach another stage, not successful verification. `exposure` estimates the broader affected surface of an extension, not its guaranteed yield. Feature detection is syntactic, imported implementations are not expanded, and spelling-based dependency closure can retain unrelated declarations. Full-verification yield is unknown until the censored downstream stages run. Counts overlap and must not be summed. Numeric exposure counts arithmetic and bitwise syntax; it does not assert that those functions actually leave the safe-integer range. `*.method` call names are syntactic receiver-agnostic candidates and may be user methods.", ""]
    lines.append(table(["Category", *[c + " next / exposure" for c in corpora]], [[CATEGORIES[cat]["label"], *[f"{first[c][cat]} / {exposure[c][cat]} ({exposure[c][cat] / max(1, metrics[c]['callables']):.0%})" for c in corpora]] for cat in ranking]))
    for cat in ranking:
        info = CATEGORIES[cat]
        lines += ["", f"### {info['label']}", "", f"Semantics: {info['semantics']}", "", f"Typing: {info['typing']}", "", f"Generator: {info['generator']}"]
        for e in examples[cat][:3]:
            spec = next(s for s in metadata["corpora"] if s["name"] == e["corpus"])
            link = f"{spec['url']}/blob/{spec['commit']}/{e['file']}#L{e['line']}"
            lines += ["", f"Example: [{e['corpus']} `{e['name']}`]({link}), {e['stage']}: `{e['reason'].replace('`', chr(39))}`."]
    lines += ["", "## Named call surface", "", "The following calls occur in callable declaration closures, whether or not translation reaches them. Already supported calls such as `slice` are included for context. Each callable contributes at most once per call name; this is exposure evidence rather than a claim that every occurrence is unsupported.", ""]
    call_counts = {c: Counter(call for f in functions if f["corpus"] == c for call in set(f["dependencies"]["calls"])) for c in corpora}
    calls = sorted(set().union(*(set(cs) for cs in call_counts.values())), key=lambda call: (-sum(call_counts[c][call] for c in corpora), call))
    lines.append(table(["Call", *corpora], [[f"`{call}`", *[call_counts[c][call] for c in corpora]] for call in calls[:60]]))
    (output / "coverage.md").write_text("\n".join(lines) + "\n")
    (output / "calls.json").write_text(json.dumps({call: {c: call_counts[c][call] for c in corpora} for call in calls}, indent=2) + "\n")
    candidates = json.loads((HERE / "candidates.json").read_text())
    candidate_lines = ["# Fifteen verification candidates", "", "These are proposed functional specifications for unmodified pinned source. Stage diagnostics below come from the dependency probes. Requirements name semantic and proof ingredients, including capabilities the pipeline supports. Link generation alone does not establish these properties. The order emphasizes reusable proof machinery and informative invariants, rather than claiming all candidates are close to automatic verification.", ""]
    for index, candidate in enumerate(candidates, 1):
        match = next(f for f in functions if all(f[k] == candidate[k] for k in ("corpus", "file", "name")))
        spec = next(s for s in metadata["corpora"] if s["name"] == candidate["corpus"])
        url = f"{spec['url']}/blob/{spec['commit']}/{candidate['file']}#L{match['line']}"
        ff = failures(match["isolated"], match["dependencies"]["categories"])
        diagnostic = "All measured stages accepted."
        if ff:
            stage, cat = ff[0]
            diagnostic = f"{stage} / {CATEGORIES[cat]['label']}: {match['isolated'][stage]['diagnostic']['reason']}"
        candidate_lines += [f"## {index}. {candidate['corpus']}: {candidate['name']}", "", f"[Pinned source]({url}). {candidate['priority']}", "", f"Property: {candidate['property']}", "", f"Needs: {candidate['needs']}", "", f"Measured first blocker: {diagnostic}", ""]
    (output / "candidates.md").write_text("\n".join(candidate_lines))
    shown = [cat for cat in ranking if sum(first[c][cat] for c in corpora)][:7]
    ceiling = max(sum(first[c][cat] for c in corpora) for cat in shown)
    chart = ['<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><style>',
        ':root{font-family:var(--font-sans);color:var(--foreground)}body{margin:0}figure{margin:0}figcaption{font-weight:500;margin-bottom:12px}.legend{display:flex;flex-wrap:wrap;gap:16px;margin-bottom:14px}.legend span{display:inline-flex;align-items:center;gap:6px}.swatch{width:10px;height:10px}.bars{height:322px}.row{height:46px}.label{display:flex;justify-content:space-between;gap:12px;margin-bottom:5px}.value{font-variant-numeric:tabular-nums}.bar{height:12px;display:flex}.series1{background:var(--chart-1)}.series2{background:var(--chart-2)}.series3{background:var(--chart-3)}.axis{display:flex;justify-content:space-between;color:var(--muted-foreground);margin-top:2px}small{color:var(--muted-foreground)}</style></head><body>',
        '<figure aria-label="Ranked first verification blockers in dependency probes"><figcaption>First blocker by exported callable</figcaption><div class="legend">']
    for i, c in enumerate(corpora, 1):
        chart.append(f'<span><i class="swatch series{i}" aria-hidden="true"></i>{escape(c)}</span>')
    chart.append('</div><div class="bars">')
    for cat in shown:
        total = sum(first[c][cat] for c in corpora)
        detail = ', '.join(f'{c}: {first[c][cat]}' for c in corpora)
        chart.append(f'<div class="row"><div class="label"><span>{escape(CATEGORIES[cat]["label"])}</span><span class="value">{total}</span></div><div class="bar" role="img" aria-label="{escape(detail)}">')
        for i, c in enumerate(corpora, 1):
            chart.append(f'<span class="series{i}" style="width:{100 * first[c][cat] / ceiling:.4f}%"></span>')
        chart.append('</div></div>')
    chart.append(f'</div><div class="axis"><span>0</span><span>{ceiling} callables</span></div><small>Dependency probes; first failures only. Downstream stages can remain blocked.</small></figure></body></html>')
    (output / "blockers.html").write_text('\n'.join(chart) + '\n')
    print(table(["Category", *corpora], [[cat, *[first[c][cat] for c in corpora]] for cat in ranking[:10]]))


if __name__ == "__main__":
    main()
