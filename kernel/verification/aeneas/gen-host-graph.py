#!/usr/bin/env python3
"""Generate typed host instructions and consuming equations from the stamped Lean image."""
import csv
from functools import cache
import hashlib
import json
from pathlib import Path
import re
import textwrap
import sys

ROOT = Path(__file__).resolve().parents[1] / "refinement"
GEN = ROOT / "generated/Kernel"
sys.path.insert(0, str(ROOT / "scripts"))
from check_external_templates import linked_declarations, parse_template_decls, split_binders_and_type, strip_lean_comments


# Monomorphic host operations. The receiver of a wait is selected by the
# generated Dispatched field, including the complete worker outcome type.
BOUNDARIES = {
    "parse.catch_worker": "catchWorker",
}


# Proof-device externals and site-only kernel functions: no generated body core or arm equation may call them, so
# every runtime reach goes through a wired host site.
REFUSED = {
    "alloc.sync.Arc.get_mut",
    "alloc.sync.Arc.strong_count",
    "alloc.sync.Arc.ptr_eq",
    "alloc.vec.Vec.capacity",
    "alloc.string.String.capacity",
    "std.collections.hash.map.HashMap.capacity",
    "std.sync.once_lock.OnceLock.new",
    "std.sync.once_lock.OnceLock.get_or_init",
    "std.sync.once_lock.OnceLock.get_mut",
    "std.sync.once_lock.OnceLock.take",
    "std.sync.poison.mutex.Mutex.new",
    "std.sync.poison.mutex.Mutex.lock",
    "core.mem.size_of_val",
    "nbe.Store.size",
    "snapshot.pages.decoded_bytes",
    "storage.page_cache.unlock",
    "std.fs.OpenOptions.open",
    "std.fs.File.Insts.CoreIoWriteWrite.write",
    "std.fs.File.Insts.CoreIoWriteWrite.write_all",
    "std.fs.File.Insts.CoreIoWriteWrite.flush",
    "std.fs.File.Insts.CoreIoSeekSeek.seek",
    "std.fs.File.Insts.CoreIoSeekSeek.stream_position",
    "std.fs.File.sync_all",
    "std.fs.rename",
    "std.fs.remove_file",
    "std.sync.mpsc.channel",
    "std.sync.mpsc.Sender.send",
    "std.sync.mpsc.Receiver.recv",
    "std.sync.mpsc.Sender.Insts.CoreCloneClone.clone",
    "std.sync.poison.mutex.Mutex.into_inner",
    "std.thread.builder.Builder.spawn",
    "core.sync.atomic.AtomicU64Align8U64.fetch_update",
    "core.sync.atomic.AtomicBoolAlign1U8.load",
    "std.thread.local.LocalKeyCell.get",
    "flat.mapped.aligned",
    "std.panic.catch_unwind",
    "std.process.id",
    "alloc.io.buffered.bufwriter.BufWriter.with_capacity",
    "alloc.io.buffered.bufwriter.BufWriter.into_inner",
    "alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoWriteWrite.write",
    "alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoWriteWrite.write_all",
    "alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoWriteWrite.flush",
    "alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoSeekSeek.seek",
    "alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoSeekSeek.stream_position",
}


@cache
def refused_present():
    """The refused symbols the stamped image defines."""
    text = "\n".join((p.read_text() for p in [GEN / "Funs.lean", GEN / "FunsExternal.lean", *(ROOT / "models").rglob("*.lean")]))
    return sorted(n for n in REFUSED
                  if re.search(r"^(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+)?(?:def|axiom)\s+" + re.escape(n) + r"(?![\w.'])", text, re.M))


def refusal(extra):
    """`refuse_in_cores` over the module's definitions and `extra`."""
    return "\nrefuse_in_cores [" + ", ".join(refused_present()) + "] with [" + ", ".join(sorted(set(extra))) + "]"


def core_gates():
    """The gates of a fine core module: the refusal gate and the site-set gate."""
    return refusal([]) + "\n\ncheck_core_sites Generated within @id Leap.Host.Generated.Site"

def check_inputs():
    stamp = (ROOT / "inventory/m1-closure.stamp").read_text()
    image = stamp.split("[generated_stamp]\n", 1)[1].split("\n[", 1)[0].rstrip("\n")
    if image.splitlines() != (GEN / "Generated.stamp").read_text().splitlines():
        raise ValueError("call-site inventory belongs to a different kernel image")
    for line in stamp.split("[sha256]\n", 1)[1].splitlines():
        digest, name = line.split("  ", 1)
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"input differs from the elaborated inventory: {name}")


def check_arc_reads(bodies):
    """Match the refcount and image comparison reads in the stamped extraction."""
    expected = {
        "alloc.sync.Arc.strong_count": {
            "storage.Map.shared_page_bytes": 1,
            "storage.page_cache.Pages.is_shared": 1,
        },
        "alloc.sync.Arc.ptr_eq": {
            "scope_backend.Storage.image_prefix_all": 5,
            "scope_backend.Storage.image_prefix_all.closure.Insts."
            "CoreOpsFunctionFnOnceTupleShared0ArcHintIndexBool.call_once": 1,
            "snapshot.encode.shared_base_image": 4,
        },
    }
    for operation, callers in expected.items():
        call = re.compile(r"(?<![.\w'])" + re.escape(operation) + r"(?![.\w'])")
        counts = {}
        open_helpers, owner_to_helper, _, _ = recursion_metadata()
        for name in bodies:
            if name in open_helpers:
                continue
            uses = call.findall(logical_rhs(bodies, owner_to_helper, name))
            if uses:
                counts[name] = len(uses)
        if counts != callers:
            raise ValueError(f"{operation}: expected calls {callers}, found {counts}")



# Qualified Lean identifier token: preserves apostrophes in primed names (e.g. `diagnostic'`, `closure'`).
IDENT_TOKEN = re.compile(r"(?<![\w.'])([A-Za-z_][\w.«»']*)")


def _no_dup_object_pairs(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"duplicate JSON key in aeneas-recursion metadata: {k!r}")
        obj[k] = v
    return obj


@cache
def recursion_metadata(funs_path=None):
    """Parse and validate `-- aeneas-recursion <JSON>` metadata and `derive_fix_eq` callee lists from `Funs.lean`."""
    path = Path(funs_path) if funs_path is not None else (GEN / "Funs.lean")
    text = path.read_text()
    open_helpers = {}
    mutual_groups = []
    fix_callees = {}
    for line in text.splitlines():
        if line.startswith("-- aeneas-recursion"):
            m = re.fullmatch(r"-- aeneas-recursion (\{.*\})", line)
            if not m:
                raise ValueError(f"malformed aeneas-recursion metadata line: {line!r}")
            data = json.loads(m.group(1), object_pairs_hook=_no_dup_object_pairs)
            if not isinstance(data, dict):
                raise ValueError(f"aeneas-recursion metadata must be a JSON object: {line!r}")
            raw_helpers = data.get("open_helpers")
            raw_groups = data.get("mutual_groups")
            if not isinstance(raw_helpers, dict) or not isinstance(raw_groups, list):
                raise ValueError(f"aeneas-recursion metadata missing open_helpers or mutual_groups: {line!r}")
            for helper, owner in raw_helpers.items():
                if not isinstance(helper, str) or not isinstance(owner, str) or not helper or not owner:
                    raise ValueError(f"invalid open_helpers entry: {helper!r} -> {owner!r}")
                if helper in open_helpers:
                    raise ValueError(f"duplicate open_helpers entry for {helper}")
                open_helpers[helper] = owner
            for group in raw_groups:
                if not isinstance(group, list) or len(group) < 2 or not all(isinstance(g, str) and g for g in group):
                    raise ValueError(f"invalid mutual_groups entry: {group!r}")
                mutual_groups.append(list(group))
        elif line.startswith("derive_fix_eq"):
            m = re.fullmatch(r"derive_fix_eq\s+(\S+)\s+(\S+)\s+\[([^\]]*)\]\s*", line)
            if not m:
                raise ValueError(f"malformed derive_fix_eq line: {line!r}")
            owner, helper, callees_str = m.group(1), m.group(2), m.group(3).strip()
            if owner in fix_callees:
                raise ValueError(f"duplicate derive_fix_eq for {owner}")
            if callees_str:
                callees_list = [c.strip() for c in callees_str.split(",")]
                if any(not c for c in callees_list):
                    raise ValueError(f"empty callee entry in derive_fix_eq for {owner}: {line!r}")
            else:
                callees_list = []
            fix_callees[owner] = (helper, callees_list)
    owner_to_helper = {}
    for helper, owner in open_helpers.items():
        if owner in owner_to_helper:
            raise ValueError(f"multiple open helpers for {owner}: {owner_to_helper[owner]}, {helper}")
        owner_to_helper[owner] = helper
    for owner, (helper, _) in fix_callees.items():
        if open_helpers.get(helper) != owner:
            raise ValueError(f"derive_fix_eq helper mismatch: {helper} -> {open_helpers.get(helper)} vs {owner}")
    fix_callees = {owner: callees_list for owner, (_, callees_list) in fix_callees.items()}
    seen_group_members = set()
    for group in mutual_groups:
        for member in group:
            if member in seen_group_members:
                raise ValueError(f"duplicate mutual_groups member: {member}")
            seen_group_members.add(member)
    if seen_group_members != set(owner_to_helper):
        missing_helpers = sorted(seen_group_members - set(owner_to_helper))
        orphan_owners = sorted(set(owner_to_helper) - seen_group_members)
        raise ValueError(
            f"inconsistent mutual_groups/open_helpers: missing helpers={missing_helpers}, orphan owners={orphan_owners}"
        )
    if set(fix_callees) != set(owner_to_helper):
        missing_eq = sorted(set(owner_to_helper) - set(fix_callees))
        extra_eq = sorted(set(fix_callees) - set(owner_to_helper))
        raise ValueError(
            f"inconsistent derive_fix_eq/open_helpers: missing={missing_eq}, extra={extra_eq}"
        )
    return open_helpers, owner_to_helper, mutual_groups, fix_callees


def strip_recursion_scaffold(text):
    """Strip explicit-fixpoint scaffold lines (`-- aeneas-recursion`, `derive_open_mono`, `aeneas_fix%` pack defs, and
    `derive_fix_eq`) before splitting `Funs.lean` into declarations so none bleed into preceding bodies."""
    pat = re.compile(r"(?m)^(?:@\[[^\]]*\]\n)*def\s+\S+\s*:=\s*aeneas_fix%\s*\[")
    out, pos = [], 0
    while m := pat.search(text, pos):
        out.append(text[pos:m.start()])
        i = m.end() - 1
        depth = 0
        while i < len(text):
            if text[i] == "[":
                depth += 1
            elif text[i] == "]":
                depth -= 1
                if depth == 0:
                    i += 1
                    if i < len(text) and text[i] == "\n":
                        i += 1
                    break
            i += 1
        else:
            raise ValueError("unclosed aeneas_fix% block in Funs.lean")
        pos = i
    out.append(text[pos:])
    stripped = "".join(out)
    stripped = re.sub(r"(?m)^-- aeneas-recursion \{.*\}\n?", "", stripped)
    stripped = re.sub(r"(?m)^derive_open_mono\s+.*\n?", "", stripped)
    stripped = re.sub(r"(?m)^derive_fix_eq\s+.*\n?", "", stripped)
    return stripped


def logical_rhs(bodies, owner_to_helper, name):
    """RHS text of `name`, following its registered open-body helper when `name` is an explicit fixpoint getter."""
    helper = owner_to_helper.get(name)
    target = helper if helper is not None else name
    if target not in bodies:
        raise ValueError(f"missing body for {target} (owner {name})")
    return bodies[target].partition(":=")[2]


def declarations():
    # Aeneas separates declarations by top-level documentation comments. Keep
    # the complete declaring body, including nested branches and line breaks.
    text = strip_recursion_scaffold((GEN / "Funs.lean").read_text())
    result = {}
    for block in re.split(r"^/-- ", text, flags=re.M)[1:]:
        found = re.search(r"^def\s+([^\s:(]+)", block, re.M)
        if found:
            result[found[1]] = block[found.start():].strip()
    check_arc_reads(result)
    return result | external_models((GEN / "FunsExternal.lean").read_text())


def external_models(source):
    """The external models defined over a refused std operation (`CancelToken::poll` over `AtomicBool::load`): they
    reach a site as the kernel's own code does, and a derivation unfolds them in place, as library functions, rather
    than deriving cores of their own. A boundary (`catch_worker` over `catch_unwind`) is a site itself."""
    result = {}
    token = IDENT_TOKEN
    # The linked file puts commands in column zero and indents their bodies.
    for command in re.split(r"(?m)(?=^[A-Za-z#@])", strip_lean_comments(source)):
        found = re.match(r"^(?:@\[[^\n]*?\][ \t]*)*(?:noncomputable\s+)?def\s+([^\s:(]+)", command)
        if not found or found[1] in BOUNDARIES:
            continue
        if set(token.findall(command.partition(":=")[2])) & REFUSED:
            result[found[1]] = command.strip()
    return result


def callees(bodies):
    """The generated functions each generated body names (with explicit-fixpoint open helpers attributed to their
    owners alongside the mutual callees from `derive_fix_eq`)."""
    token = IDENT_TOKEN
    open_helpers, _, _, fix_callees = recursion_metadata()
    result = {}
    for name, body in bodies.items():
        found = set()
        for t in token.findall(body.partition(":=")[2]):
            parts = t.split(".")
            for k in range(len(parts), 0, -1):
                candidate = ".".join(parts[:k])
                if candidate in bodies and candidate != name:
                    found.add(candidate)
                    break
        result[name] = found
    for helper, owner in open_helpers.items():
        if helper not in result:
            raise ValueError(f"open helper {helper} for {owner} not found in Funs.lean bodies")
        if owner not in bodies:
            raise ValueError(f"open helper owner {owner} not found in Funs.lean bodies")
        if owner not in fix_callees:
            raise ValueError(f"missing derive_fix_eq callees for {owner}")
        unknown = [c for c in fix_callees[owner] if c not in bodies]
        if unknown:
            raise ValueError(f"unknown derive_fix_eq callees for {owner}: {unknown}")
        helper_callees = [c for c in fix_callees[owner] if c in open_helpers]
        if helper_callees:
            raise ValueError(f"derive_fix_eq callees for {owner} reference open helpers: {helper_callees}")
        logical = {open_helpers.get(c, c) for c in result[helper]}
        logical.update(fix_callees[owner])
        logical.discard(owner)
        result[owner] = logical
    return result


# The type layout, a constant of the stamped target, which `Store::size` multiplies capacities by.
LAYOUT = {"core.mem.size_of"}
CAPACITY = {"alloc.vec.Vec.capacity", "std.collections.hash.map.HashMap.capacity"}


def pure_closure(bodies, roots, allowed, methods, label):
    """The functions `roots` reach (trait dictionaries are passed, not followed): each names no host boundary and no
    refused or opaque symbol outside `allowed`, and calls no dictionary method outside `methods`."""
    graph = callees(bodies)
    _, linked = linked_declarations()
    token = IDENT_TOKEN
    dictionary = {name for name, body in bodies.items() if body.partition(":=")[2].lstrip().startswith("{")}
    closure, stack = set(), list(roots)
    while stack:
        name = stack.pop()
        if name in closure or name in dictionary:
            continue
        closure.add(name)
        stack.extend(graph[name])
    for name in sorted(closure):
        body = bodies[name].partition(":=")[2]
        if called := [m for m in re.findall(r"(?<![\w.'])[\w']+Inst\d*\.([\w']+)", body) if m not in methods]:
            raise ValueError(f"{label} calls the dictionary methods {called} in {name}")
        for symbol in set(token.findall(body)) - dictionary - allowed - set(roots):
            if symbol in BOUNDARIES or symbol in REFUSED:
                raise ValueError(f"{label} reaches the site symbol {symbol} through {name}")
            if linked.get(symbol, ("",))[0] == "axiom":
                raise ValueError(f"{label} reaches the opaque symbol {symbol} through {name}")
    return graph


def check_site_functions(bodies):
    """The whole-function sites read only what their replies are allowed to depend on, from their one reader:
    `Store::size` (capacity and layout reads, read by `parse::check_one`) and `snapshot::pages::decoded_bytes`
    (layout, `String::capacity` and `BigUint::bits`, through the page records' `decoded_bytes` from
    `Cache::decode_page`). `page_cache::unlock` is the drop of its guard."""
    # A sealed stand-in's value is its `source` definition.
    graph = pure_closure(bodies, ["nbe.Store.size.source"], LAYOUT | CAPACITY, set(), "Store::size")
    readers = sorted(name for name, called in graph.items() if "nbe.Store.size" in called)
    if readers != ["parse.check_one"]:
        raise ValueError(f"Store::size has readers besides parse::check_one: {readers}")

    footprints = sorted(n for n in bodies if n.endswith("Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes")
                        or n == "snapshot.pages.Footprint.indirect_bytes.default")
    pure_closure(bodies, ["snapshot.pages.decoded_bytes.source", *footprints],
                 LAYOUT | {"core.mem.size_of_val", "alloc.string.String.capacity", "num_bigint.biguint.BigUint.bits"},
                 {"indirect_bytes"}, "decoded_bytes")
    wrappers = sorted(name for name, called in graph.items() if "snapshot.pages.decoded_bytes" in called)
    for name in wrappers:
        body = " ".join(bodies[name].partition(":=")[2].split())
        if not name.endswith(".Insts.Leap_kernelStoragePageRecord.decoded_bytes") or not re.fullmatch(
                r"do snapshot\.pages\.decoded_bytes (?:[\w.']+|\([\w.' ]+\)) page", body):
            raise ValueError(f"{name} is not a page record's delegation to decoded_bytes: {body}")
    record_calls = sorted(name for name, body in bodies.items()
                          if re.search(r"(?<![\w.'])[\w']+Inst\d*\.decoded_bytes(?![\w.'])", body.partition(":=")[2]))
    if record_calls != ["storage.page_cache.Cache.decode_page"]:
        raise ValueError(f"PageRecord::decoded_bytes has callers besides Cache::decode_page: {record_calls}")

    # The write-back of `OnceLock::get_mut` is its borrow's end: `take_slot`, its one reader, applies the back
    # function exactly once on every returning arm, binds the result, and never returns the function itself.
    readers = sorted(n for n, b in bodies.items()
                     if re.search(r"(?<![\w.'])std\.sync\.once_lock\.OnceLock\.get_mut(?![\w.'])", b.partition(":=")[2]))
    if readers != ["storage.page_cache.take_slot"]:
        raise ValueError(f"OnceLock::get_mut has readers besides take_slot: {readers}")
    slot = bodies["storage.page_cache.take_slot"].partition(":=")[2]
    bound = re.search(r"let \(\w+, (\w+)\) ← std\.sync\.once_lock\.OnceLock\.get_mut \w+\n", slot)
    if not bound:
        raise ValueError("take_slot does not bind OnceLock::get_mut's back function")
    back = bound[1]
    arms = re.split(r"\n\s*\| (?:none|some \w+) =>", slot[bound.end():])
    if len(arms) != 3 or not arms[0].strip().startswith("match "):
        raise ValueError(f"take_slot does not match on OnceLock::get_mut's reply: {arms[0]!r}")
    for arm in arms[1:]:
        applied = re.findall(rf"^\s*let (\w+) := {back} (?:none|\(some \w+\))$", arm, re.M)
        if len(applied) != 1 or len(re.findall(rf"\b{back}\b", arm)) != 1:
            raise ValueError(f"take_slot does not apply {back} exactly once on an arm: {arm}")
        if not re.search(rf"\b{applied[0]}\b", arm.split(f"let {applied[0]} :=", 1)[1]):
            raise ValueError(f"take_slot drops the write-back {applied[0]}: {arm}")
        ok_lines = [line for line in arm.splitlines()
                    if re.match(r"^(?:(?:_root_\.)?Aeneas\.Std\.Result\.)?ok\b", line.strip())]
        if not ok_lines:
            raise ValueError(f"take_slot has no returning ok line on an arm: {arm}")
        if any(re.search(rf"\b{re.escape(back)}\b", line) for line in ok_lines):
            raise ValueError(f"take_slot returns {back}: {arm}")

    unlock = " ".join(bodies["storage.page_cache.unlock.source"].partition(":=")[2].split())
    if unlock != "do core.mem.drop guard" or "(guard : std.sync.poison.mutex.MutexGuard" not in bodies["storage.page_cache.unlock.source"]:
        raise ValueError(f"page_cache::unlock is not the drop of its guard: {unlock}")

    # Verify every `Mutex::new` call in the extracted definitions: the two idle-list creations
    # (`parse.checkers.Pool.new` confined to `CHECKERS`, and `parse.checkers.pool`) plus the four
    # non-idle kinds, each with exact multiplicity 1. Fail closed on any other creation.
    expected_mutex_news = {
        "parse.checkers.Pool.new": ("alloc.vec.Vec.new parse.checkers.Thread", 1),
        "parse.checkers.pool": ("alloc.vec.Vec.new parse.checkers.Thread", 1),
        "parse.checkers.Checkers.run": (None, 1),
        "parse.Input.dispatch_batch.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeMutexPairUsizeUsize.call_mut": (None, 1),
        "storage.page_cache.Cache.new_empty": (None, 1),
        "snapshot.STAGING_LOCK": (None, 1),
    }
    actual_mutex_news = {
        name: len(re.findall(r"\bstd\.sync\.poison\.mutex\.Mutex\.new\b", text.partition(":=")[2]))
        for name, text in bodies.items()
        if not name.startswith("std.sync.poison.mutex.Mutex.new")
        and re.search(r"\bstd\.sync\.poison\.mutex\.Mutex\.new\b", text.partition(":=")[2])
    }
    if set(actual_mutex_news) != set(expected_mutex_news):
        raise ValueError(
            f"unexpected Mutex::new call sites: got {sorted(actual_mutex_news)}, "
            f"expected {sorted(expected_mutex_news)}"
        )
    for name, (req_arg, req_count) in expected_mutex_news.items():
        if actual_mutex_news[name] != req_count:
            raise ValueError(f"{name}: expected {req_count} Mutex::new call, got {actual_mutex_news[name]}")
        rhs = " ".join(bodies[name].partition(":=")[2].split())
        if req_arg is not None and f"std.sync.poison.mutex.Mutex.new ({req_arg})" not in rhs:
            raise ValueError(f"{name}: idle Mutex::new argument changed from ({req_arg})")
    pool_new_callers = {
        name: len(re.findall(r"\bparse\.checkers\.Pool\.new\b", text.partition(":=")[2]))
        for name, text in bodies.items()
        if name != "parse.checkers.Pool.new"
        and re.search(r"\bparse\.checkers\.Pool\.new\b", text.partition(":=")[2])
    }
    if pool_new_callers != {"parse.checkers.CHECKERS": 1}:
        raise ValueError(f"parse.checkers.Pool.new must be called only once from CHECKERS, got {pool_new_callers}")
    checkers_rhs = " ".join(bodies["parse.checkers.CHECKERS"].partition(":=")[2].split())
    if checkers_rhs != "parse.checkers.Pool.new":
        raise ValueError(f"parse.checkers.CHECKERS is no longer parse.checkers.Pool.new: {checkers_rhs}")

def instructions(bodies):
    check_site_functions(bodies)
    with (ROOT / "inventory/m1-callsites.tsv").open() as f:
        edges = {(r["target"], r["caller"]) for r in csv.DictReader(f, delimiter="\t")}
    sites = []
    for target, label in BOUNDARIES.items():
        seen = set()
        open_helpers, owner_to_helper, _, _ = recursion_metadata()
        for caller in bodies:
            if caller in open_helpers:
                continue
            helper = owner_to_helper.get(caller)
            body = bodies[helper] if helper is not None else bodies[caller]
            uses = list(re.finditer(r"(?<![.\w'])" + re.escape(target) + r"(?![.\w'])", body))
            if not uses:
                continue
            # The compiler tables name mutually recursive groups and their
            # generated proofs; the source body identifies the instruction.
            candidates = ["Kernel." + caller, "Kernel." + caller + ".mutual"]
            if helper is not None:
                candidates.append("Kernel." + helper)
            for key in candidates:
                if (target, key) in edges:
                    seen.add(key)
            for i, use in enumerate(uses):
                parts = caller.split(".")
                tag = label + "_" + "_".join(parts)
                if len(uses) > 1:
                    tag += "_" + str(i)
                sites.append((tag, target, caller))
        expected = {c for t, c in edges if t == target and "._proof_" not in c}
        if seen != expected:
            raise ValueError(f"unmatched compiler edge for {target}: {expected ^ seen}")
    # A target called at several places without a callback dictionary is one site: its calls share one argument and
    # reply type, so a label per caller would carry no information.
    plain = {}
    for tag, target, caller in sites:
        if not callback_instances(target, caller, bodies[caller], bodies):
            plain.setdefault(target, []).append(tag)
    merged = {target for target, tags in plain.items() if len(tags) > 1}
    return [(BOUNDARIES[target], target, None) for target in sorted(merged)] + [
        site for site in sites if site[1] not in merged]


def top_split(text, sep):
    """Split at `sep` outside parentheses."""
    parts, depth, cur, i = [], 0, "", 0
    while i < len(text):
        c = text[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        if depth == 0 and text.startswith(sep, i):
            parts.append(cur)
            cur, i = "", i + len(sep)
            continue
        cur += c
        i += 1
    return parts + [cur]


def unparen(text):
    """`text` without parentheses that enclose all of it."""
    text = text.strip()
    while text.startswith("(") and text.endswith(")"):
        depth = 0
        for i, c in enumerate(text):
            depth += c == "("
            depth -= c == ")"
            if depth == 0 and i < len(text) - 1:
                return text
        text = text[1:-1].strip()
    return text


def fnonce(bodies, inst):
    """The closure, argument and output types of a closure dictionary, applied to its arguments."""
    name, *applied = unparen(inst).split()
    header = " ".join(bodies[name].partition(":=")[0].split()[1:]).removeprefix(name).strip()
    binders, ty = split_binders_and_type(header)
    for value, param in zip(applied, re.findall(r"\((\w+) : [^)]*\)", binders)):
        bound = re.search(r"\{(\w+) : Type _\}", binders)
        target = " ".join(bodies[value].partition(":=")[0].split()[1:]).removeprefix(value)
        arg = re.search(r":\s*\S+\s+(\S+)\s*$", target)
        if not bound or not arg:
            raise ValueError(f"unresolved dictionary {inst}")
        ty = re.sub(rf"\b{bound[1]}\b", arg[1], ty)
    head, *args = [a for a in top_split(ty, " ") if a]
    if head != "core.ops.function.FnOnce" or len(args) != 3:
        raise ValueError(f"{inst} is not a FnOnce dictionary: {ty}")
    return [unparen(a) for a in args]


def split_signature(sig):
    parameters, ty = split_binders_and_type(sig)
    if parameters:
        raise ValueError(f"expected a monomorphic instruction: {sig}")
    parts = ty.split(" → ")
    if not parts[-1].startswith("Result "):
        raise ValueError(f"instruction does not return Result: {sig}")
    return parts[:-1], parts[-1].removeprefix("Result ")


def concrete_arguments(bodies, callee):
    """First dictionary argument at each concrete invocation of a generic caller."""
    uses = []
    for name, body in bodies.items():
        # Restrict to the RHS; the declaration header also names the callee.
        rhs = body.partition(":=")[2]
        for m in re.finditer(re.escape(callee) + r"(?![.\w'])\s+(\S+)", rhs):
            inst = m[1]
            if inst not in bodies:
                raise ValueError(f"{name}: unresolved specialization of {callee}: {inst}")
            if inst not in uses:
                uses.append(inst)
    if not uses:
        raise ValueError(f"no concrete invocation of {callee}")
    return uses


def callback_instances(target, caller, body, bodies):
    if target == "parse.catch_worker":
        m = re.search(r"parse\.catch_worker\s+(?:\(([\w.']+)\s+(\w+)\)|([\w.']+))", body)
        if not m:
            raise ValueError(f"{caller}: unrecognized catch dictionary")
        if m[3] in bodies:
            return [("catch", m[3])]
        dictionary, parameter = m[1], m[2]
        if dictionary not in bodies or parameter != "RangesInst":
            raise ValueError(f"{caller}: unresolved catch dictionary {m[0]}")
        return [("catch", f"({dictionary} {inst})") for inst in concrete_arguments(bodies, caller)]
    return []


def page_record_kinds(bodies):
    """The page record element types of the image, imageless ones included: each `PageRecord` impl's constructor
    name, element type and dictionary, read from its `decoded_bytes` and `PAGE`."""
    kinds = []
    suffix = ".Insts.Leap_kernelStoragePageRecord.decoded_bytes"
    for name in sorted(n for n in bodies if n.endswith(suffix)):
        prefix = name.removesuffix(".decoded_bytes")
        element = re.search(r"\(\w+ : Slice (.+?)\) :\s*Result", " ".join(bodies[name].split()))
        if not element:
            raise ValueError(f"{name}: no page argument")
        page_name = f"{prefix}.PAGE"
        if page_name not in bodies:
            raise ValueError(f"{name}: missing {page_name}")
        page_match = re.search(r":=\s*(\d+)#usize\b", " ".join(bodies[page_name].split()))
        if not page_match or int(page_match[1]) <= 0:
            raise ValueError(f"{page_name}: expected positive usize literal, got {bodies[page_name]!r}")
        kinds.append((prefix.removesuffix(".Insts.Leap_kernelStoragePageRecord").rsplit(".", 1)[-1], element[1], prefix))
    if not kinds:
        raise ValueError("no PageRecord implementation in the image")
    if len({ctor for ctor, _, _ in kinds}) != len(kinds):
        raise ValueError(f"page record kinds share a name: {[ctor for ctor, _, _ in kinds]}")
    return kinds


def emit_page_record_kinds(bodies):
    """The page record kinds of the image, with their element types, page lengths and records."""
    kinds = page_record_kinds(bodies)
    lines = ["inductive PageRecordKind where"]
    lines += [f"  | {ctor}" for ctor, _, _ in kinds]
    lines += ["", "abbrev PageRecordKind.Elem : PageRecordKind → Type"]
    lines += [f"  | .{ctor} => {element}" for ctor, element, _ in kinds]
    lines += ["", "def PageRecordKind.pageLen : PageRecordKind → Nat"]
    lines += [f"  | .{ctor} => {prefix}.PAGE.val" for ctor, _, prefix in kinds]
    lines += ["", "def PageRecordKind.record : (k : PageRecordKind) → storage.PageRecord k.Elem"]
    lines += [f"  | .{ctor} => {prefix}" for ctor, _, prefix in kinds]
    print("""-- Generated by kernel/verification/aeneas/gen-host-graph.py.
module

public import Kernel

@[expose] public section
noncomputable section
open Aeneas Aeneas.Std Result Kernel
namespace Leap.Host.Generated

""" + "\n".join(lines) + "\n\nend Leap.Host.Generated")


def kind_definitions(bodies):
    """The two once-cell levels of the page cache and the mutex kinds."""
    lines = ["""/-- The page cache's two once-cell levels: a super-block of page slots, and a decoded page. -/
inductive OnceLockLevel where
  | super | page

abbrev OnceLockLevel.Value (k : PageRecordKind) : OnceLockLevel → Type
  | .super => Slice (std.sync.once_lock.OnceLock (Slice k.Elem))
  | .page => Slice k.Elem

/-- The initializer closure `Cache::get` passes at each level. -/
abbrev OnceLockLevel.Closure (k : PageRecordKind) : OnceLockLevel → Type
  | .super => storage.page_cache.Cache.get.closure k.Elem
  | .page => storage.page_cache.Cache.get.closure_1 k.Elem

def OnceLockLevel.init (k : PageRecordKind) :
    (l : OnceLockLevel) → core.ops.function.FnOnce (l.Closure k) Unit (l.Value k)
  | .super => storage.page_cache.Cache.get.closure.Insts.CoreOpsFunctionFnOnceTupleBoxSliceOnceLockBoxSlice k.record
  | .page => storage.page_cache.Cache.get.closure_1.Insts.CoreOpsFunctionFnOnceTupleBoxSlice k.record

/-- The mutexes the kernel creates: a page cache's residents, a claim queue, a checking pool's idle list
(the `CHECKERS` static's or a private pool's), a work's result handle, and the process-wide `STAGING_LOCK`
static (uniqueness checked by `check-staging-lock.py`). -/
inductive MutexKind where
  | residents (k : PageRecordKind)
  | claimQueue
  | idle
  | handle
  | staging

abbrev MutexKind.Value : MutexKind → Type
  | .residents k => storage.page_cache.Residents k.Elem
  | .claimQueue => Std.Usize × Std.Usize
  | .idle => alloc.vec.Vec parse.checkers.Thread
  | .handle => std.sync.mpsc.Receiver (MessageKind.result.Msg)
  | .staging => Unit

/-- The flat tables and page caches whose shared allocation is queried. -/
inductive ArcStrongCountKind where
  | flat (k : Leap.Statement.PureFlatMapKind)
  | cache (k : PageRecordKind)

abbrev ArcStrongCountKind.Value : ArcStrongCountKind → Type
  | .flat k => k.Val
  | .cache k => storage.page_cache.Cache k.Elem"""]
    return "\n".join(lines)

def emit_instructions(bodies, sites):
    signatures = dict(parse_template_decls(GEN / "FunsExternal_Template.lean")[0])

    ctors, args, replies, calls = [], [], [], []
    for tag, target, caller in sites:
        callbacks = callback_instances(target, caller, bodies[caller], bodies) if caller else []
        if callbacks:
            # The site fixes the closure's dictionary: the argument is the closure's captures.
            for index, (kind, inst) in enumerate(callbacks):
                label = f"{tag}_{index}"
                closure, inputs, output = fnonce(bodies, inst)
                ctors.append("  | " + label)
                state, carried = top_split(inputs, " × ")
                result, back = top_split(output, " × ")
                if carried.strip() != back.strip():
                    raise ValueError(f"{inst}: catch closure does not return its carried state: {output}")
                args.append(f"  | .{label} => {state} × {carried} × {closure}")
                replies.append(f"  | .{label} => core.result.Result {result} Unit × {carried}")
                calls.append(f"  | .{label}, (s, o, f) => parse.catch_worker {inst} s o f")
            continue
        parameters, result = split_signature(signatures[target])
        ctors.append("  | " + tag)
        args.append(f"  | .{tag} => " + (" × ".join(parameters) or "Unit"))
        replies.append(f"  | .{tag} => {result}")
        names = [f"a{i}" for i in range(len(parameters))]
        pattern = ("(" + ", ".join(names) + ")" if len(names) > 1 else names[0] if names else "()")
        calls.append(f"  | .{tag}, {pattern} => " + " ".join([target, *names]))

    # The call sites the `exclusive` and `vecCapacity` sites cover.
    for caller, operation, receivers in (
        ("verified_exclusive.arc_exclusive_mut", "alloc.sync.Arc.get_mut", ["a"]),
        ("storage.Base.append", "alloc.vec.Vec.capacity", ["tail", "values"]),
    ):
        actual = re.findall(re.escape(operation) + r"\s+alloc\.alloc\.Global\s+(\w+)", bodies[caller])
        if actual != receivers:
            raise ValueError(f"{caller}: unexpected {operation} receivers: {actual}")
    ctors.append("  | exclusive (k : OpeningArc)")
    args.append("  | .exclusive k => alloc.sync.Arc k.Value")
    replies.append("  | .exclusive k => Option k.Value × (Option k.Value → alloc.sync.Arc k.Value)")
    calls.append("  | .exclusive _, arc => alloc.sync.Arc.get_mut alloc.alloc.Global arc")
    ctors.append("  | vecCapacity (k : ArenaVector)")
    args.append("  | .vecCapacity k => alloc.vec.Vec k.Element")
    replies.append("  | .vecCapacity _ => Std.Usize")
    calls.append("  | .vecCapacity _, v => alloc.vec.Vec.capacity alloc.alloc.Global v")

    # Capacity reads on the term store's hint maps and caches, and the two whole-function sites.
    fx = "rustc_hash.FxBuildHasher alloc.alloc.Global"
    for tag, key in (("hintTailCapacity", "Std.U32"), ("cacheCapacity", "Std.U128")):
        ctors.append(f"  | {tag}")
        args.append(f"  | .{tag} => std.collections.hash.map.HashMap {key} Std.U32 {fx}")
        replies.append(f"  | .{tag} => Std.Usize")
        calls.append(f"  | .{tag}, m => std.collections.hash.map.HashMap.capacity m")
    ctors.append("  | storeSize")
    args.append("  | .storeSize => nbe.Store")
    replies.append("  | .storeSize => Std.Usize")
    calls.append("  | .storeSize, s => nbe.Store.size s")
    ctors.append("  | decodedBytes (k : PageRecordKind)")
    args.append("  | .decodedBytes k => Slice k.Elem")
    replies.append("  | .decodedBytes _ => Std.Usize")
    calls.append("  | .decodedBytes k, page => k.record.decoded_bytes page")

    # The std synchronization cells of the page cache and the claim queues.
    once = "std.sync.once_lock.OnceLock"
    mutex = "std.sync.poison.mutex"
    for ctor, arg, reply, call in (
        ("onceLockNew (k : PageRecordKind) (l : OnceLockLevel)", ".onceLockNew _ _ => Unit",
         f".onceLockNew k l => {once} (l.Value k)", f".onceLockNew k l, () => {once}.new (l.Value k)"),
        ("onceLockGetOrInit (k : PageRecordKind) (l : OnceLockLevel)",
         f".onceLockGetOrInit k l => {once} (l.Value k) × l.Closure k", ".onceLockGetOrInit k l => l.Value k",
         f".onceLockGetOrInit k l, (c, f) => {once}.get_or_init (l.init k) c f"),
        ("onceLockGetMut (k : PageRecordKind)", f".onceLockGetMut k => {once} (OnceLockLevel.super.Value k)",
         f".onceLockGetMut k => Option (OnceLockLevel.super.Value k) × "
         f"(Option (OnceLockLevel.super.Value k) → {once} (OnceLockLevel.super.Value k))",
         f".onceLockGetMut _, c => {once}.get_mut c"),
        ("onceLockGetMutBack (k : PageRecordKind)",
         f".onceLockGetMutBack k => (Option (OnceLockLevel.super.Value k) → {once} (OnceLockLevel.super.Value k)) × "
         "Option (OnceLockLevel.super.Value k)",
         f".onceLockGetMutBack k => {once} (OnceLockLevel.super.Value k)",
         ".onceLockGetMutBack _, (back, v) => ok (back v)"),
        ("onceLockTake (k : PageRecordKind)", f".onceLockTake k => {once} (OnceLockLevel.page.Value k)",
         f".onceLockTake k => Option (OnceLockLevel.page.Value k) × {once} (OnceLockLevel.page.Value k)",
         f".onceLockTake _, c => {once}.take c"),
        ("mutexNew (m : MutexKind)", ".mutexNew m => m.Value", f".mutexNew m => {mutex}.Mutex m.Value",
         f".mutexNew _, v => {mutex}.Mutex.new v"),
        ("mutexLock (m : MutexKind)", f".mutexLock m => {mutex}.Mutex m.Value",
         f".mutexLock m => core.result.Result ({mutex}.MutexGuard m.Value) "
         f"(std.sync.poison.PoisonError ({mutex}.MutexGuard m.Value))", f".mutexLock _, m => {mutex}.Mutex.lock m"),
        ("mutexUnlock (m : MutexKind)", f".mutexUnlock m => {mutex}.MutexGuard m.Value",
         ".mutexUnlock _ => Unit", ".mutexUnlock _, g => storage.page_cache.unlock g"),
    ):
        ctors.append("  | " + ctor)
        args.append("  | " + arg)
        replies.append("  | " + reply)
        calls.append("  | " + call)

    # The files the bootstrap snapshot is written through: the general std::fs rows, and `BufWriter`'s public
    # contract over a file (a pending buffer that its writes append to and its flushes empty into the file).
    err = "core.io.error.Error"
    pathbuf = "(Shared0T.Insts.CoreConvertAsRef std.path.PathBuf.Insts.CoreConvertAsRefPath)"
    path = "(Shared0T.Insts.CoreConvertAsRef std.path.Path.Insts.CoreConvertAsRefPath)"
    file = "std.fs.File"
    write, seek = f"{file}.Insts.CoreIoWriteWrite", f"{file}.Insts.CoreIoSeekSeek"
    buf = "alloc.io.buffered.bufwriter.BufWriter"
    bw = f"({buf} {file})"
    for ctor, arg, reply, call in (
        ("processId", "Unit", "Std.U32", "() => std.process.id"),
        # The path leads: a rule's leading binders of finite types range over their values, as site kinds do.
        ("fileOpen", "std.path.PathBuf × std.fs.OpenOptions", f"core.result.Result {file} {err}",
         f"(p, o) => std.fs.OpenOptions.open {pathbuf} o p"),
        ("fileSyncAll", file, f"core.result.Result Unit {err}", f"f => {file}.sync_all f"),
        ("fsRename", "std.path.PathBuf × std.path.Path", f"core.result.Result Unit {err}",
         f"(a, b) => std.fs.rename {pathbuf} {path} a b"),
        ("bufNew", f"Std.Usize × {file}", bw, f"(n, f) => {buf}.with_capacity {write} n f"),
        ("bufWriteAll", f"{bw} × Slice Std.U8", f"(core.result.Result Unit {err}) × {bw}",
         f"(w, b) => {buf}.Insts.CoreIoWriteWrite.write_all {write} w b"),
        ("bufFlush", bw, f"(core.result.Result Unit {err}) × {bw}", f"w => {buf}.Insts.CoreIoWriteWrite.flush {write} w"),
        ("bufSeek", f"{bw} × core.io.seek.SeekFrom", f"(core.result.Result Std.U64 {err}) × {bw}",
         f"(w, s) => {buf}.Insts.CoreIoSeekSeek.seek {write} {seek} w s"),
        ("bufStreamPosition", bw, f"(core.result.Result Std.U64 {err}) × {bw}",
         f"w => {buf}.Insts.CoreIoSeekSeek.stream_position {write} {seek} w"),
        ("bufIntoInner", bw, f"core.result.Result {file} (alloc.io.buffered.IntoInnerError {bw})",
         f"w => {buf}.into_inner {write} w"),
        # A base's temporary file, removed on every error after it is created (`Staged::discard`).
        ("removeFile", "std.path.PathBuf", f"core.result.Result Unit {err}", f"p => std.fs.remove_file {pathbuf} p"),
        # The alignment of a caller's image backing (`flat::mapped::aligned`): equal bytes at two addresses can differ.
        ("mappedAligned", "Slice Std.U8", "Bool", "s => flat.mapped.aligned s"),
    ):
        ctors.append("  | " + ctor)
        args.append(f"  | .{ctor} => {arg}")
        replies.append(f"  | .{ctor} => {reply}")
        calls.append(f"  | .{ctor}, {call}")

    # The checking pool's std calls (`parse/checkers.rs`): its two channels (tasks to a thread, a work's result back),
    # the result handle's `Mutex::into_inner`, and the thread start.
    mpsc = "std.sync.mpsc"
    spawned = "parse.checkers.spawn.closure_1"
    started = "parse.checkers.Checkers.start.closure"
    for ctor, arg, reply, call in (
        ("channelNew (k : MessageKind)", ".channelNew _ => Unit",
         f".channelNew k => {mpsc}.Sender k.Msg × {mpsc}.Receiver k.Msg", f".channelNew k, () => {mpsc}.channel k.Msg"),
        ("send (k : MessageKind)", f".send k => {mpsc}.Sender k.Msg × k.Msg",
         f".send k => core.result.Result Unit ({mpsc}.SendError k.Msg)", f".send k, (s, v) => {mpsc}.Sender.send (T := k.Msg) s v"),
        ("recv (k : MessageKind)", f".recv k => {mpsc}.Receiver k.Msg",
         f".recv k => core.result.Result k.Msg {mpsc}.RecvError", f".recv _, r => {mpsc}.Receiver.recv r"),
        ("senderClone (k : MessageKind)", f".senderClone k => {mpsc}.Sender k.Msg", f".senderClone k => {mpsc}.Sender k.Msg",
         f".senderClone _, s => {mpsc}.Sender.Insts.CoreCloneClone.clone s"),
        ("mutexIntoInner", f".mutexIntoInner => {mutex}.Mutex MutexKind.handle.Value",
         f".mutexIntoInner => core.result.Result MutexKind.handle.Value (std.sync.poison.PoisonError MutexKind.handle.Value)",
         f".mutexIntoInner, m => {mutex}.Mutex.into_inner m"),
        ("spawn", f".spawn => std.thread.builder.Builder × {started} × parse.checkers.Checkers",
         f".spawn => core.result.Result (std.thread.join_handle.JoinHandle Unit) {err}",
         f".spawn, (b, f) => std.thread.builder.Builder.spawn ({spawned}.Insts.CoreOpsFunctionFnOnceTupleTuple "
         f"{started}.Insts.CoreOpsFunctionFnOnceTupleCheckersTuple) b f"),
        # The checkpoint counter's read-modify-write (`next_checkpoint`).
        ("atomicUpdate", ".atomicUpdate => core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64) × "
         "core.sync.atomic.Ordering × core.sync.atomic.Ordering × parse.transaction.next_checkpoint.closure",
         ".atomicUpdate => core.result.Result Std.U64 Std.U64",
         ".atomicUpdate, (a, set, fetch, f) => core.sync.atomic.AtomicU64Align8U64.fetch_update "
         "parse.transaction.next_checkpoint.closure.Insts.CoreOpsFunctionFnMutTupleU64OptionU64 a set fetch f"),
        # A cancellation flag's read (`AtomicBool::load`, which `CancelToken::poll` makes at a heartbeat).
        ("atomicBoolLoad", ".atomicBoolLoad => core.sync.atomic.Atomic Bool (core.sync.atomic.private.Align1 Std.U8) × "
         "core.sync.atomic.Ordering", ".atomicBoolLoad => Bool",
         ".atomicBoolLoad, (a, o) => core.sync.atomic.AtomicBoolAlign1U8.load a o"),
        # The calling thread's declaring limits (`LocalKey<Cell<Limits>>::get` on `DECLARING`).
        ("localKeyGet", ".localKeyGet => std.thread.local.LocalKey (core.cell.Cell limits.Limits)",
         ".localKeyGet => limits.Limits", ".localKeyGet, k => std.thread.local.LocalKeyCell.get limits.DECLARING.limitsCopy k"),
    ):
        ctors.append("  | " + ctor)
        args.append("  | " + arg)
        replies.append("  | " + reply)
        calls.append("  | " + call)

    ctors.append("  | arcStrongCount (k : ArcStrongCountKind)")
    args.append("  | .arcStrongCount k => alloc.sync.Arc k.Value")
    replies.append("  | .arcStrongCount _ => Std.Usize")
    calls.append("  | .arcStrongCount _, a => alloc.sync.Arc.strong_count alloc.alloc.Global a")
    ctors.append("  | arcPtrEqImage")
    args.append("  | .arcPtrEqImage => alloc.sync.Arc flat.Image × alloc.sync.Arc flat.Image")
    replies.append("  | .arcPtrEqImage => Bool")
    calls.append("  | .arcPtrEqImage, (a, b) => alloc.sync.Arc.ptr_eq (T := flat.Image) alloc.alloc.Global a b")

    print("""-- Generated by kernel/verification/aeneas/gen-host-graph.py.
module

public import Kernel
public import LeapRefinement.Host.Recorded
public import LeapRefinement.Host.WorkerResources
public import LeapRefinement.Statement.PureHost

@[expose] public section
noncomputable section
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
namespace Leap.Host.Generated

{kinds}

inductive Site where""".replace("{kinds}", kind_definitions(bodies)))
    print("\n".join(ctors))
    for name, body in (("Arg", args), ("Reply", replies)):
        print(f"\ndef {name} : Site → Type\n" + "\n".join(body))
    print("\nabbrev signature : Signature := ⟨Site, Arg, Reply⟩")
    print("\ndef sourceCall : (k : signature.Site) → signature.Arg k → Result (signature.Reply k)\n" + "\n".join(calls))

    print("\nend Leap.Host.Generated")


def emit_rules():
    """One read rule per site constructor, at its kind binders, from the generated `sourceCall` table. A rule is indexed
    by the source call it implements, so this is a specification module: the cores built from its rules name only
    their bodies."""
    text = (ROOT / "src/LeapRefinement/Host/Instructions.lean").read_text()
    site = text.split("inductive Site where\n", 1)[1].split("\n\n", 1)[0]
    binders = {m[1]: m[2].strip() for m in re.finditer(r"^  \| (\w+)(.*)$", site, re.M)}
    calls = text.split("def sourceCall : (k : signature.Site) → signature.Arg k → Result (signature.Reply k)\n", 1)[1].split("\n\n", 1)[0]
    print("""-- Generated by kernel/verification/aeneas/gen-host-graph.py.
module

public import LeapRefinement.Host.BodyComposition
meta import LeapRefinement.Host.ReadCheck

@[expose] public section
noncomputable section
open Aeneas Aeneas.Std Result Kernel Leap.Host.Generated Leap.Host.Occurrence
namespace Leap.Host.Generated.Rule""")
    for m in re.finditer(r"^  \| \.(\w+)((?: \w+)*), (\(\)|\([\w, ]+\)|\w+) => (.+)$", calls, re.M):
        ctor, _, pattern, rhs = m.groups()
        params = binders[ctor]
        head = f"def {ctor} {params}".rstrip()
        kinds = " ".join(re.findall(r"\((\w+) :", params))
        site_expr = f"(Site.{ctor} {kinds})" if kinds else f"Site.{ctor}"
        if pattern in kinds.split():
            rhs = re.sub(rf"\b{pattern}\b", "x", rhs)
            pattern = "x"
        if ctor == "onceLockGetMutBack":
            # The write-back applies the back function the `onceLockGetMut` reply handed out.
            value = "Option (OnceLockLevel.super.Value k)"
            print(f"\n{head} (back : {value} → std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))"
                  f" (v : {value}) :\n    BodyImplementation Leap.Host.Generated.sourceCall ({rhs}) :=\n"
                  f"  BodyImplementation.read (source := Leap.Host.Generated.sourceCall) {site_expr} (back, v)")
        elif pattern == "()":
            print(f"\n{head} : BodyImplementation Leap.Host.Generated.sourceCall ({rhs}) :=\n  BodyImplementation.read (source := Leap.Host.Generated.sourceCall) {site_expr} ()")
        elif pattern.startswith("("):
            vs = " ".join(v.strip() for v in pattern[1:-1].split(","))
            print(f"\n{head} : ∀ {vs}, BodyImplementation Leap.Host.Generated.sourceCall ({rhs}) :=\n"
                  f"  fun {vs} => BodyImplementation.read (source := Leap.Host.Generated.sourceCall) {site_expr} {pattern}")
        else:
            print(f"\n{head} ({pattern} : Arg {site_expr}) : BodyImplementation Leap.Host.Generated.sourceCall ({rhs}) :=\n"
                  f"  BodyImplementation.read (source := Leap.Host.Generated.sourceCall) {site_expr} {pattern}")
    print("\nend Leap.Host.Generated.Rule")
    # The write-back's reply is the back function an `onceLockGetMut` reply handed out, confined by the core check.
    print("\ncheck_host_rules Generated within @id Leap.Host.Generated.Site\n\ncheck_site_heads Generated except [Leap.Host.Generated.Site.onceLockGetMutBack]")


# The entry points of the multi-module ABI (`m6EntryCode`): module views, module artifacts, the bootstrap snapshot, and
# freezing and thawing an input.
MODULE_ENTRIES = [
    "parse.Input.new_root",
    "parse.views.Input.name_native_module",
    "parse.views.Input.register_unexposed_defs",
    "parse.views.Input.enter_root_view",
    "parse.artifact.Input.begin_module_artifact",
    "parse.artifact.io.Input.commit_module_artifact",
    "parse.artifact.Input.rollback_module_artifact",
    "parse.artifact.io.Input.import_module_artifact",
    "snapshot.write_bootstrap",
    "snapshot.load_bootstrap_mapped",
    "snapshot.load_bootstrap_mapped_root",
    "snapshot.thaw.freeze",
    "snapshot.thaw.thaw'",
    "parse.checkers.pool",
]


# The closure a checking thread runs (`threadEntryCode`): `spawn`'s `closure_1` calls it on the thread `spawn` starts.
THREAD_START = "parse.checkers.Checkers.start.closure.Insts.CoreOpsFunctionFnOnceTupleCheckersTuple.call_once"
# The destructor `Staged::drop`, which runs as a pinned unwinding child (`Entry.stagedDrop`).
STAGED_DROP = "snapshot.Staged.Insts.CoreOpsDropDrop.drop"


def site_reaching(bodies):
    """The functions on `Call` paths that reach a host site, below the whole-function sites, and the call graph."""
    graph = callees(bodies)
    calls = (ROOT / "src/LeapRefinement/EndStatement/Calls.lean").read_text()
    # A checking thread's start closure (`threadEntryCode`) and `Staged::drop` (`Entry.stagedDrop`) are roots no body calls directly.
    roots = sorted(n for n in set(re.findall(r"Kernel\.([\w.']+)", calls)) | {THREAD_START, STAGED_DROP} | set(MODULE_ENTRIES)
                   if n in bodies)
    barrier = {"nbe.Store.size", "snapshot.pages.decoded_bytes", "storage.page_cache.unlock"}
    reach, stack = set(), list(roots)
    while stack:
        n = stack.pop()
        if n in reach:
            continue
        reach.add(n)
        if n not in barrier and not n.endswith(".Insts.Leap_kernelStoragePageRecord.decoded_bytes"):
            stack.extend(graph[n])
    token = IDENT_TOKEN
    symbols = set(BOUNDARIES) | REFUSED | {"limits.Budget.from"}
    open_helpers, owner_to_helper, _, _ = recursion_metadata()
    direct = {n for n in reach if n not in open_helpers and (
        set(token.findall(logical_rhs(bodies, owner_to_helper, n))) & symbols
        or re.search(r"Inst\d*\.decoded_bytes", logical_rhs(bodies, owner_to_helper, n)))}
    callers = {}
    for a, bs in graph.items():
        for b in bs:
            callers.setdefault(b, set()).add(a)
    up, stack = set(), list(direct)
    while stack:
        n = stack.pop()
        if n in up:
            continue
        up.add(n)
        stack.extend(callers.get(n, ()))
    wrappers = {n for n in reach if n.endswith(".Insts.Leap_kernelStoragePageRecord.decoded_bytes")}
    return (up & reach) - barrier - wrappers, graph


def generic(body):
    """A function with type or dictionary binders: its bodies are derived per instance where it is called."""
    return bool(re.search(r"[{(]\w+ : Type|\(\w*Inst\d* :", body.partition(":=")[0]))


def computes(body):
    """A function returning a `Result`, not a dictionary or a constant."""
    _, ty = split_binders_and_type(" ".join(body.partition(":=")[0].split()[2:]))
    return ty.split(" → ")[-1].startswith("Result ")


# The Aeneas library's `partial_fixpoint`s a body derives through (`Vec::from_iter`'s `iterToList`) are not exposed by
# their module: the derivation modules import its private scope to unfold them and realize their equations.
LIBRARY_FIXPOINTS = "import all Aeneas.Std.Alloc.Vec.IntoIter"


def funs_mutual_blocks():
    """Map each member of a Lean `mutual ... end` block in `Funs.lean` to `(first_member, members)` in order."""
    text = (GEN / "Funs.lean").read_text()
    blocks = re.findall(r"^mutual\n(.*?)^end\b", text, re.M | re.S)
    by_member = {}
    for b in blocks:
        defs = re.findall(r"^(?:def|partial def|noncomputable def|private def)\s+([^\s(:{]+)", b, re.M)
        if len(defs) > 1:
            for d in defs:
                by_member[d] = (defs[0], defs)
    _, _, mutual_groups, _ = recursion_metadata()
    for defs in mutual_groups:
        if len(defs) > 1:
            for d in defs:
                if d in by_member:
                    raise ValueError(f"mutual_groups member {d} already in another mutual block")
                by_member[d] = (defs[0], defs)
    return by_member


def emit_derive_cmds(inst, refused, funcs, recovers, mutuals):
    """Emit per-function and per-mutual-member derivation commands, each in its own command budget."""
    cmd = "derive_host_recovers" if recovers else "derive_host_bodies"
    lines = []
    seen_mutual = set()
    for f in funcs:
        short = f[len("Kernel."):] if f.startswith("Kernel.") else f
        if short in mutuals:
            f0, members = mutuals[short]
            if f0 in seen_mutual:
                continue
            seen_mutual.add(f0)
            n = len(members)
            lines.append(f"derive_host_mutual_setup {inst} Kernel.{f0}")
            for j in range(n):
                lines.append(f"derive_host_mutual_member {inst} {refused} Kernel.{f0} {j}")
            lines.append(f"derive_host_mutual_members {inst} Kernel.{f0}")
            for i in range(0, n, 12):
                js = " ".join(str(j) for j in range(i, min(i + 12, n)))
                lines.append(f"derive_host_mutual_wrap {inst} Kernel.{f0} {js}")
        else:
            lines.append(f"{cmd} {inst} {refused} {f}")
    return lines


def emit_reads_cmds(inst, mod, funcs, mutuals):
    """Emit per-function and per-mutual-member read-site derivation commands (no heartbeat resets)."""
    lines = []
    seen_mutual = set()
    for f in funcs:
        short = f[len("Kernel."):] if f.startswith("Kernel.") else f
        if short in mutuals:
            f0, members = mutuals[short]
            if f0 in seen_mutual:
                continue
            seen_mutual.add(f0)
            n = len(members)
            lines.append(f"derive_reads_mutual_sites {inst} Kernel.{f0}")
            for j in range(n):
                lines.append(f"derive_reads_mutual_member {inst} Kernel.{f0} {j}")
            lines.append(f"derive_reads_mutual_finish {inst} Kernel.{f0}")
            for i in range(0, n, 12):
                fs = " ".join(f"Kernel.{m}" for m in members[i:i + 12])
                lines.append(f"derive_reads_for {inst} {mod} {fs}")
        else:
            lines.append(f"derive_reads_for {inst} {mod} {f}")
    lines.append(f"derive_reads_within {inst} {mod}")
    return lines


def emit_same_cmds(mod, funcs, mutuals):
    """Emit per-function and per-mutual-member twin-vs-fine comparison commands (no heartbeat resets)."""
    lines = []
    seen_mutual = set()
    for f in funcs:
        short = f[len("Kernel."):] if f.startswith("Kernel.") else f
        if short in mutuals:
            f0, members = mutuals[short]
            if f0 in seen_mutual:
                continue
            seen_mutual.add(f0)
            n = len(members)
            for j in range(n):
                lines.append(f"derive_same_mutual_member Kernel.{f0} {j}")
            lines.append(f"derive_same_mutual_finish Kernel.{f0}")
            for i in range(0, n, 12):
                fs = " ".join(f"Kernel.{m}" for m in members[i:i + 12])
                lines.append(f"derive_same_for {mod} {fs}")
        else:
            lines.append(f"derive_same_for {mod} {f}")
    lines.append(f"derive_same_histories {mod}")
    return lines


def plan_layers(bodies, reaching, graph):
    """Group monomorphic functions by dependency depth, tracing through generic calls and external models."""
    external = external_models((GEN / "FunsExternal.lean").read_text())
    open_helpers, _, _, _ = recursion_metadata()
    mono = {n for n in reaching if n not in external and n not in open_helpers
            and not generic(bodies[n]) and computes(bodies[n])}
    deps = {}
    def mono_deps(n):
        found, stack, seen = set(), list(graph[n]), set()
        while stack:
            c = stack.pop()
            if c in seen or c not in reaching:
                continue
            seen.add(c)
            if c in mono:
                found.add(c)
            else:
                stack.extend(graph[c])
        return found - {n}
    for n in mono:
        deps[n] = mono_deps(n)
    # Strongly connected groups are one unit: a mutual block's members are derived together.
    index, low, onstack, stack, comp, counter = {}, {}, set(), [], {}, [0]
    sys.setrecursionlimit(100000)
    def strong(v):
        index[v] = low[v] = counter[0]; counter[0] += 1; stack.append(v); onstack.add(v)
        for w in deps[v]:
            if w not in index:
                strong(w); low[v] = min(low[v], low[w])
            elif w in onstack:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            group = []
            while True:
                w = stack.pop(); onstack.discard(w); group.append(w)
                if w == v:
                    break
            for w in group:
                comp[w] = v
    for v in sorted(mono):
        if v not in index:
            strong(v)
    layer = {}
    def depth(v):
        if v in layer:
            return layer[v]
        layer[v] = 0
        layer[v] = 1 + max((depth(comp[d]) for d in deps_of[v]), default=-1)
        return layer[v]
    groups = {}
    for v in mono:
        groups.setdefault(comp[v], set()).add(v)
    deps_of = {g: {comp[d] for v in members for d in deps[v]} - {g} for g, members in groups.items()}
    for g in sorted(groups):
        depth(g)
    levels = [[] for _ in range(max(layer.values()) + 1)]
    for g in sorted(groups):
        levels[layer[g]].append(g)
    return mono, groups, levels, deps_of


def twin_modules(levels):
    """Independent chunks of a layer can derive their own module-qualified Twin specializations."""
    chunk = 12
    modules, module_of = [], {}
    for d, level in enumerate(levels):
        for i in range(0, len(level), chunk):
            name = f"L{d:03d}_{i // chunk}"
            modules.append((name, level[i:i + chunk]))
            for g in level[i:i + chunk]:
                module_of[g] = name
    return modules, module_of


def emit_bodies(out):
    """Each fine-host module imports its predecessor, so a closed specialization is declared once.
    Recoveries and read proofs follow the same chain to make every imported core's proof available."""
    check_inputs()
    bodies = declarations()
    reaching, graph = site_reaching(bodies)
    mono, groups, levels, _ = plan_layers(bodies, reaching, graph)
    recovers = out.parent / "Recovers"
    reads = out.parent / "Reads"
    for d in (out, recovers, reads):
        d.mkdir(parents=True, exist_ok=True)
        for old in d.glob("L*.lean"):
            old.unlink()
    refused = "[" + ", ".join(sorted(REFUSED)) + "]"
    header = ["-- Generated by kernel/verification/aeneas/gen-host-graph.py.", "module", ""]
    mutuals = funs_mutual_blocks()
    section_hdr = ["", "@[expose] public section", "noncomputable section", "open Aeneas Aeneas.Std Result Kernel", ""]
    # Deep layers contain few roots. Double the depth span at powers of two to amortize
    # module initialization and the transitive site checks, keeping boundaries independent of layer size.
    previous = None
    start = 0
    while start < len(levels):
        stop = max(1, 2 * start)
        name = f"L{start:03d}"
        func_list = [f"Kernel.{f}" for gs in levels[start:stop]
                     for f in sorted(v for g in gs for v in groups[g])]
        core = header + ["public import LeapRefinement.Host.Generated.Rules",
                         "public import LeapRefinement.Host.Generated.Equations"]
        if previous:
            core.append(f"public import LeapRefinement.Host.Generated.Bodies.{previous}")
        core += [LIBRARY_FIXPOINTS, "meta import LeapRefinement.Host.DeriveBodies",
                 "meta import LeapRefinement.Host.Refused"]
        core += section_hdr + emit_derive_cmds("Generated", refused, func_list, False, mutuals)
        (out / f"{name}.lean").write_text("\n".join(core) + "\n" + core_gates() + "\n")
        spec = header + [f"public import LeapRefinement.Host.Generated.Bodies.{name}"]
        if previous:
            spec.append(f"public import LeapRefinement.Host.Generated.Recovers.{previous}")
        spec += [LIBRARY_FIXPOINTS, "meta import LeapRefinement.Host.DeriveBodies",
                 "meta import LeapRefinement.Host.ReadCheck"]
        spec += section_hdr + emit_derive_cmds("Generated", refused, func_list, True, mutuals) + ["", "check_host_reads Generated"]
        (recovers / f"{name}.lean").write_text("\n".join(spec) + "\n")
        rb = header + [f"public import LeapRefinement.Host.Generated.Bodies.{name}",
                       "public import LeapRefinement.Host.ReadsWithin"]
        if previous:
            rb.append(f"public import LeapRefinement.Host.Generated.Reads.{previous}")
        rb += [LIBRARY_FIXPOINTS, "meta import LeapRefinement.Host.ReadsCores", "", "@[expose] public section", ""]
        rb += emit_reads_cmds("Generated", f"LeapRefinement.Host.Generated.Bodies.{name}", func_list, mutuals)
        (reads / f"{name}.lean").write_text("\n".join(rb) + "\n")
        previous = name
        start = stop
    (out.parent / "Equations.lean").write_text("\n".join(header + [
        "public import Kernel", LIBRARY_FIXPOINTS, "meta import LeapRefinement.Host.DeriveBodies", "",
        "/-! The unfolding equations of the kernel's `partial_fixpoint`s, realized once for every core module. -/", "",
        "realize_unfold_equations"]) + "\n")
    for d, what in ((out, "Bodies"), (recovers, "Recovers"), (reads, "Reads")):
        (d.parent / f"{what}.lean").write_text("\n".join(header +
            [f"public import LeapRefinement.Host.Generated.{what}.{previous}"]) + "\n")
    print(f"{len(mono)} monomorphic site-reaching functions in {len(groups)} groups, {len(levels)} layers",
          file=sys.stderr)
    emit_site_code(header, section_hdr, refused)
    emit_unreached(header, bodies)


# The opaque in-house declarations no statement root reaches (`unused-opaque.tsv`, which check-opaque-sources.py also
# reads), and the pinned one that the statement does not use either: the token's `Clone`, which only unused code
# reaches.
UNUSED_TABLE = [line.split("\t") for line in (Path(__file__).resolve().parent / "unused-opaque.tsv")
                .read_text().splitlines() if line and not line.startswith("#")]
UNUSED = [lean for _, _, lean in UNUSED_TABLE] + [
    "limits.CancelToken.Insts.CoreCloneClone.clone"]


def rust_segments(path):
    """A Rust item path's segments: split at the `::` outside `{…}`, `<…>` and `[…]`."""
    out, depth, current, i = [], 0, "", 0
    while i < len(path):
        if depth == 0 and path.startswith("::", i):
            out.append(current)
            current, i = "", i + 2
            continue
        ch = path[i]
        if ch in "{<[":
            depth += 1
        elif ch in "}]" or (ch == ">" and not current.endswith("-")):
            depth -= 1
        current += ch
        i += 1
    return out + [current]


def segments_match(segments, pattern):
    """Whether a path's segments are the pattern's, `{impl}` matching one impl or instance segment."""
    return len(segments) == len(pattern) and all(
        p == s or (p == "{impl}" and s[:1] in "{<") for s, p in zip(segments, pattern))


def template_axioms(template):
    """The external template's axioms with the Rust path in the documentation of their own declaration block."""
    out = []
    for block in template.split("\n/-- ")[1:]:
        head, _, rest = block.partition("\n")
        declared = re.search(r"^(\w+)\s+(\S+)", rest, re.M)
        if head.startswith("[") and declared and declared[1] == "axiom":
            out.append((rust_segments(head[1:].rstrip(":").rstrip("]")), declared[2]))
    return out


def unused_table_error(table, axioms):
    """Why `table` does not match the translated axioms row for row, or None: each row's pattern names exactly one
    axiom, the row's Lean name; and every axiom of a row's family (its pattern without a trailing `{impl}`, and below it)
    is some row's."""
    listed = {lean for _, _, lean in table}
    for _, path, lean in table:
        pattern = rust_segments(path)
        named = [name for segments, name in axioms if segments_match(segments, pattern)]
        if named != [lean]:
            return f"the row {path} names {lean}, but the template translates {named} there"
        base = pattern[:-1] if pattern[-1] == "{impl}" else pattern
        for segments, name in axioms:
            if segments_match(segments[:len(base)], base) and name not in listed:
                return f"{name} translates {'::'.join(segments)}, under the unused {path}, but unused-opaque.tsv lacks it"
    return None


def check_unused_table():
    """The unused table against the external template, with its two controls: a family member the table lacks, and a
    wrong Lean name on an impl row, are each refused."""
    template = (GEN / "FunsExternal_Template.lean").read_text()
    axioms = template_axioms(template)
    # Every axiom is read with its documentation: a block the reader skips would hide a declaration from the table.
    declared = len(re.findall(r"^axiom\s", template, re.M))
    if len(axioms) != declared:
        raise ValueError(f"the template has {declared} axioms, but {len(axioms)} documented ones were read")
    error = unused_table_error(UNUSED_TABLE, axioms)
    if error:
        raise ValueError(error)
    without_closure = [row for row in UNUSED_TABLE if row[2] != "ingest.blocksT0read_innerclosure"]
    if "lacks it" not in (unused_table_error(without_closure, axioms) or ""):
        raise ValueError("the unused table's check accepts a table without the block reader's instance")
    renamed = [[k, p, "parse.Input.fast_line_other" if l == "parse.Input.fast_lines_block" else l]
               for k, p, l in UNUSED_TABLE]
    if "names parse.Input.fast_line_other" not in (unused_table_error(renamed, axioms) or ""):
        raise ValueError("the unused table's check accepts a wrong Lean name on an impl row")


def session_sources():
    """The kernel functions `sessionEntryCode` dispatches the session calls to: each arm's derived core or lifted
    entry function."""
    text = (ROOT / "src/LeapRefinement/Host/SessionProgram.lean").read_text()
    code = text[text.index("noncomputable def sessionEntryCode"):text.index("theorem sessionEntry_eval_iff")]
    cores = set(re.findall(r"Leap\.Host\.Generated\.Body\.Kernel\.([\w.']+?)(?:\.recovers)?\s", code))
    lifted = set(re.findall(r"Body\.lift \((?:Kernel\.)?([\w.']+)", code))
    if not cores or not lifted:
        raise ValueError("sessionEntryCode dispatches to no derived core or no lifted entry function")
    return cores | lifted


def emit_unreached(header, bodies):
    """`unreached` from the statement's entries: the session dispatch, the thread program and the module dispatch as
    Lean constants, and the kernel functions they run (every function `sessionEntryCode` dispatches to, a checking
    thread's start closure and the module entries), each of which must be a generated function. A control root reaches
    one item."""
    check_unused_table()
    roots = sorted(session_sources() | {THREAD_START} | set(MODULE_ENTRIES))
    missing = [n for n in roots if n not in bodies]
    if missing:
        raise ValueError(f"statement roots that are no generated function: {missing}")
    dispatches = ["Leap.EndStatement.sessionEntryCode", "Leap.Host.Occurrence.threadEntryCode",
                  "Leap.EndStatement.armEquation"]
    # The opaque items are FunsExternal's, which declares them at the root.
    unused = ", ".join(UNUSED)
    (ROOT / "src/LeapRefinement/Host/Unreached.lean").write_text("\n".join(header + [
        "public import LeapRefinement.Host.SessionProgram", "public import LeapRefinement.Host.WorkerProgram",
        "public import LeapRefinement.Host.Boundary", "meta import LeapRefinement.Host.Refused",
        "meta import LeapRefinement.Host.ReadCheck", "",
        "/-! The opaque in-house items the statement does not use: no constant the statement's entries reach names one. -/",
        "", f"unreached [{unused}] from [{', '.join(dispatches + [f'Kernel.{n}' for n in roots])}]", "",
        "-- A root that reaches one: the export-text reader's line loop calls the fast path.",
        "fails_closed \"reaches the unused parse.Input.fast_lines_block\"",
        f"unreached [{unused}] from [Kernel.parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutTupleShared6SliceU8ResultTupleErrorDiagnostic.call_mut_loop]", "",
        "-- The reader's own instance of the block reader, a separate declaration from `ingest.blocks`.",
        "fails_closed \"reaches the unused ingest.blocksT0read_innerclosure\"",
        "unreached [ingest.blocksT0read_innerclosure] from [Kernel.parse.Input.read_inner]"]) + "\n")
    # The multi-module dispatch lives downstream of the host library, in the layered proofs.
    (ROOT / "layered/Layered/Stateful/M6Unreached.lean").write_text("\n".join([
        "-- Generated by kernel/verification/aeneas/gen-host-graph.py.",
        "import Layered.Stateful.DagHost", "import LeapRefinement.Host.Refused", "",
        "/-! The opaque in-house items the multi-module dispatch `m6EntryCode` does not use, as `Host/Unreached` checks",
        "them for the session, worker and arm dispatches. -/", "",
        f"unreached [{unused}] from [Leap.Statement.MultiProcess.entryCode]"]) + "\n")


# The closures a body-executing site runs: the two worker loops' `catch_worker` closures, at the ranges instance each
# worker loop passes. The recheck closure and the work closures are monomorphic and have cores of their own.
WORKER_RUN = ("parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTuple"
              "ResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize")
RECHECK_RUN = "parse.recheck_run.Insts.CoreOpsFunctionFnOncePairRecheckStateMut1ProgressPairOptionPairUsizeErrorDiagnosticStore"


def emit_site_code(header, options, refused):
    """The code every site runs (`siteEntryCode`): the cores of the closures body-executing sites call, derived from
    monomorphic wrappers (`SiteSources`), in a core and a recovery module of their own."""
    kinds = re.findall(r"^  \| (\w+)$", (ROOT / "src/LeapRefinement/Host/PageRecordKind.lean").read_text()
                       .split("inductive PageRecordKind where\n", 1)[1].split("\n\n", 1)[0], re.M)
    levels = ("super", "page")
    # Each worker loop's catch site, by the ranges its state is over.
    instructions = (ROOT / "src/LeapRefinement/Host/Instructions.lean").read_text()
    CATCH_WORKERS = dict(re.findall(r"^  \| \.(catchWorker_parse_worker_entry_\d+) => \(parse\.WorkerState parse\.(\w+)\) ×",
                                    instructions, re.M))
    if sorted(CATCH_WORKERS.values()) != ["Cursor", "Shared"]:
        raise ValueError(f"unexpected worker catch sites: {CATCH_WORKERS}")
    wrappers = [f"catchWorker{ranges}" for ranges in CATCH_WORKERS.values()]
    wrappers += [f"onceLockInit_{k}_{l}" for k in kinds for l in levels]
    sources = header + ["public import LeapRefinement.Host.Instructions", "",
        "/-! Monomorphic wrappers of the closures the body-executing sites run, so that each has a derived core. -/", "",
        "@[expose] public section", "noncomputable section", "open Aeneas Aeneas.Std Result Kernel Leap.Host.Generated",
        "namespace SiteSource"]
    for ranges in CATCH_WORKERS.values():
        sources += ["", f"/-- The `catch_worker` closure of the worker loop over `parse.{ranges}` ranges. -/",
                    f"def catchWorker{ranges} (s : parse.WorkerState parse.{ranges}) (o : parse.Progress) (f : Unit) :=",
                    f"  ({WORKER_RUN} parse.{ranges}.Insts.Leap_kernelParseRanges).call_once f (s, o)"]
    # Each initializer at its concrete instance: `OnceLockLevel.init` covers both levels, and the page level's decode
    # reaches the page cache's unlock.
    records = dict(re.findall(r"^  \| \.(\w+) => (\S+)$", (ROOT / "src/LeapRefinement/Host/PageRecordKind.lean").read_text()
                              .split("def PageRecordKind.record", 1)[1].split("\n\n", 1)[0], re.M))
    closures = dict(re.findall(r"^  \| \.(\w+) => (\S+) k\.record$", (ROOT / "src/LeapRefinement/Host/Instructions.lean")
                               .read_text().split("def OnceLockLevel.init", 1)[1].split("\n\n", 1)[0], re.M))
    for k in kinds:
        for l in levels:
            sources += ["", f"/-- The `{l}`-level initializer of a `{k}` page cache. -/",
                        f"def onceLockInit_{k}_{l} (f : OnceLockLevel.Closure .{k} .{l}) : Result (OnceLockLevel.Value .{k} .{l}) :=",
                        f"  ({closures[l]} {records[k]}).call_once f ()"]
    sources += ["", "end SiteSource"]
    (ROOT / "src/LeapRefinement/Host/SiteSources.lean").write_text("\n".join(sources) + "\n")
    func_list = [f"SiteSource.{w}" for w in wrappers]
    core = header + ["public import LeapRefinement.Host.Generated.Bodies", "public import LeapRefinement.Host.SiteSources",
                     LIBRARY_FIXPOINTS, "meta import LeapRefinement.Host.DeriveBodies",
                     "meta import LeapRefinement.Host.Refused"]
    core += options + emit_derive_cmds("Generated", refused, func_list, False, {})
    out = ROOT / "src/LeapRefinement/Host/Generated"
    (out / "Bodies/Sites.lean").write_text("\n".join(core) + "\n" + core_gates() + "\n")
    spec = header + ["public import LeapRefinement.Host.Generated.Bodies.Sites",
                     "public import LeapRefinement.Host.Generated.Recovers", LIBRARY_FIXPOINTS,
                     "meta import LeapRefinement.Host.DeriveBodies", "meta import LeapRefinement.Host.ReadCheck"]
    spec += options + emit_derive_cmds("Generated", refused, func_list, True, {}) + ["", "check_host_reads Generated"]
    (out / "Recovers/Sites.lean").write_text("\n".join(spec) + "\n")
    rb = header + ["public import LeapRefinement.Host.Generated.Bodies.Sites",
                   "public import LeapRefinement.Host.Generated.Reads",
                   "public import LeapRefinement.Host.ReadsWithin", LIBRARY_FIXPOINTS,
                   "meta import LeapRefinement.Host.ReadsCores", "", "@[expose] public section", ""]
    rb += emit_reads_cmds("Generated", "LeapRefinement.Host.Generated.Bodies.Sites", func_list, {})
    (out / "Reads/Sites.lean").write_text("\n".join(rb) + "\n")
    body = "Leap.Host.Generated.Body.SiteSource"
    init = "\n".join(f"  | .{k}, .{l}, f => {body}.onceLockInit_{k}_{l} f" for k in kinds for l in levels)
    catch = "\n".join(f"  | .{site}, (s, o, f) =>\n    ⟨_, Body.bind ({body}.catchWorker{ranges} s o f) "
                      f"(fun r => Body.lift (ok (.Ok r.1, r.2))), id⟩" for site, ranges in CATCH_WORKERS.items())
    (ROOT / "src/LeapRefinement/Host/SiteCode.lean").write_text("\n".join(header) + f"""
public import LeapRefinement.Host.Generated.Recovers.Sites
public import LeapRefinement.Host.DrawHistory
meta import LeapRefinement.Host.Refused

/-!
# The code of every site

`siteEntryCode k a` is what an activation entered at site `k` runs:
* the checkpoint counter's update consumes its own draw (`drawEntryCode`);
* `declaring`, a resource leaf, reads its own reply on return;
* a `catch_worker` site runs its worker closure's core and returns its result as `Ok` (a caught panic returns without
  consulting the code);
* a `OnceLock::get_or_init` site runs its initializer closure's core;
* every other site is a host primitive: it finishes without reading, and only its cell row constrains its reply.
-/

@[expose] public section
noncomputable section
namespace Leap.Host.Occurrence

open Aeneas Aeneas.Std Result Kernel Leap.Host.Generated

/-- The core of a page cache's initializer closure at each kind and level. -/
def onceLockInitCode : (k : PageRecordKind) → (l : OnceLockLevel) → l.Closure k → Body Generated.signature (l.Value k)
{init}

/-- A resource leaf's code: it reads its own reply when it returns. -/
def leafEntryCode {{A : ABI}} (k : Site) (a : Arg k) : EntryCode (Entry.site (A := A) k a) :=
  ⟨Unit, ⟨Bool, false, fun f => if f then .done () else .read k a (fun _ => true)⟩, fun _ => ()⟩

/-- A host primitive's code: it finishes without reading. -/
def primitiveEntryCode {{A : ABI}} (k : Site) (a : Arg k) : EntryCode (Entry.site (A := A) k a) :=
  ⟨Unit, ⟨Unit, (), fun _ => .done ()⟩, fun _ => ()⟩

/-- The code an activation entered at site `k` with argument `a` runs. -/
def siteEntryCode {{A : ABI}} : (k : Site) → (a : Arg k) → EntryCode (Entry.site (A := A) k a)
  | .atomicUpdate, a => drawEntryCode a
  | .localKeyGet, a => leafEntryCode _ a
{catch}
  | .catchWorker_parse_Input_recheck_0, (s, o, f) =>
    ⟨_, Body.bind (Leap.Host.Generated.Body.Kernel.{RECHECK_RUN}.call_once f (s, o))
      (fun r => Body.lift (ok (.Ok r.1, r.2))), id⟩
  | .onceLockGetOrInit k l, (_, f) => ⟨_, onceLockInitCode k l f, id⟩
  | k, a => primitiveEntryCode k a

/-- The sites whose code runs a body: the `catch_worker` closures, the `OnceLock` initializers and the checkpoint
counter's update. -/
def bodySite : Site → Bool
  | .catchWorker_parse_worker_entry_0 | .catchWorker_parse_worker_entry_1 | .catchWorker_parse_Input_recheck_0
  | .onceLockGetOrInit .. | .atomicUpdate => true
  | _ => false

/-- Every other site's code finishes on its return's inputs with any reply. -/
theorem siteEntryCode_finished {{A : ABI}} (k : Site) (a : Arg k) (v : Reply k) (t : Nat) (hk : bodySite k = false) :
    FinishedFrom (siteEntryCode (A := A) k a).body (.running (siteEntryCode (A := A) k a).body.entry)
      (returnInputs ⟨k, a, v, t⟩) ((siteEntryCode (A := A) k a).pack v) := by
  cases k <;> simp only [bodySite, Bool.true_eq_false] at hk <;> first
    | exact ⟨(), .stop _, rfl⟩
    | exact ⟨true, .enter rfl (.leave rfl (.stop _)), rfl⟩
{refusal([])}

end Leap.Host.Occurrence
""")


def live_pattern(pattern, variables, rhs):
    used = set(re.findall(r"[\w']+", rhs))
    return re.sub(r"[\w']+", lambda m: "_" if m[0] in variables and m[0] not in used else m[0], pattern)


def emit_boundary():
    """Split the existential witnesses and returning equation of each StepGraph arm."""
    check_inputs()
    calls = (ROOT / "src/LeapRefinement/EndStatement/Calls.lean").read_text()
    api = (ROOT / "src/LeapRefinement/Statement/KernelAPI.lean").read_text()
    graph = calls.split("def StepGraph ", 1)[1].split("\n/-!", 1)[0]
    entry = re.compile(r"^  \| ⟨\.(\w+)([^,]*), pre, ret, post, (obs|_)⟩ =>\n", re.M)
    arms = list(entry.finditer(graph))
    input_ty = "Kernel.parse.Input"
    cp_ty = "Kernel.parse.transaction.Checkpoint"
    pair_ty = f"{input_ty} × {input_ty}"
    # The functions with a derived core: every site-reaching monomorphic function the body modules list.
    derived = set()
    mutuals = funs_mutual_blocks()
    for module in sorted((ROOT / "src/LeapRefinement/Host/Generated/Bodies").glob("L*.lean")):
        text = module.read_text()
        for m in re.finditer(r"^derive_host_bodies Generated \[.*?\]\s+([^\n]+)", text, re.M):
            derived |= set(m[1].split())
        for m in re.finditer(r"^derive_host_mutual_setup Generated Kernel\.(\S+)", text, re.M):
            if m[1] in mutuals:
                derived |= {f"Kernel.{fn}" for fn in mutuals[m[1]][1]}
    # An arm calling `op.run` takes one equation per operation, so each operation's function gets its own core.
    operations = {}
    for kind in ("InspectOp", "ViewCallOp"):
        run = calls.split(f"noncomputable def {kind}.run ", 1)[1].split("\n\n", 1)[0]
        operations[kind] = re.findall(r"^  \| (\.\w+[^=]*?) => (.+)$", run, re.M)
    witnesses, frames, equations, checks = [], [], [], []
    for i, match in enumerate(arms):
        arm, args, obs = match.groups()
        pat = "." + arm + args
        arg_names = args.split()
        bound = "s.toUTF8.size ≤ Usize.max" if arm == "mkStrName" else (
            "params.length ≤ Usize.max" if arm in ("inferUnder", "whnfUnder", "defEqUnder") else None)
        first = "inp'" if arm == "newInput" else "inp"
        fields, ty = [first], input_ty
        if arm not in ("newInput", "inspect"):
            fields, ty = ["inp", "inp'"], pair_ty
        if arm == "checkpoint":
            fields.append("rawRet")
            ty += f" × (core.result.Result {cp_ty} Leap.Statement.KernelError)"
        if arm in ("commitCheckpoint", "rollbackCheckpoint"):
            fields.append("cp")
            ty += f" × {cp_ty}"
        pack = "⟨" + ", ".join(fields) + "⟩" if len(fields) > 1 else first
        if bound:
            proof = "hs" if arm == "mkStrName" else "hp"
            ty = f"Subtype (fun _ : {ty} => {bound})"
            pack = f"⟨{pack}, {proof}⟩"
            fields.append(proof)
        wpat = " ".join(x if x in re.findall(r"\w+", bound or "") else "_" for x in arg_names)
        witnesses.append(f"  | .{arm} {wpat} => {ty}")
        block = graph[match.end():arms[i + 1].start() if i + 1 < len(arms) else len(graph)].strip()
        binders, content = re.split(r",\s*(?=Kernel\.|pre\.)", block, maxsplit=1)
        content = "      " + content
        if not binders.startswith("∃ "):
            raise ValueError(f"{arm}: missing witness")
        eq = re.search(r"^ +((?:Kernel\.|op\.run)[^\n]+) = Result\.ok (.+) ∧\n", content, re.M)
        if not eq:
            raise ValueError(f"{arm}: missing entry result")
        prefix, suffix = content[:eq.start()], content[eq.end():].strip()
        original, output = eq[1], eq[2]
        variables = set(arg_names + fields + ["pre", "post", "ret", "obs"])
        if original.startswith("op.run "):
            if original != "op.run inp" or arg_names[-1] != "op":
                raise ValueError(f"{arm}: unexpected operation call {original}")
            kind = re.search(r"\(op : (\w+)\)", api[api.index(f"  | {arm} "):].split("\n", 1)[0])[1]
            cases = [(" ".join(arg_names[:-1] + [f"({op})"]), run, op.split()[1:]) for op, run in operations[kind]]
        else:
            cases = [(" ".join(arg_names), original, [])]
        for case_args, case_original, op_names in cases:
            args_only = case_original.partition(" ")[2]
            function = case_original.split()[0]
            if function in derived:
                core = f"Leap.Host.Generated.Body.{function}"
                body = f"(BodyImplementation.mk ({core} {args_only}) ({core}.recovers {args_only})).implementation"
            else:
                body = f"Implementation.lift (σ := signature) (call := sourceCall) ({case_original})"
            rhs = f"⟨_, {output}, {case_original}, {body}⟩"
            case_pat = "." + arm + (" " + case_args if case_args else "")
            equation_pattern = live_pattern(f"⟨{case_pat}, _, ret, _, _⟩, {pack}", variables | set(op_names), rhs)
            equations.append(f"  | {equation_pattern} =>\n    {rhs}")
        frame = (prefix + "      " + suffix).strip()
        frame_pattern = live_pattern(f"⟨{pat}, pre, ret, post, {obs}⟩, {pack}", variables, frame)
        frames.append(f"  | {frame_pattern} =>\n    {frame}")
        before = [f"h{n}" for n in range(prefix.count(" ∧\n"))]
        old = ", ".join(fields + before + ["eq", "rest"])
        rebuilt = ", ".join(before + ["rest"])
        kept = f"⟨{rebuilt}⟩" if before else "rest"
        steps = (f"apply and_congr_right; intro _\nconstructor\n"
                 f"· rintro ⟨{old}⟩\n  exact ⟨{pack}, {kept}, eq⟩\n"
                 f"· rintro ⟨{pack}, {kept}, eq⟩\n  exact ⟨{old}⟩")
        if len(cases) > 1:
            steps = "cases op\nall_goals\n" + textwrap.indent(steps, "  ")
            checks.append(f"  | {arm} {' '.join(['_'] * (len(arg_names) - 1))} op =>\n" + textwrap.indent(steps, "    "))
        else:
            checks.append(f"  | {arm} =>\n" + textwrap.indent(steps, "    "))
    print("""-- Generated by kernel/verification/aeneas/gen-host-graph.py.
module

public import LeapRefinement.EndStatement.Calls
public import LeapRefinement.Host.Generated.Recovers
meta import LeapRefinement.Host.Refused

@[expose] public section
noncomputable section
namespace Leap.EndStatement

open Aeneas Aeneas.Std Leap.Host Leap.Host.Generated Leap.Host.Occurrence

def ArmWitness : Leap.Statement.Call → Type""")
    print("\n".join(witnesses))
    print("\ndef RetainedFrame : (ev : CallEvent) → ArmWitness ev.call → Prop")
    print("\n".join(frames))
    print("""
structure ArmEquation where
  Return : Type
  value : Return
  original : Result Return
  body : Implementation (σ := signature) sourceCall original

def armEquation : (ev : CallEvent) → ArmWitness ev.call → ArmEquation""")
    print("\n".join(equations))
    print("""
def SourceEq (ev : CallEvent) (w : ArmWitness ev.call) : Prop :=
  let arm := armEquation ev w
  arm.original = Result.ok arm.value

def BodyEq (ev : CallEvent) (w : ArmWitness ev.call) (received : Cursor signature) : Prop :=
  let arm := armEquation ev w
  arm.body.core received = Result.ok (arm.value, [])

theorem stepGraph_iff_retained (st : Leap.Statement.HostState) (ev : CallEvent) :
    StepGraph st ev ↔ HostFrameBetween st ev.hostObs ev.pre ∧
      ∃ w : ArmWitness ev.call, RetainedFrame ev w ∧ SourceEq ev w := by
  obtain ⟨call, pre, ret, post, obs⟩ := ev
  cases call with""")
    print("\n".join(checks))
    print("""
/-- A body run whose replies are the stand-ins' answers recovers the source's return. -/
theorem sourceEq_of_bodyEq (ev : CallEvent) (w : ArmWitness ev.call) (received : Cursor signature)
    (hm : Matches sourceCall received) (h : BodyEq ev w received) : SourceEq ev w := by
  let arm := armEquation ev w
  obtain ⟨used, eq, recover⟩ := arm.body.recovers received arm.value [] h
  exact recover fun r hr => hm r (by rw [eq, List.append_nil]; exact hr)""".rstrip())
    # The Boundary does not open `Kernel`: the kernel's own refused functions take their namespace.
    funs = (GEN / "Funs.lean").read_text()
    qualified = ["Kernel." + n if re.search(r"^def " + re.escape(n) + r"(?![\w.'])", funs, re.M) else n for n in refused_present()]
    print("\nrefuse_in_arms [" + ", ".join(qualified) + "] at armEquation")
    print("\nend Leap.EndStatement")



# The pure host (`Statement/PureHost.lean`): its sites are the arms of `pureSourceCall`, and its cores are the extracted
# bodies with each call at a pure site read from the cursor. The module-call entries are `Host/PureM6.lean`'s.
PURE_HOST = ROOT / "src/LeapRefinement/Statement/PureHost.lean"
PURE_M6 = ROOT / "layered/Layered/Host/PureM6.lean"
PURE_SOURCE_CALL = "def pureSourceCall : (k : PureSite) → PureSite.Arg k → Result (PureSite.Reply k)\n"
# The closures the pure host runs recursively (`PureClosures`): a pool's work, the two worker loops' and the recheck's
# `catch_worker` closures, and a page cache's decode, each a root of the pure cores.
PURE_ROOTS = {"parse.Work.run", "parse.recheck_run"}


def top_split(text, sep):
    """`text` split at `sep` outside brackets."""
    parts, depth, cur, i = [], 0, "", 0
    while i < len(text):
        c = text[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        if depth == 0 and text.startswith(sep, i):
            parts.append(cur.strip()); cur = ""; i += len(sep); continue
        cur += c; i += 1
    parts.append(cur.strip())
    return parts


def pure_table():
    """The pure sites: each `PureSite` constructor's kind binders, each constructor's argument type, and each
    `pureSourceCall` arm as (constructor, kind patterns, value pattern, call)."""
    text = PURE_HOST.read_text()
    block = text.split("inductive PureSite where\n", 1)[1].split("\n\n", 1)[0]
    binders = {m[1]: m[2].strip() for m in re.finditer(r"^  \| (\w+)(.*)$", block, re.M)}
    args_block = text.split("def PureSite.Arg : PureSite → Type\n", 1)[1].split("\n\n", 1)[0]
    arg_types = {m[1]: (m[2].split(), m[3].strip()) for m in re.finditer(r"^  \| \.(\w+)((?: \w+)*) => (.+)$", args_block, re.M)}
    calls = text.split(PURE_SOURCE_CALL, 1)[1].split("\n\n", 1)[0]
    arms = []
    for m in re.finditer(r"^  \| \.(\w+)((?: [\w.']+)*), (\(\)|\([\w, ]+\)|\w+) =>(.*?)(?=^  \| |\Z)", calls, re.M | re.S):
        ctor, kinds, pattern, rhs = m.groups()
        arms.append((ctor, kinds.split(), pattern, " ".join(rhs.split())))
    if len(arms) < len(binders):
        raise ValueError(f"pureSourceCall has {len(arms)} arms for {len(binders)} sites")
    return binders, arg_types, arms


def pure_heads(arms):
    """The functions the pure sites call: where a pure body stops."""
    return {rhs.split()[0] for _, _, _, rhs in arms}


def emit_pure_rules(binders, arg_types, arms):
    """One read rule per `pureSourceCall` arm, at its kind binders; an arm at a kind constructor is the rule
    `Rule.<site>.<kind>`."""
    lines = ["-- Generated by kernel/verification/aeneas/gen-host-graph.py.", "module", "",
             "public import LeapRefinement.Host.Twin.Instructions", "public import LeapRefinement.Host.BodyComposition",
             "meta import LeapRefinement.Host.ReadCheck", "", "@[expose] public section", "noncomputable section",
             "open Aeneas Aeneas.Std Result Kernel Leap.Host.Occurrence Leap.Statement",
             "open Leap.Host.Generated (PageRecordKind)", "namespace Leap.Host.Twin.Rule"]
    for ctor, kinds, pattern, rhs in arms:
        params = re.findall(r"\((\w+) : ([^)]+)\)", binders[ctor])
        fixed = [k for k in kinds if k.startswith(".")]
        name = ctor + "".join("." + k[1:] for k in fixed)
        args, decl = [], []
        for (var, ty), pat in zip(params, kinds):
            if pat.startswith("."):
                args.append(pat)
            else:
                if pat not in ("_", var):
                    rhs = re.sub(rf"\b{pat}\b", var, rhs)
                args.append(var)
                decl.append(f"({var} : {ty})")
        site = f"(PureSite.{ctor} {' '.join(args)})" if args else f"PureSite.{ctor}"
        head = f"def {name} {' '.join(decl)}".rstrip()
        rtype = f"BodyImplementation Leap.Host.Twin.sourceCall ({rhs})"
        read = f"BodyImplementation.read (source := Leap.Host.Twin.sourceCall) {site}"
        if pattern == "()":
            lines += ["", f"{head} : {rtype} :=", f"  {read} ()"]
        elif pattern.startswith("("):
            vs = [v.strip() for v in pattern[1:-1].split(",")]
            kind_vars, ty = arg_types[ctor]
            for kv, pv in zip(kind_vars, [a for a in args]):
                ty = re.sub(rf"\b{kv}\b", pv.lstrip("."), ty) if not pv.startswith(".") else ty
            parts = top_split(ty, " × ")
            binder = " ".join(f"({v} : {t})" for v, t in zip(vs, parts)) if len(parts) == len(vs) else " ".join(vs)
            lines += ["", f"{head} : ∀ {binder}, {rtype} :=", f"  fun {' '.join(vs)} => {read} ({', '.join(vs)})"]
        else:
            lines += ["", f"{head} ({pattern} : Leap.Host.Twin.Arg {site}) : {rtype} :=", f"  {read} {pattern}"]
    lines += ["", "end Leap.Host.Twin.Rule", "", "check_host_rules Twin within @id Leap.Host.Twin.Site", ""]
    (ROOT / "src/LeapRefinement/Host/Twin/Rules.lean").write_text("\n".join(lines))


def emit_pure_instructions():
    """The cut's names in the instance namespace the deriver and the checks read."""
    (ROOT / "src/LeapRefinement/Host/Twin").mkdir(parents=True, exist_ok=True)
    (ROOT / "src/LeapRefinement/Host/Twin/Instructions.lean").write_text("""-- Generated by kernel/verification/aeneas/gen-host-graph.py.
module

public import LeapRefinement.Statement.PureHost

/-! The cut of the shared body: its keys are the pure host's sites, so `cutSignature` and
`cutSource` are `Statement/PureHost.lean`'s signature and source call. Each fine or simple host interprets a key by its
own body (`Twin.fineOp`, `Twin.pureOp`). -/

@[expose] public section
noncomputable section
namespace Leap.Host.Twin

open Aeneas.Std Leap.Statement

abbrev cutSignature : Signature := pureSignature
abbrev cutSource : (k : cutSignature.Site) → cutSignature.Arg k → Result (cutSignature.Reply k) := pureSourceCall
abbrev Site := cutSignature.Site
abbrev Arg := cutSignature.Arg
abbrev Reply := cutSignature.Reply
abbrev signature : Signature := cutSignature
abbrev sourceCall : (k : signature.Site) → signature.Arg k → Result (signature.Reply k) := cutSource

end Leap.Host.Twin
""")


def pure_reaching(bodies, heads):
    """The functions on paths from the pure roots to a pure site, stopping at the functions the sites call."""
    graph = callees(bodies)
    roots = sorted(n for n in session_sources() | set(MODULE_ENTRIES) | PURE_ROOTS if n in bodies)
    reach, stack = set(), list(roots)
    while stack:
        n = stack.pop()
        if n in reach:
            continue
        reach.add(n)
        if n not in heads:
            stack.extend(graph[n])
    token = IDENT_TOKEN
    open_helpers, owner_to_helper, _, _ = recursion_metadata()
    direct = {n for n in reach if n not in heads and n not in open_helpers
              and set(token.findall(logical_rhs(bodies, owner_to_helper, n))) & heads}
    callers = {}
    for a, bs in graph.items():
        for b in bs:
            callers.setdefault(b, set()).add(a)
    up, stack = set(), list(direct)
    while stack:
        n = stack.pop()
        if n in up:
            continue
        up.add(n)
        stack.extend(callers.get(n, ()))
    return (up & reach) - heads, graph


def emit_pure():
    """The pure host's tables: its instance names, rules, cores and recoveries (`Leap.Host.Twin.Body.*`), and its
    programs (`PureProgram`): the closures it runs recursively and the session and module-call entries."""
    check_inputs()
    bodies = declarations()
    binders, arg_types, arms = pure_table()
    heads = pure_heads(arms)
    emit_pure_instructions()
    emit_pure_rules(binders, arg_types, arms)
    reaching, graph = pure_reaching(bodies, heads)
    mono, groups, levels, deps_of = plan_layers(bodies, reaching, graph)
    modules, module_of = twin_modules(levels)
    out = ROOT / "src/LeapRefinement/Host/Twin/Bodies"
    recovers = out.parent / "Recovers"
    same = out.parent / "Same"
    reads = out.parent / "Reads"
    for d in (out, recovers, same, reads):
        d.mkdir(parents=True, exist_ok=True)
        for old in d.glob("*.lean"):
            old.unlink()
    refused_set = REFUSED | set(BOUNDARIES) | heads
    refused = "[" + ", ".join(sorted(refused_set)) + "]"
    present = [n for n in refused_present_of(refused_set)]
    gates = ("\nrefuse_in_cores [" + ", ".join(present) + "] with []"
             "\n\ncheck_core_sites Twin within @id Leap.Host.Twin.Site")
    header = ["-- Generated by kernel/verification/aeneas/gen-host-graph.py.", "module", ""]
    mutuals = funs_mutual_blocks()
    section_hdr = ["", "@[expose] public section", "noncomputable section", "open Aeneas Aeneas.Std Result Kernel", ""]
    for name, gs in modules:
        imports = sorted({module_of[d] for g in gs for d in deps_of[g]} - {name})
        func_list = [f"Kernel.{f}" for f in sorted(v for g in gs for v in groups[g])]
        core = header + ["public import LeapRefinement.Host.Twin.Rules",
                         "public import LeapRefinement.Host.Generated.Equations"]
        core += [f"public import LeapRefinement.Host.Twin.Bodies.{m}" for m in imports]
        core += [LIBRARY_FIXPOINTS, "meta import LeapRefinement.Host.DeriveBodies",
                 "meta import LeapRefinement.Host.Refused"]
        core += section_hdr + emit_derive_cmds("Twin", refused, func_list, False, mutuals)
        (out / f"{name}.lean").write_text("\n".join(core) + "\n" + gates + "\n")
        spec = header + [f"public import LeapRefinement.Host.Twin.Bodies.{name}"]
        spec += [f"public import LeapRefinement.Host.Twin.Recovers.{m}" for m in imports]
        spec += [LIBRARY_FIXPOINTS, "meta import LeapRefinement.Host.DeriveBodies",
                 "meta import LeapRefinement.Host.ReadCheck"]
        spec += section_hdr + emit_derive_cmds("Twin", refused, func_list, True, mutuals) + ["", "check_host_reads Twin"]
        (recovers / f"{name}.lean").write_text("\n".join(spec) + "\n")
        # The comparisons of the module's cores with the fine host's (`Host/SameCores.lean`).
        compare = header + [f"public import LeapRefinement.Host.Twin.Bodies.{name}",
                            "public import LeapRefinement.Host.Generated.Bodies",
                            "public import LeapRefinement.Host.SameHistoriesCongr"]
        compare += [f"public import LeapRefinement.Host.Twin.Same.{m}" for m in imports]
        compare += [LIBRARY_FIXPOINTS, "meta import LeapRefinement.Host.SameCores", "", "@[expose] public section", ""]
        compare += emit_same_cmds(f"LeapRefinement.Host.Twin.Bodies.{name}", func_list, mutuals)
        (same / f"{name}.lean").write_text("\n".join(compare) + "\n")
        rb = header + [f"public import LeapRefinement.Host.Twin.Bodies.{name}",
                       "public import LeapRefinement.Host.ReadsWithin"]
        rb += [f"public import LeapRefinement.Host.Twin.Reads.{m}" for m in imports]
        rb += [LIBRARY_FIXPOINTS, "meta import LeapRefinement.Host.ReadsCores", "", "@[expose] public section", ""]
        rb += emit_reads_cmds("Twin", f"LeapRefinement.Host.Twin.Bodies.{name}", func_list, mutuals)
        (reads / f"{name}.lean").write_text("\n".join(rb) + "\n")
    # The closures' monomorphic wrappers: the worker loops' closures at each ranges instance and a page cache's decode
    # at each kind, derived in a module of their own.
    kinds = re.findall(r"^  \| (\w+)$", (ROOT / "src/LeapRefinement/Host/PageRecordKind.lean").read_text()
                       .split("inductive PageRecordKind where\n", 1)[1].split("\n\n", 1)[0], re.M)
    wrappers = ["workerRunCursor", "workerRunShared"] + [f"decodeUncached_{k}" for k in kinds]
    sources = header + ["public import Kernel", "public import LeapRefinement.Host.PageRecordKind", "",
        "/-! Monomorphic wrappers of the closures the pure host runs recursively, so that each has a derived core. -/", "",
        "@[expose] public section", "noncomputable section",
        "open Aeneas Aeneas.Std Result Kernel Leap.Host.Generated", "namespace PureSource", "",
        "/-- The worker loop's closure over `parse.Cursor` ranges. -/",
        "def workerRunCursor (s : parse.WorkerState parse.Cursor) (o : parse.Progress) :=",
        "  parse.worker_run parse.Cursor.Insts.Leap_kernelParseRanges s o", "",
        "/-- The worker loop's closure over `parse.Shared` ranges. -/",
        "def workerRunShared (s : parse.WorkerState parse.Shared) (o : parse.Progress) :=",
        "  parse.worker_run parse.Shared.Insts.Leap_kernelParseRanges s o"]
    # Each kind's own record instance, not `PageRecordKind.record` (a lifted call would name every kind's instance).
    instances = dict(re.findall(r"^  \| \.(\w+) => ([\w.']+)$", (ROOT / "src/LeapRefinement/Host/PageRecordKind.lean")
                                .read_text().split("def PageRecordKind.record", 1)[1].split("\n\n", 1)[0], re.M))
    for k in kinds:
        sources += ["", f"/-- A `{k}` page cache's decode of a page. -/",
                    f"def decodeUncached_{k} (p : storage.page_cache.Pages (PageRecordKind.Elem .{k})) (i : Std.Usize) :=",
                    f"  storage.page_cache.Pages.decode_uncached {instances[k]} p i"]
    sources += ["", "end PureSource"]
    (ROOT / "src/LeapRefinement/Host/PureSources.lean").write_text("\n".join(sources) + "\n")
    func_list = [f"PureSource.{w}" for w in wrappers]
    core = header + ["public import LeapRefinement.Host.Twin.Bodies", "public import LeapRefinement.Host.PureSources",
                     LIBRARY_FIXPOINTS, "meta import LeapRefinement.Host.DeriveBodies",
                     "meta import LeapRefinement.Host.Refused"]
    core += section_hdr + emit_derive_cmds("Twin", refused, func_list, False, {})
    (out / "Sites.lean").write_text("\n".join(core) + "\n" + gates + "\n")
    spec = header + ["public import LeapRefinement.Host.Twin.Bodies.Sites", "public import LeapRefinement.Host.Twin.Recovers",
                     LIBRARY_FIXPOINTS, "meta import LeapRefinement.Host.DeriveBodies",
                     "meta import LeapRefinement.Host.ReadCheck"]
    spec += section_hdr + emit_derive_cmds("Twin", refused, func_list, True, {}) + ["", "check_host_reads Twin"]
    (recovers / "Sites.lean").write_text("\n".join(spec) + "\n")
    rb = header + ["public import LeapRefinement.Host.Twin.Bodies.Sites",
                   "public import LeapRefinement.Host.Twin.Reads",
                   "public import LeapRefinement.Host.ReadsWithin", LIBRARY_FIXPOINTS,
                   "meta import LeapRefinement.Host.ReadsCores", "", "@[expose] public section", ""]
    rb += emit_reads_cmds("Twin", "LeapRefinement.Host.Twin.Bodies.Sites", func_list, {})
    (reads / "Sites.lean").write_text("\n".join(rb) + "\n")
    for d, what in ((out, "Bodies"), (recovers, "Recovers"), (same, "Same"), (reads, "Reads")):
        (d.parent / f"{what}.lean").write_text("\n".join(header +
            [f"public import LeapRefinement.Host.Twin.{what}.{name}" for name, _ in modules]) + "\n")
    (ROOT / "src/LeapRefinement/Host/Twin/Aliases.lean").write_text("\n".join(header + [
        "public import LeapRefinement.Host.Twin.Bodies", "public import LeapRefinement.Host.Twin.Bodies.Sites",
        "meta import LeapRefinement.Host.BodyAliases", "",
        "/-! The specialized cores of the twin under stable names (`Body.<f>.<static suffix>`), each with `eq_body`. -/",
        "", "@[expose] public section", "noncomputable section", "", "host_body_aliases Twin"]) + "\n")
    (ROOT / "src/LeapRefinement/Host/Twin/RecoversAliases.lean").write_text("\n".join(header + [
        "public import LeapRefinement.Host.Twin.Aliases", "public import LeapRefinement.Host.Twin.Recovers",
        "public import LeapRefinement.Host.Twin.Recovers.Sites", "meta import LeapRefinement.Host.BodyAliases", "",
        "/-! The recoveries of the twin's specialized cores under their stable names. -/", "",
        "@[expose] public section", "noncomputable section", "", "host_recovers_aliases Twin"]) + "\n")
    (ROOT / "src/LeapRefinement/Host/Generated/Aliases.lean").write_text("\n".join(header + [
        "public import LeapRefinement.Host.Generated.Bodies", "public import LeapRefinement.Host.Generated.Bodies.TwinLower",
        "meta import LeapRefinement.Host.BodyAliases", "",
        "/-! The specialized fine cores under stable names (`Body.<f>.<static suffix>`), each with `eq_body`. -/",
        "", "@[expose] public section", "noncomputable section", "", "host_body_aliases Generated"]) + "\n")
    (ROOT / "src/LeapRefinement/Host/Generated/RecoversAliases.lean").write_text("\n".join(header + [
        "public import LeapRefinement.Host.Generated.Aliases", "public import LeapRefinement.Host.Generated.Recovers",
        "public import LeapRefinement.Host.Generated.Recovers.TwinLower",
        "meta import LeapRefinement.Host.BodyAliases", "",
        "/-! The recoveries of the specialized fine cores under their stable names. -/", "",
        "@[expose] public section", "noncomputable section", "", "host_recovers_aliases Generated"]) + "\n")
    emit_twin_lowering(binders, arg_types, arms, "[" + ", ".join(sorted(REFUSED)) + "]")
    emit_pure_programs(mono, kinds)
    emit_coarse_entry()
    print(f"{len(mono)} monomorphic pure-site-reaching functions in {len(groups)} groups, {len(modules)} modules",
          file=sys.stderr)


def kind_values(kind_type):
    """The constructors of a site kind type (`PureVecKind`, `PageRecordKind`, …), none of which takes arguments."""
    for path in (PURE_HOST, ROOT / "src/LeapRefinement/Host/PageRecordKind.lean"):
        text = path.read_text()
        if f"inductive {kind_type} where\n" in text:
            block = text.split(f"inductive {kind_type} where\n", 1)[1].split("\n\n", 1)[0]
            return re.findall(r"\|\s*(\w+)", block)
    raise ValueError(f"no kind type {kind_type}")


def emit_twin_lowering(binders, arg_types, arms, refused):
    """The fine interpretation of each cut key (`Twin.fineOp`) with its source recovery, and the simple one
    (`Twin.pureOp`, the key's own read). A key's fine body is the `Generated` derivation of its source call at each kind:
    one monomorphic wrapper per key and kind (`TwinLower.*`), derived in `Generated/Bodies/TwinLower.lean`."""
    header = ["-- Generated by kernel/verification/aeneas/gen-host-graph.py.", "module", ""]
    instances = dict(re.findall(r"^  \| \.(\w+) => ([\w.']+)$", (ROOT / "src/LeapRefinement/Host/PageRecordKind.lean")
                                .read_text().split("def PageRecordKind.record", 1)[1].split("\n\n", 1)[0], re.M))
    rows = []
    for ctor, kinds, pattern, rhs in arms:
        kind_binders = re.findall(r"\((\w+) : (\w+)\)", binders[ctor])
        choices = []
        for (var, ty), k in zip(kind_binders, kinds + ["_"] * (len(kind_binders) - len(kinds))):
            choices.append([k[1:]] if k.startswith(".") else kind_values(ty))
        combos = [[]]
        for c in choices:
            combos = [x + [v] for x in combos for v in c]
        for combo in combos:
            call = rhs
            for k, v, (_, ty) in zip(kinds, combo, kind_binders):
                if not k.startswith(".") and k != "_":
                    if ty == "PageRecordKind" and f"{k}.record" in call:
                        call = re.sub(rf"(\S+)\s+\b{k}\.record\b", rf"@\1 (.{v} : {ty}).Elem {instances[v]}", call)
                    call = re.sub(rf"\b{k}\b", f"(.{v} : {ty})", call)
            rows.append((ctor, combo, [t for _, t in kind_binders], pattern, call))
    sources = header + ["public import LeapRefinement.Statement.PureHost", "",
        "/-! Monomorphic wrappers of each cut key's source call, one per key and kind, so that each has a `Generated`",
        "derivation: the key's fine interpretation. -/", "",
        "@[expose] public section", "noncomputable section",
        "open Aeneas Aeneas.Std Result Kernel Leap.Statement Leap.Host.Generated", "namespace TwinLower"]
    arms_fine, arms_rec, names = [], [], []
    for ctor, combo, tys, pattern, source in rows:
        name = ctor + "".join("_" + v for v in combo)
        names.append(name)
        site = f"(PureSite.{ctor} {' '.join(f'(.{v} : {t})' for v, t in zip(combo, tys))})" if combo else f"PureSite.{ctor}"
        kind_vars, arg_type = arg_types[ctor]
        for kv, v, t in zip(kind_vars, combo, tys):
            if kv != "_":
                arg_type = re.sub(rf"\b{kv}\b", f"(.{v} : {t})", arg_type)
        if pattern == "()":
            params, call, args = "", "()", ""
        elif pattern.startswith("("):
            vs = [v.strip() for v in pattern[1:-1].split(",")]
            parts = top_split(arg_type, " × ")
            # A product named by its kind (`k.Arg`) leaves its components to the source call's own types.
            typed = len(parts) == len(vs)
            params = " ".join(f"({v} : {t})" if typed else f"({v})" for v, t in zip(vs, parts if typed else vs))
            call, args = f"({', '.join(vs)})", " ".join(vs)
        else:
            params, call, args = f"({pattern} : PureSite.Arg {site})", pattern, pattern
        # The key's own source call, so that the wrapper is its source arm (`cutSource` at the key reduces to it) and
        # its derivation never lifts the whole source table.
        sources += ["", f"def {name} {params} :=".replace("  ", " "), f"  {source}"]
        lhs = f"| .{ctor}{''.join(f' .{v}' for v in combo)}, {call}"
        arms_fine += [f"  {lhs} => Leap.Host.Generated.Body.TwinLower.{name} {args}".rstrip()]
        arms_rec += [f"  {lhs} => Leap.Host.Generated.Body.TwinLower.{name}.recovers {args}".rstrip()]
    sources += ["", "end TwinLower"]
    (ROOT / "src/LeapRefinement/Host/Twin/LowerSources.lean").write_text("\n".join(sources) + "\n")
    section_hdr = ["", "@[expose] public section", "noncomputable section", "open Aeneas Aeneas.Std Result Kernel", ""]
    func_list = [f"TwinLower.{n}" for n in names]
    core = header + ["public import LeapRefinement.Host.Generated.Bodies.Sites", "public import LeapRefinement.Host.Twin.LowerSources",
                     LIBRARY_FIXPOINTS, "meta import LeapRefinement.Host.DeriveBodies",
                     "meta import LeapRefinement.Host.Refused"]
    core += section_hdr + emit_derive_cmds("Generated", refused, func_list, False, {})
    (ROOT / "src/LeapRefinement/Host/Generated/Bodies/TwinLower.lean").write_text("\n".join(core) + "\n" + core_gates() + "\n")
    spec = header + ["public import LeapRefinement.Host.Generated.Bodies.TwinLower",
                     "public import LeapRefinement.Host.Generated.Recovers.Sites", LIBRARY_FIXPOINTS,
                     "meta import LeapRefinement.Host.DeriveBodies", "meta import LeapRefinement.Host.ReadCheck"]
    spec += section_hdr + emit_derive_cmds("Generated", refused, func_list, True, {})
    (ROOT / "src/LeapRefinement/Host/Generated/Recovers/TwinLower.lean").write_text("\n".join(spec) + "\n")
    rb = header + ["public import LeapRefinement.Host.Generated.Bodies.TwinLower",
                   "public import LeapRefinement.Host.Generated.Reads.Sites",
                   "public import LeapRefinement.Host.ReadsWithin", LIBRARY_FIXPOINTS,
                   "meta import LeapRefinement.Host.ReadsCores", "", "@[expose] public section", ""]
    rb += emit_reads_cmds("Generated", "LeapRefinement.Host.Generated.Bodies.TwinLower", func_list, {})
    (ROOT / "src/LeapRefinement/Host/Generated/Reads/TwinLower.lean").write_text("\n".join(rb) + "\n")
    ops = header + ["public import LeapRefinement.Host.Generated.Recovers.TwinLower",
                    "public import LeapRefinement.Host.BodyExpand", "public import LeapRefinement.Host.Recorded",
                    "public import LeapRefinement.Host.Twin.Rules", "",
                    "/-! The two interpretations of a cut key: the fine host runs the key's",
                    "`Generated` body, the simple host reads the key itself. -/", "",
                    "@[expose] public section", "noncomputable section",
                    "open Aeneas Aeneas.Std Result Kernel Leap.Statement Leap.Host.Occurrence", "namespace Leap.Host.Twin", "",
                    "/-- A cut key's fine interpretation: its source call's `Generated` body. -/",
                    "def fineOp : (k : cutSignature.Site) → cutSignature.Arg k → Body Generated.signature (cutSignature.Reply k)"]
    ops += arms_fine
    ops += ["", "/-- A key's fine interpretation recovers its source call. -/",
            "theorem fineOp.recovers : (k : cutSignature.Site) → (a : cutSignature.Arg k) →",
            "    Leap.Host.Recovers Generated.sourceCall (cutSource k a) ((fineOp k a).eval (fineOp k a).entry)"]
    ops += arms_rec
    ops += ["", "/-- The fine implementation of a twin body: the body expanded by each key's fine interpretation. -/",
            "def fineImpl {α : Type} {original : Result α} (b : BodyImplementation cutSource original) :",
            "    Leap.Host.Implementation Generated.sourceCall original :=",
            "  ⟨(b.body.expand fineOp).eval (b.body.expand fineOp).entry,",
            "    Body.expand_recovers_source b.recovers fineOp.recovers⟩", "",
            "/-- A fine implementation runs the expanded twin body. -/",
            "theorem fineImpl.core_eq {α : Type} {original : Result α} (b : BodyImplementation cutSource original) :",
            "    (fineImpl b).core = (b.body.expand fineOp).eval (b.body.expand fineOp).entry := rfl"]
    ops += ["", "/-- A cut key's simple interpretation: its own read. -/",
            "def pureOp (k : cutSignature.Site) (a : cutSignature.Arg k) : Body pureSignature (cutSignature.Reply k) :=",
            "  Body.read k a", ""]
    for kind in kind_values("PageRecordKind"):
        page = f".{kind}"
        site = f"PureSite.pagesIsShared {page}"
        arg = f"(p : cutSignature.Arg ({site}))"
        ops += [
            f"theorem pagesIsShared_rule_{kind} {arg} :",
            f"    (Rule.pagesIsShared {page} p).body = Body.read (σ := cutSignature) ({site}) p := rfl",
            "",
            f"theorem pagesIsShared_pure_{kind} {arg} :",
            f"    pureOp ({site}) p = Body.read (σ := cutSignature) ({site}) p := rfl",
            "",
            f"theorem pagesIsShared_fine_{kind} {arg} :",
            f"    fineOp ({site}) p =",
            f"      (Body.read (σ := Generated.signature) (.arcStrongCount (.cache {page})) p.cache).bind",
            "        (fun (count : Usize) => Body.lift (ok (decide (count > 1#usize)))) := rfl",
            "",
        ]
    ops += ["end Leap.Host.Twin"]
    (ROOT / "src/LeapRefinement/Host/Twin/Ops.lean").write_text("\n".join(ops) + "\n")


def refused_present_of(names):
    """The symbols of `names` the stamped image declares as axioms or sealed definitions: the ones `refuse_in_cores`
    can hold out of a core. A plain definition among the pure sites' heads (`catch_worker`, over `catch_unwind`) is held
    out by the refused leaves it calls."""
    text = "\n".join((p.read_text() for p in [GEN / "Funs.lean", GEN / "FunsExternal.lean", *(ROOT / "models").rglob("*.lean")]))
    return sorted(n for n in names
                  if re.search(r"^(?:@\[[^\]]*\]\s*)*axiom\s+" + re.escape(n) + r"(?![\w.'])", text, re.M)
                  or re.search(r"^opaque\s+" + re.escape(n) + r"\.sealed(?![\w.'])", text, re.M))


def pure_impl(call, mono):
    """The implementation of a source call: its function's pure core when it has one, else the call lifted whole."""
    f, _, args = call.partition(" ")
    if f in mono:
        core = f"Leap.Host.Twin.Body.Kernel.{f}"
        return f"(BodyImplementation.mk ({core} {args}) ({core}.recovers {args})).implementation"
    return f"Implementation.lift ({call})"


def source_arms(text, head):
    """The arms of the definition starting at `head` in `text`: (pattern, call), each call on one line."""
    block = text.split(head, 1)[1].split("\n\n", 1)[0]
    arms = []
    for m in re.finditer(r"^  \| (.+?) =>(.*?)(?=^  \| |\Z)", block, re.M | re.S):
        arms.append((m[1], " ".join(m[2].split())))
    return arms


def emit_coarse_entry():
    """`coarseEntry` (`Host/Twin/CoarseEntry.lean`): each session call's coarse entry, read off `sessionEntryCode`.
    Where the pinned entry runs a kernel function's `Generated` core, the coarse entry runs its twin core; where it
    runs the function lifted whole, so does the coarse entry. Either way the pure program's entry is the body's run."""
    text = (ROOT / "src/LeapRefinement/Host/SessionProgram.lean").read_text()
    code = text[text.index("noncomputable def sessionEntryCode"):text.index("theorem sessionEntry_eval_iff")]
    lines = code.split("  cases c with\n", 1)[1].split("\n\n", 1)[0].rstrip().split("\n")
    core = re.compile(r"exact ⟨_, \(BodyImplementation\.mk \(Leap\.Host\.Generated\.Body\.([\w.']+) (.*?)\) "
                      r"\(Leap\.Host\.Generated\.Body\.\1\.recovers .*?\)\)\.body, fun p => .*⟩$")
    lifted = re.compile(r"exact ⟨_, (Body\.lift \(.+?\)), fun p => .*⟩$")
    arms = []
    for line in lines:
        dsimp = "by dsimp only [pureSessionProgram, SessionArgs.toSimple, SessionWriteback.toSimple, simplePack, sessionEntryCode] at h ⊢; "
        if m := core.search(line):
            line = line[:m.start()] + f"exact ⟨Leap.Host.Twin.Body.{m[1]} {m[2]}, fun _ _ _ h => {dsimp}exact h⟩"
        elif m := lifted.search(line):
            line = line[:m.start()] + (f"exact ⟨{m[1]}, fun _ _ _ h => {dsimp}"
                                       "exact (congrFun (Body.lift_eval (σ := pureSignature) _) _).symm.trans h⟩")
        elif "exact" in line:
            raise ValueError(f"sessionEntryCode arm neither a core nor a lifted function: {line}")
        arms.append(line)
    (ROOT / "src/LeapRefinement/Host/Twin/CoarseEntry.lean").write_text(f"""-- Generated by kernel/verification/aeneas/gen-host-graph.py.
module

public import LeapRefinement.Host.SimpleBridge
public import LeapRefinement.Host.Twin.Ops

/-! Each session call's coarse entry: the twin core of the kernel function `sessionEntryCode` runs the call's
`Generated` core of, or the function lifted whole where `sessionEntryCode` lifts it. Its runs are the pure program's
entry runs. -/

@[expose] public section
noncomputable section
namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Occurrence Leap.Statement

def coarseEntry (c : Call) (args : SessionArgs c) : CoarseEntry c args := by
  cases c with
""" + "\n".join(arms) + """

end Leap.EndStatement
""")


def emit_pure_programs(mono, kinds):
    """The pure host's programs: `pureClosures`, `pureSessionProgram` (`Statement/PureHost.lean`) and
    `pureM6Program` (`Host/PureM6.lean`), each entry the implementation of its source call."""
    host = PURE_HOST.read_text()
    session = source_arms(host, "def sessionSourceCall : (c : Call) → SimpleArgs c → Result (SimpleOutput c)\n")
    session_impl = "\n".join(f"  | {p} => {pure_impl(call, mono)}" for p, call in session)
    decode = "\n".join(f"  | .{k}, p, i => (BodyImplementation.mk (Leap.Host.Twin.Body.PureSource.decodeUncached_{k} p i) "
                       f"(Leap.Host.Twin.Body.PureSource.decodeUncached_{k}.recovers p i)).implementation" for k in kinds)
    work = pure_impl("parse.Work.run w", mono)
    recheck = pure_impl("parse.recheck_run s o", mono)
    text = f"""-- Generated by kernel/verification/aeneas/gen-host-graph.py.
module

public import LeapRefinement.Host.Twin.Bodies.Sites
public import LeapRefinement.Host.Twin.Recovers.Sites

/-! The pure host's programs: each runs the pure core of its source call, or the call lifted whole when it reaches no
pure site. -/

@[expose] public section
noncomputable section
namespace Leap.Statement

open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.Host.Occurrence Leap.EndStatement
open Leap.Host.Generated (PageRecordKind)

/-- A pool's work. -/
def pureWorkRun (w : parse.Work) : Implementation (σ := pureSignature) pureSourceCall (parse.Work.run w) :=
  {work}

/-- A `catch_worker` closure. -/
def pureCatchRun : (k : CatchKind) → (a : k.Arg) → Implementation (σ := pureSignature) pureSourceCall (k.source a)
  | .workerCursor, (s, o, _) => (BodyImplementation.mk (Leap.Host.Twin.Body.PureSource.workerRunCursor s o)
      (Leap.Host.Twin.Body.PureSource.workerRunCursor.recovers s o)).implementation
  | .workerShared, (s, o, _) => (BodyImplementation.mk (Leap.Host.Twin.Body.PureSource.workerRunShared s o)
      (Leap.Host.Twin.Body.PureSource.workerRunShared.recovers s o)).implementation
  | .recheck, (s, o, _) => {recheck}

/-- A page cache's decode of a page. -/
def pureDecodeUncached : (k : PageRecordKind) → (p : storage.page_cache.Pages k.Elem) → (i : Usize) →
    Implementation (σ := pureSignature) pureSourceCall (storage.page_cache.Pages.decode_uncached k.record p i)
{decode}

/-- The closures the pure host runs recursively. -/
def pureClosures : PureClosures where
  workRun w := (pureWorkRun w).core
  workRun_recovers w := (pureWorkRun w).recovers
  catchRun k a := (pureCatchRun k a).core
  catchRun_recovers k a := (pureCatchRun k a).recovers
  decodeUncached k p i := (pureDecodeUncached k p i).core
  decodeUncached_recovers k p i := (pureDecodeUncached k p i).recovers

/-- A session call's entry. -/
def pureSessionImpl : (c : Call) → (args : SimpleArgs c) → Implementation (σ := pureSignature) pureSourceCall (sessionSourceCall c args)
{session_impl}

/-- The pure program of the session interface. -/
def pureSessionProgram : PureSessionProgram where
  closures := pureClosures
  entry c args := (pureSessionImpl c args).core
  entry_recovers c args := (pureSessionImpl c args).recovers

end Leap.Statement
"""
    (ROOT / "src/LeapRefinement/Host/Twin/Program.lean").write_text(text)
    emit_fine_programs(text, "src/LeapRefinement/Host/Twin/FineProgram.lean", ["LeapRefinement.Host.Twin.Program"],
                       ["pureWorkRun", "pureCatchRun", "pureDecodeUncached", "pureSessionImpl"])
    m6 = source_arms(PURE_M6.read_text(), "noncomputable def m6SourceCall : (c : MultiProcess.Call) → SimpleArgsM6 c → Result (SimpleOutputM6 c)\n")
    lines = []
    for p, call in m6:
        if call.startswith("sessionSourceCall "):
            lines.append(f"  | {p} => pureSessionImpl {call.partition(' ')[2]}")
        elif p.strip().startswith("_"):
            lines.append("  | c, args => Implementation.lift (m6SourceCall c args)")
        else:
            lines.append(f"  | {p} => {pure_impl(call, mono)}")
    (ROOT / "layered/Layered/Host/PureProgramM6.lean").write_text(f"""-- Generated by kernel/verification/aeneas/gen-host-graph.py.
import LeapRefinement.Host.Twin.Program
import Layered.Host.PureM6

/-! The pure program of the multi-process call interface: each entry runs the pure core of its source call. -/

noncomputable section
namespace Leap.Statement

open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.Host.Occurrence Leap.EndStatement Layered.Host Layered.Stateful

/-- A module call's entry. -/
def pureM6Impl : (c : Leap.Statement.MultiProcess.Call) → (args : SimpleArgsM6 c) → Implementation (σ := pureSignature) pureSourceCall (m6SourceCall c args)
{chr(10).join(lines)}

/-- The pure program of the multi-process call interface. -/
def pureM6Program : PureM6Program where
  closures := pureClosures
  entry c args := (pureM6Impl c args).core
  entry_recovers c args := (pureM6Impl c args).recovers

end Leap.Statement
""")
    emit_fine_programs((ROOT / "layered/Layered/Host/PureProgramM6.lean").read_text(),
                       "layered/Layered/Host/FineProgramM6.lean",
                       ["Layered.Host.PureProgramM6", "LeapRefinement.Host.Twin.FineProgram"], ["pureM6Impl", "pureSessionImpl"])


def emit_fine_programs(text, path, source_modules, names):
    """The fine host's entries and closures from the simple program `text`: each entry
    named in `names` runs the same twin body expanded by `Twin.fineOp`, a lifted entry the same lifted call."""
    blocks = [b for b in text.split("\n\n") if any(f"def {n} " in b for n in names)]
    body = "\n\n".join(blocks)
    for n in names:
        body = body.replace(n, "fine" + n[len("pure"):])
    body = (body.replace("Implementation (σ := pureSignature) pureSourceCall", "Implementation Leap.Host.Generated.sourceCall")
            .replace("(BodyImplementation.mk ", "Leap.Host.Twin.fineImpl (BodyImplementation.mk ")
            .replace(").implementation", ")").replace("pure core", "fine expansion"))
    opens = next(l for l in text.splitlines() if l.startswith("open Aeneas"))
    module = "module\n\n" if text.splitlines()[1] == "module" else ""
    public = "public " if module else ""
    exposed = "@[expose] public section\n" if module else ""
    (ROOT / path).write_text(f"""-- Generated by kernel/verification/aeneas/gen-host-graph.py.
{module}{"".join(f"{public}import {m}\n" for m in source_modules)}{public}import LeapRefinement.Host.Twin.Ops

/-! The fine host's entries and closures: each runs the twin body of its source call expanded by the fine
interpretation of the cut keys (`Twin.fineImpl`), or the call lifted whole where the simple program lifts it. -/

{exposed}noncomputable section
namespace Leap.Statement

{opens}
open Leap.Host.Generated (PageRecordKind)

{body}

end Leap.Statement
""")


if __name__ == "__main__":
    if sys.argv[1:] == ["boundary"]:
        emit_boundary()
    elif sys.argv[1:] == ["pagekinds"]:
        check_inputs()
        emit_page_record_kinds(declarations())
    elif sys.argv[1:] == ["bodies"]:
        emit_bodies(ROOT / "src/LeapRefinement/Host/Generated/Bodies")
    elif sys.argv[1:] == ["rules"]:
        emit_rules()
    elif sys.argv[1:] == ["instructions"]:
        check_inputs()
        bodies = declarations()
        emit_instructions(bodies, instructions(bodies))
    elif sys.argv[1:] == ["pure"]:
        emit_pure()
    else:
        sys.exit("usage: gen-host-graph.py [boundary|bodies|instructions|pagekinds|pure|rules]")
