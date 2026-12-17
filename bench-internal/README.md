# Internal tooling

This is leap's internal testing and measurement tooling. It runs on our own infrastructure (Boat VMs, our host), isn't meant for public use, and isn't a supported interface. The benchmarks, harnesses and checks it runs are in [bench/](../bench).

The tooling runs from `~/code/leap-internal` (its checkout; a link to `~/code/leap` while the two share one repository) and works on the code at `~/code/leap`, main's checkout: tooling paths name the first, code paths the second.

- [remote/](remote) ([README](remote/README.md)): the VM pool and everything that drives it from the host: `remote-run` and `remote-job`, `land`, the pull request checks (`pr-watch.py`, `pr-check`, `ci-vm.sh`), the validation lane (`watch-main.sh`, `validate.sh`, `validate-bisect.py`), the dependency lane (`deps-run.sh`, `deps-lane.sh`), the closure check (`mathlib-check-lane.py`), the shared data's regeneration and publication (`shared-write`, `export-exchange.sh`, `deps-publish.sh`, `leap-publish.sh`), releases (`release-tag.sh`), and the host's timers (`leap-minute`, `leap-ten-minutes`, `leap-busy`, `validate-deps`, `disk-watch`, `unit-watch`).
- [gate/](gate): the CI and the nightly from the host: `gate.sh` (land's CI) and `nightly.sh`/`nightly-head.sh` with `nightly-bisect.py` run the public shards on ephemeral VMs (`stateless-run.sh`, the base snapshot `stateless-base.sh`, the shard archives `stateless-archives.sh`); `canary.sh` checks the runner every six hours. Units: `nightly`, `nightly-next`, `canary`.
- [dashboard/](dashboard): the progress dashboard. `collect.py` runs at the end of the validation lane, the dependency lane, the Lean test suite and the daily wall-time ground truth, appends each run to `~/sites/leap/data/history.ndjson` and regenerates `~/sites/leap/current`, which `leap-dashboard.service` serves on 127.0.0.1:8319 for `tailscale serve`; the host's drop-in `leap-dashboard.service.d` sets its tailnet address.
- `validate-board.sh`, `passes.py`, `fixtures-known.txt`: the validation board of a run against the previous one, and the fixture suite's known failures.
- `deps-board.py`, `closure-board.py`: the dependency board, and the end-to-end board of a project's whole import closure from the newest validation and dependency results on disk; the dashboard charts Aeneas's and publishes its ranked roots as `aeneas-e2e.json`.
- [qualified/](qualified): the nightly qualified speed session (`nightly.sh`, `run.sh`, unit `qualified`).
- [kernel-arena/](kernel-arena): the daily Lean Kernel Arena run on a pool VM (`daily.sh`, unit `kernel-arena`).
- [lean-tests/](lean-tests): the daily run of Lean's test suite (`daily.sh`, unit `lean-tests`).
- [file-build/](file-build): the host's entry points to the file builds: `guards.sh` (land's guard on a format change), `dependencies.sh` and `diverge.sh` (through `remote-run`).
- `public-check.py`: every reference a public file makes to our infrastructure or to an internal file.
