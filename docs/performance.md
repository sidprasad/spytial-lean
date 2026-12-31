# Performance reports

From the repository root, run the CLI with Node.js 24 and the [project prerequisites](../DEVGUIDE.md#prerequisites).
Each file is elaborated with `lake lean`, which builds its imports as needed. No source edits are required.

```sh
# See each inspection in a file.
node render/perf.mjs Demos/UnionFind.lean

# Repeat a selection and show both file and site summaries.
node render/perf.mjs Demos/AVL.lean Demos/Confluence.lean --runs 5 --sites

# Export a suite, or one row per measurement for a spreadsheet.
node render/perf.mjs Demos --runs 3 --format json > perf.json
node render/perf.mjs Demos/UnionFind.lean --runs 5 --format csv > perf.csv
```

`just perf` accepts the same arguments. Directories are searched recursively, skipping hidden entries
and `node_modules`. Overlapping paths are counted once. Each run uses a fresh Lean process per file.
The CLI writes progress and Lean warnings to stderr so stdout contains just the report.
A Lean error or a selection with no completed inspections exits with a nonzero status.

## Reading a report

A **site** is a file, one-based line and column, and inspection kind. The CLI measures
`#spytial`, `#spytial.proof`, the `spytial` tactic and term, and the `spytial.proof` tactic.
Each completed invocation produces one **sample**, including work later discarded by tactic
backtracking. The declaration's explorer reuses these results and contributes no extra sample.
Debug output such as `#spytial.datum` is excluded.

| Column | Meaning |
| --- | --- |
| ms/run | Sum of the Lean times in each run, then the median of those sums. Overlapping work can make this different from elapsed file time. |
| p50 ms, p95 ms | Median and nearest-rank 95th percentile over individual Lean samples in the row. For one sample both equal that observation. |
| HB | Median Lean heartbeats in the same units as `maxHeartbeats`. |
| Atoms, Tuples | Median sizes of the generated data instances, before layout filtering. |
| Bytes | Median UTF-8 size of the compact JSON inspection payload before explorer metadata. |
| Layouts, Layout ms | Number of successful browser measurements and their median duration, with `--browser`. |

Lean time covers construction of the inspection payload, including observations and layout spec
elaboration. A term inspection starts once its value is available. Timings exclude imports, unrelated
proof work, saving the widget, exporting measurements, RPC and browser work. A contradiction diagnosis
includes the cost of its previews but has no single graph, so its graph counts and layout time are blank.
Use a quiet machine and the same toolchain and inputs when comparing reports.

JSON includes the toolchain, platform, run count, suite, file and per-site summaries, and all raw
samples. Read `files[].bySite` for each site's median and p95 across repeated runs.
CSV contains the raw samples, including `run`, `kind`, `leanMs`, `heartbeats`, `relations` and `payloadBytes`.
The CLI passes widget data through a temporary directory and removes it on completion. The exports
include file names and positions but omit the widget data, local hypotheses and source text.

## Optional browser measurements

```sh
pnpm -C render exec playwright install chromium
node render/perf.mjs Demos/UnionFind.lean --browser --runs 3
```

The CLI builds the render harness and replays each individual diagram in a fresh page of a shared
headless Chromium instance. The timer starts at React mount and ends at the first `layout-complete`
event. It excludes script loading, viewport fitting, and the editor. A widget layout diagnostic
(e.g. conflicting constraints) keeps its Lean measurement and is excluded from layout statistics.
The exported `layoutStatus` distinguishes `ok`, `diagnosis` and `diagnostic`. Browser failures abort
the run.
