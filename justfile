default:
    @just --list

build:
    lake build

# headless unit tests
test:
    lake build SpytialTests
    lake env lean --run SpytialTests/EditorTest.lean
    pnpm -C widget test
    node --test render/perf.test.mjs

# report inspection times for Lean files or directories
[positional-arguments]
perf *args:
    @node render/perf.mjs "$@"

# elaborate every demo
demos:
    lake build Demos

# rebuild widget JS and re-embed it
widget-reload:
    cd widget && pnpm run build
    lake build

# the golden pins the exact serialized SGQ the lowering emits, which nothing
# type-level checks. blessing is manual because a golden the build rewrites
# pins nothing: rewrite, then read the diff.
rebless-sgq:
    lake build SpytialLean
    SPYTIAL_REBLESS=1 lake env lean SpytialTests/SelectorLoweringTest.lean
