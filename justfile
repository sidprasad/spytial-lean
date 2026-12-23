default:
    @just --list

build:
    lake build

# headless unit tests
test:
    lake build SpytialTests
    lake env lean --run SpytialTests/EditorTest.lean
    pnpm -C widget test

# elaborate every demo
demos:
    lake build Demos

# Inspect the actual demo widgets and check their relational and spatial claims.
evaluate:
    lake build SpytialLeanInspectionSemantics Demos
    node widget/evaluation.mjs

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
