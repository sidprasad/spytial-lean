import SpytialLean

/-!
# Which incidence lets us identify the lines?

The first proof in ProofWidgets.Demos.Euclidean draws points on lines. Here we show
the incidence graph at two steps in that proof. The order of points is a separate
ternary fact, hidden from this view. The proof needs it to establish the missing
incidence and the inequality b ≠ c. The diagram alone cannot establish that inequality.

We take just the three properties used in the proof as hypotheses. In the pinned
ProofWidgets version the Euclidean construction editor depends on an obsolete Lean API.
-/

namespace EuclideanProofWidgets

theorem sameLine {Point Line : Type} (between : Point → Point → Point → Prop)
    (onLine : Point → Line → Prop)
    (distinct : ∀ {a b c}, between a b c → b ≠ c)
    (middle : ∀ {a b c L}, between a b c → onLine a L → onLine c L → onLine b L)
    (unique : ∀ {b c L M}, b ≠ c → onLine b L → onLine c L → onLine b M → onLine c M → L = M)
    {a b c : Point} {L M : Line} (h : between a b c)
    (aL : onLine a L) (bM : onLine b M) (cL : onLine c L) (cM : onLine c M) : L = M := by
  spytial b with [
    hideField between, orientation onLine below,
    atomStyle univ.onLine (fillStyle "#ccfbf1")
  ] titled "Only c is recorded on both lines"
  have bc := distinct h
  have bL := middle h aL cL
  spytial b with [
    hideField between, orientation onLine below,
    atomStyle univ.onLine (fillStyle "#ccfbf1")
  ] titled "b and c are on both lines"
  exact unique bc bL cL bM cM

end EuclideanProofWidgets
