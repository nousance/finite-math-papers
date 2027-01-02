module

public import Review.NearFair.ThetaLabels

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open _root_.NearFair

/-- No canonical theta label is satisfied by all matrix columns. -/
def NoThetaRows {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  ¬ ∃ l : ThetaLabel m, columnEvent (thetaLabelPattern l) W

end FiniteMath.NearFair.Analytic
