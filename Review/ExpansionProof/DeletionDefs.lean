module

public import Review.ExpansionProof.Model

@[expose] public section

/-! # Real left normals of a sample -/

noncomputable section
namespace FiniteMath.Boundary

/-- A real linear relation on the rows, allowing the zero relation. -/
def normal {m l : ℕ} (x : Sample m l) (u : Fin m → ℝ) : Prop :=
  ∀ j, ∑ i, (vector (x j) i : ℝ) * u i = 0

end FiniteMath.Boundary
end
