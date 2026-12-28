module

public import Review.ExpansionProof.SevenLabelClass
public import Review.ExpansionProof.SixLabel

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open scoped Classical

/-- On seven active labels there are 21 possible isolated pairs, each
with two signs, and 80 fully active hyperplanes on the remaining labels. -/
theorem seven_count :
    ((fullPlanes 7).filter (fun V => fair V = 1/8)).card = 3360 := by
  change Seven.family.card = 3360
  rw [Seven.card_family, five_count]

end FiniteMath.Boundary.Expansion.Sixth
end
