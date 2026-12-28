module

public import Review.ExpansionProof.PolyStripsAtom
public import Review.ExpansionProof.PolyStripsLocal

@[expose] public section

/-!
# Transfer at every polynomial order for fair signs

The conditional estimate is derived independently of the strict square
gap. When a polynomial-sized fresh atom bound fails, the exceptional
pair-free square has an exponential saving. Its strips are charged using
the unconditional atom bound with base slightly above one half.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter

namespace PolyStrips

variable {f : ℕ → ℝ} {β γ B : ℝ}

private theorem double (hf : Rapid B f) (hB : 0 ≤ B) :
    Rapid B (fun n => 2 * f n) := by
  simpa only [two_mul] using hf.add hf hB

private theorem medium (r : ℕ) (hβ : 0 < β) (hγ : 0 < γ) (hB : γ*β^r < B)
    (hf : ∀ᶠ n : ℕ in atTop, f n ≤ γ^n) :
    Rapid B (fun n => 2 * f n * (β^n)^r) := by
  have h : Below B (fun n => f n * (β^n)^r) := by
    refine ⟨γ*β^r, by positivity, hB, hf.mono ?_⟩
    intro n hn
    rw [mul_pow, ← pow_mul β r n, Nat.mul_comm r n, pow_mul]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  simpa only [mul_assoc] using double h.rapid ((by positivity : 0 < γ*β^r).trans hB).le

/-- The polynomial atom hypothesis here concerns only ordinary normals
of a square. The cutoff does not depend on the requested polynomial order. -/
theorem transfer (hA : OnSquare) (hS : Rapid (1/2) (fun n => sigma n 0 0)) :
    RapidUnbordered := by
  intro a b ha hb
  let r := (a-1)+(b-1)
  let B := (1/2 : ℝ)^(r+1)
  have hB : 0 < B := by unfold B; positivity
  have hB' : B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨L, D, γ, hL, hγ, hγ', hbad⟩ := exceptional hA
  obtain ⟨β, hβ, hβ', hgap⟩ := TwoSide.exists_strip_base hγ' r
  have hβ₀ : 0 < β := by linarith
  obtain ⟨z, hz, hz'⟩ := exists_between hB
  obtain ⟨s, hs, hlarge⟩ := large hβ hβ' hz
  let E (n : ℕ) := prob 0 (1/2) (1/2) (twoBad (n := n) 0 0 (β^n) s)
  let M (n : ℕ) := prob 0 (1/2) (1/2) (bad (n := n) (threshold L D n) s)
  let cost (n : ℕ) := 2 * E n + (2 * M n * (β^n)^r + sigma n 0 0 * (threshold L D n)^r)
  have hp : (0 : ℝ) ≤ 1/2 := by norm_num
  have hσ (n) : 0 ≤ sigma n 0 0 := by rw [sigma_eq]; exact prob_nonneg le_rfl hp hp _
  have hcost (n) : 0 ≤ cost n := by
    have hE : 0 ≤ E n := prob_nonneg le_rfl hp hp _
    have hM : 0 ≤ M n := prob_nonneg le_rfl hp hp _
    have ht := threshold_nonneg hL D n
    have hS' := hσ n
    unfold cost
    positivity
  have hE : Below B E := ⟨z, hz, hz', hlarge⟩
  have hM : ∀ᶠ n : ℕ in atTop, M n ≤ γ^n := hbad.mono fun _ h => h s
  have hrapid : Rapid B cost := (double hE.rapid hB.le).add
    ((medium r hβ₀ hγ hgap hM).add (tests hS hσ hL D r) hB.le) hB.le
  refine ⟨s, hs, ?_⟩
  rw [show a+b-1 = r+1 by unfold r; omega]
  refine (placements ha hb (shift hrapid hcost hB.le hB') (fun t => hcost (t+1))).mono ?_
  exact Eventually.of_forall fun t => union_le ha hb hs (pow_nonneg hβ₀.le (t+1))
    (threshold_nonneg hL D (t+1)) t

end PolyStrips

theorem rapid_unbordered (hA : PolyAtoms) (hS : Rapid (1/2) (fun n => sigma n 0 0)) :
    RapidUnbordered :=
  PolyStrips.transfer (PolyStrips.onSquare hA) hS

theorem rapid_unlocalized (hA : PolyAtoms) (hS : Rapid (1/2) (fun n => sigma n 0 0)) :
    RapidUnlocalized :=
  rapid_localization (rapid_unbordered hA hS)

end FiniteMath.Boundary.Converse
end
