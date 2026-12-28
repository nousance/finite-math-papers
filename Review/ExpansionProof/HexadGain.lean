module

public import Review.ExpansionProof.BiasDefs
public import Review.ExpansionProof.ChartClasses

@[expose] public section

/-!
# No one-zero word in an active ternary system

For each active coordinate choose a ternary equation using it.
The values of a ternary equation on sign words differ by even integers.
Replacing one participating sign by zero changes its value by one.
-/

noncomputable section
namespace FiniteMath.Boundary.Core

open Expansion Finset Function Module
open scoped Classical

variable {m k : ℕ} {V : Space m}

private theorem sign_diff_even (b c : Bool) {a : ℝ} (ha : ternary a) :
    ∃ z : ℤ, sign b * a - sign c * a = 2 * (z : ℝ) := by
  rcases ha with rfl|rfl|rfl <;> cases b <;> cases c
  all_goals
    solve
    | (refine ⟨0,?_⟩; norm_num [sign,FiniteMath.Review.ExpansionGeometry.sign])
    | (refine ⟨1,?_⟩; norm_num [sign,FiniteMath.Review.ExpansionGeometry.sign])
    | (refine ⟨-1,?_⟩; norm_num [sign,FiniteMath.Review.ExpansionGeometry.sign])

private theorem form_diff_even (f : Form m) (hf : ∀ i, ternary (coeff f i))
    (x y : Fin m → Bool) : ∃ z : ℤ, f (signs x) - f (signs y) = 2 * (z : ℝ) := by
  choose z hz using fun i => sign_diff_even (x i) (y i) (hf i)
  refine ⟨∑ i, z i,?_⟩
  rw [form_sum f (signs x),form_sum f (signs y),← sum_sub_distrib,Int.cast_sum,mul_sum]
  exact sum_congr rfl (fun i _ => hz i)

private theorem not_one_zero (f : Form m) (hf : ∀ i, ternary (coeff f i))
    (x : Fin m → Bool) (hx : f (signs x) = 0) {i : Fin m} (hi : coeff f i ≠ 0)
    (y : Fin m → Bool) : f (update (signs y) i 0) ≠ 0 := by
  intro hy
  have he : signs y = update (signs y) i 0 + sign (y i) • Pi.single i (1 : ℝ) := by
    ext j
    by_cases hj : j = i <;> simp [hj,signs]
  obtain ⟨z,hz⟩ := form_diff_even f hf y x
  rw [hx,sub_zero,he,map_add,hy,zero_add,map_smul,smul_eq_mul] at hz
  change sign (y i) * coeff f i = 2 * (z : ℝ) at hz
  rcases sign_cases (y i) with h|h <;> rcases (hf i).resolve_left hi with g|g
  all_goals
    rw [h,g] at hz
    norm_cast at hz
    omega

namespace Chart

variable (P : Chart V k)

theorem equation_zero (p : Fin m) {x : Fin m → ℝ} (hx : x ∈ V) : P.equation p x = 0 := by
  have he : (x ∘ P.idx) = P.read ⟨x,hx⟩ := funext fun j => (P.read_apply ⟨x,hx⟩ j).symm
  rw [P.equation_apply,he,P.form_apply,LinearEquiv.symm_apply_apply,sub_self]

theorem forcedZero_empty (ht : ∀ p j, ternary (coeff (P.form p) j))
    (hn : (accepted V).Nonempty) {i : Fin m} (hi : i ∈ active V) : forcedZero V i = ∅ := by
  have hex : ∃ p ∈ P.pivots, coeff (P.equation p) i ≠ 0 := by
    by_cases hp : i ∈ P.pivots
    · exact ⟨i,hp,by simp [P.coeff_equation_pivot _ hp]⟩
    rw [P.mem_pivots] at hp
    push Not at hp
    obtain ⟨j,rfl⟩ := hp
    obtain ⟨p,hp,hj⟩ := P.exists_pivot hi
    exact ⟨p,hp,by rw [P.coeff_equation_free hp]; exact neg_ne_zero.mpr hj⟩
  obtain ⟨p,hp,hpi⟩ := hex
  obtain ⟨x,hx⟩ := hn
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact not_one_zero _ (P.ternary_equation hp (ht p)) x (P.equation_zero p (mem_accepted.mp hx))
    hpi y (P.equation_zero p (mem_forcedZero.mp hy))

end Chart

theorem Reduced.forcedZero_empty (hr : Reduced V) (hs : signSpan V = V)
    (hc : 2 * (accepted V).card = 2 ^ finrank ℝ V) (hd : 5 ≤ finrank ℝ V)
    (i : Fin m) : forcedZero V i = ∅ := by
  obtain ⟨P⟩ := exists_chart V
  have hn : (accepted V).Nonempty := by
    rw [← card_pos]
    have : 0 < 2 ^ finrank ℝ V := by positivity
    omega
  exact P.forcedZero_empty (P.ternary_of_reduced hc.ge hs hr hd) hn (hr.1 i)

theorem Reduced.gain_zero (hr : Reduced V) (hs : signSpan V = V)
    (hc : 2 * (accepted V).card = 2 ^ finrank ℝ V) (hd : 5 ≤ finrank ℝ V) :
    gain V = 0 := gain_eq_zero (fun i _ => hr.forcedZero_empty hs hc hd i)

end FiniteMath.Boundary.Core
end
