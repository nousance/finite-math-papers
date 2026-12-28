module

public import Review.ExpansionProof.MetricDefs
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

/-!
# Counting coefficient vectors of small energy

At orders at most 1024, every nonzero coordinate has distance at least
1/1024 from the nearest integer. At larger orders at most one residue
in 256 lies within that distance. A product of Gaussian weights then
bounds the number of rows of small total energy.
-/

noncomputable section
namespace FiniteMath.Boundary.Metric

open Finset
open scoped Classical

variable {m q : ℕ} [NeZero q]

private lemma norm_formula (z : ZMod q) :
    ‖ZMod.toAddCircle z‖ = ((min z.val (q - z.val) : ℕ) : ℝ) / (q : ℝ) := by
  rw [ZMod.toAddCircle_apply, UnitAddCircle.norm_eq, abs_sub_round_div_natCast_eq,
    Nat.mod_eq_of_lt (ZMod.val_lt z)]

private lemma norm_lower (hq : q ≤ 1024) (z : ZMod q) (hz : z ≠ 0) :
    (1 / 1024 : ℝ) ≤ ‖ZMod.toAddCircle z‖ := by
  have hp : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hv : z.val ≠ 0 := by
    intro h
    apply hz
    rw [← ZMod.natCast_zmod_val z, h, Nat.cast_zero]
  have hm : 1 ≤ min z.val (q - z.val) := by
    have := ZMod.val_lt z
    omega
  rw [norm_formula]
  exact div_le_div₀ (by positivity) (by exact_mod_cast hm) hp (by exact_mod_cast hq)

/-- At a fixed bounded order, low energy implies few surviving coordinates. -/
theorem support_le_energy (hq : q ≤ 1024) (v : Fin m → ℤ) :
    ((univ.filter fun i => ¬ (q : ℤ) ∣ v i).card : ℝ) ≤ 1048576 * energy q v := by
  let S := univ.filter fun i => ¬ (q : ℤ) ∣ v i
  have hterm (i : Fin m) (hi : i ∈ S) :
      (1 / 1024 : ℝ) ^ 2 ≤ ‖ZMod.toAddCircle (v i : ZMod q)‖ ^ 2 := by
    have hz : (v i : ZMod q) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (mem_filter.mp hi).2
    exact pow_le_pow_left₀ (by norm_num) (norm_lower hq _ hz) _
  have h : (S.card : ℝ) * (1 / 1024 : ℝ) ^ 2 ≤ energy q v := by
    calc
      _ = ∑ _i ∈ S, (1 / 1024 : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, ‖ZMod.toAddCircle (v i : ZMod q)‖ ^ 2 := sum_le_sum hterm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => sq_nonneg _
  change (S.card : ℝ) ≤ _
  linarith only [h]

/-- At most a 1/256 fraction of the residues are in the narrow arc. -/
theorem close_count (hq : 1024 ≤ q) :
    ((univ.filter fun z : ZMod q => ‖ZMod.toAddCircle z‖ ≤ 1 / 1024).card : ℝ) ≤
      (q : ℝ) / 256 := by
  let S := univ.filter fun z : ZMod q => ‖ZMod.toAddCircle z‖ ≤ 1 / 1024
  let B := range (q / 1024 + 1)
  let L := B.image fun i : ℕ => (i : ZMod q)
  let R := B.image fun i : ℕ => -(i : ZMod q)
  have hsub : S ⊆ L ∪ R := by
    intro z hz
    have hu := (mem_filter.mp hz).2
    rw [norm_formula] at hu
    have hp : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hmin : min z.val (q - z.val) ≤ q / 1024 := by
      apply (Nat.le_div_iff_mul_le (by decide)).mpr
      have h : ((min z.val (q - z.val) : ℕ) : ℝ) * 1024 ≤ q := by
        linarith only [(div_le_iff₀ hp).mp hu]
      exact_mod_cast h
    apply mem_union.mpr
    rcases min_le_iff.mp hmin with h | h
    · exact Or.inl (mem_image.mpr ⟨z.val, mem_range.mpr (Nat.lt_succ_of_le h),
        ZMod.natCast_zmod_val z⟩)
    · refine Or.inr (mem_image.mpr ⟨q - z.val, mem_range.mpr (Nat.lt_succ_of_le h), ?_⟩)
      rw [Nat.cast_sub (ZMod.val_lt z).le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_neg]
  have hsize : S.card ≤ B.card + B.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have hb : B.card = q / 1024 + 1 := card_range _
  have hnat : S.card * 256 ≤ q := by omega
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).mpr (by exact_mod_cast hnat)

private def gaussian (z : ZMod q) : ℝ :=
  Real.exp (-268435456 * ‖ZMod.toAddCircle z‖ ^ 2)

private theorem gaussian_sum (hq : 1024 ≤ q) :
    (∑ z : ZMod q, gaussian z) ≤ (q : ℝ) / 128 := by
  let S := univ.filter fun z : ZMod q => ‖ZMod.toAddCircle z‖ ≤ 1 / 1024
  have hnear : (∑ z ∈ S, gaussian z) ≤ (q : ℝ) / 256 := by
    refine le_trans ?_ (close_count hq)
    have h (z : ZMod q) : gaussian z ≤ 1 := by
      unfold gaussian
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    simpa only [sum_const, nsmul_eq_mul, mul_one] using (sum_le_sum (s := S) fun z _ => h z)
  have far (z : ZMod q) (hz : z ∈ Sᶜ) : gaussian z ≤ 1 / 256 := by
    have hd : (1 / 1024 : ℝ) ≤ ‖ZMod.toAddCircle z‖ := by
      by_contra! h
      exact mem_compl.mp hz (mem_filter.mpr ⟨mem_univ _, h.le⟩)
    have h : 256 ≤ Real.exp (268435456 * ‖ZMod.toAddCircle z‖ ^ 2) := by
      linarith only [Real.add_one_le_exp (268435456 * ‖ZMod.toAddCircle z‖ ^ 2),
        pow_le_pow_left₀ (by norm_num) hd 2]
    rw [gaussian, neg_mul, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  have hfar : (∑ z ∈ Sᶜ, gaussian z) ≤ (q : ℝ) / 256 := by
    have hcard : Sᶜ.card ≤ q := (card_le_univ _).trans_eq (ZMod.card q)
    refine (sum_le_sum far).trans ?_
    rw [sum_const, nsmul_eq_mul]
    linarith only [Nat.cast_le (α := ℝ) |>.mpr hcard]
  rw [← sum_add_sum_compl S]
  linarith only [hnear, hfar]

/-- Representatives of residue rows as integers. -/
def rep (z : Fin m → ZMod q) : Fin m → ℤ := fun i => (z i).val

@[simp] theorem cast_rep (z : Fin m → ZMod q) (i : Fin m) : (rep z i : ZMod q) = z i := by
  rw [rep, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- At an energy less than m / 536870912, each row contributes
at least 2 to the power minus m to the product weight. -/
private theorem product_lower {c₃ : ℝ} (hc : c₃ ≤ 1 / 536870912)
    (z : Fin m → ZMod q) (hz : energy q (rep z) < c₃ * m) :
    (1 / 2 : ℝ) ^ m ≤ ∏ i, gaussian (z i) := by
  have he : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith only [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  refine (pow_le_pow_left₀ (by norm_num) he m).trans ?_
  simp only [gaussian, ← Real.exp_natCast_mul, ← Real.exp_sum, ← mul_sum]
  apply Real.exp_le_exp.mpr
  have htotal := hz.trans_le (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m))
  simp only [energy, cast_rep] at htotal
  linarith only [htotal]

/-- The candidate count has a fixed saving relative to the full residue cube.
The constants are independent of the order and of the dimension. -/
theorem small_energy_count (m : ℕ) (hq : 1024 ≤ q) {c₃ : ℝ}
    (hc : c₃ ≤ 1 / 536870912) :
    ((univ.filter fun z : Fin m → ZMod q => energy q (rep z) < c₃ * m).card : ℝ) ≤
      ((q : ℝ) / 64) ^ m := by
  let S := univ.filter fun z : Fin m → ZMod q => energy q (rep z) < c₃ * m
  let f (z : Fin m → ZMod q) := ∏ i, gaussian (z i)
  have hsum : (∑ z, f z) ≤ ((q : ℝ) / 128) ^ m := by
    unfold f
    rw [← Fintype.prod_sum (κ := fun _ : Fin m => ZMod q) (fun _ => gaussian), prod_const,
      card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le) (gaussian_sum hq) m
  have hb : (S.card : ℝ) * (1 / 2 : ℝ) ^ m ≤ ((q : ℝ) / 128) ^ m := by
    calc
      _ = ∑ _z ∈ S, (1 / 2 : ℝ) ^ m := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ S, f z := sum_le_sum fun z hz => product_lower hc z (mem_filter.mp hz).2
      _ ≤ ∑ z, f z := sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun z _ _ => prod_nonneg fun i _ => (Real.exp_pos _).le)
      _ ≤ _ := hsum
  apply le_of_mul_le_mul_right _ (show 0 < (1 / 2 : ℝ) ^ m by positivity)
  rw [← mul_pow, show (q : ℝ) / 64 * (1 / 2) = (q : ℝ) / 128 by ring]
  exact hb

end FiniteMath.Boundary.Metric
end
