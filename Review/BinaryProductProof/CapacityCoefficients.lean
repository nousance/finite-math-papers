module

public import Review.BinaryProductProof.SpanningFormula
public import Review.BinaryProductProof.SpanningLabels
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-! # The coefficients of the formula, by the size of the domains -/

noncomputable section
namespace SignProjection.Spanning

open Finset Polynomial
open scoped Classical Nat Polynomial.Bivariate

variable {r a t u x : ℕ}

def L (r x : ℕ) : ℚ[X][Y] :=
  (∑ᶠ F ∈ {F ∈ families r | (domain F).card = x}, Delta F) -
    if 2*x = 2^(r-1) then ∑ᶠ F ∈ families r, (halves F : ℚ) • Delta F else 0

def Lt (r x t : ℕ) : ℚ[X] := (L r x).coeff t

def familySet (r : ℕ) : Finset (Finset (Space r)) := (families_finite r).toFinset

theorem mem_familySet {F : Finset (Space r)} : F ∈ familySet r ↔ F ∈ families r :=
  (families_finite r).mem_toFinset

/-- The coefficient of `y^t z^u`. -/
def share (t u : ℕ) (F : Finset (Space r)) : ℚ := ((Delta F).coeff t).coeff u

theorem Lt_coeff : (Lt r x t).coeff u = ∑ F ∈ familySet r with #(domain F) = x, share t u F -
    if 2*x = 2^(r-1) then ∑ F ∈ familySet r, halves F * share t u F else 0 := by
  have e1 : ∑ᶠ F ∈ {F ∈ families r | (domain F).card = x}, Delta F =
      ∑ F ∈ familySet r with #(domain F) = x, Delta F := by
    rw [← finsum_mem_coe_finset]
    congr 1
    ext F
    rw [show (F ∈ (((familySet r).filter fun F => #(domain F) = x : Finset _) : Set (Finset (Space r)))) =
      (F ∈ {F ∈ families r | (domain F).card = x}) from propext (by
        rw [mem_coe, mem_filter, mem_familySet]; rfl)]
  have e2 : ∑ᶠ F ∈ families r, (halves F : ℚ) • Delta F = ∑ F ∈ familySet r, (halves F : ℚ) • Delta F :=
    finsum_mem_eq_finite_toFinset_sum _ (families_finite r)
  rw [Lt, L, e1, e2, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
    Polynomial.finsetSum_coeff]
  congr 1
  split
  · rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun F _ => ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, share]
  · rw [Polynomial.coeff_zero, Polynomial.coeff_zero]

theorem domain_card_le (hr : 1 ≤ r) (F : Finset (Space r)) : #(domain F) ≤ 2^(r-1) := by
  rw [← half_card hr]; exact card_le_card (filter_subset _ _)

/-- The formula, collected by the size of the domains. -/
theorem formula_by_size (hr : 2 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) (hu : u ≤ t) :
    (2^(r-1) * r ! * J (r-1) a (r+u) (r+t) : ℚ) / (a ! * (r+u)!) =
      ∑ x ∈ range (2^(r-1)+1) with 15*2^(r-1) ≤ 32*x, (x.choose a : ℚ) * (Lt r x t).coeff u := by
  have even : 2^(r-1) = 2 * 2^(r-2) := by rw [← pow_succ']; congr 1; omega
  have main : (2^(r-1) * r ! * J (r-1) a (r+u) (r+t) : ℚ) / (a ! * (r+u)!) =
      ∑ F ∈ familySet r, (((domain F).card.choose a : ℚ) - halves F * (2^(r-1)/2).choose a) * share t u F := by
    rw [formula_sum hr ha hu (familySet r) (fun F h => mem_familySet.mp h) fun F h _ => mem_familySet.mpr h,
      Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun F _ => ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, share]
  have all : ∑ x ∈ range (2^(r-1)+1) with 15*2^(r-1) ≤ 32*x, (x.choose a : ℚ) * (Lt r x t).coeff u =
      ∑ x ∈ range (2^(r-1)+1), (x.choose a : ℚ) * (Lt r x t).coeff u := by
    refine sum_subset (filter_subset _ _) fun x hx hx' => ?_
    have : ¬ 15*2^(r-1) ≤ 32*x := fun g => hx' (mem_filter.mpr ⟨hx, g⟩)
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  rw [main, all]
  simp only [Lt_coeff, mul_sub, sum_sub_distrib, sub_mul]
  congr 1
  · rw [← sum_fiberwise_of_maps_to (g := fun F => #(domain F)) (t := range (2^(r-1)+1)) fun F _ =>
      mem_range.mpr (Nat.lt_succ_of_le (domain_card_le (by omega) F))]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun F hF => by rw [(mem_filter.mp hF).2]
  · rw [sum_eq_single_of_mem (2^(r-2)) (mem_range.mpr (by omega)), ite_eq_left even.symm, mul_sum]
    · refine sum_congr rfl fun F _ => ?_
      rw [even, Nat.mul_div_cancel_left _ (by norm_num)]; ring
    · intro x _ ne
      rw [ite_eq_right (by omega), mul_zero]

/-- The degree in `z` is at most the degree in `y`. -/
theorem share_zero (h : t < u) (F : Finset (Space r)) : share t u F = 0 := by
  rw [share, Delta, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun T _ => ?_
  have sign : (-1 : ℚ[X][Y])^(#F-#T) = C (C ((-1)^(#F-#T))) := by simp
  rw [sign, coeff_C_mul, coeff_C_mul, coeff_mul_C, coeff_X_pow]
  split
  · rename_i e
    have z : (spanning T).coeff u = 0 := by
      rw [spanning, Polynomial.finsetSum_coeff]
      refine sum_eq_zero fun v hv => ?_
      rw [coeff_monomial, Finsupp.single_apply, ite_eq_right]
      have := mem_range.mp hv
      omega
    rw [one_mul, coeff_C_mul, z, mul_zero, mul_zero]
  · rw [zero_mul, coeff_zero, mul_zero]

theorem Lt_zero (h : t < u) : (Lt r x t).coeff u = 0 := by
  rw [Lt_coeff]
  simp [share_zero h]

theorem Lt_degree : (Lt r x t).natDegree < t+1 := by
  rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
  exact fun u hu => Lt_zero hu

theorem Lt_eval : (Lt r x t).eval (-1) = ∑ u ∈ range (t+1), (-1)^u * (Lt r x t).coeff u := by
  rw [eval_eq_sum_range' Lt_degree]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem Lt_derivative : (derivative (Lt r x t)).eval (-1) =
    -∑ u ∈ range (t+1), (-1)^u * u * (Lt r x t).coeff u := by
  rw [derivative_eval, sum_over_range' _ (fun n => by simp) (t+1) Lt_degree, ← sum_neg_distrib]
  refine sum_congr rfl fun u _ => ?_
  rcases u with _ | u
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; ring

/-- Domains with more than `N` points do not exist. -/
theorem Lt_large (hr : 1 ≤ r) (h : 2^(r-1)+1 ≤ x) : Lt r x t = 0 := by
  ext u
  have pos : 0 < 2^(r-1) := by positivity
  rw [Lt_coeff, ite_eq_right (by omega), sub_zero, coeff_zero]
  refine sum_eq_zero fun F hF => ?_
  have := (mem_filter.mp hF).2
  have := domain_card_le hr F
  omega

/-- The entries of the refinement at the large indices. -/
theorem entries {K : ℕ} (hK : ∀ x, K ≤ x ↔ 15*2^(r-1) ≤ 32*x) (hr : 2 ≤ r) (ha : K ≤ a) (hu : u ≤ t) :
    (J (r-1) a (r+u) (r+t) : ℚ) / (r+u)! =
      a ! * ∑ x ∈ Ico K (2^(r-1)+1), (x.choose a : ℚ) * ((Lt r x t).coeff u / (2^(r-1) * r !)) := by
  have h := formula_by_size (t := t) hr ((hK a).mp ha) hu
  have e : (range (2^(r-1)+1)).filter (fun x => 15*2^(r-1) ≤ 32*x) = Ico K (2^(r-1)+1) := by
    ext x
    rw [mem_filter, mem_range, mem_Ico, ← hK]
    exact and_comm
  rw [e] at h
  have f1 : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have f2 : (a ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero
  have f3 : ((r+u)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have g : ∑ x ∈ Ico K (2^(r-1)+1), (x.choose a : ℚ) * ((Lt r x t).coeff u / (2^(r-1) * r !)) =
      (∑ x ∈ Ico K (2^(r-1)+1), (x.choose a : ℚ) * (Lt r x t).coeff u) * (2^(r-1) * r ! : ℚ)⁻¹ := by
    rw [sum_mul]
    exact sum_congr rfl fun x _ => by rw [div_eq_mul_inv]; ring
  rw [g, ← h]
  field_simp

theorem exists_start (r : ℕ) : ∃ K, ∀ x, K ≤ x ↔ 15*2^(r-1) ≤ 32*x :=
  ⟨(15*2^(r-1)+31)/32, fun x => by omega⟩

/-- Where the refinement can be positive. -/
theorem support {b q : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : J (r-1) a b q ≠ 0) :
    r ≤ b ∧ b ≤ q ∧ q ≤ 2^(a-1) := by
  have bounds := (refinement (r-1) (a-1) (b-1)).2 q (by rwa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb])
  obtain ⟨M, -, rk, -⟩ := Set.nonempty_of_ncard_ne_zero h
  have := M.rank_le_width
  omega

/-- A sum over the possible numbers of columns. -/
theorem collapse (hr : 1 ≤ r) {g : ℕ → ℚ} {M : ℕ} (h : ∀ b, 1 ≤ b → g b ≠ 0 → r ≤ b ∧ b ≤ r+t ∧ b ≤ M) :
    ∑ b ∈ Icc 1 M, g b = ∑ u ∈ range (t+1), g (r+u) := by
  rw [← sum_image (f := g) (g := fun u => r+u) fun x _ y _ e => Nat.add_left_cancel e]
  have im : (range (t+1)).image (fun u => r+u) = Icc r (r+t) := by
    ext b
    rw [mem_image, mem_Icc]
    constructor
    · rintro ⟨u, hu, rfl⟩; have := mem_range.mp hu; omega
    · rintro ⟨h1, h2⟩; exact ⟨b-r, mem_range.mpr (by omega), by omega⟩
  rw [im]
  have left : ∑ b ∈ Icc 1 M, g b = ∑ b ∈ Icc 1 M ∩ Icc r (r+t), g b := by
    symm
    refine sum_subset inter_subset_left fun b hb no => ?_
    by_contra nz
    obtain ⟨h1, h2, h3⟩ := h b (mem_Icc.mp hb).1 nz
    exact no (mem_inter.mpr ⟨hb, mem_Icc.mpr ⟨h1, h2⟩⟩)
  rw [left]
  refine sum_subset inter_subset_right fun b hb no => ?_
  by_contra nz
  have low := (mem_Icc.mp hb).1
  obtain ⟨h1, h2, h3⟩ := h b (by omega) nz
  exact no (mem_inter.mpr ⟨mem_Icc.mpr ⟨by omega, h3⟩, hb⟩)

end SignProjection.Spanning
