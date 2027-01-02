module

public import Review.DiagonalFormalProof.Tilt

@[expose] public section

/-! # The finite rule for R_j -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalFormal
open Finset MvPolynomial DiagonalExpansion
open scoped Nat Classical

variable {ι : Type*} [Fintype ι] {A : Type*} [CommRing A] [Algebra ℝ A] (b : ι → ι → A)

/-- The part of the rule with p paths and h cycles. -/
def part (p h : ℕ) : A := ((-1) ^ h / (2 * p)! : ℝ) •
  ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin (2 * p)) => π.partition.parts.card = h ∧ ∀ a ∈ π.partition.parts, 3 ≤ a),
    ∑ μ ∈ univ.filter (fun μ : Equiv.Perm (Fin (2 * p)) => ∀ u, μ u ≠ u ∧ μ (μ u) = u),
      ∑ i ∈ univ.filter (fun i : Fin (2 * p) → ι => ∀ u, i (π u) = i u), ∏ u ∈ univ.filter (fun u => u < μ u), b (i u) (i (μ u))

/-- R_j. -/
def Rj (j : ℕ) : A := if j = 0 then 1 else ∑ h ∈ Icc 1 (2 * j), part b (h + j) h

theorem PM_univ (p : ℕ) : (univ.filter (fun μ : Equiv.Perm (Fin (2 * p)) => ∀ u, μ u ≠ u ∧ μ (μ u) = u)) = PM univ := by
  ext μ
  simp only [PM, mem_filter, mem_univ, true_and, not_true, iff_false]
  exact ⟨fun h => ⟨fun u => (h u).2, fun u => (h u).1⟩, fun h u => ⟨h.2 u, h.1 u⟩⟩

theorem part_eq (p h : ℕ) : part b p h = ((-1) ^ h / (2 * p)! : ℝ) •
    ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin (2 * p)) => π.partition.parts.card = h ∧ ∀ a ∈ π.partition.parts, 3 ≤ a),
      ∑ i ∈ univ.filter (fun i : Fin (2 * p) → ι => ∀ u, i (π u) = i u), Hf (fun u v => b (i u) (i v)) univ := by
  rw [part]
  congr 1
  refine sum_congr rfl fun π _ => ?_
  rw [sum_comm, PM_univ]; rfl

theorem card_le {p h : ℕ} {π : Equiv.Perm (Fin (2 * p))} (h1 : π.partition.parts.card = h) (h2 : ∀ a ∈ π.partition.parts, 3 ≤ a) :
    3 * h ≤ 2 * p := by
  have h3 := Multiset.card_nsmul_le_sum h2
  rw [π.partition.parts_sum.trans (Fintype.card_fin _), h1, smul_eq_mul] at h3
  omega

theorem part_zero_of_lt {p h : ℕ} (hp : 2 * p < 3 * h) : part b p h = 0 := by
  rw [part_eq, sum_eq_zero, smul_zero]
  intro π hπ
  obtain ⟨h1, h2⟩ := (mem_filter.mp hπ).2
  have := card_le h1 h2; omega

theorem part_zero_cycles {p : ℕ} (hp : 1 ≤ p) : part b p 0 = 0 := by
  rw [part_eq, sum_eq_zero, smul_zero]
  intro π hπ
  obtain ⟨h1, h2⟩ := (mem_filter.mp hπ).2
  have h3 := π.partition.parts_sum
  rw [Multiset.card_eq_zero.mp h1, Fintype.card_fin] at h3
  simp at h3; omega

theorem part_zero_zero : part b 0 0 = 1 := by
  rw [part_eq]
  have h1 : (univ.filter (fun π : Equiv.Perm (Fin (2 * 0)) => π.partition.parts.card = 0 ∧ ∀ a ∈ π.partition.parts, 3 ≤ a)) = univ := by
    refine filter_true_of_mem fun π _ => ?_
    have h3 : π.partition.parts = 0 := by
      rw [Equiv.Perm.parts_partition, show π = 1 from Subsingleton.elim (α := Equiv.Perm (Fin 0)) _ _]; simp
    rw [h3]; simp
  have h2 : ∀ π : Equiv.Perm (Fin (2 * 0)), (univ.filter fun i : Fin (2 * 0) → ι => ∀ u, i (π u) = i u) = univ := fun π =>
    filter_true_of_mem fun i _ u => absurd u.2 (by simp)
  have h3 : (univ : Finset (Fin (2 * 0))) = ∅ := by ext u; exact absurd u.2 (by simp)
  rw [h1]
  simp only [h2, h3, Hf_empty, sum_const, card_univ]
  have e1 : Fintype.card (Equiv.Perm (Fin (2 * 0))) = 1 := by simp [Fintype.card_perm]
  have e2 : Fintype.card (Fin (2 * 0) → ι) = 1 := by simp
  rw [e1, e2]; simp

/-- The sum over the number of cycles. -/
theorem Sg_even (p k : ℕ) (hk : p ≤ k) : Sg b (2 * p) = ∑ h ∈ range (k + 1), part b p h := by
  rw [Sg]
  have hm : ∀ π ∈ univ.filter (fun π : Equiv.Perm (Fin (2 * p)) => ∀ a ∈ π.partition.parts, 3 ≤ a), π.partition.parts.card ∈ range (k + 1) := by
    intro π hπ
    have := card_le rfl (mem_filter.mp hπ).2
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hm, smul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [part_eq, div_eq_inv_mul, mul_smul]
  congr 1
  rw [smul_sum, filter_filter]
  refine sum_congr (by ext π; simp only [mem_filter, mem_univ, true_and]; exact and_comm) fun π hπ => ?_
  have h1 := (mem_filter.mp hπ).2
  have h2 := sign_parts (A := ℝ) π
  have h3 : (π.partition.parts.map fun r => -(-1 : ℝ) ^ r).prod = (-1) ^ (Multiset.card π.partition.parts) := by
    have : ∀ m : Multiset ℕ, (m.map fun r => -(-1 : ℝ) ^ r).prod = (-1) ^ (Multiset.card m) * (-1) ^ m.sum := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, Multiset.sum_cons, pow_succ, pow_add]; ring
    rw [this, π.partition.parts_sum.trans (Fintype.card_fin _)]; simp
  have h4 : Multiset.card π.partition.parts = h := by first | exact h1.1 | exact h1.2
  rw [h3, h4] at h2
  rw [h2, Algebra.smul_def, map_intCast]

theorem Sg_odd (hb : ∀ u v, b u v = b v u) (p : ℕ) : Sg b (2 * p + 1) = 0 := by
  rw [Sg, sum_eq_zero, smul_zero]
  intro π _
  rw [sum_eq_zero, mul_zero]
  intro i _
  exact Hf_odd _ (fun u v => hb _ _) p univ (by simp)

theorem map_part {A' : Type*} [CommRing A'] [Algebra ℝ A'] (φ : A →+* A') (hφ : ∀ (c : ℝ) a, φ (c • a) = c • φ a) (p h : ℕ) :
    φ (part b p h) = part (fun u v => φ (b u v)) p h := by
  simp only [part, hφ, map_sum, map_prod]

/-- With entries of positive order the part with p paths has order at least p. -/
theorem part_order {b : ι → ι → PowerSeries ℝ} (hb : ∀ u v, PowerSeries.coeff 0 (b u v) = 0) (p h i : ℕ) (hi : i < p) :
    PowerSeries.coeff i (part b p h) = 0 := by
  have key : ∀ μ : Equiv.Perm (Fin (2 * p)), (∀ u, μ u ≠ u ∧ μ (μ u) = u) → #(univ.filter fun u => u < μ u) = p := by
    intro μ hμ
    have h1 : #(univ.filter fun u => u < μ u) = #(univ.filter fun u => ¬ u < μ u) := by
      refine card_bij (fun u _ => μ u) ?_ (fun _ _ _ _ h => μ.injective h) ?_
      · intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        rw [(hμ u).2]; exact hu.not_gt
      · intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu
        exact ⟨μ u, by simp only [mem_filter, mem_univ, true_and]; rw [(hμ u).2]; exact lt_of_le_of_ne (not_lt.mp hu) (hμ u).1, (hμ u).2⟩
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * p)))) (fun u => u < μ u)
    rw [card_univ, Fintype.card_fin] at h2
    omega
  rw [part, map_smul, map_sum, sum_eq_zero, smul_zero]
  intro π _
  rw [map_sum, sum_eq_zero]
  intro μ hμ
  rw [map_sum, sum_eq_zero]
  intro j _
  have h1 : ∀ u v, ∃ c, b u v = PowerSeries.X * c := fun u v =>
    PowerSeries.X_dvd_iff.mpr (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hb u v)
  choose c hc using h1
  simp only [hc]
  rw [prod_mul_distrib, prod_const, key μ (mem_filter.mp hμ).2, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

theorem sum_common {κ M : Type*} [AddCommMonoid M] {s t : Finset κ} {f : κ → M} (h1 : ∀ a ∈ s, a ∉ t → f a = 0) (h2 : ∀ a ∈ t, a ∉ s → f a = 0) :
    ∑ a ∈ s, f a = ∑ a ∈ t, f a := by
  rw [← sum_subset (inter_subset_left (s₁ := s) (s₂ := t)) (fun a ha hb => h1 a ha (fun h => hb (mem_inter.mpr ⟨ha, h⟩))),
    sum_subset (inter_subset_right (s₁ := s) (s₂ := t)) (fun a ha hb => h2 a ha (fun h => hb (mem_inter.mpr ⟨h, ha⟩)))]

/-- Sorting by p or by j is the same at degrees at most k. -/
theorem sort_eq {b : ι → ι → PowerSeries ℝ} (hb : ∀ u v, PowerSeries.coeff 0 (b u v) = 0) (k i : ℕ) (hi : i ≤ k) :
    PowerSeries.coeff i (∑ p ∈ range (k + 1), ∑ h ∈ range (k + 1), part b p h) = PowerSeries.coeff i (∑ j ∈ range (k + 1), Rj b j) := by
  have e1 : ∀ j ∈ range (k + 1), PowerSeries.coeff i (Rj b j) = ∑ h ∈ range (k + 1), PowerSeries.coeff i (part b (h + j) h) := by
    intro j hj
    have hz : ∀ h, (h = 0 ∧ 1 ≤ j) ∨ 2 * j < h ∨ k < h + j → PowerSeries.coeff i (part b (h + j) h) = 0 := by
      rintro h (⟨rfl, h1⟩ | h1 | h1)
      · rw [part_zero_cycles b (by omega), map_zero]
      · rw [part_zero_of_lt b (by omega), map_zero]
      · exact part_order hb _ _ _ (by omega)
    rw [Rj]
    split_ifs with h0
    · subst h0
      rw [sum_eq_single 0 (fun h _ hh => hz h (Or.inr (Or.inl (by omega)))) (by simp)]
      rw [add_zero, part_zero_zero]
    · rw [map_sum]
      refine sum_common ?_ ?_
      · intro h h1 h2
        refine hz h ?_
        simp only [mem_Icc, mem_range] at h1 h2; omega
      · intro h h1 h2
        refine hz h ?_
        simp only [mem_Icc, mem_range] at h1 h2; omega
  rw [map_sum, map_sum, sum_congr rfl e1, sum_comm (s := range (k + 1)) (t := range (k + 1))]
  simp only [map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  have hh' := mem_range.mp hh
  have e2 : ∑ p ∈ range (k + 1), PowerSeries.coeff i (part b p h) = ∑ p ∈ Ico h (h + (k + 1)), PowerSeries.coeff i (part b p h) := by
    refine sum_common ?_ ?_
    · intro p h1 h2
      simp only [mem_Ico, mem_range] at h1 h2
      rw [part_zero_of_lt b (by omega), map_zero]
    · intro p h1 h2
      simp only [mem_Ico, mem_range] at h1 h2
      exact part_order hb _ _ _ (by omega)
  rw [e2, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

/-- Display (formal) for the coefficients of L. -/
theorem formal {V : Type*} [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ) (hQ : ∀ i j, Q i j = Q j i) (h0 : ∀ i, ∑ j, Q i j = 0)
    {G : PowerSeries ℝ} (G0 : PowerSeries.coeff 0 G = 1) (hG : D G = ((-(1 / 2) : ℝ) • ∑ i, B Q i i) * G) (k : ℕ) :
    PowerSeries.coeff k (L Q P1) = PowerSeries.coeff k (G * ∑ j ∈ range (k + 1), Rj (B Q) j) := by
  have hB : ∀ u v, PowerSeries.coeff 0 (B Q u v) = 0 := fun u v => by simp [B]
  have h1 : ∑ N ∈ range (2 * k + 1), Sg (Bh Q) N = sq (∑ p ∈ range (k + 1), ∑ h ∈ range (k + 1), part (B Q) p h) := by
    have h2 : ∀ m, ∑ N ∈ range (2 * m + 1), Sg (Bh Q) N = ∑ p ∈ range (m + 1), Sg (Bh Q) (2 * p) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ _ (m + 1),
          Sg_odd _ (Bh_symm Q hQ), add_zero]; rfl
    rw [h2, map_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [Sg_even _ p k (by have := mem_range.mp hp; omega), map_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [map_part (B Q) sq (fun c a => by rw [PowerSeries.smul_eq_C_mul, map_mul, sq_C, PowerSeries.smul_eq_C_mul])]; rfl
  rw [main_coeff Q hQ h0 G0 hG, h1, ← map_mul, coeff_sq2, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun q hq => ?_
  rw [sort_eq hB k q.2 (by have := mem_antidiagonal.mp hq; omega)]

end DiagonalFormal
