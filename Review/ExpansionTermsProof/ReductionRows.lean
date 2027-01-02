module

public import Review.ExpansionTermsProof.ReductionWords
public import Review.ExpansionTermsProof.Forms
public import Review.ExpansionProof.Coarse

@[expose] public section

/-! # Prescribed rows, and one signed sum -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsReduction

open Finset Filter Module Topology FiniteMath.Boundary
open scoped Classical Matrix

variable {m n i l : ℕ} {ρ δ : ℝ}

/-- A linear dependence among the random rows and the prescribed rows is a relation in the sense of
the library. -/
theorem relation_of_dependent (x : Draw m n) (g : Fin i → Fin n → ℝ)
    (h : ¬ LinearIndependent ℝ (Sum.elim (real x).row g)) :
    _root_.NearFair.AugmentedRelation ((mat (flipEquiv m n x)).map (Int.castRingHom ℝ)) g := by
  have hx : (mat (flipEquiv m n x)).map (Int.castRingHom ℝ) = real x := real_flip x
  rw [hx]
  rw [Fintype.not_linearIndependent_iff] at h
  obtain ⟨c, hc, hne⟩ := h
  refine ⟨fun k => c (.inl k), fun k => -c (.inr k), ?_, ?_⟩
  · rw [Fintype.sum_sum_type] at hc
    simp only [Sum.elim_inl, Sum.elim_inr] at hc
    simp only [neg_smul, sum_neg_distrib]
    rw [← eq_neg_of_add_eq_zero_left hc]
    funext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  · obtain ⟨k | k, hk⟩ := hne
    · exact Or.inl fun h => hk (congrFun h k)
    · exact Or.inr fun h => hk (neg_eq_zero.mp (congrFun h k))

theorem prescribed (T : ℝ) {c : ℝ} (hc : 1/2 < c) :
    ∃ w : ℝ, 0 < w ∧ ∀ J : ℕ, ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w →
      (n : ℝ) * δ ^ 2 ≤ T → ∀ m i : ℕ, n ≤ m + J → m + i ≤ n →
      ∀ g : Fin i → Fin n → ℝ, LinearIndependent ℝ g →
        pr ρ δ {x : Draw m n | ¬ LinearIndependent ℝ (Sum.elim (real x).row g)} ≤ c ^ n := by
  obtain ⟨w, hw, hw', h⟩ := rectangular_dependence (max T 0) c (le_max_right _ _) hc
  refine ⟨w, hw, fun J => ?_⟩
  obtain ⟨N, hN⟩ := Square.eventually_bias_small (max T 0) |>.exists_forall_of_atTop
  filter_upwards [h (J + 1), eventually_ge_atTop (N + J + 1)] with n hn hnJ ρ δ hρ hρw hδ m i hJ hmi g hg
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hδ' := hδ.trans (le_max_left T 0)
  have hb := hN n (by omega) δ hδ'
  rw [pr_eq ρ δ _ (fun y : Sample (m + 1) n => ∃ x, y = flipEquiv _ _ x ∧
    ¬ LinearIndependent ℝ (Sum.elim (real x).row g))]
  · refine le_trans ?_ (hn m i (by omega) (by omega) ρ δ hρ hρw hδ' g hg)
    refine prob_mono hρ (pos_nonneg (by linarith) hb) (neg_nonneg (by linarith) hb) ?_
    rintro _ ⟨x, rfl, hx⟩
    exact relation_of_dependent x g hx
  · intro x
    constructor
    · exact fun hx => ⟨x, rfl, hx⟩
    · rintro ⟨y, hy, hx⟩
      rwa [(flipEquiv _ _).injective hy]

open ExpansionTermsCounts in
theorem single_eq (hl : Odd l) (c : Fin l → ℝ) (hc : ∀ i, c i = 1 ∨ c i = -1) :
    ((univ.filter fun x : Fin l → Bool => (∑ i, c i * if x i then 1 else -1) = 1 ∨
      (∑ i, c i * if x i then 1 else -1) = -1).card : ℝ) / 2 ^ l = single l := by
  obtain ⟨t, rfl⟩ := hl
  let f : (Fin (2 * t + 1) → Bool) → Fin (2 * t + 1) → Bool := fun x i => x i == decide (c i = 1)
  have hf (x : Fin (2 * t + 1) → Bool) :
      (∑ i, c i * if x i then (1 : ℝ) else -1) = (count univ (f x) : ℤ) := by
    rw [count, Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rcases hc i with h | h <;> cases hx : x i <;>
      simp [f, h, hx, show ¬ (-1 : ℝ) = 1 by norm_num]
  have h1 := pr_sign (univ : Finset (Fin (2 * t + 1))) 0
  have h2 : (univ.filter fun x : Fin (2 * t + 1) → Bool => (∑ i, c i * if x i then 1 else -1) = 1 ∨
      (∑ i, c i * if x i then 1 else -1) = -1).card =
      (univ.filter fun x : Fin (2 * t + 1) → Bool => count univ x = 1 - 0 ∨
        count univ x = -1 - 0).card := by
    have hinv (x) : f (f x) = x := by
      funext i
      simp only [f]
      cases x i <;> cases decide (c i = 1) <;> rfl
    refine card_nbij' f f ?_ ?_ (fun x _ => hinv x) (fun x _ => hinv x)
    · intro x hx
      have hx' := (mem_filter.mp hx).2
      rw [hf] at hx'
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      norm_cast at hx'
    · intro x hx
      have hx' := (mem_filter.mp hx).2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [hf, hinv]
      norm_cast
  rw [h2]
  have h3 : ((univ.filter fun x : Fin (2 * t + 1) → Bool => count univ x = 1 - 0 ∨
      count univ x = -1 - 0).card : ℝ) / 2 ^ (2 * t + 1) =
      ExpansionTermsCounts.pr fun x : Fin (2 * t + 1) → Bool =>
        count univ x = 1 - 0 ∨ count univ x = -1 - 0 := (ExpansionTermsCounts.pr_eq _).symm
  rw [h3, h1, ExpansionTermsCounts.T, card_univ, Fintype.card_fin]
  have h4 : ExpansionTermsCounts.D (2 * t + 1) (1 - 0) = ((2 * t + 1).choose (t + 1) : ℝ) / 2 ^ (2 * t + 1) := by
    rw [ExpansionTermsCounts.D, ite_eq_left ⟨⟨t + 1, by push_cast; ring⟩, by push_cast; omega⟩]
    congr 3
    push_cast
    omega
  have h5 : ExpansionTermsCounts.D (2 * t + 1) (-1 - 0) = ((2 * t + 1).choose t : ℝ) / 2 ^ (2 * t + 1) := by
    rw [ExpansionTermsCounts.D, ite_eq_left ⟨⟨t, by push_cast; ring⟩, by push_cast; omega⟩]
    congr 3
    push_cast
    omega
  rw [h4, h5, Nat.choose_symm_half, single, show (2 * t + 1 - 1) / 2 = t by omega,
    show 2 * t + 1 - 1 = 2 * t by omega, pow_succ]
  field_simp
  ring

/-- It decreases along the odd numbers. -/
theorem single_lt (hl : Odd l) : single (l + 2) < single l := by
  obtain ⟨t, rfl⟩ := hl
  rw [single, single, show (2 * t + 1 + 2 - 1) / 2 = t + 1 by omega,
    show (2 * t + 1 - 1) / 2 = t by omega, show 2 * t + 1 + 2 - 1 = 2 * t + 2 by omega,
    show 2 * t + 1 - 1 = 2 * t by omega, pow_add, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : (t + 2) * (2 * t + 1 + 2).choose (t + 1) = 2 * (2 * t + 3) * (2 * t + 1).choose t := by
    have a1 := Nat.add_one_mul_choose_eq (2 * t + 2) t
    have a3 : (2 * t + 2).choose t * (t + 2) = (2 * t + 2) * (2 * t + 1).choose t := by
      have := Nat.choose_mul_succ_eq (2 * t + 1) t
      rw [show 2 * t + 1 + 1 - t = t + 2 by omega] at this
      rw [← this]
      ring
    have a4 : (2 * t + 1 + 2).choose (t + 1) * (t + 1) = (2 * t + 3) * (2 * t + 2).choose t := by
      rw [← a1]
    nlinarith
  have h2 : (0 : ℝ) < (2 * t + 1).choose t := by exact_mod_cast Nat.choose_pos (by omega)
  have h3 : ((t : ℝ) + 2) * (2 * t + 1 + 2).choose (t + 1) = 2 * (2 * t + 3) * (2 * t + 1).choose t := by
    exact_mod_cast h1
  have h4 : ((2 * t + 1 + 2).choose (t + 1) : ℝ) < 4 * (2 * t + 1).choose t := by
    have h5 : (0 : ℝ) < t + 2 := by positivity
    refine lt_of_mul_lt_mul_left ?_ h5.le
    rw [h3]
    nlinarith
  calc ((2 * t + 1 + 2).choose (t + 1) : ℝ) * 2 ^ (2 * t) <
      4 * (2 * t + 1).choose t * 2 ^ (2 * t) := mul_lt_mul_of_pos_right h4 (by positivity)
    _ = _ := by ring

theorem single_nine : single 9 = 63 / 128 := by
  rw [single, show Nat.choose 9 ((9 - 1) / 2) = 126 by decide]
  norm_num

end FiniteMath.Verification.ExpansionTermsReduction
end
