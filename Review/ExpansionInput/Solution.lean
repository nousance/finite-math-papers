module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

public import Review.RareZero.Kernel
public import Review.Tikhomirov.TheoremA.Params

@[expose] public section

/-!
# Uniform small atoms for fresh rows under a ternary law with sign bias

A sample has values −1, 0 and 1. The parameter δ is the change in the
conditional probability of a positive sign given a nonzero entry. The
density window is chosen before the fixed row deficit and exception base.
-/

noncomputable section
namespace FiniteMath.Review.ExpansionInput

open Finset
open scoped Classical

def value : Option Bool → ℝ
  | none => 0
  | some true => 1
  | some false => -1

def entry (ρ δ : ℝ) : Option Bool → ℝ
  | none => ρ
  | some true => (1 - ρ) * (1 / 2 + δ)
  | some false => (1 - ρ) * (1 / 2 - δ)

def linear {n : ℕ} (x : Fin n → ℝ) (v : Fin n → Option Bool) : ℝ :=
  ∑ i, value (v i) * x i

def freshAtom {n : ℕ} (ρ δ : ℝ) (x : Fin n → ℝ) (z : ℝ) : ℝ :=
  ∑ v : Fin n → Option Bool, (∏ i, entry ρ δ (v i)) * if linear x v = z then 1 else 0

def incompressible {n : ℕ} (α ν : ℝ) (x : Fin n → ℝ) : Prop :=
  (∑ i, x i ^ 2) = 1 ∧
  ∀ y : Fin n → ℝ, ((univ.filter (fun i => y i ≠ 0)).card : ℝ) ≤ α * n →
    ν < Real.sqrt (∑ i, (x i - y i) ^ 2)

def exceptional {m n : ℕ} (ρ δ α ν η : ℝ)
    (M : Fin m → Fin n → Option Bool) : Prop :=
  ∃ x : Fin n → ℝ, incompressible α ν x ∧ (∀ i, linear x (M i) = 0) ∧
    ∃ z : ℝ, (1 / 2 + η) ^ n < freshAtom ρ δ x z

def exceptionProbability (ρ δ α ν η : ℝ) (m n : ℕ) : ℝ :=
  ∑ M : Fin m → Fin n → Option Bool, (∏ i, ∏ j, entry ρ δ (M i j)) *
    if exceptional ρ δ α ν η M then 1 else 0

open Tikhomirov _root_.RareZero

theorem value_eq (z : Option Bool) : value z = ternaryValue z := by
  cases z with
  | none => rfl
  | some b => cases b <;> norm_num [ternaryValue, value, Tikhomirov.bit]

def factor (δ : ℝ) (z : Option Bool) : ℝ := 1 + 2 * δ * value z

theorem entry_eq (ρ δ : ℝ) (z : Option Bool) :
    entry ρ δ z = ternary ρ z * factor δ z := by
  cases z with
  | none => simp [entry, ternary, factor, value]
  | some b => cases b <;> simp [entry, ternary, factor, value] <;> ring

theorem entry_nonneg {ρ δ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hδ : |δ| ≤ 1 / 2)
    (z : Option Bool) : 0 ≤ entry ρ δ z := by
  have h := abs_le.mp hδ
  cases z with
  | none => exact h₀
  | some b => cases b <;> simp only [entry] <;> exact mul_nonneg (by linarith) (by linarith)

theorem row_bound {n : ℕ} {ρ δ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hδ : |δ| ≤ 1 / 2)
    (x : Fin n → ℝ) (z : ℝ) :
    freshAtom ρ δ x z ≤ (1 + 2 * |δ|) ^ n *
      prob (ternaryVec ρ (Fin n)) (fun v => ternarySum x v = z) := by
  unfold freshAtom prob
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  have hw : (∏ i, entry ρ δ (v i)) ≤ (1 + 2 * |δ|) ^ n * ternaryVec ρ (Fin n) v := by
    calc
      _ ≤ ∏ i : Fin n, (1 + 2 * |δ|) * ternary ρ (v i) := by
        apply prod_le_prod₀ (fun i _ => entry_nonneg h₀ h₁ hδ (v i))
        intro i _
        rw [entry_eq, mul_comm]
        apply mul_le_mul_of_nonneg_right _ (ternary_nonneg h₀ h₁ _)
        have ha : -|δ| ≤ δ := neg_abs_le _
        have hb : δ ≤ |δ| := le_abs_self _
        unfold factor
        cases v i with
        | none => simp [value]
        | some b => cases b <;> simp only [value] <;> linarith
      _ = _ := by simp [prod_mul_distrib, ternaryVec, piW]
  have he : linear x v = ternarySum x v := by simp only [linear, value_eq, ternarySum]
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (ind_nonneg _)

def likelihood {m n : ℕ} (δ : ℝ) (M : Fin m → Fin n → Option Bool) : ℝ :=
  ∏ i, ∏ j, factor δ (M i j)

theorem second_moment (ρ δ : ℝ) (m n : ℕ) :
    (∑ M, ternaryMat ρ m n M * likelihood δ M ^ 2) =
      ((1 + 4 * (1 - ρ) * δ ^ 2) ^ n) ^ m := by
  have h : ∑ z, ternary ρ z * factor δ z ^ 2 = 1 + 4 * (1 - ρ) * δ ^ 2 := by
    simp [Fintype.sum_option, ternary, factor, value]
    ring
  have hrow : (∑ v, ternaryVec ρ (Fin n) v * ∏ j, factor δ (v j) ^ 2) =
      (1 + 4 * (1 - ρ) * δ ^ 2) ^ n := by
    unfold ternaryVec
    rw [sum_piW_mul_prod (fun _ : Fin n => ternary ρ) (fun _ z => factor δ z ^ 2)]
    simp [h]
  change (∑ M, piW (fun _ : Fin m => ternaryVec ρ (Fin n)) M * (∏ i, ∏ j,
    factor δ (M i j)) ^ 2) = _
  simp only [← prod_pow]
  rw [sum_piW_mul_prod (fun _ : Fin m => ternaryVec ρ (Fin n))
    (fun _ v => ∏ j, factor δ (v j) ^ 2)]
  simp [hrow]

theorem square_comparison {ρ δ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    {m n : ℕ} (E : (Fin m → Fin n → Option Bool) → Prop) :
    (∑ M, (∏ i, ∏ j, entry ρ δ (M i j)) * if E M then (1 : ℝ) else 0) ^ 2 ≤
      prob (ternaryMat ρ m n) E * ((1 + 4 * (1 - ρ) * δ ^ 2) ^ n) ^ m := by
  have hμ := isLaw_ternaryMat h₀ h₁ m n
  rw [← second_moment]
  unfold prob
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun M _ => mul_nonneg (hμ.nonneg _) (ind_nonneg _))
    (fun M _ => mul_nonneg (hμ.nonneg _) (sq_nonneg _)) ?_
  intro M _
  have hp : (∏ i, ∏ j, entry ρ δ (M i j)) = ternaryMat ρ m n M * likelihood δ M := by
    simp only [entry_eq, prod_mul_distrib]
    rfl
  by_cases he : E M
  · rw [hp, ite_eq_left he, ind_of he]
    exact le_of_eq (by ring)
  · simp [he, ind_of_not]

theorem second_bound {n m : ℕ} {ρ δ T : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (hm : m ≤ n) (hT : (n : ℝ) * δ ^ 2 ≤ T) :
    ((1 + 4 * (1 - ρ) * δ ^ 2) ^ n) ^ m ≤ (Real.exp (4 * T)) ^ n := by
  have h₂ : 0 ≤ 1 + 4 * (1 - ρ) * δ ^ 2 :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _))
  have h₃ : 1 + 4 * (1 - ρ) * δ ^ 2 ≤ Real.exp (4 * δ ^ 2) := by
    have h := Real.add_one_le_exp (4 * δ ^ 2)
    nlinarith [mul_nonneg h₀ (sq_nonneg δ)]
  have h₄ : 0 ≤ T := le_trans (by positivity) hT
  calc
    _ ≤ ((Real.exp (4 * δ ^ 2)) ^ n) ^ m :=
      pow_le_pow_left₀ (pow_nonneg h₂ n) (pow_le_pow_left₀ h₂ h₃ n) m
    _ ≤ Real.exp (4 * T) ^ m := by
      refine pow_le_pow_left₀ (by positivity) ?_ m
      rw [← Real.exp_natCast_mul, Real.exp_le_exp]
      linarith
    _ ≤ _ := pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (by positivity)) hm

theorem bias_small (T u : ℝ) (hu : 0 < u) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ δ : ℝ, (n : ℝ) * δ ^ 2 ≤ T → |δ| ≤ u := by
  obtain ⟨N, hN⟩ := exists_nat_gt (T / u ^ 2)
  refine ⟨N, fun n hn δ hδ => ?_⟩
  have h : T < (n : ℝ) * u ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos hu)).mp (lt_of_lt_of_le hN (by exact_mod_cast hn))
  by_contra! h'
  have hc := mul_le_mul_of_nonneg_left
    (show u ^ 2 ≤ δ ^ 2 by rw [← sq_abs δ]; exact pow_le_pow_left₀ hu.le h'.le _) (Nat.cast_nonneg (α := ℝ) n)
  linarith

theorem row_absorb {L η T : ℝ} (hL : 1 ≤ L) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ δ : ℝ, (n : ℝ) * δ ^ 2 ≤ T →
      (1 + 2 * |δ|) ^ n * (L * (1 / 2 + η / 2) ^ n) ≤ (1 / 2 + η) ^ n := by
  let a : ℝ := 1 / 2 + η / 2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨N, hN⟩ := bias_small T (η / (8 * a)) (by positivity)
  obtain ⟨K, hK⟩ := TheoremA.exists_poly_mul_pow_le
    (by positivity : (0 : ℝ) < 1 / 2 + 3 * η / 4)
    (show (1 / 2 : ℝ) + 3 * η / 4 < 1 / 2 + η by linarith) L
  refine ⟨max N K, fun n hn δ hδ => ?_⟩
  obtain ⟨hn₁, hn₂⟩ := max_le_iff.mp hn
  have h' := (le_div_iff₀ (show 0 < 8 * a by positivity)).mp (hN n hn₁ δ hδ)
  have hab : (1 + 2 * |δ|) * a ≤ 1 / 2 + 3 * η / 4 := by
    unfold a at *
    linarith
  calc
    _ = L * ((1 + 2 * |δ|) * a) ^ n := by rw [mul_pow]; unfold a; ring
    _ ≤ L * ((n : ℝ) + 1) ^ 2 * (1 / 2 + 3 * η / 4) ^ n := by
      have hL₀ : 0 ≤ L := by linarith
      exact mul_le_mul (le_mul_of_one_le_right hL₀
        (one_le_pow₀ (by simp : (1 : ℝ) ≤ n + 1)))
        (pow_le_pow_left₀ (by positivity) hab n) (by positivity) (by positivity)
    _ ≤ _ := hK n hn₂

theorem bad_subset {ρ δ α ν η L : ℝ} {m n : ℕ}
    (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hδ : |δ| ≤ 1 / 2) (hL : 1 ≤ L)
    (habs : (1 + 2 * |δ|) ^ n * (L * (1 / 2 + η / 2) ^ n) ≤ (1 / 2 + η) ^ n)
    (M : Fin m → Fin n → Option Bool) (he : exceptional ρ δ α ν η M) :
    BadThreshold ρ L α ν (1 / 2 + η / 2) M := by
  obtain ⟨x, ⟨hx, htail⟩, hM, z, hz⟩ := he
  have hi : x ∈ Incomp n α ν := by
    refine ⟨hx, ?_⟩
    rintro ⟨_, y, hy, hxy⟩
    exact (not_lt_of_ge hxy) (htail y hy)
  have hK : (ternaryRealMat M).mulVec x = 0 := by
    funext i
    rw [ternaryRealMat_mulVec, Pi.zero_apply]
    simpa only [linear, value_eq, ternarySum] using hM i
  refine ⟨x, hi, hK, ?_⟩
  by_contra! h
  have hξ := ternary_atom_le_of_threshold_le h₀ h₁ hL x h z
  exact hz.not_ge ((row_bound h₀ h₁ hδ x z).trans
    ((mul_le_mul_of_nonneg_left hξ (by positivity)).trans habs))

/-- Except on a set of arbitrarily small exponential base, every incompressible
unit normal to the random rows has small fresh-row atoms at every center.
All estimates are uniform under the bound n δ² ≤ T. -/
theorem kernel_atoms {α ν η : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2)
    (hν : 0 < ν) (hν' : ν ≤ 1) (hη : 0 < η) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧
      ∀ T : ℝ, 0 ≤ T → ∀ j : ℕ, ∀ ξ : ℝ, 0 < ξ →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n m : ℕ, N ≤ n → m ≤ n → n - m ≤ j →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ 1 / 2 → n * δ ^ 2 ≤ T →
        exceptionProbability ρ δ α ν η m n ≤ ξ ^ n := by
  obtain ⟨w, L, hw, hw', hL, h⟩ :=
    kernel_threshold hα hα' hν hν' (show 0 < η / 2 by positivity)
  refine ⟨w, hw, hw', ?_⟩
  intro T _ j ξ hξ
  let r := ξ ^ 2 / Real.exp (4 * T)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨N, hN, H⟩ := h j r hr
  obtain ⟨K, hK⟩ := row_absorb (T := T) hL hη
  refine ⟨max N K, hN.trans (le_max_left _ _), ?_⟩
  intro n m hn hm hj ρ δ h₀ hρ hδ hT
  have h₁ : ρ ≤ 1 := by linarith
  obtain ⟨hn₁, hn₂⟩ := max_le_iff.mp hn
  have hμ := isLaw_ternaryMat h₀ h₁ m n
  have he : prob (ternaryMat ρ m n) (exceptional ρ δ α ν η) ≤ r ^ n :=
    (prob_mono hμ.nonneg (bad_subset h₀ h₁ hδ hL (hK n hn₂ δ hT))).trans
      (H n m hn₁ hm hj ρ h₀ hρ)
  have hs : exceptionProbability ρ δ α ν η m n ^ 2 ≤ (ξ ^ n) ^ 2 := by
    calc
      _ ≤ prob (ternaryMat ρ m n) (exceptional ρ δ α ν η) *
          ((1 + 4 * (1 - ρ) * δ ^ 2) ^ n) ^ m :=
        square_comparison h₀ h₁ (exceptional ρ δ α ν η)
      _ ≤ r ^ n * Real.exp (4 * T) ^ n :=
        mul_le_mul he (second_bound h₀ h₁ hm hT)
          (pow_nonneg (pow_nonneg (add_nonneg zero_le_one
            (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _))) _) _)
          (by positivity)
      _ = _ := by
        rw [← mul_pow, show r * Real.exp (4 * T) = ξ ^ 2 from
          div_mul_cancel₀ _ (Real.exp_pos _).ne', ← pow_mul, ← pow_mul, Nat.mul_comm]
  exact le_of_sq_le_sq hs (by positivity)

#print axioms kernel_atoms

end FiniteMath.Review.ExpansionInput
end
