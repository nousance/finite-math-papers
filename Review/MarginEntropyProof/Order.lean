module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # A good order of the lines

Paper 8, Section 11.3, "Ordering the lines": sampling without replacement. -/

noncomputable section
namespace MarginEntropy
open Finset Equiv
open scoped Classical

variable {M : Type*} [Fintype M]

lemma cross_nonpos {f : M → ℝ} (hf : ∑ i, f i = 0) {i k : M} (hik : i ≠ k) :
    ∑ σ : Perm M, f (σ i) * f (σ k) ≤ 0 := by
  have same : ∀ k' ∈ univ.erase i, ∑ σ : Perm M, f (σ i) * f (σ k') = ∑ σ : Perm M, f (σ i) * f (σ k) := by
    intro k' hk'
    rw [← Equiv.sum_comp (Equiv.mulRight (swap k k'))]
    refine sum_congr rfl fun σ _ => ?_
    have h1 : swap k k' i = i := swap_apply_of_ne_of_ne hik (ne_of_mem_erase hk').symm
    simp [h1]
  have tot : ∑ k', ∑ σ : Perm M, f (σ i) * f (σ k') = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun σ _ => ?_
    rw [← mul_sum, Equiv.sum_comp σ f, hf, mul_zero]
  rw [← add_sum_erase _ _ (mem_univ i), sum_congr rfl same, sum_const, nsmul_eq_mul] at tot
  have c1 : (1 : ℝ) ≤ #(univ.erase i) := by
    exact_mod_cast card_pos.2 ⟨k, mem_erase.2 ⟨hik.symm, mem_univ _⟩⟩
  have v0 : 0 ≤ ∑ σ : Perm M, f (σ i) * f (σ i) := sum_nonneg fun σ _ => mul_self_nonneg _
  by_contra! h
  nlinarith

lemma perm_second {f : M → ℝ} (hf : ∑ i, f i = 0) (h1 : ∀ i, |f i| ≤ 1) (G : Finset M) :
    ∑ σ : Perm M, (∑ i ∈ G, f (σ i)) ^ 2 ≤ #G * Fintype.card (Perm M) := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun i hi => ?_
  rw [sum_comm, ← add_sum_erase _ _ hi]
  have a : ∑ σ : Perm M, f (σ i) * f (σ i) ≤ Fintype.card (Perm M) := by
    calc _ ≤ ∑ _ : Perm M, (1 : ℝ) := by
          refine sum_le_sum fun σ _ => ?_
          rw [← abs_mul_abs_self]
          nlinarith [h1 (σ i), abs_nonneg (f (σ i))]
      _ = _ := by simp
  have b : ∑ k ∈ G.erase i, ∑ σ : Perm M, f (σ i) * f (σ k) ≤ 0 :=
    sum_nonpos fun k hk => cross_nonpos hf (ne_of_mem_erase hk).symm
  linarith

lemma perm_abs {f : M → ℝ} (hf : ∑ i, f i = 0) (h1 : ∀ i, |f i| ≤ 1) (G : Finset M) :
    ∑ σ : Perm M, |∑ i ∈ G, f (σ i)| ≤ Fintype.card (Perm M) * √(#G : ℝ) := by
  have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Perm M))) (f := fun σ => |∑ i ∈ G, f (σ i)|)
  simp only [sq_abs, card_univ] at cs
  have s := perm_second hf h1 G
  have c0 : (0 : ℝ) ≤ Fintype.card (Perm M) := Nat.cast_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc _ ≤ _ := cs
    _ ≤ Fintype.card (Perm M) * (#G * Fintype.card (Perm M)) := by gcongr
    _ = _ := by ring

variable {ι : Type*} [Fintype ι]

/-- The expected total deviation of a sample. -/
lemma sample {A : M → ι → Bool} {p D : ℝ} (m0 : 0 < Fintype.card M) (hD : ∑ j, |(#{i | A i j = true} : ℝ) - p * Fintype.card M| ≤ D)
    (G : Finset M) :
    ∑ σ : Perm M, ∑ j, |(#{i ∈ G | A (σ i) j = true} : ℝ) - p * #G| ≤
      Fintype.card (Perm M) * (Fintype.card ι * √(#G : ℝ) + #G * D / Fintype.card M) := by
  have mr : (0 : ℝ) < Fintype.card M := by exact_mod_cast m0
  set m : ℝ := (Fintype.card M : ℝ) with hm
  set P : ℝ := (Fintype.card (Perm M) : ℝ) with hP
  have P0 : 0 ≤ P := Nat.cast_nonneg _
  rw [sum_comm]
  have each : ∀ j, ∑ σ : Perm M, |(#{i ∈ G | A (σ i) j = true} : ℝ) - p * #G| ≤
      P * √(#G : ℝ) + P * (#G / m) * |(#{i | A i j = true} : ℝ) - p * m| := by
    intro j
    set h : M → ℝ := fun i => if A i j = true then 1 else 0 with hh
    have e0 : ∑ i, h i = #{i | A i j = true} := by rw [hh, sum_boole]
    set μ : ℝ := (#{i | A i j = true} : ℝ) / m with hμ
    have cle : (#{i | A i j = true} : ℝ) ≤ m := by rw [hm]; exact_mod_cast card_le_univ _
    have μ0 : 0 ≤ μ := by positivity
    have μ1 : μ ≤ 1 := by rw [hμ, div_le_one mr]; exact cle
    have f0 : ∑ i, (h i - μ) = 0 := by
      rw [sum_sub_distrib, e0, sum_const, card_univ, nsmul_eq_mul, ← hm, hμ, mul_div_cancel₀ _ mr.ne', sub_self]
    have f1 : ∀ i, |h i - μ| ≤ 1 := by
      intro i; rw [hh]; dsimp only; rw [abs_le]; split <;> constructor <;> linarith
    have pa := perm_abs f0 f1 G
    have pt : ∀ σ : Perm M, |(#{i ∈ G | A (σ i) j = true} : ℝ) - p * #G| ≤
        |∑ i ∈ G, (h (σ i) - μ)| + #G / m * |(#{i | A i j = true} : ℝ) - p * m| := by
      intro σ
      have e1 : (#{i ∈ G | A (σ i) j = true} : ℝ) = ∑ i ∈ G, h (σ i) := by rw [hh, sum_boole]
      have e2 : (#{i ∈ G | A (σ i) j = true} : ℝ) - p * #G =
          ∑ i ∈ G, (h (σ i) - μ) + #G / m * ((#{i | A i j = true} : ℝ) - p * m) := by
        rw [e1, sum_sub_distrib, sum_const, nsmul_eq_mul, hμ]; field_simp; ring
      rw [e2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (#G : ℝ) / m by positivity)]
    refine (sum_le_sum fun σ _ => pt σ).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hP]
    linarith
  refine (sum_le_sum fun j _ => each j).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  have := mul_le_mul_of_nonneg_left hD (show 0 ≤ P * (#G / m) by positivity)
  have e : P * (Fintype.card ι * √(#G : ℝ) + #G * D / m) = Fintype.card ι * (P * √(#G : ℝ)) + P * (#G / m) * D := by ring
  linarith

/-- One order is good for two families of samples. -/
theorem good_order {A : M → ι → Bool} {p D : ℝ} (m0 : 0 < Fintype.card M) (hD : ∑ j, |(#{i | A i j = true} : ℝ) - p * Fintype.card M| ≤ D)
    {κ₁ κ₂ : Type*} (s₁ : Finset κ₁) (s₂ : Finset κ₂) (G₁ : κ₁ → Finset M) (G₂ : κ₂ → Finset M) {B₁ B₂ : ℝ}
    (b₁ : 0 < B₁) (b₂ : 0 < B₂)
    (h₁ : ∑ a ∈ s₁, (Fintype.card ι * √(#(G₁ a) : ℝ) + #(G₁ a) * D / Fintype.card M) ≤ B₁)
    (h₂ : ∑ a ∈ s₂, (Fintype.card ι * √(#(G₂ a) : ℝ) + #(G₂ a) * D / Fintype.card M) ≤ B₂) :
    ∃ σ : Perm M, ∑ a ∈ s₁, ∑ j, |(#{i ∈ G₁ a | A (σ i) j = true} : ℝ) - p * #(G₁ a)| ≤ 2 * B₁ ∧
      ∑ a ∈ s₂, ∑ j, |(#{i ∈ G₂ a | A (σ i) j = true} : ℝ) - p * #(G₂ a)| ≤ 2 * B₂ := by
  set P : ℝ := (Fintype.card (Perm M) : ℝ) with hP
  have P0 : 0 < P := by rw [hP]; exact_mod_cast Fintype.card_pos
  set F₁ : Perm M → ℝ := fun σ => ∑ a ∈ s₁, ∑ j, |(#{i ∈ G₁ a | A (σ i) j = true} : ℝ) - p * #(G₁ a)| with hF₁
  set F₂ : Perm M → ℝ := fun σ => ∑ a ∈ s₂, ∑ j, |(#{i ∈ G₂ a | A (σ i) j = true} : ℝ) - p * #(G₂ a)| with hF₂
  have f₁ : ∀ σ, 0 ≤ F₁ σ := fun σ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have f₂ : ∀ σ, 0 ≤ F₂ σ := fun σ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have t₁ : ∑ σ, F₁ σ ≤ P * B₁ := by
    rw [hF₁, sum_comm]
    refine (sum_le_sum fun a _ => sample m0 hD (G₁ a)).trans ?_
    rw [← mul_sum]; gcongr
  have t₂ : ∑ σ, F₂ σ ≤ P * B₂ := by
    rw [hF₂, sum_comm]
    refine (sum_le_sum fun a _ => sample m0 hD (G₂ a)).trans ?_
    rw [← mul_sum]; gcongr
  have tot : ∑ σ : Perm M, (F₁ σ / B₁ + F₂ σ / B₂) ≤ ∑ _ : Perm M, (2 : ℝ) := by
    rw [sum_add_distrib, ← sum_div, ← sum_div, sum_const, card_univ, nsmul_eq_mul, ← hP]
    have a₁ : (∑ σ, F₁ σ) / B₁ ≤ P := by rw [div_le_iff₀ b₁]; exact t₁
    have a₂ : (∑ σ, F₂ σ) / B₂ ≤ P := by rw [div_le_iff₀ b₂]; exact t₂
    linarith
  obtain ⟨σ, -, hσ⟩ := exists_le_of_sum_le univ_nonempty tot
  have c₁ := div_nonneg (f₁ σ) b₁.le
  have c₂ := div_nonneg (f₂ σ) b₂.le
  refine ⟨σ, ?_, ?_⟩
  · have : F₁ σ / B₁ ≤ 2 := by linarith
    rwa [div_le_iff₀ b₁] at this
  · have : F₂ σ / B₂ ≤ 2 := by linarith
    rwa [div_le_iff₀ b₂] at this

end MarginEntropy
