module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Summing the probabilities of the complementary moduli, levels and free sets

For a fixed modulus, level and free set the input already accounts for all
choices of exposed columns and trials. Divide by the cost of representation
and sum the resulting upper bounds. No independence between layers is needed.
-/

noncomputable section
namespace FiniteMath.Review.ExpansionIndex.Layers

open Finset
open scoped Classical

private theorem level_le_one {m k : ℕ} {c : ℝ} (hc : 0 < c)
    (hk : k ∈ range (⌊(c * m) / Real.log (3 / 2)⌋₊ + 1)) :
    Real.exp (-(c * m)) * (3 / 2 : ℝ) ^ k ≤ 1 := by
  have hl : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hk' : (k : ℝ) ≤ c * m / Real.log (3 / 2) :=
    (Nat.le_floor_iff (by positivity)).mp (Nat.lt_succ_iff.mp (mem_range.mp hk))
  have hp : (3 / 2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log (3 / 2)) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
  rw [hp, ← Real.exp_add, Real.exp_le_one_iff]
  linarith only [(le_div_iff₀ hl).mp hk']

private theorem cancel_level {m l j : ℕ} {u A S : ℝ} (hj : j ≤ m) (hml : m ≤ l)
    (hlm : l ≤ m + 1) (hu : 0 < u) (hu1 : u ≤ 1) (hA : 0 ≤ A)
    (h : S * (2 * u) ^ (m - j) ≤ A * (3 * u / 2) ^ (l - j)) :
    S ≤ A * (3 / 2) * (3 / 4) ^ (m - j) := by
  have hbase : 3 * u / 2 = (3 / 4) * (2 * u) := by ring
  apply le_of_mul_le_mul_right _ (pow_pos (by positivity : 0 < 2 * u) (m - j))
  refine h.trans ?_
  rw [mul_assoc (A * (3 / 2)) _ _, ← mul_pow, ← hbase, mul_assoc A]
  apply mul_le_mul_of_nonneg_left _ hA
  have hn : 0 ≤ (3 * u / 2) ^ (m - j) := by positivity
  rcases hml.eq_or_lt with he | he
  · rw [← he]
    exact le_mul_of_one_le_left hn (by norm_num)
  · rw [show l - j = m - j + 1 by omega, pow_succ']
    exact mul_le_mul_of_nonneg_right (by linarith only [hu1]) hn

private theorem cover_sum {X I : Type*} [Fintype X] (μ : X → ℝ)
    (failure : X → Prop) (s : Finset I) (event : I → X → Prop) (charge : I → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hcover : ∀ x, failure x → ∃ i ∈ s, event i x)
    (hcase : ∀ i ∈ s, (∑ x, if event i x then μ x else 0) ≤ charge i) :
    (∑ x, if failure x then μ x else 0) ≤ ∑ i ∈ s, charge i := by
  refine le_trans ?_ (sum_le_sum hcase)
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have hn (i : I) (_ : i ∈ s) : 0 ≤ if event i x then μ x else 0 := by
    split
    · exact hμ x
    · exact le_rfl
  by_cases h : failure x
  · obtain ⟨i, hi, hx⟩ := hcover x h
    rw [ite_eq_left h]
    simpa only [ite_eq_left hx] using single_le_sum hn hi
  · rw [ite_eq_right h]
    exact sum_nonneg hn

private theorem count_family {X : Type*} [Fintype X] {m : ℕ} (μ : X → ℝ)
    (failure : X → Prop) (event : ℕ → ℕ → Finset (Fin m) → X → Prop)
    (ds ks js : Finset ℕ) (charge : ℕ → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hcover : ∀ x, failure x → ∃ d ∈ ds, ∃ k ∈ ks,
      ∃ F : Finset (Fin m), F.card ∈ js ∧ event d k F x)
    (hcase : ∀ d ∈ ds, ∀ k ∈ ks, ∀ F : Finset (Fin m), F.card ∈ js →
      (∑ x, if event d k F x then μ x else 0) ≤ charge F.card) :
    (∑ x, if failure x then μ x else 0) ≤
      (ks.card : ℝ) * ds.card * ∑ j ∈ js, (m.choose j : ℝ) * charge j := by
  let sets (j : ℕ) := powersetCard j (univ : Finset (Fin m))
  let family : Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Finset (Fin m)) :=
    ds.sigma fun _ => ks.sigma fun _ => js.sigma sets
  refine (cover_sum μ failure family (fun i => event i.1 i.2.1 i.2.2.2)
    (fun i => charge i.2.2.1) hμ ?_ ?_).trans_eq ?_
  · intro x hx
    obtain ⟨d, hd, k, hk, F, hF, h⟩ := hcover x hx
    refine ⟨⟨d, k, F.card, F⟩, ?_, h⟩
    exact mem_sigma.mpr ⟨hd, mem_sigma.mpr ⟨hk, mem_sigma.mpr
      ⟨hF, mem_powersetCard_univ.mpr rfl⟩⟩⟩
  · rintro ⟨d, k, j, F⟩ hi
    change (∑ x, if event d k F x then μ x else 0) ≤ charge j
    simp only [family, sets, mem_sigma, mem_powersetCard_univ] at hi
    obtain ⟨hd, hk, hj, rfl⟩ := hi
    exact hcase d hd k hk F hj
  · simp only [family, sets, sum_sigma, sum_const, card_powersetCard, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_assoc, mul_left_comm]

/-- Combine the bounds for individual free sets. The cutoff on the level index
implies that its lower endpoint is at most one. The factor of three halves
covers the possible extra column. -/
theorem layers_bound {X : Type*} [Fintype X] (δ c : ℝ) (m l : ℕ)
    (hc : 0 < c) (hml : m ≤ l) (hlm : l ≤ m + 1)
    (μ : X → ℝ) (failure : X → Prop) (event : ℕ → ℕ → Finset (Fin m) → X → Prop)
    (hμ : ∀ x, 0 ≤ μ x)
    (hcover : ∀ x, failure x → ∃ d : ℕ, 0 < d ∧ (d : ℝ) < 16 / Real.exp (-(c * m)) ∧
      ∃ k ∈ range (⌊(c * m) / Real.log (3 / 2)⌋₊ + 1),
      ∃ F : Finset (Fin m), (F.card : ℝ) * δ ≤ c * m ∧ event d k F x)
    (hcase : ∀ d : ℕ, 0 < d → (d : ℝ) < 16 / Real.exp (-(c * m)) →
      ∀ k ∈ range (⌊(c * m) / Real.log (3 / 2)⌋₊ + 1),
      ∀ F : Finset (Fin m), (F.card : ℝ) * δ ≤ c * m →
        let u := Real.exp (-(c * m)) * (3 / 2 : ℝ) ^ k
        u ≤ 1 →
        (∑ x, if event d k F x then μ x else 0) * (2 * u) ^ (m - F.card) ≤
          (l.choose F.card : ℝ) * 16 ^ F.card * ((2 * m ^ 2 : ℕ) : ℝ) *
            (3 * u / 2) ^ (l - F.card)) :
    (∑ x, if failure x then μ x else 0) ≤
      ((⌊(c * m) / Real.log (3 / 2)⌋₊ + 1 : ℕ) : ℝ) * (16 * Real.exp (c * m)) *
        ∑ j ∈ (range (m + 1)).filter (fun j : ℕ => (j : ℝ) * δ ≤ c * m),
          (m.choose j : ℝ) * (l.choose j : ℝ) * 16 ^ j * ((2 * m ^ 2 : ℕ) : ℝ) *
            (3 / 2) * (3 / 4) ^ (m - j) := by
  let B := 16 / Real.exp (-(c * m))
  let ds := (Icc 1 ⌊B⌋₊).filter (fun d : ℕ => (d : ℝ) < B)
  let ks := range (⌊(c * m) / Real.log (3 / 2)⌋₊ + 1)
  let js := (range (m + 1)).filter (fun j : ℕ => (j : ℝ) * δ ≤ c * m)
  let charge (j : ℕ) := (l.choose j : ℝ) * 16 ^ j * ((2 * m ^ 2 : ℕ) : ℝ) *
    (3 / 2) * (3 / 4) ^ (m - j)
  have hdcard : (ds.card : ℝ) ≤ 16 * Real.exp (c * m) := by
    have h : ds.card ≤ ⌊B⌋₊ := by
      apply (card_filter_le _ _).trans
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    calc
      _ ≤ (⌊B⌋₊ : ℝ) := Nat.cast_le.mpr h
      _ ≤ B := Nat.floor_le (by unfold B; positivity)
      _ = _ := by
        unfold B
        rw [Real.exp_neg, div_inv_eq_mul]
  have hF (F : Finset (Fin m)) : F.card ≤ m := by
    simpa only [Fintype.card_fin] using card_le_univ F
  have htotal : 0 ≤ ∑ j ∈ js, (m.choose j : ℝ) * charge j := by
    refine sum_nonneg fun j _ => ?_
    unfold charge
    positivity
  calc
    _ ≤ (ks.card : ℝ) * ds.card * ∑ j ∈ js, (m.choose j : ℝ) * charge j := by
      refine count_family μ failure event ds ks js charge hμ ?_ ?_
      · intro x hx
        obtain ⟨d, hd, hdB, k, hk, F, hf, he⟩ := hcover x hx
        exact ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, Nat.le_floor hdB.le⟩, hdB⟩, k, hk, F,
          mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hF F)), hf⟩, he⟩
      · intro d hd k hk F hf
        obtain ⟨hd', hdB⟩ := mem_filter.mp hd
        have hu := level_le_one (m := m) (c := c) hc hk
        have h := hcase d (mem_Icc.mp hd').1 hdB k hk F (mem_filter.mp hf).2 hu
        exact cancel_level (hF F) hml hlm (by positivity) hu (by positivity) h
    _ ≤ (ks.card : ℝ) * (16 * Real.exp (c * m)) *
          ∑ j ∈ js, (m.choose j : ℝ) * charge j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdcard (Nat.cast_nonneg _)) htotal
    _ = _ := by simp only [ks, card_range, js, charge, mul_assoc]

#print axioms layers_bound

end FiniteMath.Review.ExpansionIndex.Layers
end
