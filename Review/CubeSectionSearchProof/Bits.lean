module

public import Review.CubeSectionSearchProof.Prim
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Batteries.Data.Nat.Lemmas

@[expose] public section
/-! # Sets as numbers, and the linear algebra of tests -/

namespace CubeSearch
open Finset

lemma bit_le (x i : ℕ) : bit x i = 0 ∨ bit x i = 1 := by unfold bit; omega

lemma bit_testBit (x i : ℕ) : bit x i = 1 ↔ x.testBit i = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]; rfl

/-- Every property of the places below `n` is the set of ones of a number below `2^n`. -/
lemma exists_bits (n : ℕ) (P : ℕ → Prop) : ∃ x < 2^n, ∀ i < n, (bit x i = 1 ↔ P i) := by
  classical
  refine ⟨Nat.ofBits (n := n) fun i => decide (P i), Nat.ofBits_lt_two_pow _, fun i hi => ?_⟩
  rw [bit_testBit, Nat.testBit_ofBits_lt _ _ hi]; simp

lemma bits_ext {n x y : ℕ} (hx : x < 2^n) (hy : y < 2^n) (h : ∀ i < n, (bit x i = 1 ↔ bit y i = 1)) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have := h i hi
    rw [bit_testBit, bit_testBit] at this
    exact Bool.eq_iff_iff.mpr this
  · have h2 : 2^n ≤ 2^i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le h2), Nat.testBit_lt_two_pow (hy.trans_le h2)]

/-- The set of `Fin n` with the number `x`. -/
def pt (n x : ℕ) : Finset (Fin n) := univ.filter fun i => bit x i = 1

lemma mem_pt {n x : ℕ} {i : Fin n} : i ∈ pt n x ↔ bit x i = 1 := by simp [pt]

lemma pt_inj {n x y : ℕ} (hx : x < 2^n) (hy : y < 2^n) (h : pt n x = pt n y) : x = y := by
  refine bits_ext hx hy fun i hi => ?_
  have := congrArg ((⟨i, hi⟩ : Fin n) ∈ ·) h
  simpa [mem_pt] using this

lemma pt_surj {n : ℕ} (S : Finset (Fin n)) : ∃ x < 2^n, pt n x = S := by
  obtain ⟨x, hx, h⟩ := exists_bits n fun i => ∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ S
  refine ⟨x, hx, ?_⟩
  ext i
  rw [mem_pt, h i i.2]; simp

/-- The number of elements. -/
def cnt (n c : ℕ) : ℕ := ∑ x ∈ range (2^n), bit c x

lemma cnt_eq {n c : ℕ} (F : Finset (Finset (Fin n))) (h : ∀ x < 2^n, (bit c x = 1 ↔ pt n x ∈ F)) :
    cnt n c = #F := by
  classical
  have h1 : cnt n c = #((range (2^n)).filter fun x => bit c x = 1) := by
    rw [card_filter]
    exact sum_congr rfl fun x _ => by rcases bit_le c x with h | h <;> simp [h]
  rw [h1]
  refine card_bij (fun x _ => pt n x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, h2⟩ := mem_filter.mp hx
    exact (h x (mem_range.mp hx)).mp h2
  · intro x hx y hy hxy
    exact pt_inj (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1) hxy
  · intro S hS
    obtain ⟨x, hx, rfl⟩ := pt_surj S
    exact ⟨x, mem_filter.mpr ⟨mem_range.mpr hx, (h x hx).mpr hS⟩, rfl⟩

/-- Separation of a vector from a subspace. -/
lemma sep {ι : Type} [Fintype ι] (W : Submodule ℚ (ι → ℚ)) {v : ι → ℚ} (hv : v ∉ W) :
    ∃ μ : ι → ℚ, (∀ w ∈ W, ∑ i, μ i * w i = 0) ∧ ∑ i, μ i * v i ≠ 0 := by
  classical
  obtain ⟨f, h1, h2⟩ := Submodule.exists_le_ker_of_notMem hv
  have h3 : ∀ w : ι → ℚ, f w = ∑ i, f (Pi.single i 1) * w i := by
    intro w
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    have : Pi.single i (w i) = w i • (Pi.single i 1 : ι → ℚ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun i => f (Pi.single i 1), fun w hw => ?_, ?_⟩
  · rw [← h3]; exact h2 hw
  · rw [← h3]; exact h1

/-- If no form with values in `{0,1}` at the vectors `V k` has another value at `x`, then every
assignment of values has a linear relation that shows it. -/
lemma duality {κ ι : Type} [Fintype κ] [Fintype ι] (V : κ → ι → ℚ) (x : ι → ℚ)
    (h : ∀ f : ι → ℚ, (∀ k, ∑ i, f i * V k i = 0 ∨ ∑ i, f i * V k i = 1) →
      ∑ i, f i * x i = 0 ∨ ∑ i, f i * x i = 1) (χ : κ → ℚ) (hχ : ∀ k, χ k = 0 ∨ χ k = 1) :
    ∃ ν : κ → ℚ, ((∀ i, ∑ k, ν k * V k i = 0) ∧ ∑ k, ν k * χ k ≠ 0) ∨
      ((∀ i, ∑ k, ν k * V k i = x i) ∧ (∑ k, ν k * χ k = 0 ∨ ∑ k, ν k * χ k = 1)) := by
  classical
  by_cases h0 : ∃ f₀ : ι → ℚ, ∀ k, ∑ i, f₀ i * V k i = χ k
  · obtain ⟨f₀, h0⟩ := h0
    by_cases hx : x ∈ Submodule.span ℚ (Set.range V)
    · obtain ⟨ν, hν⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hx
      have h1 : ∀ i, ∑ k, ν k * V k i = x i := by
        intro i; rw [← hν]; simp
      refine ⟨ν, Or.inr ⟨h1, ?_⟩⟩
      have h2 : ∑ k, ν k * χ k = ∑ i, f₀ i * x i := by
        simp_rw [← h0, ← h1, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
      rw [h2]
      exact h f₀ fun k => by rw [h0]; exact hχ k
    · exfalso
      obtain ⟨μ, h1, h2⟩ := sep _ hx
      set s := ∑ i, μ i * x i
      set r := ∑ i, f₀ i * x i with hr
      have h3 := h (fun i => f₀ i + (2 - r) / s * μ i) (fun k => by
        have := h1 (V k) (Submodule.subset_span ⟨k, rfl⟩)
        simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, this, mul_zero, add_zero, h0]
        exact hχ k)
      simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum] at h3
      rw [div_mul_cancel₀ _ h2, ← hr] at h3
      rcases h3 with h3 | h3 <;> linarith
  · let Φ : (ι → ℚ) →ₗ[ℚ] (κ → ℚ) :=
      { toFun := fun f k => ∑ i, f i * V k i
        map_add' := fun f g => by ext k; simp [add_mul, sum_add_distrib]
        map_smul' := fun c f => by ext k; simp [mul_assoc, mul_sum] }
    have hx : χ ∉ LinearMap.range Φ := by
      rintro ⟨f, hf⟩
      exact h0 ⟨f, fun k => congrFun hf k⟩
    obtain ⟨μ, h1, h2⟩ := sep _ hx
    refine ⟨μ, Or.inl ⟨fun i => ?_, h2⟩⟩
    have := h1 (Φ (Pi.single i 1)) ⟨_, rfl⟩
    simpa [Φ, Pi.single_apply] using this

/-- Clearing denominators. -/
lemma clear {κ : Type} [Fintype κ] (ν : κ → ℚ) : ∃ M : ℕ, 1 ≤ M ∧ ∃ p m : κ → ℕ, ∀ k, (M:ℚ) * ν k = p k - m k := by
  refine ⟨∏ k, (ν k).den, Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun k _ => (ν k).den_nz), ?_⟩
  have : ∀ k, ∃ z : ℤ, ((∏ k, (ν k).den : ℕ) : ℚ) * ν k = z := by
    intro k
    obtain ⟨c, hc⟩ := dvd_prod_of_mem (fun k => (ν k).den) (mem_univ k)
    refine ⟨c * (ν k).num, ?_⟩
    rw [hc]; push_cast
    have := Rat.mul_den_eq_num (ν k)
    rw [mul_comm ((ν k).den : ℚ), mul_assoc, mul_comm ((ν k).den : ℚ), this]
  choose z hz using this
  refine ⟨fun k => (z k).toNat, fun k => (-z k).toNat, fun k => ?_⟩
  rw [hz]
  have := Int.toNat_sub_toNat_neg (z k)
  exact_mod_cast this.symm

end CubeSearch
