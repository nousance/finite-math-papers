module

public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Order

@[expose] public section

/-! # Sums over perfect matchings

A perfect matching of a set s of ends is an involution that moves exactly the elements of s. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalFormal
open Finset Equiv
open scoped Classical

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Type*} [CommRing A]

/-- The perfect matchings of s. -/
def PM (s : Finset ι) : Finset (Perm ι) := univ.filter fun μ => (∀ u, μ (μ u) = u) ∧ ∀ u, μ u = u ↔ u ∉ s

/-- The sum over the perfect matchings of s of the product over the pairs. -/
def Hf (b : ι → ι → A) (s : Finset ι) : A := ∑ μ ∈ PM s, ∏ u ∈ univ.filter (fun u => u < μ u), b u (μ u)

theorem Hf_empty (b : ι → ι → A) : Hf b ∅ = 1 := by
  have : PM (∅ : Finset ι) = {1} := by
    ext μ
    simp only [PM, mem_filter, mem_univ, true_and, notMem_empty, not_false_eq_true, iff_true, mem_singleton]
    exact ⟨fun h => by ext u; exact h.2 u, fun h => by subst h; simp⟩
  rw [Hf, this, sum_singleton]; simp

/-- Expansion along one end. -/
theorem Hf_rec (b : ι → ι → A) (hb : ∀ u v, b u v = b v u) (s : Finset ι) (a : ι) (ha : a ∈ s) :
    Hf b s = ∑ c ∈ s.erase a, b a c * Hf b ((s.erase a).erase c) := by
  have hmaps : ∀ μ ∈ PM s, μ a ∈ s.erase a := by
    intro μ hμ
    simp only [PM, mem_filter, mem_univ, true_and] at hμ
    refine mem_erase.mpr ⟨fun h => (hμ.2 a).mp h ha, ?_⟩
    by_contra hc
    have h1 := (hμ.2 (μ a)).mpr hc
    rw [hμ.1 a] at h1
    exact (hμ.2 a).mp h1.symm ha
  rw [Hf, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨hca, hcs⟩ := mem_erase.mp hc
  rw [Hf, mul_sum]
  refine sum_nbij' (fun μ => μ * swap a c) (fun μ => μ * swap a c) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨hμ, e⟩ := mem_filter.mp hμ
    simp only [PM, mem_filter, mem_univ, true_and] at hμ ⊢
    have e' : μ c = a := by rw [← e, hμ.1]
    have k : ∀ u, u ≠ a → u ≠ c → (μ * swap a c) u = μ u := fun u h1 h2 => by simp [swap_apply_of_ne_of_ne h1 h2]
    have ka : (μ * swap a c) a = a := by simp [e']
    have kc : (μ * swap a c) c = c := by simp [e]
    constructor
    · intro u
      rcases eq_or_ne u a with rfl | h1
      · rw [ka, ka]
      rcases eq_or_ne u c with rfl | h2
      · rw [kc, kc]
      rw [k u h1 h2, k, hμ.1]
      · intro h; apply h2; rw [← hμ.1 u, h, e]
      · intro h; apply h1; rw [← hμ.1 u, h, e']
    · intro u
      rcases eq_or_ne u a with rfl | h1
      · simp [ka]
      rcases eq_or_ne u c with rfl | h2
      · simp [kc]
      rw [k u h1 h2, hμ.2]; simp [h1, h2]
  · intro μ hμ
    simp only [PM, mem_filter, mem_univ, true_and] at hμ ⊢
    have e : μ a = a := (hμ.2 a).mpr (by simp)
    have e' : μ c = c := (hμ.2 c).mpr (by simp)
    have k : ∀ u, u ≠ a → u ≠ c → (μ * swap a c) u = μ u := fun u h1 h2 => by simp [swap_apply_of_ne_of_ne h1 h2]
    have ka : (μ * swap a c) a = c := by simp [e']
    have kc : (μ * swap a c) c = a := by simp [e]
    refine ⟨⟨?_, ?_⟩, ka⟩
    · intro u
      rcases eq_or_ne u a with rfl | h1
      · rw [ka, kc]
      rcases eq_or_ne u c with rfl | h2
      · rw [kc, ka]
      rw [k u h1 h2, k, hμ.1]
      · intro h; apply h1; rw [← hμ.1 u, h, e]
      · intro h; apply h2; rw [← hμ.1 u, h, e']
    · intro u
      rcases eq_or_ne u a with rfl | h1
      · simp [ka, hca, ha]
      rcases eq_or_ne u c with rfl | h2
      · simp [kc, hcs, hca.symm]
      rw [k u h1 h2, hμ.2]; simp [h1, h2]
  · intro μ _; rw [mul_assoc, swap_mul_self, mul_one]
  · intro μ _; rw [mul_assoc, swap_mul_self, mul_one]
  · intro μ hμ
    obtain ⟨hμ, e⟩ := mem_filter.mp hμ
    simp only [PM, mem_filter, mem_univ, true_and] at hμ
    have e' : μ c = a := by rw [← e, hμ.1]
    have k : ∀ u, u ≠ a → u ≠ c → (μ * swap a c) u = μ u := fun u h1 h2 => by simp [swap_apply_of_ne_of_ne h1 h2]
    have ka : (μ * swap a c) a = a := by simp [e']
    have kc : (μ * swap a c) c = c := by simp [e]
    rw [prod_filter, prod_filter, ← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase (univ.erase a) _ (mem_erase.mpr ⟨hca, mem_univ c⟩),
      ← mul_prod_erase univ (fun u => if u < (μ * swap a c) u then _ else _) (mem_univ a),
      ← mul_prod_erase (univ.erase a) (fun u => if u < (μ * swap a c) u then _ else _) (mem_erase.mpr ⟨hca, mem_univ c⟩)]
    simp only [ka, kc, e, e', lt_irrefl, if_false, one_mul]
    rw [← mul_assoc]
    congr 1
    · rcases lt_or_gt_of_ne hca with h | h
      · rw [if_neg h.not_gt, if_pos h, one_mul, hb]
      · rw [if_pos h, if_neg h.not_gt, mul_one]
    · refine prod_congr rfl fun u hu => ?_
      simp only [mem_erase, mem_univ, and_true] at hu
      rw [k u hu.2 hu.1]

/-- A set of odd size has no perfect matching. -/
theorem Hf_odd (b : ι → ι → A) (hb : ∀ u v, b u v = b v u) (k : ℕ) : ∀ s : Finset ι, #s = 2 * k + 1 → Hf b s = 0 := by
  induction k with
  | zero =>
    intro s hs
    obtain ⟨a, rfl⟩ := card_eq_one.mp hs
    rw [Hf_rec b hb _ a (mem_singleton_self a)]; simp
  | succ k ih =>
    intro s hs
    obtain ⟨a, ha⟩ : s.Nonempty := card_pos.mp (by omega)
    rw [Hf_rec b hb _ a ha]
    refine sum_eq_zero fun c hc => ?_
    rw [ih _ (by rw [card_erase_of_mem hc, card_erase_of_mem ha]; omega), mul_zero]

/-- Matching sums and ring maps. -/
theorem map_Hf {A' : Type*} [CommRing A'] (φ : A →+* A') (b : ι → ι → A) (s : Finset ι) : φ (Hf b s) = Hf (fun u v => φ (b u v)) s := by
  simp only [Hf, map_sum, map_prod]

end DiagonalFormal
