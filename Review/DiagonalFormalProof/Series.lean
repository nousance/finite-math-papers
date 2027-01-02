module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Permutations sorted by their cycle lengths

Ψ_k is the series over multisets of parts at least k of ∏ x_i^(c_i) / (i^(c_i) c_i!). Taking off the parts of size k gives
Ψ_k = E_k Ψ_(k+1) with E_k = exp(x_k t^k / k). -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalFormal
open Finset
open scoped Nat

/-- The number of permutations with the parts m is N! c(m). -/
def cf (m : Multiset ℕ) : ℝ := ((m.prod * ∏ a ∈ m.toFinset, (m.count a)! : ℕ) : ℝ)⁻¹

theorem cf_add (b k : ℕ) (m : Multiset ℕ) (hk : k ∉ m) : cf (Multiset.replicate b k + m) = ((k ^ b * b ! : ℕ) : ℝ)⁻¹ * cf m := by
  have h : ∀ (m' : Multiset ℕ) (s : Finset ℕ), m'.toFinset ⊆ s → ∏ a ∈ m'.toFinset, (m'.count a)! = ∏ a ∈ s, (m'.count a)! := by
    intro m' s hs
    refine prod_subset hs fun a _ ha => ?_
    rw [Multiset.count_eq_zero.mpr (by simpa using ha)]; rfl
  have hk' : k ∉ m.toFinset := by simpa using hk
  rw [cf, cf, ← mul_inv, h _ (insert k m.toFinset), prod_insert hk']
  · rw [Multiset.prod_add, Multiset.prod_replicate, Multiset.count_add, Multiset.count_replicate_self, Multiset.count_eq_zero.mpr hk, add_zero,
      prod_congr rfl fun a ha => by
        rw [Multiset.count_add, Multiset.count_replicate, if_neg (fun h => hk' (by rw [h]; exact ha)), zero_add]]
    push_cast; congr 1; ring
  · intro a ha
    simp only [Multiset.toFinset_add, mem_union, Multiset.mem_toFinset] at ha
    rcases ha with ha | ha
    · rw [Multiset.eq_of_mem_replicate ha]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (by simpa using ha)

/-- Multisets with sum s and all parts at least k. -/
def Ms (k s : ℕ) : Finset (Multiset ℕ) := ((univ : Finset s.Partition).image fun p => p.parts).filter fun m => ∀ a ∈ m, k ≤ a

theorem mem_Ms {k s : ℕ} (hk : 1 ≤ k) (m : Multiset ℕ) : m ∈ Ms k s ↔ m.sum = s ∧ ∀ a ∈ m, k ≤ a := by
  simp only [Ms, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨p, rfl⟩, h⟩; exact ⟨p.parts_sum, h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨m, fun {i} hi => lt_of_lt_of_le hk (h2 i hi), h1⟩, rfl⟩, h2⟩

variable {A : Type*} [CommRing A] [Algebra ℝ A] (x : ℕ → A)

/-- The series of the parts at least k. -/
def Psi (k : ℕ) : PowerSeries A := PowerSeries.mk fun s => ∑ m ∈ Ms k s, cf m • (m.map x).prod

/-- exp(x_k t^k / k). -/
def Ek (k : ℕ) : PowerSeries A := PowerSeries.mk fun s => if k ∣ s then (((k ^ (s / k) * (s / k)! : ℕ) : ℝ)⁻¹) • x k ^ (s / k) else 0

theorem coeff_Ek (k s : ℕ) : PowerSeries.coeff s (Ek x k) =
    if k ∣ s then (((k ^ (s / k) * (s / k)! : ℕ) : ℝ)⁻¹) • x k ^ (s / k) else 0 := PowerSeries.coeff_mk _ _

theorem coeff_Ek_mul (k b : ℕ) (hk : 1 ≤ k) : PowerSeries.coeff (k * b) (Ek x k) = (((k ^ b * b ! : ℕ) : ℝ)⁻¹) • x k ^ b := by
  rw [coeff_Ek, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by omega)]

theorem coeff_Psi (k s : ℕ) : PowerSeries.coeff s (Psi x k) = ∑ m ∈ Ms k s, cf m • (m.map x).prod := PowerSeries.coeff_mk _ _

theorem split_part (k : ℕ) (m : Multiset ℕ) : Multiset.replicate (m.count k) k + m.filter (fun a => a ≠ k) = m := by
  conv_rhs => rw [← Multiset.filter_add_not (fun a => a = k) m]
  rw [Multiset.filter_eq']

/-- Taking off the parts of size k. -/
theorem Psi_step (k : ℕ) (hk : 1 ≤ k) : Psi x k = Ek x k * Psi x (k + 1) := by
  ext1 s
  rw [coeff_Psi, PowerSeries.coeff_mul]
  simp only [coeff_Psi, coeff_Ek, ite_mul, zero_mul]
  rw [← sum_filter]
  simp only [mul_sum]
  rw [sum_sigma']
  refine sum_bij' (fun m _ => ⟨(k * m.count k, s - k * m.count k), m.filter (fun a => a ≠ k)⟩)
    (fun p _ => Multiset.replicate (p.1.1 / k) k + p.2) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨h1, h2⟩ := (mem_Ms hk m).mp hm
    have h3 : k * m.count k + (m.filter (fun a => a ≠ k)).sum = s := by
      rw [← h1]; conv_rhs => rw [← split_part k m]
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_comm]
    simp only [mem_sigma, mem_filter, mem_antidiagonal]
    refine ⟨⟨by omega, dvd_mul_right _ _⟩, (mem_Ms (by omega) _).mpr ⟨by omega, fun a ha => ?_⟩⟩
    obtain ⟨h4, h5⟩ := Multiset.mem_filter.mp ha
    have := h2 a h4; omega
  · intro p hp
    simp only [mem_sigma, mem_filter, mem_antidiagonal] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    obtain ⟨h4, h5⟩ := (mem_Ms (by omega) _).mp h3
    refine (mem_Ms hk _).mpr ⟨?_, fun a ha => ?_⟩
    · rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Nat.div_mul_cancel h2, h4, h1]
    · rcases Multiset.mem_add.mp ha with ha | ha
      · rw [Multiset.eq_of_mem_replicate ha]
      · have := h5 a ha; omega
  · intro m hm
    simp only []
    rw [Nat.mul_div_cancel_left _ (by omega)]; exact split_part k m
  · rintro ⟨⟨a, b⟩, m⟩ hp
    simp only [mem_sigma, mem_filter, mem_antidiagonal] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    obtain ⟨h4, h5⟩ := (mem_Ms (by omega) _).mp h3
    have hkm : k ∉ m := fun h => by have := h5 k h; omega
    have e1 : (Multiset.replicate (a / k) k + m).count k = a / k := by
      rw [Multiset.count_add, Multiset.count_replicate_self, Multiset.count_eq_zero.mpr hkm, add_zero]
    have e2 : (Multiset.replicate (a / k) k + m).filter (fun a => a ≠ k) = m := by
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun c hc => by simp [Multiset.eq_of_mem_replicate hc]), zero_add]
      exact Multiset.filter_eq_self.mpr (fun c hc h => hkm (by rw [← h]; exact hc))
    simp only [e1, e2, Nat.mul_div_cancel' h2]
    congr 2; omega
  · intro m hm
    simp only []
    have hkm : k ∉ m.filter (fun a => a ≠ k) := by simp
    rw [Nat.mul_div_cancel_left _ (by omega)]
    conv_lhs => rw [← split_part k m]
    rw [cf_add _ _ _ hkm, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate, smul_mul_smul_comm]

/-- The sum over all permutations. -/
theorem sum_perms (N : ℕ) (F : Multiset ℕ → A) :
    ∑ π : Equiv.Perm (Fin N), F π.partition.parts = (N ! : ℝ) • ∑ m ∈ Ms 1 N, cf m • F m := by
  have hmaps : ∀ π ∈ (univ : Finset (Equiv.Perm (Fin N))), π.partition.parts ∈ Ms 1 N := fun π _ =>
    (mem_Ms le_rfl _).mpr ⟨by rw [π.partition.parts_sum, Fintype.card_fin], fun a ha => π.partition.parts_pos ha⟩
  rw [← sum_fiberwise_of_maps_to hmaps, smul_sum]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨h1, h2⟩ := (mem_Ms le_rfl m).mp hm
  rw [sum_congr rfl fun π hπ => by rw [(mem_filter.mp hπ).2], sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have h3 := split_part 1 m
  set m2 := m.filter (fun a => a ≠ 1) with hm2
  have h4 : m2.sum + m.count 1 = N := by
    rw [← h1]; conv_rhs => rw [← h3]
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, add_comm]
  have h5 : ∀ a ∈ m2, 2 ≤ a := by
    intro a ha
    obtain ⟨h6, h7⟩ := Multiset.mem_filter.mp ha
    have := h2 a h6; omega
  have h6 : ∀ π : Equiv.Perm (Fin N), π.partition.parts = m ↔ π.cycleType = m2 := by
    intro π
    constructor
    · intro h
      rw [← Equiv.Perm.filter_parts_partition_eq_cycleType, h, hm2]
      refine Multiset.filter_congr fun a ha => ?_
      have := h2 a ha; omega
    · intro h
      rw [Equiv.Perm.parts_partition, h, ← Equiv.Perm.sum_cycleType, h, Fintype.card_fin, add_comm, ← h3]
      congr 2; omega
  have h7 := Equiv.Perm.card_of_cycleType_mul_eq (Fin N) m2
  rw [if_pos ⟨by rw [Fintype.card_fin]; omega, h5⟩, Fintype.card_fin] at h7
  have h8 : #(univ.filter fun π : Equiv.Perm (Fin N) => π.partition.parts = m) = #(univ.filter fun π : Equiv.Perm (Fin N) => π.cycleType = m2) := by
    congr 1; ext π; simp only [mem_filter, mem_univ, true_and, h6]
  rw [h8, ← h3, cf_add _ _ _ (by simp [hm2]), cf, ← h7, show N - m2.sum = m.count 1 by omega]
  have h9 : ((m2.prod * ∏ a ∈ m2.toFinset, (m2.count a)! : ℕ) : ℝ) ≠ 0 := by
    have : 0 < m2.prod := Multiset.prod_pos fun a ha => by have := h5 a ha; omega
    have h10 : 0 < ∏ a ∈ m2.toFinset, (m2.count a)! := prod_pos fun a _ => Nat.factorial_pos _
    positivity
  have h11 : ((m.count 1)! : ℝ) ≠ 0 := by positivity
  push_cast at h9 ⊢
  obtain ⟨h12, h13⟩ := mul_ne_zero_iff.mp h9
  rw [one_pow, one_mul, ← mul_inv]
  field_simp

end DiagonalFormal
