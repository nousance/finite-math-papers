module

public import Review.ExpansionSuppProof.Profiles

@[expose] public section

/-! # Grouping the block assignments by their profile -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp

open Finset Function Core Partition Sixth.Triples Marked
open scoped Classical

variable {s k d l : ℕ}

section Recursion

variable {J : Finset (Fin s)} (j : Fin (k+1)) (hJ : J.card = l) (g : ℕ → ℝ)

include hJ in
theorem raw_set (hl : 2 ≤ l) :
    (∑ u ∈ (assignments s (k+1)).filter (fun u => fiber u j = J), ∏ b, g (sizes u b)) =
      g l * raw (s-l) k g := by
  rw [raw, mul_sum]
  symm
  refine sum_bij (fun v _ => addBlock j hJ v) ?_
    (fun _ _ _ _ h => addBlock_injective j hJ h) ?_ ?_
  · exact fun v hv => mem_filter.mpr ⟨(addBlock_iff j hJ v).mpr ⟨hl, hv⟩, fiber_addBlock j hJ v⟩
  · intro u hu
    obtain ⟨hv, he⟩ := mem_filter.mp hu
    obtain ⟨v, rfl⟩ := exists_addBlock j hJ he
    exact ⟨v, ((addBlock_iff j hJ v).mp hv).2, rfl⟩
  · intro v _
    rw [Fin.prod_univ_succAbove _ j, show sizes (addBlock j hJ v) j = l by
      rw [sizes, fiber_addBlock, hJ], ← sizes_addBlock j hJ v]
    rfl

theorem raw_size (hl : 2 ≤ l) :
    (∑ u ∈ (assignments s (k+1)).filter (fun u => sizes u j = l), ∏ b, g (sizes u b)) =
      s.choose l * (g l * raw (s-l) k g) := by
  let F := (assignments s (k+1)).filter (fun u => sizes u j = l)
  let T := powersetCard l (univ : Finset (Fin s))
  have ht : ∀ u ∈ F, fiber u j ∈ T :=
    fun u hu => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hu).2⟩
  have hc : T.card = s.choose l := by rw [show T = _ from rfl, card_powersetCard, card_fin]
  rw [← sum_fiberwise_of_maps_to ht, ← hc, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun J hj => ?_
  have hJ : J.card = l := (mem_powersetCard.mp hj).2
  rw [← raw_set j hJ g hl]
  refine sum_congr ?_ fun _ _ => rfl
  ext u
  simp only [F, mem_filter]
  exact ⟨fun ⟨⟨hu, _⟩, h⟩ => ⟨hu, h⟩, fun ⟨hu, h⟩ => ⟨⟨hu, by rw [sizes, h, hJ]⟩, h⟩⟩

theorem raw_succ (t : ℕ) (hs : t + k + 1 = s) : raw s (k+1) g =
    ∑ i ∈ range t, s.choose (i+2) * (g (i+2) * raw (s-(i+2)) k g) := by
  have ht : ∀ u ∈ assignments s (k+1), sizes u 0 - 2 ∈ range t := by
    intro u hu
    have hle := sizes_le hu 0
    have hge := mem_assignments.mp hu 0
    rw [mem_range]
    omega
  rw [raw, ← sum_fiberwise_of_maps_to ht]
  refine sum_congr rfl fun i _ => ?_
  rw [← raw_size (0 : Fin (k+1)) g (by omega : 2 ≤ i+2)]
  refine sum_congr ?_ fun _ _ => rfl
  ext u
  simp only [mem_filter]
  refine and_congr_right fun hu => ?_
  have := mem_assignments.mp hu 0
  omega

end Recursion

theorem raw_zero (g : ℕ → ℝ) (h : s < 2*k) : raw s k g = 0 := by
  have he : assignments s k = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun u hu => ?_
    have h1 := sum_sizes u
    have h2 := sum_le_sum (s := univ) (fun b _ => mem_assignments.mp hu b)
    rw [sum_const, smul_eq_mul, card_fin] at h2
    omega
  rw [raw, he, sum_empty]

theorem raw_base (g : ℕ → ℝ) (s : ℕ) : raw s 0 g = if s = 0 then 1 else 0 := by
  split
  · next h =>
    subst h
    have : assignments 0 0 = univ := by
      ext u
      simp only [mem_univ, iff_true]
      exact mem_assignments.mpr fun j => j.elim0
    rw [raw, this]
    simp
  · next h =>
    have : IsEmpty (Fin s → Fin 0) := ⟨fun u => (u ⟨0, by omega⟩).elim0⟩
    rw [raw, eq_empty_of_isEmpty (assignments s 0), sum_empty]

open Polynomial in
/-- The generating polynomial of one block. -/
def poly (M : ℕ) (h : ℕ → ℝ) : ℝ[X] := ∑ i ∈ range M, C (h i) * X^(i+2)

theorem coeff_poly_succ (M : ℕ) (h : ℕ → ℝ) (k s : ℕ) : (poly M h ^ (k+1)).coeff s =
    ∑ i ∈ range M, h i * if i+2 ≤ s then (poly M h ^ k).coeff (s-(i+2)) else 0 := by
  rw [pow_succ', poly, sum_mul, Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']

theorem raw_coeff (g : ℕ → ℝ) (M : ℕ) (k : ℕ) : ∀ s ≤ k + M, raw s k g / s.factorial =
    (poly M (fun i => g (i+2) / (i+2).factorial) ^ k).coeff s := by
  induction k with
  | zero =>
    intro s _
    rw [raw_base, pow_zero, Polynomial.coeff_one]
    split
    · next h => subst h; simp
    · simp
  | succ k ih =>
    intro s hs
    rw [coeff_poly_succ]
    have hz (i : ℕ) (hi : i + 2 ≤ s) :
        (poly M (fun i => g (i+2) / (i+2).factorial) ^ k).coeff (s-(i+2)) =
          raw (s-(i+2)) k g / (s-(i+2)).factorial := (ih _ (by omega)).symm
    by_cases h : k + 1 ≤ s
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [raw_succ g t (by omega), sum_div]
      have hsub : range t ⊆ range M := range_subset_range.mpr (by omega)
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun i hi => ?_
        have hi := mem_range.mp hi
        have hle : i + 2 ≤ k + 1 + t := by omega
        rw [ite_eq_left hle, hz i hle]
        have hc : ((k+1+t).choose (i+2) : ℝ) * (i+2).factorial * (k+1+t-(i+2)).factorial =
            (k+1+t).factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
        have h1 : ((i+2).factorial : ℝ) ≠ 0 := by positivity
        have h2 : ((k+1+t-(i+2)).factorial : ℝ) ≠ 0 := by positivity
        rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity), ← hc]
        ring
      · intro i _ hn
        have hn : t ≤ i := not_lt.mp fun h => hn (mem_range.mpr h)
        split
        · next hi => rw [hz i hi, raw_zero g (by omega), zero_div, mul_zero]
        · rw [mul_zero]
    · rw [raw_zero g (by omega), zero_div]
      symm
      refine sum_eq_zero fun i _ => ?_
      split
      · next hi => rw [hz i hi, raw_zero g (by omega), zero_div, mul_zero]
      · rw [mul_zero]

/-- The profiles at defect d. The entry at i counts the blocks of size i+2. -/
def profiles (d : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ => range (d+1)).filter fun a => ∑ i, (i.val+1) * a i = d

theorem mem_profiles {a : Fin d → ℕ} : a ∈ profiles d ↔ ∑ i, (i.val+1) * a i = d := by
  rw [profiles, mem_filter, and_iff_right_of_imp]
  intro h
  rw [Fintype.mem_piFinset]
  intro i
  rw [mem_range]
  have h1 : (i.val+1) * a i ≤ d := by
    conv_rhs => rw [← h]
    exact single_le_sum (f := fun i : Fin d => (i.val+1) * a i) (fun _ _ => Nat.zero_le _)
      (mem_univ i)
  nlinarith

theorem coeff_profiles (h : ℕ → ℝ) (d k : ℕ) : (poly d h ^ k).coeff (k+d) =
    k.factorial * ∑ a ∈ (profiles d).filter (fun a => ∑ i, a i = k),
      ∏ i : Fin d, h i.val ^ a i / (a i).factorial := by
  rw [poly, ← Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (h i) * Polynomial.X^(i+2)) d,
    sum_pow_eq_sum_piAntidiag, Polynomial.finsetSum_coeff, mul_sum]
  have h1 (a : Fin d → ℕ) : ∏ i : Fin d, (Polynomial.C (h i) * Polynomial.X^(i.val+2)) ^ a i =
      Polynomial.C (∏ i : Fin d, h i ^ a i) * Polynomial.X ^ (∑ i : Fin d, (i.val+2) * a i) := by
    rw [map_prod, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← Polynomial.C_pow, pow_mul]
  have hs (a : Fin d → ℕ) : ∑ i : Fin d, (i.val+2) * a i =
      ∑ i : Fin d, (i.val+1) * a i + ∑ i, a i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  symm
  refine sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro a ha
    exact mem_piAntidiag.mpr ⟨(mem_filter.mp ha).2, fun i _ => mem_univ i⟩
  · intro a ha
    obtain ⟨h2, h3⟩ := mem_sdiff.mp ha
    have h2 := (mem_piAntidiag.mp h2).1
    have h4 : ∑ i : Fin d, (i.val+1) * a i ≠ d :=
      fun h => h3 (mem_filter.mpr ⟨mem_profiles.mpr h, h2⟩)
    rw [h1, ← Polynomial.C_eq_natCast, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, ite_eq_right (by rw [hs, h2]; omega)]
  · intro a ha
    obtain ⟨h2, h3⟩ := mem_filter.mp ha
    have h2 := mem_profiles.mp h2
    rw [h1, ← Polynomial.C_eq_natCast, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, ite_eq_left (by rw [hs, h2, h3]; omega), prod_div_distrib]
    have h5 : (∏ i, ((a i).factorial : ℝ)) * Nat.multinomial univ a = k.factorial := by
      rw [← h3]
      exact_mod_cast Nat.multinomial_spec univ a
    have h6 : (∏ i, ((a i).factorial : ℝ)) ≠ 0 := by positivity
    rw [← h5]
    field_simp

end FiniteMath.Boundary.Expansion.Supp
end
