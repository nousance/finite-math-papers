module

public import Review.ExpansionProof.PartitionStirling
public import Review.ExpansionProof.PartitionBijection
public import Review.ExpansionProof.CorrectionDefs

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Partition

open Module Finset Function Core
open scoped Classical

variable {m k : ℕ} {P : Fin m → Fin m} {b : Fin m → Bool}

/-! # Signed copy counts and incidences at arbitrary defect -/

variable {t d : ℕ} {W : Space m}

/-- Distinct maximal allowed spaces at exact defect t, including t = 0. -/
def family (m t : ℕ) : Finset (Space m) :=
  (Correction.pool false m).filter (fun W => finrank ℝ W + t = m ∧
    (accepted W).card = 2 ^ finrank ℝ W)

theorem mem_family :
    W ∈ family m t ↔ ∃ (k : ℕ) (C : SignedCopy m k), k + t = m ∧ C.space = W := by
  rw [family, mem_filter, Correction.mem_sign_pool]
  constructor
  · rintro ⟨-, hd, he⟩
    obtain ⟨C, hC⟩ := (maximal_iff W).mp he
    exact ⟨_, C, hd, hC⟩
  · rintro ⟨k, C, hd, rfl⟩
    rw [C.dim, C.card]
    exact ⟨C.span_eq, hd, rfl⟩

theorem family_succ (m d : ℕ) : family m (d+1) = Correction.copies m d := rfl

theorem family_empty (h : m < t) : family m t = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro W hw
  obtain ⟨k, C, hk, -⟩ := mem_family.mp hw
  omega

/-- Sum any sign-independent function of the partition over all labelled
spaces of the specified defect. The partition and relative signs are
recovered from the space, so each summand is counted exactly once. -/
theorem sum_family {R : Type*} [AddCommMonoid R] (hd : k + t = m)
    (f : Space m → R) (g : (Fin m → Fin m) → R)
    (hf : ∀ (P : Fin m → Fin m) (hP : P ∈ partitions m k)
      (b : Fin m → Bool) (hb : b ∈ orientations P), f (copies hP hb).space = g P) :
    ∑ W ∈ family m t, f W = 2 ^ t • ∑ P ∈ partitions m k, g P := by
  have hsum : ∑ z ∈ (partitions m k).sigma orientations, g z.1 = ∑ W ∈ family m t, f W := by
    refine sum_bij (fun z hz => (copies (mem_sigma.mp hz).1 (mem_sigma.mp hz).2).space)
      ?_ ?_ ?_ ?_
    · intro z hz
      exact mem_family.mpr ⟨k, _, hd, rfl⟩
    · intro z hz w hw he
      obtain ⟨hp, hb⟩ := copies_injective (mem_sigma.mp hz).1 (mem_sigma.mp hz).2
        (mem_sigma.mp hw).1 (mem_sigma.mp hw).2 he
      exact Sigma.ext hp (heq_of_eq hb)
    · intro W hw
      obtain ⟨l, C, hl, rfl⟩ := mem_family.mp hw
      have : l = k := by omega
      subst l
      exact ⟨⟨least C, relative C⟩, mem_sigma.mpr ⟨least_mem C, relative_mem C⟩, canonical C⟩
    · exact fun z hz => (hf _ _ _ _).symm
  rw [← hsum, sum_sigma, ← sum_nsmul]
  refine sum_congr rfl (fun P hP => ?_)
  change (∑ _ ∈ orientations P, g P) = _
  rw [sum_const, card_orientations hP, show m - k = t by omega]

/-- The near-diagonal signed Stirling number A_t, zero for impossible indices. -/
def A (t m : ℕ) : ℕ :=
  if t ≤ m then 2 ^ t * Nat.stirlingSecond m (m - t) else 0

theorem card_family (m t : ℕ) : (family m t).card = A t m := by
  by_cases ht : t ≤ m
  · have h := sum_family (Nat.sub_add_cancel ht) (fun _ => (1 : ℕ)) (fun _ => 1)
      (fun _ _ _ _ => rfl)
    simpa [A, ht, card_partitions] using h
  · rw [family_empty (by omega), card_empty, A, ite_eq_right ht]

theorem card_copies (m d : ℕ) : (Correction.copies m d).card = A (d+1) m :=
  card_family m (d+1)

/-- Each factor is evaluated once per block, at its cardinality. -/
def weight (f : ℕ → ℕ) (P : Fin m → Fin m) : ℕ :=
  ∏ i ∈ univ.image P, f (univ.filter (fun j => P j = i)).card

theorem product_eq_weight (hP : P ∈ partitions m k) (hb : b ∈ orientations P) (f : ℕ → ℕ) :
    ∏ j, f ((copies hP hb).size j) = weight f P := by
  let C := copies hP hb
  have hr (i : Fin m) : C.rep (C.block i) = P i := rep_block hP hb i
  have hi : Injective C.rep := LeftInverse.injective (show LeftInverse C.block C.rep from C.block_rep)
  refine prod_bij (fun j _ => C.rep j) ?_ (fun _ _ _ _ h => hi h) ?_ ?_
  · intro j _
    exact (reps hP j).property
  · intro i hi
    obtain ⟨i, -, rfl⟩ := mem_image.mp hi
    exact ⟨C.block i, mem_univ _, hr i⟩
  · intro j _
    have he (i : Fin m) : P i = C.rep j ↔ C.block i = j := by rw [← hr i, hi.eq_iff]
    change f (C.size j) = _
    rw [SignedCopy.size, Fintype.card_subtype]
    simp only [he]

/-- The weighted Stirling count S_* in the sign incidence formula. -/
def Sstar (m k : ℕ) : ℕ :=
  ∑ P ∈ partitions m k, weight (fun l => 2 ^ l - 1) P

/-- Total strict incidences I_d, zero for impossible indices. -/
def I (d m : ℕ) : ℕ :=
  if d + 1 ≤ m then
    2 ^ d * (Sstar m (m - (d+1)) - Nat.stirlingSecond m (m - (d+1))) else 0

theorem weighted_sum (hd : k + t = m) :
    2 * (∑ W ∈ family m t, Correction.r W) + (family m t).card = 2 ^ t * Sstar m k := by
  have he := sum_family hd (fun W => 2 * Correction.r W + 1) (weight (fun l => 2 ^ l - 1))
    (fun P hP b hb => by
      rw [Correction.r_copy, SignedCopy.card_incident]
      exact product_eq_weight hP hb (fun l => 2 ^ l - 1))
  simpa only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one, Sstar] using he

theorem sum_r (m d : ℕ) :
    (∑ W ∈ Correction.copies m d, Correction.r W) = I d m := by
  rw [← family_succ, I]
  by_cases hd : d + 1 ≤ m
  · rw [ite_eq_left hd]
    have he := weighted_sum (Nat.sub_add_cancel hd)
    rw [card_family, A, ite_eq_left hd] at he
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← mul_assoc, ← pow_succ', Nat.mul_sub]
    exact Nat.eq_sub_of_add_eq he
  · rw [ite_eq_right hd, family_empty (by omega), sum_empty]

end FiniteMath.Boundary.Expansion.Partition
end
