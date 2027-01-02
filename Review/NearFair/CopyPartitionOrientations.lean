module

public import Review.NearFair.CopyPartitionMass
public import Review.NearFair.CircuitMoments

@[expose] public section

/-!
# Exact unsigned/signed decomposition of canonical partitions

Each unsigned level-k partition has exactly 2^k orientations. For every
column exactly one orientation holds. This supplies an exact first-moment
decomposition and the fair-law minimum without asymptotic assumptions.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

abbrev UnsignedCopyPartition (n : ℕ) :=
  {r : Fin n → Fin n // (∀ i, r (r i) = r i) ∧ (∀ i, r i ≤ i)}

def unsignedCopyDefect {n : ℕ} (r : UnsignedCopyPartition n) : ℕ :=
  (univ.filter (fun i => r.val i ≠ i)).card

abbrev UnsignedCopyLevelLabel (n k : ℕ) := {r : UnsignedCopyPartition n // unsignedCopyDefect r = k}

abbrev UnsignedNonroot {n : ℕ} (r : UnsignedCopyPartition n) := {i // r.val i ≠ i}

def signedCopyPartition {n : ℕ} (r : UnsignedCopyPartition n) (σ : UnsignedNonroot r → Bool) :
    CopyPartition n :=
  ⟨(r.val, fun i => if hi : r.val i ≠ i then σ ⟨i, hi⟩ else false),
    r.property.1, r.property.2, fun i hi => by
      change r.val i = i at hi
      simp only [hi, ne_eq, not_true_eq_false, dite_false]⟩

theorem signedCopyPartition_defect {n : ℕ} (r : UnsignedCopyPartition n)
    (σ : UnsignedNonroot r → Bool) : copyDefect (signedCopyPartition r σ) = unsignedCopyDefect r := rfl

def signedCopyLevel {n k : ℕ} (r : UnsignedCopyLevelLabel n k)
    (σ : UnsignedNonroot r.val → Bool) : CopyLevelLabel n k :=
  ⟨signedCopyPartition r.val σ, (signedCopyPartition_defect r.val σ).trans r.property⟩

def unsignedCopyOf {n : ℕ} (l : CopyPartition n) : UnsignedCopyPartition n :=
  ⟨copyParent l, copyParent_idempotent l, copyParent_le l⟩

def unsignedCopyLevelOf {n k : ℕ} (l : CopyLevelLabel n k) : UnsignedCopyLevelLabel n k :=
  ⟨unsignedCopyOf l.val, l.property⟩

def copyLevelOrientationMap {n k : ℕ} :
    (Σ r : UnsignedCopyLevelLabel n k, UnsignedNonroot r.val → Bool) → CopyLevelLabel n k :=
  fun x => signedCopyLevel x.1 x.2

theorem copyLevelOrientationMap_injective {n k : ℕ} :
    Function.Injective (copyLevelOrientationMap (n := n) (k := k)) := by
  rintro ⟨r, σ⟩ ⟨r', τ⟩ he
  have hp := congrArg (fun l : CopyLevelLabel n k => copyParent l.val) he
  change r.val.val = r'.val.val at hp
  have hr : r = r' := Subtype.ext (Subtype.ext hp)
  subst r'
  apply congrArg (fun f : UnsignedNonroot r.val → Bool =>
    (⟨r, f⟩ : Σ t : UnsignedCopyLevelLabel n k, UnsignedNonroot t.val → Bool))
  funext i
  have hs := congrFun (congrArg (fun l : CopyLevelLabel n k => copyOrientation l.val) he) i
  change (if hi : r.val.val i ≠ i then σ ⟨i, hi⟩ else false) =
    (if hi : r.val.val i ≠ i then τ ⟨i, hi⟩ else false) at hs
  simpa only [dite_eq_left i.property] using hs

theorem copyLevelOrientationMap_surjective {n k : ℕ} :
    Function.Surjective (copyLevelOrientationMap (n := n) (k := k)) := by
  intro l
  let r := unsignedCopyLevelOf l
  let σ : UnsignedNonroot r.val → Bool := fun i => copyOrientation l.val i
  refine ⟨⟨r, σ⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · funext i
    change (if hi : copyParent l.val i ≠ i then copyOrientation l.val i else false) = copyOrientation l.val i
    by_cases hi : copyParent l.val i ≠ i
    · simp [hi]
    · have hroot : copyParent l.val i = i := not_not.mp hi
      simp [hi, copyOrientation_root l.val i hroot]

def copyLevelOrientationEquiv (n k : ℕ) :
    (Σ r : UnsignedCopyLevelLabel n k, UnsignedNonroot r.val → Bool) ≃ CopyLevelLabel n k :=
  Equiv.ofBijective copyLevelOrientationMap
    ⟨copyLevelOrientationMap_injective, copyLevelOrientationMap_surjective⟩

theorem card_unsignedNonroot {n : ℕ} (r : UnsignedCopyPartition n) :
    Fintype.card (UnsignedNonroot r) = unsignedCopyDefect r := by
  rw [Fintype.card_subtype]
  rfl

theorem card_copyLevelLabel_eq (n k : ℕ) :
    Fintype.card (CopyLevelLabel n k) = 2 ^ k * Fintype.card (UnsignedCopyLevelLabel n k) := by
  rw [← Fintype.card_congr (copyLevelOrientationEquiv n k), Fintype.card_sigma]
  simp_rw [Fintype.card_fun, Fintype.card_bool, card_unsignedNonroot]
  have hdef (r : UnsignedCopyLevelLabel n k) : unsignedCopyDefect r.val = k := r.property
  simp_rw [hdef]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  simp [mul_comm]

def observedCopyOrientation {n : ℕ} (r : UnsignedCopyPartition n) (x : Fin n → Bool)
    (i : UnsignedNonroot r) : Bool := xor (x i) (x (r.val i))

theorem signedCopyPartition_pattern_iff {n : ℕ} (r : UnsignedCopyPartition n)
    (σ : UnsignedNonroot r → Bool) (x : Fin n → Bool) :
    copyPartitionPattern (signedCopyPartition r σ) x ↔ σ = observedCopyOrientation r x := by
  constructor
  · intro hx
    funext i
    have hi := hx i
    change x i = xor (if h : r.val i ≠ i then σ ⟨i, h⟩ else false) (x (r.val i)) at hi
    rw [dite_eq_left i.property] at hi
    change σ i = xor (x i) (x (r.val i))
    cases h₁ : σ i <;> cases h₂ : x i <;> cases h₃ : x (r.val i) <;>
      simp_all
  · rintro rfl i
    change x i = xor (if h : r.val i ≠ i then observedCopyOrientation r x ⟨i, h⟩ else false) (x (r.val i))
    by_cases hi : r.val i ≠ i
    · simp [hi, observedCopyOrientation]
    · have hroot : r.val i = i := not_not.mp hi
      simp [hroot]

theorem signedCopyPartition_mass_sum {n : ℕ} (p : ℝ) (r : UnsignedCopyPartition n) :
    (∑ σ : UnsignedNonroot r → Bool, columnMass p (copyPartitionPattern (signedCopyPartition r σ))) = 1 := by
  have hσ (x : Fin n → Bool) :
      (∑ σ : UnsignedNonroot r → Bool, ind (σ = observedCopyOrientation r x)) = 1 := by
    rw [Finset.sum_eq_single (observedCopyOrientation r x)]
    · simp [ind]
    · intro σ _ hne
      simp [ind, hne]
    · intro hnot
      exact (hnot (mem_univ _)).elim
  unfold columnMass prob
  rw [sum_comm]
  simp_rw [← mul_sum, signedCopyPartition_pattern_iff]
  simp_rw [hσ, mul_one]
  exact Reduction.sum_bernVec p (Fin n)

theorem signedCopyLevel_power_lower {n k c : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : UnsignedCopyLevelLabel n k) :
    (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k * c) ≤
      ∑ σ : UnsignedNonroot r.val → Bool,
        columnMass p (copyPartitionPattern (signedCopyPartition r.val σ)) ^ c := by
  have hc : Fintype.card (UnsignedNonroot r.val → Bool) = 2 ^ k := by
    rw [Fintype.card_fun, Fintype.card_bool, card_unsignedNonroot, r.property]
  have h := orientation_power_sum_lower
    (fun σ : UnsignedNonroot r.val → Bool => columnMass p (copyPartitionPattern (signedCopyPartition r.val σ)))
    (fun _ => prob_nonneg (isLaw_bernVec hp0 hp1 (Fin n)).nonneg _) ((1 / 2 : ℝ) ^ k)
    (by rw [signedCopyPartition_mass_sum, hc]; push_cast; rw [← mul_pow]; norm_num) c
  simpa only [hc, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] using h

end

end NearFair
