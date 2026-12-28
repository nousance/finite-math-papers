module

public import Review.CubeSectionProof.PackAxes

@[expose] public section
/-!
# Packing representatives on the omitted coordinates

All inputs below are subsets of X. If a collection of real affine
tests is constant on Z and distinguishes representatives by integer
differences with at least one unit difference per pair, we obtain a
cardinality bound without a rank calculation.
-/
noncomputable section
namespace CubeSections.Packing
open Finset
open scoped Classical

variable {ι : Type*} [DecidableEq ι] {X U : Finset ι} {Z : Finset (Finset ι)}

namespace Axes

def entry (x : Finset ι) (i : ι) : ℕ := if i ∈ x then 1 else 0

def correction (p : Axes X U Z) (x : Finset ι) (j : ι) :=
  if j ∈ x then p.lo j else p.hi j

def adjusted (p : Axes X U Z) (x : Finset ι) (i : ι) :=
  entry x i + ∑ j ∈ U, entry (p.correction x j) i

variable (p : Axes X U Z)

lemma adjusted_bound (x : Finset ι) (i : ι) : p.adjusted x i ≤ #U+1 := by
  have h (y : Finset ι) : entry y i ≤ 1 := by unfold entry; split <;> decide
  have hs := sum_le_card_nsmul U (fun j => entry (p.correction x j) i) 1 (fun _ _ => h _)
  rw [smul_eq_mul,mul_one] at hs
  unfold adjusted
  exact (Nat.add_le_add (h x) hs).trans (Nat.add_comm ..).le

lemma fixed (x y : Finset ι) {i : ι} (hi : i ∈ U) : p.adjusted x i = p.adjusted y i := by
  have one (z : Finset ι) : entry z i + entry (p.correction z i) i = 1 := by
    by_cases hz : i ∈ z <;> simp [entry,correction,hz,p.low i hi,p.high i hi]
  have eq : (∑ j ∈ U.erase i, entry (p.correction x j) i) =
      ∑ j ∈ U.erase i, entry (p.correction y j) i := by
    apply sum_congr rfl
    intro j hj
    have he := p.agree j (mem_erase.mp hj).2 i hi (mem_erase.mp hj).1.symm
    by_cases hx : j ∈ x <;> by_cases hy : j ∈ y <;> simp [correction,entry,hx,hy,he]
  unfold adjusted
  rw [← add_sum_erase _ _ hi,← add_sum_erase U (fun j => entry (p.correction y j) i) hi,
    ← add_assoc,← add_assoc,one,one,eq]

lemma correct_good (x : Finset ι) {i : ι} (hi : i ∈ U) : p.correction x i ∈ Z := by
  unfold correction
  split
  · exact (p.good i hi).1
  · exact (p.good i hi).2

private lemma dot_entry (a : ι → ℝ) {x : Finset ι} (hx : x ⊆ X) :
    eval X a (entry x) = ∑ i ∈ x, a i := by
  have he : X.filter (· ∈ x) = x := by ext; simp [and_iff_right_iff_imp]; exact fun h => hx h
  rw [← he]
  simp only [eval,entry,mem_filter,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    mul_ite,mul_one,mul_zero,← sum_filter]
  congr 1
  ext
  simp

private lemma dot (a : ι → ℝ) (hZ : Z ⊆ X.powerset) {x : Finset ι} (hx : x ⊆ X) :
    eval X a (p.adjusted x) = (∑ i ∈ x, a i) +
      ∑ j ∈ U, ∑ i ∈ p.correction x j, a i := by
  simp only [eval,adjusted,Nat.cast_add,Nat.cast_sum,mul_add,Finset.mul_sum,sum_add_distrib]
  congr 1
  · exact dot_entry a hx
  rw [sum_comm]
  exact sum_congr rfl fun j hj => dot_entry a (mem_powerset.mp (hZ (p.correct_good x hj)))

theorem difference (hZ : Z ⊆ X.powerset) (a : ι → ℝ)
    (hz : ∀ x ∈ Z, ∀ y ∈ Z, (∑ i ∈ x, a i) = ∑ i ∈ y, a i)
    {x y : Finset ι} (hx : x ⊆ X) (hy : y ⊆ X) :
    eval (X \ U) a (p.adjusted x) - eval (X \ U) a (p.adjusted y) =
      (∑ i ∈ x, a i) - ∑ i ∈ y, a i := by
  have split (z : Finset ι) : eval (X \ U) a (p.adjusted z) + eval U a (p.adjusted z) =
      eval X a (p.adjusted z) := sum_sdiff p.inside
  have he : eval U a (p.adjusted x) = eval U a (p.adjusted y) :=
    sum_congr rfl fun i hi => by rw [p.fixed x y hi]
  have hg : (∑ j ∈ U, ∑ i ∈ p.correction x j, a i) =
      ∑ j ∈ U, ∑ i ∈ p.correction y j, a i :=
    sum_congr rfl fun _ hi => hz _ (p.correct_good x hi) _ (p.correct_good y hi)
  have h1 := split x
  have h2 := split y
  rw [p.dot _ hZ hx,he,hg] at h1
  rw [p.dot _ hZ hy] at h2
  linarith

end Axes
/-- Only integer *values of differences* are required. -/
theorem count {α : Type*} [Fintype α] (f : α → Finset ι) (hf : ∀ x, f x ⊆ X)
    (hZ : Z ⊆ X.powerset) {d : ℕ} (hs : 2^#X < #Z*2^(d+1))
    (sep : ∀ x y, x ≠ y → ∃ a : ι → ℝ,
      (∀ u ∈ Z, ∀ v ∈ Z, (∑ i ∈ u, a i) = ∑ i ∈ v, a i) ∧
      (∀ u v, ∃ z : ℤ, (∑ i ∈ f u, a i) - (∑ i ∈ f v, a i) = z) ∧
      ((∑ i ∈ f x, a i) - (∑ i ∈ f y, a i) = 1 ∨
       (∑ i ∈ f x, a i) - (∑ i ∈ f y, a i) = -1)) :
    Fintype.card α ≤ 2^d := by
  obtain ⟨U,⟨p⟩⟩ := axes hZ
  have hh := hs.trans_le (Nat.mul_le_mul_right _ p.enough)
  rw [← pow_add] at hh
  have hl : #(X \ U) ≤ d := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
    rw [card_sdiff_of_subset p.inside]
    omega
  apply le_trans _ (Nat.pow_le_pow_right (by decide) hl)
  apply card_bound (Nat.succ_pos #U) (v := fun x => p.adjusted (f x))
    (fun _ _ _ => p.adjusted_bound _ _)
  intro x y hn
  obtain ⟨a,hz,hi,hp⟩ := sep x y hn
  refine ⟨a,fun u v => ?_,?_⟩
  · dsimp only
    rw [p.difference hZ a hz (hf _) (hf _)]
    exact hi u v
  · dsimp only
    rw [p.difference hZ a hz (hf _) (hf _)]
    exact hp

end CubeSections.Packing
