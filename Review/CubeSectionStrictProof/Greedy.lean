module

public import Review.CubeSectionStrictProof.Fresh

@[expose] public section
/-! # Selecting tests with at least two fresh inputs -/

noncomputable section
namespace CubeStrict
open Finset
open scoped Classical

variable {ι J : Type*} [Fintype ι]

/-- The test `j` at `x`. -/
def pass (a : J → ι → ℝ) (b : J → ℝ) (j : J) (x : Finset ι) : Prop :=
  b j + ∑ i ∈ x, a j i = 0 ∨ b j + ∑ i ∈ x, a j i = 1

def supp (a : J → ι → ℝ) (j : J) : Finset ι := univ.filter fun i => a j i ≠ 0

lemma mem_supp {a : J → ι → ℝ} {j : J} {i : ι} : i ∈ supp a j ↔ a j i ≠ 0 := by simp [supp]

/-- The solutions of the tests in `T`. -/
def sols (a : J → ι → ℝ) (b : J → ℝ) (T : Finset J) : Finset (Finset ι) :=
  univ.filter fun x => ∀ j ∈ T, pass a b j x

lemma mem_sols {a : J → ι → ℝ} {b : J → ℝ} {T : Finset J} {x : Finset ι} :
    x ∈ sols a b T ↔ ∀ j ∈ T, pass a b j x := by simp [sols]

lemma sols_anti (a : J → ι → ℝ) (b : J → ℝ) {S T : Finset J} (h : S ⊆ T) :
    sols a b T ⊆ sols a b S := fun _ hx => mem_sols.mpr fun j hj => mem_sols.mp hx j (h hj)

lemma pass_inter (a : J → ι → ℝ) (b : J → ℝ) (j : J) (x : Finset ι) :
    pass a b j x ↔ pass a b j (x ∩ supp a j) := by
  have h1 : ∑ i ∈ x, a j i = ∑ i ∈ x ∩ supp a j, a j i := by
    refine (sum_subset inter_subset_left fun i hi hi' => ?_).symm
    by_contra h0
    exact hi' (mem_inter.mpr ⟨hi, mem_supp.mpr h0⟩)
  unfold pass; rw [h1]

lemma pass_local (a : J → ι → ℝ) (b : J → ℝ) {H : Finset ι} {j : J} (h : supp a j ⊆ H)
    {x y : Finset ι} (hxy : x ∩ H = y ∩ H) : pass a b j x ↔ pass a b j y := by
  rw [pass_inter, pass_inter a b j y]
  have : ∀ x : Finset ι, x ∩ supp a j = (x ∩ H) ∩ supp a j := by
    intro x; rw [inter_assoc, inter_eq_right.mpr h]
  rw [this x, this y, hxy]

/-- The conditional bound: a test with the fresh inputs `D`. -/
lemma fresh_cut (a : J → ι → ℝ) (b : J → ℝ) (H : Finset ι) (j : J)
    (P : Finset ι → Prop) (hP : ∀ x y, x ∩ H = y ∩ H → (P x ↔ P y)) :
    2^#(supp a j \ H) * #((univ : Finset (Finset ι)).filter fun x => P x ∧ pass a b j x) ≤
      (#(supp a j \ H) + 1).choose ((#(supp a j \ H) + 1)/2) *
        #((univ : Finset (Finset ι)).filter P) := by
  set D := supp a j \ H with hD
  have hDH : Disjoint D H := sdiff_disjoint
  have hDc : ∀ z : Finset ι, Disjoint z D →
      #(D.powerset.filter fun y => pass a b j (z ∪ y)) ≤ (#D+1).choose ((#D+1)/2) := by
    intro z hz
    have h := pass_card (fun i : D => a j i) (fun i => mem_supp.mp (mem_sdiff.mp i.2).1)
      (b j + ∑ i ∈ z, a j i)
    rw [Fintype.card_coe] at h
    refine le_trans ?_ h
    refine card_le_card_of_injOn (fun y => (D.attach.filter fun i : D => (i:ι) ∈ y : Finset D)) ?_ ?_
    · intro y hy
      obtain ⟨hy, hp⟩ := mem_filter.mp hy
      have hs : ∑ i ∈ D.attach.filter (fun i : D => (i:ι) ∈ y), a j i = ∑ i ∈ y, a j i := by
        rw [sum_filter, sum_attach D (fun i => if i ∈ y then a j i else 0), ← sum_filter,
          filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hy)]
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [hs, add_assoc, ← sum_union (hz.mono_right (mem_powerset.mp hy))]
      exact hp
    · intro y hy y' hy' h
      replace hy := mem_powerset.mp (mem_filter.mp hy).1
      replace hy' := mem_powerset.mp (mem_filter.mp hy').1
      ext i
      by_cases hi : i ∈ D
      · have := congrArg ((⟨i, hi⟩ : D) ∈ ·) h
        simpa using this
      · exact ⟨fun h => absurd (hy h) hi, fun h => absurd (hy' h) hi⟩
  have hPz : ∀ z y : Finset ι, y ∈ D.powerset → (P (z ∪ y) ↔ P z) := by
    intro z y hy
    apply hP
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp
      (hDH.mono_left (mem_powerset.mp hy)), union_empty]
  rw [card_filter, card_filter, CubeRate.sum_split_univ D, CubeRate.sum_split_univ D, mul_sum, mul_sum]
  refine sum_le_sum fun z hz => ?_
  have hzD : Disjoint z D := by
    rw [disjoint_left]; intro i hi; exact mem_compl.mp (mem_powerset.mp hz hi)
  by_cases hp : P z
  · have h1 : ∑ y ∈ D.powerset, (if P (z ∪ y) ∧ pass a b j (z ∪ y) then 1 else 0) =
        #(D.powerset.filter fun y => pass a b j (z ∪ y)) := by
      rw [card_filter]
      exact sum_congr rfl fun y hy => by simp [(hPz z y hy).mpr hp]
    have h2 : ∑ y ∈ D.powerset, (if P (z ∪ y) then 1 else 0) = 2^#D := by
      rw [← card_powerset, card_eq_sum_ones]
      exact sum_congr rfl fun y hy => by simp [(hPz z y hy).mpr hp]
    rw [h1, h2, mul_comm]
    exact Nat.mul_le_mul_right _ (hDc z hzD)
  · rw [sum_eq_zero fun y hy => by simp [mt (hPz z y hy).mp hp]]
    simp

lemma fresh_cut' (a : J → ι → ℝ) (b : J → ℝ) (H : Finset ι) (j : J) {A B : Finset (Finset ι)}
    (hP : ∀ x y, x ∩ H = y ∩ H → (x ∈ A ↔ y ∈ A)) (hB : ∀ x, x ∈ B ↔ x ∈ A ∧ pass a b j x) :
    2^#(supp a j \ H) * #B ≤ (#(supp a j \ H) + 1).choose ((#(supp a j \ H) + 1)/2) * #A := by
  have h := fresh_cut a b H j (· ∈ A) hP
  have h1 : B = univ.filter fun x => x ∈ A ∧ pass a b j x := by ext x; simp [hB]
  have h2 : A = univ.filter fun x => x ∈ A := by ext x; simp
  rw [h1]; conv_rhs => rw [h2]
  convert h

/-- The selected tests `S` with their inputs `H`: the density is at most `(1 + #H/4)^(-1/2)`. -/
structure Stage (a : J → ι → ℝ) (b : J → ℝ) (H : Finset ι) (S : Finset J) : Prop where
  sub : ∀ j ∈ S, supp a j ⊆ H
  two : 2 * #S ≤ #H
  dens : #(sols a b S)^2 * (4 + #H) ≤ 4 * (2^Fintype.card ι)^2

lemma Stage.zero (a : J → ι → ℝ) (b : J → ℝ) : Stage a b ∅ ∅ := by
  refine ⟨by simp, by simp, ?_⟩
  have : #(sols a b ∅) = 2^Fintype.card ι := by simp [sols]
  rw [this]; simp; omega

lemma Stage.step {a : J → ι → ℝ} {b : J → ℝ} {H : Finset ι} {S : Finset J} (h : Stage a b H S)
    {j : J} (hj : 2 ≤ #(supp a j \ H)) : Stage a b (H ∪ supp a j) (insert j S) ∧ #H < #(H ∪ supp a j) := by
  have hc : #(H ∪ supp a j) = #H + #(supp a j \ H) := by
    rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
  refine ⟨⟨?_, ?_, ?_⟩, by omega⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact subset_union_right
    · exact (h.sub i hi).trans subset_union_left
  · have := card_insert_le j S
    have := h.two
    omega
  · have h1 := fresh_cut' a b H j (A := sols a b S) (B := sols a b (insert j S))
      (fun x y hxy => by
        rw [mem_sols, mem_sols]
        exact forall₂_congr fun i hi => pass_local a b (h.sub i hi) hxy)
      (fun x => by simp [mem_sols, and_comm])
    have h2 := choose_sq _ hj
    have h3 := h.dens
    rw [hc]
    set m := #(supp a j \ H)
    set C := (m+1).choose ((m+1)/2)
    set c := #(sols a b S)
    set c' := #(sols a b (insert j S))
    set n := #H
    set K := 2^Fintype.card ι
    have h4 : (2^m)^2 = 4^m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    refine le_of_mul_le_mul_left (a := 4 * 4^m) ?_ (by positivity)
    calc 4 * 4^m * (c'^2 * (4 + (n+m))) = (2^m*c')^2 * (4*(4+(n+m))) := by rw [← h4]; ring
      _ ≤ (C*c)^2 * ((4+n)*(4+m)) := Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) (by nlinarith)
      _ = (C^2 * (4+m)) * (c^2*(4+n)) := by ring
      _ ≤ (4*4^m) * (4*K^2) := Nat.mul_le_mul h2 h3

/-- Either few tests expose more than `H₀` inputs, or at most `H₀` inputs leave at most one fresh
input in every test. -/
lemma greedy (a : J → ι → ℝ) (b : J → ℝ) (H₀ : ℕ) :
    (∃ H S, Stage a b H S ∧ H₀ < #H ∧ #S ≤ H₀/2 + 1) ∨
    ∃ H S, Stage a b H S ∧ #H ≤ H₀ ∧ ∀ j, #(supp a j \ H) ≤ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have : ∀ t : ℕ, ∃ H S, Stage a b H S ∧ #H ≤ H₀ ∧ t ≤ #H := by
    intro t
    induction t with
    | zero => exact ⟨∅, ∅, Stage.zero a b, by simp, by simp⟩
    | succ t ih =>
      obtain ⟨H, S, hS, hH, ht⟩ := ih
      obtain ⟨j, hj⟩ := h2 H S hS hH
      obtain ⟨h3, h4⟩ := hS.step (j := j) (by omega)
      refine ⟨_, _, h3, ?_, by omega⟩
      by_contra hlt
      have := h1 _ _ h3 (by omega)
      have h5 := card_insert_le j S
      have h6 := hS.two
      omega
  obtain ⟨H, S, _, h3, h4⟩ := this (H₀+1)
  omega

end CubeStrict
