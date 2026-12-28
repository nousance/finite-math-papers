module

public import Review.CubeSectionRateProof.FewForms

@[expose] public section
/-! # Exposing controls -/

noncomputable section
namespace CubeRate
open Finset Module
open scoped Classical
set_option linter.unusedSectionVars false

variable {ι J : Type*} [Fintype ι]

/-- Independent equations on the coordinates in `D` keep at most the proportion `2^(-#T)`. -/
lemma cube_codim (a : J → ι → ℚ) (T : Finset J) (u : J → ℚ) {D : Finset ι} (h : Full a T D) :
    #(D.powerset.filter fun x => ∀ t ∈ T, ∑ i ∈ x, a t i = u t) * 2^#T ≤ 2^#D := by
  obtain ⟨E, hE, hEc, hEf⟩ := h.block
  have hli := hEf.columns hEc
  rw [Fintype.linearIndependent_iff] at hli
  have h1 : #(D.powerset.filter fun x => ∀ t ∈ T, ∑ i ∈ x, a t i = u t) ≤ #(D \ E).powerset := by
    refine card_le_card_of_injOn (fun x => x \ E) ?_ ?_
    · intro x hx
      exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hx).1) le_rfl)
    · intro x hx y hy hxy
      dsimp only at hxy
      replace hx := (mem_filter.mp hx).2
      replace hy := (mem_filter.mp hy).2
      have hz := hli (fun i => (if (i:ι) ∈ x then 1 else 0) - (if (i:ι) ∈ y then 1 else 0)) (by
        ext t
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col]
        rw [sum_coe_sort E (fun i => ((if i ∈ x then (1:ℚ) else 0) - (if i ∈ y then 1 else 0)) * a t i)]
        have h2 : ∀ z : Finset ι, ∑ i ∈ E, (if i ∈ z then (1:ℚ) else 0) * a t i =
            ∑ i ∈ z, a t i - ∑ i ∈ z \ E, a t i := by
          intro z
          have : ∑ i ∈ z, a t i = ∑ i ∈ z \ E, a t i + ∑ i ∈ z ∩ E, a t i := by
            rw [← sum_union (disjoint_sdiff_inter z E), sdiff_union_inter]
          rw [this, add_sub_cancel_left, inter_comm, ← filter_mem_eq_inter, sum_filter]
          exact sum_congr rfl fun i _ => by split_ifs <;> simp
        simp_rw [sub_mul, sum_sub_distrib, h2]
        rw [hx t t.2, hy t t.2, hxy, sub_self])
      ext i
      by_cases hi : i ∈ E
      · have := hz ⟨i, hi⟩
        by_cases h3 : i ∈ x <;> by_cases h4 : i ∈ y <;> simp_all
      · have := congrArg (i ∈ ·) hxy
        simpa [hi] using this
  calc _ ≤ #(D \ E).powerset * 2^#T := Nat.mul_le_mul_right _ h1
    _ = 2^(#(D \ E) + #E) := by rw [card_powerset, hEc, pow_add]
    _ = 2^#D := by rw [card_sdiff_add_card_eq_card hE]

/-- Split a sum over subsets of `A` at a subset `D` of `A`. -/
lemma sum_split {M : Type*} [AddCommMonoid M] {A D : Finset ι} (hD : D ⊆ A) (f : Finset ι → M) :
    ∑ x ∈ A.powerset, f x = ∑ z ∈ (A \ D).powerset, ∑ y ∈ D.powerset, f (z ∪ y) := by
  rw [← sum_product']
  refine sum_nbij' (fun x => (x \ D, x ∩ D)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_product.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hx) le_rfl),
      mem_powerset.mpr inter_subset_right⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp h1).trans sdiff_subset)
      ((mem_powerset.mp h2).trans hD))
  · intro x _
    exact sdiff_union_inter x D
  · rintro ⟨z, y⟩ hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    replace h1 := mem_powerset.mp h1
    replace h2 := mem_powerset.mp h2
    dsimp only at h1 h2
    ext i
    · simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd (h2 h) h'
      · exact fun h => ⟨Or.inl h, (mem_sdiff.mp (h1 h)).2⟩
    · simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd h' (mem_sdiff.mp (h1 h)).2
        · exact h
      · exact fun h => ⟨Or.inr h, h2 h⟩
  · intro x _
    rw [sdiff_union_inter]

lemma sum_split_univ {M : Type*} [AddCommMonoid M] (D : Finset ι) (f : Finset ι → M) :
    ∑ x : Finset ι, f x = ∑ z ∈ Dᶜ.powerset, ∑ y ∈ D.powerset, f (z ∪ y) := by
  rw [← powerset_univ, sum_split (subset_univ D), compl_eq_univ_sdiff]

/-- The test `j` at `x`. -/
def pass (a : J → ι → ℚ) (b : J → ℚ) (j : J) (x : Finset ι) : Prop :=
  b j + ∑ i ∈ x, a j i = 0 ∨ b j + ∑ i ∈ x, a j i = 1

/-- A test with a fresh coefficient other than `±1`, or with two fresh inputs. -/
def Bad (a : J → ι → ℚ) (H : Finset ι) (j : J) : Prop :=
  ∃ i ∉ H, a j i ≠ 0 ∧ ((a j i ≠ 1 ∧ a j i ≠ -1) ∨ ∃ l ∉ H, l ≠ i ∧ a j l ≠ 0)

def supp (a : J → ι → ℚ) (j : J) : Finset ι := univ.filter fun i => a j i ≠ 0

lemma bad_cut (a : J → ι → ℚ) (b : J → ℚ) {H : Finset ι} {j : J} (h : Bad a H j)
    (P : Finset ι → Prop) (hP : ∀ x y, x ∩ H = y ∩ H → (P x ↔ P y)) :
    4 * #((univ : Finset (Finset ι)).filter fun x => P x ∧ pass a b j x) ≤
      3 * #((univ : Finset (Finset ι)).filter P) := by
  obtain ⟨D, hD, hDc⟩ : ∃ D : Finset ι, Disjoint D H ∧ ∀ z : Finset ι, Disjoint z D →
      4 * #(D.powerset.filter fun y => pass a b j (z ∪ y)) ≤ 3 * 2^#D := by
    obtain ⟨i, hi, h0, h | ⟨l, hl, hli, h1⟩⟩ := h
    · refine ⟨{i}, by simpa using hi, fun z hz => ?_⟩
      have hz' : i ∉ z := by simpa using hz
      have : #(({i} : Finset ι).powerset.filter fun y => pass a b j (z ∪ y)) ≤ 1 := by
        rw [card_le_one]
        intro y hy y' hy'
        obtain ⟨hy, h2⟩ := mem_filter.mp hy
        obtain ⟨hy', h3⟩ := mem_filter.mp hy'
        rw [mem_powerset, subset_singleton_iff] at hy hy'
        have hs : ∑ x ∈ z ∪ {i}, a j x = ∑ x ∈ z, a j x + a j i := by
          rw [sum_union hz, sum_singleton]
        rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl <;> try rfl
        all_goals
          exfalso
          simp only [pass, union_empty, hs] at h2 h3
          rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
            first
              | exact h0 (by linarith)
              | exact h.1 (by linarith)
              | exact h.2 (by linarith)
      rw [card_singleton]; omega
    · refine ⟨{i, l}, ?_, fun z hz => ?_⟩
      · rw [disjoint_left]
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hi
        · rwa [mem_singleton.mp hx]
      · have hc : #({i, l} : Finset ι) = 2 := card_pair hli.symm
        have hsub : (({i, l} : Finset ι).powerset.filter fun y => pass a b j (z ∪ y)) ⊂
            ({i, l} : Finset ι).powerset := by
          refine ⟨filter_subset _ _, fun hall => ?_⟩
          have g : ∀ y ⊆ ({i, l} : Finset ι), pass a b j (z ∪ y) := fun y hy =>
            (mem_filter.mp (hall (mem_powerset.mpr hy))).2
          have g0 := g ∅ (empty_subset _)
          have g1 := g {i} (by simp)
          have g2 := g {l} (by simp)
          have g3 := g {i, l} le_rfl
          have hzi : i ∉ z := fun h => disjoint_left.mp hz h (by simp)
          have hzl : l ∉ z := fun h => disjoint_left.mp hz h (by simp)
          simp only [pass] at g0 g1 g2 g3
          rw [union_empty] at g0
          rw [sum_union (by simpa using hzi), sum_singleton] at g1
          rw [sum_union (by simpa using hzl), sum_singleton] at g2
          rw [sum_union hz, sum_pair hli.symm] at g3
          rcases g0 with g0 | g0 <;> rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;>
            rcases g3 with g3 | g3 <;> first | exact h0 (by linarith) | exact h1 (by linarith)
        have := card_lt_card hsub
        rw [card_powerset, hc] at this
        rw [hc]; omega
  have hPz : ∀ z y : Finset ι, y ∈ D.powerset → (P (z ∪ y) ↔ P z) := by
    intro z y hy
    apply hP
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp
      (hD.mono_left (mem_powerset.mp hy)), union_empty]
  rw [card_filter, card_filter, sum_split_univ D, sum_split_univ D, mul_sum, mul_sum]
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
    rw [h1, h2]
    exact hDc z hzD
  · rw [sum_eq_zero fun y hy => by simp [mt (hPz z y hy).mp hp]]
    simp

lemma pass_local (a : J → ι → ℚ) (b : J → ℚ) {H : Finset ι} {j : J} (h : supp a j ⊆ H)
    {x y : Finset ι} (hxy : x ∩ H = y ∩ H) : pass a b j x ↔ pass a b j y := by
  have h1 : ∀ x : Finset ι, ∑ i ∈ x, a j i = ∑ i ∈ x ∩ H, a j i := by
    intro x
    refine (sum_subset inter_subset_left fun i hi hi' => ?_).symm
    by_contra h0
    exact hi' (mem_inter.mpr ⟨hi, h (mem_filter.mpr ⟨mem_univ _, h0⟩)⟩)
  unfold pass
  rw [h1 x, h1 y, hxy]

/-- Expose the inputs of bad tests, at most `t` times. -/
lemma expose (a : J → ι → ℚ) (b : J → ℚ) (H₀ : Finset ι) {K : ℕ}
    (hK : ∀ j, #(supp a j) ≤ K) (t : ℕ) :
    (∃ H, H₀ ⊆ H ∧ #H ≤ #H₀ + t*K ∧ ∀ j, ¬ Bad a H j) ∨
    (∃ H, H₀ ⊆ H ∧ #H ≤ #H₀ + t*K ∧
      4^t * #((univ : Finset (Finset ι)).filter fun x => ∀ j, supp a j ⊆ H → pass a b j x) ≤
        3^t * 2^(Fintype.card ι)) := by
  induction t with
  | zero =>
    refine Or.inr ⟨H₀, le_rfl, by simp, ?_⟩
    rw [pow_zero, one_mul, pow_zero, one_mul, ← Fintype.card_finset]
    exact card_le_univ _
  | succ t ih =>
    have hle : #H₀ + t*K ≤ #H₀ + (t+1)*K := by gcongr; omega
    rcases ih with ⟨H, h1, h2, h3⟩ | ⟨H, h1, h2, h3⟩
    · exact Or.inl ⟨H, h1, h2.trans hle, h3⟩
    · by_cases hb : ∃ j, Bad a H j
      swap
      · push Not at hb
        exact Or.inl ⟨H, h1, h2.trans hle, hb⟩
      obtain ⟨j, hj⟩ := hb
      refine Or.inr ⟨H ∪ supp a j, h1.trans subset_union_left, ?_, ?_⟩
      · refine (card_union_le _ _).trans ?_
        have := hK j
        rw [add_mul, one_mul]; omega
      · have h4 := bad_cut a b hj (fun x => ∀ j, supp a j ⊆ H → pass a b j x) (by
          intro x y hxy
          exact forall_congr' fun j => forall_congr' fun h => pass_local a b h hxy)
        have h5 : #((univ : Finset (Finset ι)).filter fun x =>
              ∀ i, supp a i ⊆ H ∪ supp a j → pass a b i x) ≤
            #((univ : Finset (Finset ι)).filter fun x =>
              (∀ i, supp a i ⊆ H → pass a b i x) ∧ pass a b j x) := by
          refine card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, ?_⟩
          replace hx := (mem_filter.mp hx).2
          exact ⟨fun i hi => hx i (hi.trans subset_union_left), hx j subset_union_right⟩
        calc _ ≤ 4^t * (4 * #((univ : Finset (Finset ι)).filter fun x =>
              (∀ i, supp a i ⊆ H → pass a b i x) ∧ pass a b j x)) := by
              rw [pow_succ, mul_assoc]
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h5)
          _ ≤ 4^t * (3 * #((univ : Finset (Finset ι)).filter fun x =>
              ∀ i, supp a i ⊆ H → pass a b i x)) := Nat.mul_le_mul_left _ h4
          _ = 3 * (4^t * #((univ : Finset (Finset ι)).filter fun x =>
              ∀ i, supp a i ⊆ H → pass a b i x)) := by ring
          _ ≤ 3 * (3^t * 2^(Fintype.card ι)) := Nat.mul_le_mul_left _ h3
          _ = _ := by ring

end CubeRate
