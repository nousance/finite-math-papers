module

public import Review.BallsFillingProof.Moment
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! Fibers of regular tables as fillings, and the first lemma. -/

noncomputable section
namespace BallsFill
open Finset
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

def Regular {n : ℕ} (X : Table n) (d : ℕ) : Prop :=
  (∀ i, #{j | X i j = true} = d) ∧ ∀ j, #{i | X i j = true} = d

def tables (n d : ℕ) : Finset (Table n) := univ.filter fun X => Regular X d

def transpose {n : ℕ} (X : Table n) : Table n := fun i j => X j i

def rowFiber {n : ℕ} (d : ℕ) (I : Finset (Fin n)) (X : Table n) : Finset (Table n) :=
  (tables n d).filter fun Y => ∀ i, i ∉ I → ∀ j, Y i j = X i j

def colFiber {n : ℕ} (d : ℕ) (I : Finset (Fin n)) (X : Table n) : Finset (Table n) :=
  (tables n d).filter fun Y => ∀ j, j ∉ I → ∀ i, Y i j = X i j

def ones {n : ℕ} (X : Table n) (I : Finset (Fin n)) (j : Fin n) : ℕ := #{i ∈ I | X i j = true}

def score {n : ℕ} (I : Finset (Fin n)) (X : Table n) : ℝ :=
  ∑ j, Real.log ((#I).choose (ones X I j))

def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0

variable {n : ℕ}

lemma mem_tables {d : ℕ} {X : Table n} : X ∈ tables n d ↔ Regular X d := by simp [tables]

lemma mem_rowFiber {d : ℕ} {I : Finset (Fin n)} {X Y : Table n} :
    Y ∈ rowFiber d I X ↔ Regular Y d ∧ ∀ i, i ∉ I → ∀ j, Y i j = X i j := by
  simp [rowFiber, mem_tables]

lemma regular_transpose {d : ℕ} {X : Table n} (h : Regular X d) : Regular (transpose X) d := ⟨h.2, h.1⟩

lemma colFiber_card (d : ℕ) (I : Finset (Fin n)) (X : Table n) :
    #(colFiber d I X) = #(rowFiber d I (transpose X)) := by
  refine Finset.card_nbij' transpose transpose ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro Y hY
    simp only [colFiber, coe_filter, mem_tables, Set.mem_ofPred_eq] at hY
    exact mem_coe.2 (mem_rowFiber.2 ⟨regular_transpose hY.1, fun i hi j => hY.2 i hi j⟩)
  · intro Y hY
    have hY := mem_rowFiber.1 (mem_coe.1 hY)
    simp only [colFiber, coe_filter, mem_tables, Set.mem_ofPred_eq]
    exact ⟨regular_transpose hY.1, fun i hi j => hY.2 i hi j⟩

lemma ones_coe (X : Table n) (I : Finset (Fin n)) (j : Fin n) :
    #{a : ↥I | X a.1 j = true} = ones X I j := by
  unfold ones
  rw [Finset.card_filter, Finset.card_filter]
  exact Finset.sum_coe_sort I (fun i => if X i j = true then 1 else 0)

lemma ones_total {d : ℕ} {X : Table n} (hX : Regular X d) (I : Finset (Fin n)) :
    ∑ j, ones X I j = #I * d := by
  unfold ones
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun i _ => show ∑ j, (if X i j = true then 1 else 0) = d by
    rw [← Finset.card_filter]; exact hX.1 i]
  simp

lemma col_split (X : Table n) (I : Finset (Fin n)) (j : Fin n) :
    #{i | X i j = true} = ones X I j + #{i ∈ Iᶜ | X i j = true} := by
  unfold ones
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_add_sum_compl]

lemma fiber_card {d : ℕ} {X : Table n} (hX : Regular X d) (I : Finset (Fin n)) :
    #(rowFiber d I X) = cnt (H := ↥I) (fun j => ones X I j) (fun _ => (d : ℤ)) := by
  refine Finset.card_nbij' (fun Y j a => Y a.1 j)
    (fun y i j => if h : i ∈ I then y j ⟨i, h⟩ else X i j) ?_ ?_ ?_ ?_
  · intro Y hY
    have hY := mem_rowFiber.1 (mem_coe.1 hY)
    refine mem_coe.2 (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => mem_words.2 ?_, fun a => ?_⟩)
    · show #{a : ↥I | Y a.1 j = true} = ones X I j
      rw [ones_coe]
      have h1 := col_split X I j
      have h2 := col_split Y I j
      have h3 : #{i ∈ Iᶜ | Y i j = true} = #{i ∈ Iᶜ | X i j = true} := by
        congr 1
        refine Finset.filter_congr fun i hi => ?_
        rw [hY.2 i (mem_compl.1 hi)]
      rw [hX.2] at h1; rw [hY.1.2, h3] at h2; omega
    · rw [sum_val, hY.1.1]
  · intro y hy
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hy)
    have h1 : ∀ j, #{a : ↥I | y j a = true} = ones X I j := fun j => mem_words.1 (Fintype.mem_piFinset.1 h1 j)
    have h2 : ∀ a : ↥I, ∑ j, val (y j a) = (d : ℤ) := h2
    obtain ⟨Y, hYdef⟩ : ∃ Y : Table n, Y = fun i j => if h : i ∈ I then y j ⟨i, h⟩ else X i j := ⟨_, rfl⟩
    show (fun i j => if h : i ∈ I then y j ⟨i, h⟩ else X i j : Table n) ∈ _
    rw [← hYdef]
    have hin : ∀ (a : ↥I) j, Y a.1 j = y j a := fun a j => by simp [hYdef]
    have hout : ∀ i, i ∉ I → ∀ j, Y i j = X i j := fun i hi j => by simp [hYdef, hi]
    refine mem_coe.2 (mem_rowFiber.2 ⟨⟨fun i => ?_, fun j => ?_⟩, hout⟩)
    · by_cases hi : i ∈ I
      · have h3 := h2 ⟨i, hi⟩
        rw [sum_val] at h3
        rw [← Int.ofNat_inj, ← h3]
        congr 2
        refine Finset.filter_congr fun j _ => ?_
        rw [hin ⟨i, hi⟩]
      · rw [← hX.1 i]; congr 1
        refine Finset.filter_congr fun j _ => ?_
        rw [hout i hi]
    · have h3 := col_split X I j
      rw [col_split Y I j, ← hX.2 j, h3]
      congr 1
      · rw [← ones_coe Y, ← h1 j]
        congr 1
        refine Finset.filter_congr fun a _ => ?_
        rw [hin]
      · congr 1
        refine Finset.filter_congr fun i hi => ?_
        rw [hout i (mem_compl.1 hi)]
  · intro Y hY
    have hY := mem_rowFiber.1 (mem_coe.1 hY)
    funext i j
    by_cases hi : i ∈ I
    · simp [hi]
    · simp [hi, hY.2 i hi j]
  · intro y _
    funext j a
    simp

lemma ones_le (X : Table n) (I : Finset (Fin n)) (j : Fin n) : ones X I j ≤ #I := card_filter_le _ _

lemma exp_score (I : Finset (Fin n)) (X : Table n) :
    Real.exp (score I X) = ∏ j, ((#I).choose (ones X I j) : ℝ) := by
  rw [score, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => Real.exp_log ?_
  exact_mod_cast Nat.choose_pos (ones_le X I j)

lemma cnt_upper {H : Type} [Fintype H] (t : Fin n → ℕ) (s : H → ℤ) :
    (cnt t s : ℝ) ≤ ∏ j, ((Fintype.card H).choose (t j) : ℝ) := by
  have : cnt t s ≤ ∏ j, (Fintype.card H).choose (t j) := by
    refine (card_filter_le _ _).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset]; simp only [card_words]
  exact_mod_cast this

lemma row_bounds {h : ℕ} (hh : 1 ≤ h) {d : ℕ} {X : Table n} (hX : Regular X d) {I : Finset (Fin n)} (hI : #I = h) :
    1 / (2 * (2 * √h + 1) ^ (h - 1)) * (n : ℝ) ^ (-(((h : ℝ) - 1) / 2)) * Real.exp (score I X) ≤ #(rowFiber d I X) ∧
      (#(rowFiber d I X) : ℝ) ≤ Real.exp (score I X) := by
  have hne : I.Nonempty := card_pos.1 (by omega)
  have hne' : Nonempty ↥I := hne.to_subtype
  have hn : 1 ≤ n := by
    obtain ⟨i, _⟩ := hne; exact Fin.pos i
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcI : Fintype.card ↥I = h := by simp [hI]
  rw [fiber_card hX, exp_score]
  constructor
  · have h1 := cnt_lower (H := ↥I) hn (fun j => ones X I j) d (by rw [ones_total hX, hcI, hI])
    rw [hcI] at h1
    rw [hI]
    have h2 : (n : ℝ) ^ (-(((h : ℝ) - 1) / 2)) = (√n ^ (h - 1))⁻¹ := by
      rw [Real.rpow_neg hnpos.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
      congr 2
      rw [Nat.cast_sub hh]; push_cast; ring
    rw [h2]
    have h3 : (0 : ℝ) < √n ^ (h - 1) := pow_pos (Real.sqrt_pos.2 hnpos) _
    have h4 : (0 : ℝ) < (2 * √h + 1) ^ (h - 1) := by positivity
    rw [one_div, ← mul_inv, inv_mul_le_iff₀ (by positivity)]
    exact h1
  · have := cnt_upper (H := ↥I) (fun j => ones X I j) (fun _ => (d : ℤ))
    rw [hcI] at this
    rw [hI]; exact this

theorem filling_size (h : ℕ) (hh : 1 ≤ h) : ∃ c : ℝ, 0 < c ∧
    ∀ (n d : ℕ) (X : Table n), Regular X d → ∀ I : Finset (Fin n), #I = h →
      (c * (n : ℝ) ^ (-(((h : ℝ) - 1) / 2)) * Real.exp (score I X) ≤ #(rowFiber d I X) ∧
        (#(rowFiber d I X) : ℝ) ≤ Real.exp (score I X)) ∧
      (c * (n : ℝ) ^ (-(((h : ℝ) - 1) / 2)) * Real.exp (score I (transpose X)) ≤ #(colFiber d I X) ∧
        (#(colFiber d I X) : ℝ) ≤ Real.exp (score I (transpose X))) := by
  refine ⟨1 / (2 * (2 * √h + 1) ^ (h - 1)), by positivity, fun n d X hX I hI => ⟨row_bounds hh hX hI, ?_⟩⟩
  rw [colFiber_card]
  exact row_bounds hh (regular_transpose hX) hI

/-- A matrix supported on r + 1 rows with zero column sums has rank at most r. -/
lemma rank_strip (D : Matrix (Fin n) (Fin n) ℝ) (I : Finset (Fin n)) (r : ℕ) (hI : #I = r + 1)
    (h0 : ∀ i, i ∉ I → ∀ j, D i j = 0) (hs : ∀ j, ∑ i, D i j = 0) : D.rank ≤ r := by
  obtain ⟨i0, hi0⟩ : I.Nonempty := card_pos.1 (by omega)
  have hrow : ∀ j, D i0 j = - ∑ k ∈ I.erase i0, D k j := by
    intro j
    have h1 := hs j
    rw [← Finset.sum_subset (subset_univ I) (fun i _ hi => h0 i hi j), ← Finset.add_sum_erase _ _ hi0] at h1
    linarith
  have hD : D = (Matrix.of fun (i : Fin n) (k : ↥(I.erase i0)) =>
      if i = k.1 then (1 : ℝ) else if i = i0 then -1 else 0) * (Matrix.of fun (k : ↥(I.erase i0)) j => D k.1 j) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [Finset.sum_coe_sort (I.erase i0) (fun k => (if i = k then (1 : ℝ) else if i = i0 then -1 else 0) * D k j)]
    by_cases hi : i = i0
    · subst hi
      rw [hrow, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have : i ≠ k := fun h => (mem_erase.1 hk).1 h.symm
      simp [this]
    · simp only [hi, ite_false]
      by_cases hiI : i ∈ I
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro h; exact absurd (mem_erase.2 ⟨hi, hiI⟩) h
      · rw [h0 i hiI j]
        symm
        refine Finset.sum_eq_zero fun k hk => ?_
        have : i ≠ k := fun h => hiI (h ▸ (mem_erase.1 hk).2)
        simp [this]
  rw [hD]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  rw [Fintype.card_coe, card_erase_of_mem hi0, hI]; simp

lemma diff_colsum {d : ℕ} {X Y : Table n} (hX : Regular X d) (hY : Regular Y d) (j : Fin n) :
    ∑ i, difference Y X i j = 0 := by
  simp only [difference, Matrix.of_apply, Finset.sum_sub_distrib]
  have e : ∀ Z : Table n, ∑ i, (if Z i j = true then (1 : ℝ) else 0) = #{i | Z i j = true} := by
    intro Z; rw [Finset.card_filter]; push_cast; rfl
  rw [e, e, hX.2, hY.2]; simp

theorem row_rank {d r : ℕ} {X Y : Table n} (hX : Regular X d) (hY : Regular Y d) (I : Finset (Fin n))
    (hI : #I = r + 1) (h : ∀ i, i ∉ I → ∀ j, Y i j = X i j) : (difference Y X).rank ≤ r :=
  rank_strip _ I r hI (fun i hi j => by simp [difference, h i hi j]) (diff_colsum hX hY)

theorem col_rank {d r : ℕ} {X Y : Table n} (hX : Regular X d) (hY : Regular Y d) (I : Finset (Fin n))
    (hI : #I = r + 1) (h : ∀ j, j ∉ I → ∀ i, Y i j = X i j) : (difference Y X).rank ≤ r := by
  have := row_rank (regular_transpose hX) (regular_transpose hY) I hI (fun j hj i => h j hj i)
  rw [← Matrix.rank_transpose]
  exact this

end BallsFill
