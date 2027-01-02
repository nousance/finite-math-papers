module

public import Review.SymmTypesProof.Fill
public import Review.SymmTypesProof.Rank
public import Review.SymmetricRepair.Solution

@[expose] public section

/-! # Tables read from letters, and the last hubs -/

noncomputable section
namespace FiniteMath.SymmTypes
open Finset Matrix Module
open scoped Classical

variable {K : Type} [Field K] {κ : Type} [Fintype κ]

/-- Letters at the positions `i < j`, transpose sign `ε` and diagonal `δ`. -/
def mat (val : κ → K) (ε : K) (n : ℕ) (ω : ℕ → ℕ → κ) (δ : ℕ → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i < j then val (ω i j) else if j < i then ε * val (ω j i) else δ i

/-- Positions above the diagonal of order `n`. -/
def prs (n : ℕ) : Finset (ℕ × ℕ) := (range n ×ˢ range n).filter fun e => e.1 < e.2

/-- Occurrences of a letter above the diagonal. -/
def cnt (n : ℕ) (ω : ℕ → ℕ → κ) (a : κ) : ℕ := ((prs n).filter fun e => ω e.1 e.2 = a).card

theorem mem_prs {n : ℕ} {e : ℕ × ℕ} : e ∈ prs n ↔ e.1 < e.2 ∧ e.2 < n := by
  simp only [prs, mem_filter, mem_product, mem_range]; omega

theorem prs_card (n : ℕ) : (prs n).card = n.choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : prs (n+1) = prs n ∪ (range n).image fun i => (i, n) := by
      ext ⟨i, j⟩
      simp only [mem_prs, mem_union, mem_image, mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : j = n
        · exact Or.inr ⟨i, by omega, rfl, h.symm⟩
        · exact Or.inl (by omega)
      · rintro (h | ⟨a, h1, h2, h3⟩) <;> omega
    rw [this, card_union_of_disjoint, ih, card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, card_range,
      Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
    rw [disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [mem_prs, mem_image, mem_range, Prod.mk.injEq] at h1 h2
    obtain ⟨a, h3, h4, h5⟩ := h2; omega

theorem cnt_sum (n : ℕ) (ω : ℕ → ℕ → κ) : ∑ a, cnt n ω a = n.choose 2 := by
  rw [← prs_card, card_eq_sum_card_fiberwise (f := fun e : ℕ × ℕ => ω e.1 e.2) (t := univ) (fun _ _ => mem_univ _)]
  rfl

theorem mat_transpose (val : κ → K) {ε : K} (hε : ε * ε = 1) (n : ℕ) (ω : ℕ → ℕ → κ) (δ : ℕ → K) (hδ : ∀ i < n, ε * δ i = δ i) :
    (mat val ε n ω δ)ᵀ = ε • mat val ε n ω δ := by
  ext i j
  simp only [mat, transpose_apply, of_apply, smul_apply, smul_eq_mul]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst h; simp [hδ i i.2]
  · simp [h, h.not_gt, ← mul_assoc, hε]

theorem mat_congr (val : κ → K) (ε : K) {n : ℕ} {ω ω' : ℕ → ℕ → κ} {δ δ' : ℕ → K} (h : ∀ i j, i < j → j < n → ω i j = ω' i j)
    (h' : ∀ i < n, δ i = δ' i) : mat val ε n ω δ = mat val ε n ω' δ' := by
  ext i j
  simp only [mat, of_apply]
  rcases lt_trichotomy i j with h1 | h1 | h1
  · simp [h1, h i j h1 j.2]
  · subst h1; simp [h' i i.2]
  · simp [h1, h1.not_gt, h j i h1 i.2]

/-- Positions with a new vertex. -/
theorem cnt_new {n q : ℕ} (hq : q ≤ n) (ω : ℕ → ℕ → κ) (a : κ) :
    cnt n ω a = cnt q ω a + ((prs n).filter fun e => q ≤ e.2 ∧ ω e.1 e.2 = a).card := by
  unfold cnt
  rw [← card_union_of_disjoint]
  · congr 1
    ext e
    simp only [mem_union, mem_filter, mem_prs]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : e.2 < q
      · exact Or.inl ⟨⟨h1.1, h⟩, h2⟩
      · exact Or.inr ⟨h1, by omega, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨⟨h1.1, by omega⟩, h2⟩
      · exact ⟨h1, h3⟩
  · rw [disjoint_left]
    intro e h1 h2
    simp only [mem_filter, mem_prs] at h1 h2
    omega

theorem cnt_congr {n : ℕ} {ω ω' : ℕ → ℕ → κ} (h : ∀ i j, i < j → j < n → ω i j = ω' i j) (a : κ) : cnt n ω a = cnt n ω' a := by
  unfold cnt
  congr 1
  refine filter_congr fun e he => ?_
  rw [mem_prs] at he
  rw [h _ _ he.1 he.2]

/-- The block form of a table with `H` more vertices. -/
theorem mat_blocks (val : κ → K) (ε : K) {q H : ℕ} (ω : ℕ → ℕ → κ) (δ : ℕ → K) :
    (mat val ε (q+H) ω δ).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (mat val ε q ω δ) (Matrix.of fun (i : Fin q) (j : Fin H) => val (ω i (q+j)))
        (Matrix.of fun (j : Fin H) (i : Fin q) => ε * val (ω i (q+j)))
        (mat val ε H (fun i j => ω (q+i) (q+j)) fun i => δ (q+i)) := by
  ext (i | i) (j | j) <;> simp only [mat, submatrix_apply, of_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
  · have : i.1 < q + j.1 := by omega
    rw [ite_eq_left this]
  · have : j.1 < q + i.1 := by omega
    rw [ite_eq_right this.not_gt, ite_eq_left this]
  · simp only [add_lt_add_iff_left]

theorem choose_two_add (q H : ℕ) : (q+H).choose 2 = q.choose 2 + q*H + H.choose 2 := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [← add_assoc, Nat.choose_succ_succ' (q+H) 1, Nat.choose_succ_succ' H 1, ih, Nat.choose_one_right, Nat.choose_one_right]
    ring

/-- The final adjustment: `H` hubs meet the remaining quotas exactly and raise the rank by `2H`. -/
theorem last_hubs (val : κ → K) (hv : ∃ c d, val c ≠ val d) {ε : K} (hε : ε * ε = 1) {q H : ℕ} (ω : ℕ → ℕ → κ) (δ : ℕ → K)
    (hδ : ∀ i < q, ε * δ i = δ i) (hr : (mat val ε q ω δ).rank + H ≤ q) (m : κ → ℕ) (hm : ∑ a, m a = (q+H).choose 2)
    (hc : ∀ a, cnt q ω a + q ≤ m a) (hT : Fintype.card κ * q ≤ H.choose 2) :
    ∃ ω' : ℕ → ℕ → κ, (∀ i j, i < j → j < q → ω' i j = ω i j) ∧ (∀ a, cnt (q+H) ω' a = m a) ∧
      (mat val ε (q+H) ω' δ).rank = (mat val ε q ω δ).rank + 2*H := by
  obtain ⟨c, d, hcd⟩ := hv
  haveI : Nonempty κ := ⟨c⟩
  have ε0 : ε ≠ 0 := fun h => by simp [h] at hε
  set Q := mat val ε q ω δ with hQ
  obtain ⟨W₀, hW₀, rW₀⟩ := witness_columns Q hcd hr
  let A : (Fin q × Fin H → κ) → Matrix (Fin q) (Fin q ⊕ Fin H) K := fun x => fromCols Q (Matrix.of fun i j => val (x (i, j)))
  obtain ⟨s, _, _, hs, hrep⟩ := FiniteMath.Verification.SymmetricRepair.repair_rank (B := fun _ => κ) A (fun i j => by
      rcases j with j | j
      · exact ⟨∅, by simp, fun x y _ => rfl⟩
      · refine ⟨{(i, j)}, by simp, fun x y hxy => ?_⟩
        have : x (i, j) = y (i, j) := hxy _ (by simp)
        simp only [A, fromCols_apply_inr, of_apply, this])
    (fun e => if W₀ e.1 e.2 = val c then c else d)
  have w1 : (Matrix.of fun (i : Fin q) (j : Fin H) => val (if W₀ i j = val c then c else d)) = W₀ := by
    ext i j
    simp only [of_apply]
    split
    · next h => exact h.symm
    · next h => exact ((hW₀ i j).resolve_left h).symm
  have a1 : (A fun e => if W₀ e.1 e.2 = val c then c else d).rank = Q.rank + H := by
    rw [← rW₀]
    change (fromCols Q _).rank = _
    rw [w1]
  rw [a1] at hs hrep
  have hs' : s.card ≤ q := hs.trans hr
  -- quotas on the new positions
  let κ' : κ → ℕ := fun a => m a - cnt q ω a
  have hκ : ∀ a, κ' a + cnt q ω a = m a := fun a => Nat.sub_add_cancel (by have := hc a; omega)
  have sκ : ∑ a, κ' a = q * H + H.choose 2 := by
    have h1 : ∑ a, κ' a + ∑ a, cnt q ω a = ∑ a, m a := by rw [← sum_add_distrib]; exact sum_congr rfl fun a _ => hκ a
    rw [cnt_sum, hm] at h1
    have : (q+H).choose 2 = q.choose 2 + q*H + H.choose 2 := choose_two_add q H
    omega
  have qκ : ∀ a, q ≤ κ' a := fun a => by have := hc a; have := hκ a; omega
  obtain ⟨y, hy⟩ := exists_fill_le (P := Fin q × Fin H) (fun a => κ' a - q) (by
    have : ∑ a, (κ' a - q) + Fintype.card κ * q = ∑ a, κ' a := by
      rw [← smul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => Nat.sub_add_cancel (qκ a)
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega)
  obtain ⟨z, hz, -, hzr⟩ := hrep y
  have oz : ∀ a, occ z a ≤ κ' a := by
    intro a
    have h1 : occ z a ≤ occ y a + s.card := by
      unfold occ
      refine (card_le_card (t := (univ.filter fun e => y e = a) ∪ s) fun e he => ?_).trans (card_union_le _ _)
      by_cases h : e ∈ s
      · exact mem_union_right _ h
      · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
        rw [← hz e h]; exact (mem_filter.1 he).2
    have := hy a; have := qκ a
    omega
  obtain ⟨τ, hτ⟩ := exists_fill (P := ↥(prs H)) (fun a => κ' a - occ z a) (by
    have : ∑ a, (κ' a - occ z a) + ∑ a, occ z a = ∑ a, κ' a := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun a _ => Nat.sub_add_cancel (oz a)
    rw [occ_sum, sκ] at this
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_coe, prs_card]; omega)
  let ω' : ℕ → ℕ → κ := fun i j => if j < q then ω i j else if h : i < q ∧ j - q < H then z (⟨i, h.1⟩, ⟨j - q, h.2⟩)
    else if h : (i - q, j - q) ∈ prs H then τ ⟨_, h⟩ else c
  have old : ∀ i j, i < j → j < q → ω' i j = ω i j := fun i j _ h => by simp [ω', h]
  have cross : ∀ (i : Fin q) (j : Fin H), ω' i (q+j) = z (i, j) := fun i j => by
    have h1 : ¬ q + j.1 < q := by omega
    have h2 : i.1 < q ∧ q + j.1 - q < H := ⟨i.2, by omega⟩
    simp only [ω', h1, ite_false, h2, and_self, dite_true]
    congr 1
    exact Prod.ext rfl (Fin.ext (by simp))
  have inn : ∀ e : ↥(prs H), ω' (q+e.1.1) (q+e.1.2) = τ e := fun e => by
    have h1 : ¬ q + e.1.2 < q := by omega
    have h2 : ¬ (q + e.1.1 < q ∧ q + e.1.2 - q < H) := by omega
    have h3 : (q + e.1.1 - q, q + e.1.2 - q) = e.1 := by simp
    have h4 : (q + e.1.1 - q, q + e.1.2 - q) ∈ prs H := by rw [h3]; exact e.2
    simp only [ω', h1, ite_false, h2, dite_false, h4, dite_true]
    congr 1
    exact Subtype.ext h3
  refine ⟨ω', old, fun a => ?_, ?_⟩
  · rw [cnt_new (Nat.le_add_right q H), cnt_congr old, ← hκ a, add_comm]
    congr 1
    have e1 : ((prs (q+H)).filter fun e => q ≤ e.2 ∧ ω' e.1 e.2 = a) =
        ((univ.filter fun e => z e = a).image fun e : Fin q × Fin H => (e.1.1, q+e.2.1)) ∪
        ((univ.filter fun e => τ e = a).image fun e : ↥(prs H) => (q+e.1.1, q+e.1.2)) := by
      ext ⟨i, j⟩
      simp only [mem_filter, mem_prs, mem_union, mem_image, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        by_cases hi : i < q
        · refine Or.inl ⟨(⟨i, hi⟩, ⟨j-q, by omega⟩), ?_, rfl, by simp; omega⟩
          rw [← cross]; simpa [Nat.add_sub_cancel' h3] using h4
        · refine Or.inr ⟨⟨(i-q, j-q), mem_prs.2 ⟨by simp; omega, by simp; omega⟩⟩, ?_, by simp; omega, by simp; omega⟩
          rw [← inn]; simpa [Nat.add_sub_cancel' h3, Nat.add_sub_cancel' (not_lt.1 hi)] using h4
      · rintro (⟨e, h1, rfl, rfl⟩ | ⟨e, h1, rfl, rfl⟩)
        · refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
          rw [cross]; exact h1
        · have := mem_prs.1 e.2
          refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
          rw [inn]; exact h1
    rw [e1, card_union_of_disjoint, card_image_of_injective, card_image_of_injective]
    · have := hτ a; have := oz a
      unfold occ at *
      omega
    · intro x y h
      simp only [Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext (by omega) (by omega))
    · intro x y h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext (by omega))
    · rw [disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq] at h1 h2
      obtain ⟨x, -, h1, -⟩ := h1; obtain ⟨y, -, h2, -⟩ := h2
      omega
  · rw [← rank_submatrix _ finSumFinEquiv finSumFinEquiv, mat_blocks]
    have qe : mat val ε q ω' δ = Q := mat_congr val ε old fun _ _ => rfl
    rw [qe]
    have we : (Matrix.of fun (i : Fin q) (j : Fin H) => val (ω' i (q+j))) = Matrix.of fun i j => val (z (i, j)) := by
      ext i j; simp only [of_apply, cross]
    have we' : (Matrix.of fun (j : Fin H) (i : Fin q) => ε * val (ω' i (q+j))) = ε • (Matrix.of fun i j => val (z (i, j)))ᵀ := by
      ext i j; simp [cross]
    rw [we, we']
    have rz : (fromCols Q (Matrix.of fun i j => val (z (i, j)))).rank = Q.rank + Fintype.card (Fin H) :=
      le_antisymm (rank_cols_le _ _) (by rw [Fintype.card_fin]; exact hzr)
    have := hub_rank Q _ _ (mat val ε H (fun i j => ω' (q+i) (q+j)) fun i => δ (q+i)) ε ε0 (mat_transpose val hε q ω δ hδ) rfl rz
    rw [Fintype.card_fin] at this
    exact this

end FiniteMath.SymmTypes
