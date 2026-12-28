module

public import Review.BinaryProductProof.FrontSizes

@[expose] public section

/-! # Realizing all dominated sizes

Select cliques and stable sets of a threshold graph. Keeping every
singleton preserves an identity minor. The two empty sets are optional. -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical


variable {m a b : ℕ}

structure Family (G : SimpleGraph (Fin m)) (p : Fin a → Finset (Fin m)) (z : ℕ) : Prop where
  distinct : Function.Injective p
  clique : ∀ i, G.IsClique ↑(p i)
  units : ∀ k : Fin m, ∃ i, p i = {k}
  origin : (∃ i, p i = ∅) ↔ z = 1

private theorem select (G : SimpleGraph (Fin m)) {z : ℕ} (hz : z ≤ 1)
    (lo : m+z ≤ a) (hi : a+1 ≤ cl G Finset.univ + z) :
    ∃ p : Fin a → Finset (Fin m), Family G p z := by
  let all := Finset.univ.powerset.filter fun I : Finset (Fin m) => G.IsClique ↑I
  let single := Finset.univ.image fun i : Fin m => ({i} : Finset (Fin m))
  have cnt : all.card = cl G Finset.univ := by
    unfold cl
    congr 1
    ext I
    simp [all]
  have c : single.card = m := by
    unfold single
    rw [Finset.card_image_of_injective _ (by
      intro i j h
      simpa using h), Finset.card_univ, Fintype.card_fin]
  have zero : ∅ ∈ all := by simp [all]
  have sub : single ⊆ all.erase ∅ := by
    intro I hi'
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hi'
    simp [all]
  obtain ⟨T, low, high, card⟩ := Finset.exists_subsuperset_card_eq sub
    (show single.card ≤ a-z by omega) (by rw [Finset.card_erase_of_mem zero]; omega)
  have nz : ∅ ∉ T := fun h => Finset.notMem_erase ∅ all (high h)
  let S := if z = 1 then insert ∅ T else T
  have st : T ⊆ S := by unfold S; split; exact Finset.subset_insert _ _; exact Finset.Subset.refl _
  have sa : S ⊆ all := by
    have inc := high.trans (Finset.erase_subset _ _)
    unfold S
    split
    · exact Finset.insert_subset_iff.2 ⟨zero, inc⟩
    · exact inc
  have cs : S.card = a := by
    unfold S
    split
    · rw [Finset.card_insert_of_notMem nz]; omega
    · omega
  let e : Fin a ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans cs)).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective,
    fun i => (Finset.mem_filter.1 (sa (e i).property)).2, ?_, ?_⟩
  · intro k
    let t : S := ⟨{k}, st (low (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩))⟩
    exact ⟨e.symm t, congrArg Subtype.val (e.apply_symm_apply t)⟩
  · constructor
    · rintro ⟨i, he⟩
      by_contra hn
      have eq : S = T := ite_eq_right hn
      have h : (e i).val ∈ S := (e i).property
      rw [he, eq] at h
      exact nz h
    · intro he
      let t : S := ⟨∅, by simp [S, he]⟩
      exact ⟨e.symm t, congrArg Subtype.val (e.apply_symm_apply t)⟩

def meet (p : Fin a → Finset (Fin m)) (q : Fin b → Finset (Fin m)) :
    Matrix (Fin a) (Fin b) ℝ := Matrix.of fun i j =>
  ∑ k : Fin m, if k ∈ p i ∧ k ∈ q j then 1 else 0

variable {G : SimpleGraph (Fin m)} {p : Fin a → Finset (Fin m)}
  {q : Fin b → Finset (Fin m)} {z w : ℕ}

private theorem meet_binary (hp : Family G p z) (hq : Family Gᶜ q w) (i j) :
    meet p q i j = 0 ∨ meet p q i j = 1 := by
  simp only [meet, Matrix.of_apply]
  by_cases h : ∃ k, k ∈ p i ∧ k ∈ q j
  · obtain ⟨k,hk⟩ := h
    right
    rw [Fintype.sum_eq_single k, ite_eq_left hk]
    intro l ne
    exact ite_eq_right fun hl => (hq.clique j hl.2 hk.2 ne).2 (hp.clique i hl.1 hk.1 ne)
  · left
    exact Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => h ⟨k,hk⟩

private theorem unit_entry (p : Fin a → Finset (Fin m)) {k j} (hj : q j = {k}) (i) :
    meet p q i j = if k ∈ p i then 1 else 0 := by
  simp only [meet, Matrix.of_apply, hj, Finset.mem_singleton]
  rw [Fintype.sum_eq_single k]
  · simp
  · intro l ne
    simp [ne]

private theorem meet_transpose (p : Fin a → Finset (Fin m)) (q : Fin b → Finset (Fin m)) :
    (meet p q).transpose = meet q p := by
  ext i j
  simp [meet, and_comm]

private theorem row_info (hp : Family G p z) (hq : Family Gᶜ q w) :
    Function.Injective (meet p q).row ∧ ((∃ i, (meet p q).row i = 0) ↔ z = 1) := by
  constructor
  · intro i j e
    apply hp.distinct
    ext k
    obtain ⟨t, ht⟩ := hq.units k
    have eq : meet p q i t = meet p q j t := congrFun e t
    rw [unit_entry _ ht, unit_entry _ ht] at eq
    split_ifs at eq with ha hb hb <;> simp [*] at eq ⊢
  · rw [← hp.origin]
    constructor
    · rintro ⟨i, eq⟩
      refine ⟨i, Finset.eq_empty_iff_forall_notMem.2 fun k hk => ?_⟩
      obtain ⟨j,hj⟩ := hq.units k
      have e : meet p q i j = 0 := congrFun eq j
      simp [unit_entry _ hj, hk] at e
    · rintro ⟨i, hi⟩
      refine ⟨i, funext fun j => ?_⟩
      simp [meet, Matrix.row, hi]

private theorem meet_rank (hp : Family G p z) (hq : Family Gᶜ q w) :
    (meet p q).rank = m := by
  apply le_antisymm
  · let A : Matrix (Fin a) (Fin m) ℝ := Matrix.of fun i k => if k ∈ p i then 1 else 0
    let B : Matrix (Fin m) (Fin b) ℝ := Matrix.of fun k j => if k ∈ q j then 1 else 0
    have eq : meet p q = A * B := by
      ext i j
      simp only [meet, Matrix.of_apply, Matrix.mul_apply, A, B]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp_all
    rw [eq]
    exact (Matrix.rank_mul_le_left A B).trans (A.rank_le_card_width.trans_eq (Fintype.card_fin m))
  · choose f hf using hp.units
    choose g hg using hq.units
    have eq : (meet p q).submatrix f g = 1 := by
      ext i j
      rw [Matrix.submatrix_apply, unit_entry _ (hg j), hf, Matrix.one_apply]
      simp [eq_comm]
    have h := (meet p q).rank_submatrix_le f g
    rwa [eq, Matrix.rank_one, Fintype.card_fin] at h

/-- Select any number of rows and columns permitted by the two origin choices.
The flags z,w are zero or one and specify exactly which zero lines occur. -/
theorem realize {z w : ℕ} (hz : z ≤ 1) (hw : w ≤ 1) (lo : m+z ≤ a) (lo' : m+w ≤ b)
    (le : Below m (a+1-z,b+1-w)) :
    ∃ M : Matrix (Fin a) (Fin b) ℝ, M.rank = m ∧ (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      Function.Injective M.row ∧ Function.Injective M.col ∧
      ((∃ i, M.row i = 0) ↔ z = 1) ∧ ((∃ j, M.col j = 0) ↔ w = 1) := by
  obtain ⟨⟨c,d⟩, hf, hi⟩ := le
  obtain ⟨G, _, c_eq, d_eq⟩ := (front_reach hf).graph
  obtain ⟨hc,hd⟩ := Prod.mk_le_mk.1 hi
  obtain ⟨p,hp⟩ := select G hz lo (by omega)
  obtain ⟨q,hq⟩ := select Gᶜ hw lo' (by omega)
  have hrow := row_info hp hq
  have hcol := row_info hq (show Family (Gᶜ)ᶜ p z by simpa)
  rw [← meet_transpose p q] at hcol
  exact ⟨meet p q, meet_rank hp hq, meet_binary hp hq, hrow.1, hcol.1, hrow.2, hcol.2⟩

/-- The exact range when no restriction is placed on zero types. -/
theorem possible_sizes :
    (∃ M : Matrix (Fin a) (Fin b) ℝ, M.rank = m ∧ (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      Function.Injective M.row ∧ Function.Injective M.col) ↔
    m ≤ a ∧ m ≤ b ∧ Below m (a,b) := by
  constructor
  · rintro ⟨M,rfl,bin,rows,cols⟩
    exact ⟨M.rank_le_card_height.trans_eq (Fintype.card_fin a),
      M.rank_le_card_width.trans_eq (Fintype.card_fin b), by
        simpa using sizes M bin rows cols⟩
  · rintro ⟨ha,hb,h⟩
    let z (n : ℕ) := if m < n then 1 else 0
    have cap (n) : z n ≤ 1 := by unfold z; split <;> omega
    have low (n) (hn : m ≤ n) : m + z n ≤ n := by unfold z; split <;> omega
    have le : Below m (a+1-z a,b+1-z b) := by
      obtain ⟨⟨c,d⟩,hf,hi⟩ := h
      have left := (front_reach hf).swap.lower
      have right := (front_reach hf).lower
      obtain ⟨hac,hbd⟩ := Prod.mk_le_mk.1 hi
      refine ⟨(c,d), hf, Prod.mk_le_mk.2 ⟨?_, ?_⟩⟩ <;> unfold z <;> split <;> omega
    obtain ⟨M, hM, bin, rows, cols, _⟩ := realize (cap a) (cap b) (low a ha) (low b hb) le
    exact ⟨M, hM, bin, rows, cols⟩

end SignProjection.Front.Parity
