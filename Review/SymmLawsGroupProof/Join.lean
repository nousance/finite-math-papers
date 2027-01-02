module

public import Review.SymmLawsGroupProof.Attach

@[expose] public section

/-! # A free block joined to an arbitrary hollow symmetric background -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open scoped Classical

variable {κ : Type} [Fintype κ]

theorem join_of (val : κ → ℂ) {a m : ℕ} (c : κ) (β : Fin m × Fin m → κ) (ω : Fin (a+m) × Fin (a+m) → κ)
    (h1 : ∀ i j : Fin m, i ≤ j → ω (Fin.natAdd a i, Fin.natAdd a j) = β (i, j))
    (h2 : ∀ (i : Fin a) (j : Fin m), ω (Fin.castAdd m i, Fin.natAdd a j) = c) :
    (matrixOf val .hollow ω).rank =
      (join (matrixOf val .hollow β) (Matrix.of fun i j : Fin a => matrixOf val .hollow ω (Fin.castAdd m i) (Fin.castAdd m j)) (val c)).rank := by
  rw [← rank_submatrix (matrixOf val .hollow ω) ((Equiv.sumComm _ _).trans finSumFinEquiv) ((Equiv.sumComm _ _).trans finSumFinEquiv)]
  congr 1
  have cross : ∀ (i : Fin a) (j : Fin m), matrixOf val .hollow ω (Fin.castAdd m i) (Fin.natAdd a j) = val c := by
    intro i j
    rw [matrixOf_upper val _ _ (by simp [Fin.lt_def]; omega), h2]
  ext (i | i) (j | j)
  · simp [join, back_block val .hollow ω β h1]
  · simp [join, hollow_symm val ω (Fin.castAdd m j), cross]
  · simp [join, cross]
  · simp [join]

theorem hollow_isSymm (val : κ → ℂ) {m : ℕ} (β : Fin m × Fin m → κ) : (matrixOf val .hollow β).IsSymm := by
  ext i j; exact hollow_symm val β i j

/-- The completion of the text, as letters. -/
theorem completed (val : κ → ℂ) (hv : Function.Injective val) (h2 : 2 ≤ Fintype.card κ) (hz : ∀ a, val a ≠ 0) (c : κ)
    {u m : ℕ} (hu : 3 ≤ u) (β : Fin m × Fin m → κ) : ∃ A : Fin u → Fin u → κ,
      (matrixOf val .hollow (place A (fun _ _ => c) β)).rank = visible (matrixOf val .hollow β) (val c) + u := by
  obtain ⟨A, ⟨a1, a2, a3⟩, hA⟩ := short_completion (univ.image val) (by rw [card_image_of_injective _ hv, card_univ]; exact h2) true (val c)
    (mem_image_of_mem _ (mem_univ _)) (fun h => by obtain ⟨a, -, h⟩ := mem_image.1 h; exact absurd h (hz a))
    (matrixOf val .hollow β) (hollow_isSymm val β) hu
  have : ∀ i j, ∃ a, i ≠ j → val a = A i j := by
    intro i j
    by_cases h : i = j
    · exact ⟨c, fun h' => absurd h h'⟩
    · obtain ⟨a, -, ha⟩ := mem_image.1 (a2 i j h); exact ⟨a, fun _ => ha⟩
  choose B hB using this
  refine ⟨B, ?_⟩
  have pl : ∀ i j : Fin u, place B (fun _ _ => c) β (Fin.castAdd m i, Fin.castAdd m j) = B i j := by
    intro i j; simp only [place, Fin.addCases_left]
  rw [join_of val c β _ (fun i j _ => place_inr _ _ _ _ _) (fun i j => place_cross _ _ _ _ _)]
  have e : (Matrix.of fun i j : Fin u => matrixOf val .hollow (place B (fun _ _ => c) β) (Fin.castAdd m i) (Fin.castAdd m j)) = A := by
    ext i j
    simp only [of_apply]
    rcases lt_trichotomy i j with h | h | h
    · rw [matrixOf_upper val _ _ (show Fin.castAdd m i < Fin.castAdd m j from h), pl, hB _ _ h.ne]
    · subst h; have := a3 i; simp only [ite_true] at this; rw [this]; simp [matrixOf]
    · rw [hollow_symm, matrixOf_upper val _ _ (show Fin.castAdd m j < Fin.castAdd m i from h), pl, hB _ _ h.ne]
      exact congrFun (congrFun a1 i) j
  rw [e]
  exact le_antisymm (join_upper _ (hollow_isSymm val β) _ _) hA

/-- First branch over any background: `a ≥ 3` free vertices joined with the modal letter. -/
theorem free_branch' {p : κ → ℝ} {δ : ℝ} (δ0 : 0 < δ) (hδ : ∀ a, δ ≤ p a) (δ1 : δ ≤ 1) (h1 : ∑ a, p a = 1)
    (val : κ → ℂ) (hv : Function.Injective val) (h2 : 2 ≤ Fintype.card κ) (hz : ∀ a, val a ≠ 0)
    {a m h D : ℕ} (c : κ) (ha : 3 ≤ a) (β : Fin m × Fin m → κ) (hh : visible (matrixOf val .hollow β) (val c) = h)
    (hD : (univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ β e ≠ c).card ≤ D) :
    0 < (pr p fun ω : Fin (a+m) × Fin (a+m) → κ => (matrixOf val .hollow ω).rank = a+h) ∧
    -lg (pr p fun ω : Fin (a+m) × Fin (a+m) → κ => (matrixOf val .hollow ω).rank = a+h) ≤
      (((univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2).card : ℝ) -
        ((univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2 ∧ e.2.1 < a).card : ℕ)) * lg (1/p c) +
        (D + (a+m : ℕ) + (a+h : ℕ)) * lg (1/δ) := by
  obtain ⟨A, hA⟩ := completed val hv h2 hz c ha β
  set Q : Finset (Fin (a+m) × Fin (a+m)) := univ.filter fun e => e.2 < e.1 ∨ e.1.1 < a ∧ e.2.1 < a with hQ
  set ω₀ := place A (fun _ _ => c) β with hω
  have up : ∀ ω : Fin (a+m) × Fin (a+m) → κ, (∀ e ∉ Q, ω e = ω₀ e) → (matrixOf val .hollow ω).rank ≤ a+h := by
    intro ω hω'
    rw [join_of val c β ω (fun i j hij => by rw [hω' _ (by simp [hQ, hij]), hω, place_inr]) (fun i j => by
      rw [hω' _ (fun hh => by
        have := (mem_filter.1 hh).2
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at this; omega), hω, place_cross]), ← hh]
    exact (join_upper _ (hollow_isSymm val β) _ _).trans (Nat.add_comm _ _).le
  refine from_witness_bits δ0 hδ δ1 h1 val .hollow (n := a+m) (t := a+h) (D := D) c Q ω₀
    (fun e he => by simp [hQ, he]) ?_ ?_ up (by rw [hA, hh, add_comm])
  · congr 1; ext e
    simp only [hQ, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : e.1.1 < e.2.1 := h1
      exact ⟨Or.inr ⟨by omega, h2⟩, h1⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2.not_gt
      · exact ⟨h2, h1.2⟩
  · refine le_trans ?_ hD
    refine le_trans (card_le_card (t := (univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ β e ≠ c).image
      fun e => (Fin.natAdd a e.1, Fin.natAdd a e.2)) ?_) card_image_le
    rintro ⟨i, j⟩ he
    simp only [hQ, mem_filter, mem_compl, mem_univ, true_and, not_or, not_lt] at he
    obtain ⟨⟨-, h2⟩, h3, h4⟩ := he
    have h3v : i.1 < j.1 := h3
    have h2' : a ≤ j.1 := by by_contra hh; exact h2 ⟨by omega, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = Fin.natAdd a j' := ⟨⟨j.1 - a, by omega⟩, Fin.ext (by simp; omega)⟩
    by_cases hi : i.1 < a
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin a, i = Fin.castAdd m i' := ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
      rw [hω, place_cross] at h4; exact absurd rfl h4
    obtain ⟨i', rfl⟩ : ∃ i', i = Fin.natAdd a i' := ⟨⟨i.1 - a, by omega⟩, Fin.ext (by simp; omega)⟩
    refine mem_image.2 ⟨(i', j'), mem_filter.2 ⟨mem_univ _, by simpa using h3, ?_⟩, rfl⟩
    rwa [hω, place_inr] at h4

/-- Deviations after completing with `u` vertices. -/
theorem place_dev {u m D : ℕ} (c : κ) (A : Fin u → Fin u → κ) (β : Fin m × Fin m → κ)
    (hD : (univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ β e ≠ c).card ≤ D) :
    (univ.filter fun e : Fin (u+m) × Fin (u+m) => e.1 < e.2 ∧ place A (fun _ _ => c) β e ≠ c).card ≤ u*u + D := by
  have : (univ.filter fun e : Fin (u+m) × Fin (u+m) => e.1 < e.2 ∧ place A (fun _ _ => c) β e ≠ c) ⊆
      ((univ : Finset (Fin u × Fin u)).image fun e => (Fin.castAdd m e.1, Fin.castAdd m e.2)) ∪
      ((univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ β e ≠ c).image fun e => (Fin.natAdd u e.1, Fin.natAdd u e.2)) := by
    rintro ⟨i, j⟩ he
    obtain ⟨h1, h2⟩ := (mem_filter.1 he).2
    have h1v : i.1 < j.1 := h1
    rw [mem_union]
    by_cases hi : i.1 < u
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin u, i = Fin.castAdd m i' := ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
      by_cases hj : j.1 < u
      · obtain ⟨j', rfl⟩ : ∃ j' : Fin u, j = Fin.castAdd m j' := ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
        exact Or.inl (mem_image.2 ⟨(i', j'), mem_univ _, rfl⟩)
      · obtain ⟨j', rfl⟩ : ∃ j', j = Fin.natAdd u j' := ⟨⟨j.1 - u, by omega⟩, Fin.ext (by simp; omega)⟩
        rw [place_cross] at h2; exact absurd rfl h2
    · obtain ⟨i', rfl⟩ : ∃ i', i = Fin.natAdd u i' := ⟨⟨i.1 - u, by omega⟩, Fin.ext (by simp; omega)⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = Fin.natAdd u j' := ⟨⟨j.1 - u, by omega⟩, Fin.ext (by simp; omega)⟩
      rw [place_inr] at h2
      exact Or.inr (mem_image.2 ⟨(i', j'), mem_filter.2 ⟨mem_univ _, by simpa using h1, h2⟩, rfl⟩)
  refine (card_le_card this).trans ((card_union_le _ _).trans (add_le_add (card_image_le.trans (by simp)) (card_image_le.trans hD)))

end FiniteMath.SymmLaws
