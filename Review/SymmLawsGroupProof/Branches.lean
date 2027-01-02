module

public import Review.SymmLawsGroupProof.Template
public import Review.SymmLawsGroupProof.Hubs

@[expose] public section

/-! # The hub branch and the block branch of the cost of grouping -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open scoped Classical

variable {κ : Type} [Fintype κ]

/-- The transpose sign. -/
def Kind.sign : Kind → ℂ
  | .alternating => -1
  | _ => 1

theorem Kind.sign_ne (k : Kind) : k.sign ≠ 0 := by cases k <;> simp [Kind.sign]

theorem matrixOf_lower (val : κ → ℂ) (k : Kind) {n : ℕ} (ω : Fin n × Fin n → κ) {i j : Fin n} (h : i < j) :
    matrixOf val k ω j i = k.sign * matrixOf val k ω i j := by
  cases k <;> simp [matrixOf, h, h.not_gt, Kind.sign]

theorem matrixOf_upper (val : κ → ℂ) (k : Kind) {n : ℕ} (ω : Fin n × Fin n → κ) {i j : Fin n} (h : i < j) :
    matrixOf val k ω i j = val (ω (i, j)) := by simp [matrixOf, h]

/-- Letters on the last `m` of `a + m` vertices, given as letters for `Fin m`. -/
def place {a m : ℕ} (A : Fin a → Fin a → κ) (Y : Fin a → Fin m → κ) (β : Fin m × Fin m → κ) :
    Fin (a+m) × Fin (a+m) → κ := fun e =>
  Fin.addCases (fun i => Fin.addCases (fun j => A i j) (fun j => Y i j) e.2)
    (fun i => Fin.addCases (fun j => Y j i) (fun j => β (i, j)) e.2) e.1

@[simp] theorem place_inr {a m : ℕ} (A : Fin a → Fin a → κ) (Y : Fin a → Fin m → κ) (β : Fin m × Fin m → κ) (i j : Fin m) :
    place A Y β (Fin.natAdd a i, Fin.natAdd a j) = β (i, j) := by simp [place]

@[simp] theorem place_cross {a m : ℕ} (A : Fin a → Fin a → κ) (Y : Fin a → Fin m → κ) (β : Fin m × Fin m → κ) (i : Fin a) (j : Fin m) :
    place A Y β (Fin.castAdd m i, Fin.natAdd a j) = Y i j := by simp [place]

/-- The background block only sees the background letters. -/
theorem back_block (val : κ → ℂ) (k : Kind) {a m : ℕ} (ω : Fin (a+m) × Fin (a+m) → κ) (β : Fin m × Fin m → κ)
    (h : ∀ i j : Fin m, i ≤ j → ω (Fin.natAdd a i, Fin.natAdd a j) = β (i, j)) (i j : Fin m) :
    matrixOf val k ω (Fin.natAdd a i) (Fin.natAdd a j) = matrixOf val k β i j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · rw [matrixOf_upper val k ω (by simpa using h1), matrixOf_upper val k β h1, h i j h1.le]
  · subst h1; cases k <;> simp [matrixOf, h i i le_rfl]
  · rw [matrixOf_lower val k ω (by simpa using h1), matrixOf_lower val k β h1,
      matrixOf_upper val k ω (by simpa using h1), matrixOf_upper val k β h1, h j i h1.le]

/-- Second branch: `a` hubs over a prescribed background of rank `h` with classes `cl`, `D` of whose letters
differ from the modal letter `c`. The free positions are those meeting a hub. -/
theorem hub_branch {p : κ → ℝ} {δ : ℝ} (δ0 : 0 < δ) (hδ : ∀ a, δ ≤ p a) (δ1 : δ ≤ 1) (h1 : ∑ a, p a = 1)
    (val : κ → ℂ) (k : Kind) {a m h D : ℕ} (c d : κ) (hcd : val d ≠ val c) (β : Fin m × Fin m → κ)
    (B : Matrix (Fin h) (Fin h) ℂ) (hB : B.det ≠ 0) (cl : Fin m → Option (Fin h))
    (hβ : ∀ i j, matrixOf val k β i j = back B (cl i) (cl j)) (h0 : ∀ j, cl j = none → val c = 0)
    (ρ : Fin h → Fin m) (hρ : ∀ q, cl (ρ q) = some q) (hm : a + h ≤ m)
    (hD : (univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ β e ≠ c).card ≤ D) :
    0 < (pr p fun ω : Fin (a+m) × Fin (a+m) → κ => (matrixOf val k ω).rank = 2*a+h) ∧
    -lg (pr p fun ω : Fin (a+m) × Fin (a+m) → κ => (matrixOf val k ω).rank = 2*a+h) ≤
      (((univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2).card : ℝ) -
        ((univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2 ∧ e.1.1 < a).card : ℕ)) * lg (1/p c) +
        (D + (a+m : ℕ) + (2*a+h : ℕ)) * lg (1/δ) := by
  have ρi : Function.Injective ρ := fun q r h => by
    have := congrArg cl h; rw [hρ, hρ] at this; exact Option.some.inj this
  obtain ⟨e⟩ : Nonempty (Fin a ↪ {j : Fin m // j ∉ univ.image ρ}) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, card_image_of_injective _ ρi]; simp; omega)
  have eρ : ∀ i q, ρ q ≠ (e i).1 := fun i q h => (e i).2 (by rw [← h]; exact mem_image_of_mem _ (mem_univ _))
  set Q : Finset (Fin (a+m) × Fin (a+m)) := univ.filter fun e => e.2 < e.1 ∨ e.1.1 < a with hQ
  set ω₀ := place (a := a) (fun _ _ => c) (fun i j => if j = (e i).1 then d else c) β with hω
  have blk : ∀ ω : Fin (a+m) × Fin (a+m) → κ, (∀ e ∉ Q, ω e = ω₀ e) → ∀ i j : Fin m,
      matrixOf val k ω (Fin.natAdd a i) (Fin.natAdd a j) = back B (cl i) (cl j) := by
    intro ω hω' i j
    rw [back_block val k ω β (fun i j hij => ?_), hβ]
    rw [hω' _ (by simp [hQ, hij]), hω, place_inr]
  have re : ∀ ω : Fin (a+m) × Fin (a+m) → κ, (matrixOf val k ω).rank =
      ((matrixOf val k ω).submatrix finSumFinEquiv finSumFinEquiv).rank := fun ω => (rank_submatrix _ _ _).symm
  refine from_witness_bits δ0 hδ δ1 h1 val k (n := a+m) (t := 2*a+h) (D := D) c Q ω₀
    (fun e he => by simp [hQ, he]) ?_ ?_ ?_ ?_
  · congr 1; ext e
    simp only [hQ, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨Or.inr h2, h1⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2.not_gt
      · exact ⟨h2, h1⟩
  · refine le_trans ?_ hD
    refine le_trans (card_le_card (t := (univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ β e ≠ c).image
      fun e => (Fin.natAdd a e.1, Fin.natAdd a e.2)) ?_) card_image_le
    rintro ⟨i, j⟩ he
    simp only [hQ, mem_filter, mem_compl, mem_univ, true_and, not_or, not_lt] at he
    obtain ⟨⟨-, h2⟩, h3, h4⟩ := he
    obtain ⟨i', rfl⟩ : ∃ i', i = Fin.natAdd a i' := ⟨⟨i.1 - a, by omega⟩, Fin.ext (by simp; omega)⟩
    have h3' : a + i'.1 < j.1 := h3
    obtain ⟨j', rfl⟩ : ∃ j', j = Fin.natAdd a j' := ⟨⟨j.1 - a, by omega⟩, Fin.ext (by simp; omega)⟩
    refine mem_image.2 ⟨(i', j'), mem_filter.2 ⟨mem_univ _, by simpa using h3, ?_⟩, rfl⟩
    rwa [hω, place_inr] at h4
  · intro ω hω'
    rw [re]
    exact hub_upper _ B cl fun i j => by simpa using blk ω hω' i j
  · rw [re]
    have b0 := blk ω₀ fun _ _ => rfl
    refine le_antisymm (hub_upper _ B cl fun i j => by simpa using b0 i j) ?_
    have cross : ∀ (i : Fin a) (j : Fin m), matrixOf val k ω₀ (Fin.castAdd m i) (Fin.natAdd a j) =
        if j = (e i).1 then val d else val c := by
      intro i j
      rw [matrixOf_upper val k _ (by simp [Fin.lt_def]; omega), hω, place_cross]
      split <;> rfl
    refine hub_lower _ B cl (fun i j => by simpa using b0 i j) hB k.sign k.sign_ne (fun i j => ?_) ρ hρ
      (fun i => (e i).1) ?_
    · simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      exact matrixOf_lower val k _ (by simp [Fin.lt_def]; omega)
    · have : (Matrix.of fun i j => ((matrixOf val k ω₀).submatrix finSumFinEquiv finSumFinEquiv) (.inl i) (.inr (e j).1) -
          (cl (e j).1).elim 0 fun q => ((matrixOf val k ω₀).submatrix finSumFinEquiv finSumFinEquiv) (.inl i) (.inr (ρ q))) =
          diagonal fun _ : Fin a => val d - val c := by
        ext i j
        simp only [of_apply, submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, cross, diagonal_apply]
        have z : ((cl (e j).1).elim 0 fun q => if ρ q = (e i).1 then val d else val c) = val c := by
          cases hc : cl (e j).1 with
          | none => simp [h0 _ hc]
          | some q => simp [eρ]
        rw [z]
        by_cases hij : i = j
        · subst hij; simp
        · have : (e j).1 ≠ (e i).1 := fun h => hij (e.injective (Subtype.ext h)).symm
          simp [this, hij]
      rw [this, det_diagonal]
      simp [sub_ne_zero.2 hcd]

end FiniteMath.SymmLaws
