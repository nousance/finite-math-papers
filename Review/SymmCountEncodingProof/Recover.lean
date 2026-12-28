module

public import Review.SymmCountEncodingProof.Cube

@[expose] public section

/-! # Recovering a symmetric matrix from its encoding -/

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

variable {K : Type} [Field K] {s d : ℕ}

/-- The 0/1 matrix over `K` given by a Boolean table. -/
def entries (K : Type) [Field K] (U : Fin s → Fin s → Bool) : Matrix (Fin s) (Fin s) K :=
  Matrix.of fun i j => if U i j then 1 else 0

/-- The indices `G₀` kept on both sides, for the label `(A, T, Δ₂, Δ₁)`. -/
def kept (A T Δ₂ Δ₁ : Finset (Fin s)) : Finset (Fin s) := A \ (T ∪ Δ₂) ∪ Aᶜ \ (T ∪ Δ₁)

/-- The invertible block `Π` of the bordered matrix. -/
def core (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (T Δ₂ Δ₁ : Finset (Fin s)) : Matrix (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) K :=
  (bordered U Λ₁ Λ₂).submatrix (withBorder d (T ∪ Δ₂)ᶜ) (withBorder d (T ∪ Δ₁)ᶜ)

/-- The symmetric 0/1 matrices for which (2), (3) and (4) of Lemma 4.1 hold with this label. -/
def Labelled (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (A T Δ₂ Δ₁ : Finset (Fin s))
    (U : Fin s → Fin s → Bool) : Prop :=
  (∀ i j, U i j = U j i) ∧
  (∀ c ∈ Δ₂, ∃ (α : Fin s → K) (β : Fin d → K), (∀ i ∉ A \ (T ∪ Δ₂), α i = 0) ∧
    (entries K U).row c = Matrix.vecMul α (entries K U) + Λ₁.mulVec β ∧
    Λ₂.row c = Matrix.vecMul α Λ₂) ∧
  (∀ c ∈ Δ₁, ∃ (α : Fin s → K) (β : Fin d → K), (∀ i ∉ Aᶜ \ (T ∪ Δ₁), α i = 0) ∧
    (entries K U).col c = (entries K U).mulVec α + Λ₂.mulVec β ∧
    Λ₁.row c = Matrix.vecMul α Λ₁) ∧
  ∃ P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K,
    core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1 ∧ P * core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ = 1 ∧
    bordered (entries K U) Λ₁ Λ₂ =
      (bordered (entries K U) Λ₁ Λ₂).submatrix id (withBorder d (T ∪ Δ₁)ᶜ) * P *
        (bordered (entries K U) Λ₁ Λ₂).submatrix (withBorder d (T ∪ Δ₂)ᶜ) id

/-- A binary word on `G`, extended by zero. -/
def spread (K : Type) [Field K] {G : Finset (Fin s)} (x : ↥G → Bool) : Fin s → K :=
  fun i => if h : i ∈ G then (if x ⟨i, h⟩ then 1 else 0) else 0

/-- The row of an omitted index `c` at the columns of `Π`, as an affine function
of its word `x` on `G₀`. -/
def rowMap (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (c : Fin s) (x : ↥(kept A T Δ₂ Δ₁) → Bool) : ↥(T ∪ Δ₁)ᶜ ⊕ Fin d → K :=
  Sum.elim
    (fun i => if i.1 ∈ kept A T Δ₂ Δ₁ then spread K x i else
      Matrix.vecMul (fun k => bordered U Λ₁ Λ₂ (Sum.inl i.1) (withBorder d _ k)) P ⬝ᵥ
        Sum.elim (fun r => spread K x r.1) (Λ₁ c))
    (Λ₂ c)

/-- The column of an omitted index `c` at the rows of `Π`. -/
def colMap (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (c : Fin s) (x : ↥(kept A T Δ₂ Δ₁) → Bool) : ↥(T ∪ Δ₂)ᶜ ⊕ Fin d → K :=
  Sum.elim
    (fun i => if i.1 ∈ kept A T Δ₂ Δ₁ then spread K x i else
      Sum.elim (fun r => spread K x r.1) (Λ₂ c) ⬝ᵥ
        P.mulVec (fun k => bordered U Λ₁ Λ₂ (withBorder d _ k) (Sum.inl i.1)))
    (Λ₁ c)

/-- The test at two omitted indices with words `x`, `x'`. -/
def Fits (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (c c' : Fin s) (x x' : ↥(kept A T Δ₂ Δ₁) → Bool) : Prop :=
  rowMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x ⬝ᵥ P.mulVec (colMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x') = 0 ∨
  rowMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x ⬝ᵥ P.mulVec (colMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x') = 1

theorem entries_inj {U V : Fin s → Fin s → Bool} {i j i' j' : Fin s}
    (h : entries K U i j = entries K V i' j') : U i j = V i' j' := by
  simp only [entries, Matrix.of_apply] at h
  cases hx : U i j <;> cases hy : V i' j' <;> simp_all

theorem withBorder_inj (G : Finset (Fin s)) : Function.Injective (withBorder d G) :=
  Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩

/-- Coefficients supported on the rows of an invertible block are found from its columns. -/
theorem coefficients {I J R C : Type} [Fintype I] [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C]
    (B : Matrix I J K) (f : R → I) (hf : Function.Injective f) (g : C → J) (P : Matrix C R K)
    (hP : B.submatrix f g * P = 1) (b : J → K) (a : I → K) (e : b = Matrix.vecMul a B)
    (h0 : ∀ i, i ∉ Set.range f → a i = 0) :
    Matrix.vecMul (fun k => b (g k)) P = a ∘ f ∧ ∀ k, b k = (a ∘ f) ⬝ᵥ fun r => B (f r) k := by
  have h : ∀ k, b k = (a ∘ f) ⬝ᵥ fun r => B (f r) k := by
    intro k
    rw [e]
    simp only [Matrix.vecMul, dotProduct, Function.comp]
    exact (Fintype.sum_of_injective f hf (fun r => a (f r) * B (f r) k) (fun i => a i * B i k)
      (fun i hi => by rw [h0 i hi, zero_mul]) (fun _ => rfl)).symm
  refine ⟨?_, h⟩
  have : (fun k => b (g k)) = Matrix.vecMul (a ∘ f) (B.submatrix f g) := by
    funext k; exact h (g k)
  rw [this, Matrix.vecMul_vecMul, hP, Matrix.vecMul_one]

section
variable {Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K} {A T Δ₂ Δ₁ : Finset (Fin s)}
  {U : Fin s → Fin s → Bool}

theorem row_coefficients (hU : Labelled Λ₁ Λ₂ A T Δ₂ Δ₁ U)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (hP : core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1) (c : Fin s) (hc : c ∈ Δ₂) :
    (∀ r : ↥(T ∪ Δ₂)ᶜ, r.1 ∉ A \ (T ∪ Δ₂) → Matrix.vecMul (fun k =>
      bordered (entries K U) Λ₁ Λ₂ (Sum.inl c) (withBorder d (T ∪ Δ₁)ᶜ k)) P (Sum.inl r) = 0) ∧
    ∀ k, bordered (entries K U) Λ₁ Λ₂ (Sum.inl c) k = Matrix.vecMul (fun k =>
      bordered (entries K U) Λ₁ Λ₂ (Sum.inl c) (withBorder d (T ∪ Δ₁)ᶜ k)) P ⬝ᵥ
        fun r => bordered (entries K U) Λ₁ Λ₂ (withBorder d (T ∪ Δ₂)ᶜ r) k := by
  obtain ⟨α, β, h0, e1, e2⟩ := hU.2.1 c hc
  obtain ⟨h1, h2⟩ := coefficients (bordered (entries K U) Λ₁ Λ₂) (withBorder d (T ∪ Δ₂)ᶜ)
    (withBorder_inj _) (withBorder d (T ∪ Δ₁)ᶜ) P hP
    (bordered (entries K U) Λ₁ Λ₂ (Sum.inl c)) (Sum.elim α β)
    (by
      rw [vecMul_bordered, ← e1, ← e2]
      ext i; cases i <;> rfl)
    (by
      rintro (i | j) hi
      · refine h0 i fun h => hi ⟨Sum.inl ⟨i, ?_⟩, rfl⟩
        simp only [mem_sdiff] at h; exact mem_compl.2 h.2
      · exact absurd ⟨Sum.inr j, rfl⟩ hi)
  rw [h1]
  exact ⟨fun r hr => h0 r.1 hr, h2⟩

theorem column_coefficients (hU : Labelled Λ₁ Λ₂ A T Δ₂ Δ₁ U)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (hP : P * core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ = 1) (c : Fin s) (hc : c ∈ Δ₁) :
    (∀ r : ↥(T ∪ Δ₁)ᶜ, r.1 ∉ Aᶜ \ (T ∪ Δ₁) → P.mulVec (fun k =>
      bordered (entries K U) Λ₁ Λ₂ (withBorder d (T ∪ Δ₂)ᶜ k) (Sum.inl c)) (Sum.inl r) = 0) ∧
    ∀ k, bordered (entries K U) Λ₁ Λ₂ k (Sum.inl c) =
      (fun r => bordered (entries K U) Λ₁ Λ₂ k (withBorder d (T ∪ Δ₁)ᶜ r)) ⬝ᵥ P.mulVec (fun k =>
        bordered (entries K U) Λ₁ Λ₂ (withBorder d (T ∪ Δ₂)ᶜ k) (Sum.inl c)) := by
  obtain ⟨α, β, h0, e1, e2⟩ := hU.2.2.1 c hc
  obtain ⟨h1, h2⟩ := coefficients (bordered (entries K U) Λ₁ Λ₂).transpose
    (withBorder d (T ∪ Δ₁)ᶜ) (withBorder_inj _) (withBorder d (T ∪ Δ₂)ᶜ) P.transpose
    (by
      have := congrArg Matrix.transpose hP
      rw [Matrix.transpose_mul, Matrix.transpose_one] at this
      exact this)
    (fun k => bordered (entries K U) Λ₁ Λ₂ k (Sum.inl c)) (Sum.elim α β)
    (by
      rw [bordered_transpose, vecMul_bordered, Matrix.vecMul_transpose, ← e1, ← e2]
      ext i; cases i <;> rfl)
    (by
      rintro (i | j) hi
      · refine h0 i fun h => hi ⟨Sum.inl ⟨i, ?_⟩, rfl⟩
        simp only [mem_sdiff] at h; exact mem_compl.2 h.2
      · exact absurd ⟨Sum.inr j, rfl⟩ hi)
  rw [Matrix.vecMul_transpose] at h1
  rw [h1]
  refine ⟨fun r hr => h0 r.1 hr, fun k => ?_⟩
  rw [dotProduct_comm]; exact h2 k

/-- The word of an omitted index. -/
def word (U : Fin s → Fin s → Bool) (G : Finset (Fin s)) (c : Fin s) : ↥G → Bool := fun i => U c i

theorem spread_word (U : Fin s → Fin s → Bool) (G : Finset (Fin s)) (c i : Fin s) :
    spread K (word U G c) i = if i ∈ G then entries K U c i else 0 := by
  by_cases h : i ∈ G
  · simp only [spread, word, h, entries, dite_eq_left, ite_eq_left, Matrix.of_apply]
    congr
  · simp [spread, h]

theorem mem_kept_of (h1 : Δ₁ ⊆ Aᶜ \ T) {i : Fin s} (hi : i ∈ (T ∪ Δ₂)ᶜ) :
    i ∈ kept A T Δ₂ Δ₁ ∨ (i ∈ Δ₁ ∧ i ∉ A) := by
  have := @h1 i
  simp only [kept, mem_union, mem_sdiff, mem_compl] at *; tauto

theorem mem_kept_of' (h2 : Δ₂ ⊆ A \ T) {i : Fin s} (hi : i ∈ (T ∪ Δ₁)ᶜ) :
    i ∈ kept A T Δ₂ Δ₁ ∨ (i ∈ Δ₂ ∧ i ∈ A) := by
  have := @h2 i
  simp only [kept, mem_union, mem_sdiff, mem_compl] at *; tauto

theorem symm_entries (h : ∀ i j, U i j = U j i) (i j : Fin s) :
    entries K U i j = entries K U j i := by simp [entries, h i j]

theorem rowMap_word (h1 : Δ₁ ⊆ Aᶜ \ T) (h2 : Δ₂ ⊆ A \ T) (hU : Labelled Λ₁ Λ₂ A T Δ₂ Δ₁ U)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (hP : core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1) (c : Fin s) :
    rowMap (entries K U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c (word U _ c) =
      fun k => bordered (entries K U) Λ₁ Λ₂ (Sum.inl c) (withBorder d (T ∪ Δ₁)ᶜ k) := by
  funext k
  rcases k with i | j
  · change (if _ then _ else _) = entries K U c i.1
    split_ifs with hi
    · rw [spread_word, ite_eq_left hi]
    · have hi2 := ((mem_kept_of' h2 i.2).resolve_left hi).1
      obtain ⟨z, e⟩ := row_coefficients hU P hP i.1 hi2
      rw [symm_entries (K := K) hU.1 c i.1]
      refine Eq.trans ?_ (e (Sum.inl c)).symm
      refine Finset.sum_congr rfl fun r _ => ?_
      rcases r with r | j
      · by_cases hr : r.1 ∈ A \ (T ∪ Δ₂)
        · congr 1
          change spread K (word U _ c) r.1 = entries K U r.1 c
          rw [spread_word, ite_eq_left (show r.1 ∈ kept A T Δ₂ Δ₁ from mem_union_left _ hr),
            symm_entries (K := K) hU.1]
        · rw [z r hr, zero_mul, zero_mul]
      · rfl
  · rfl

theorem colMap_word (h1 : Δ₁ ⊆ Aᶜ \ T) (h2 : Δ₂ ⊆ A \ T) (hU : Labelled Λ₁ Λ₂ A T Δ₂ Δ₁ U)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (hP : P * core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ = 1) (c : Fin s) :
    colMap (entries K U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c (word U _ c) =
      fun k => bordered (entries K U) Λ₁ Λ₂ (withBorder d (T ∪ Δ₂)ᶜ k) (Sum.inl c) := by
  funext k
  rcases k with i | j
  · change (if _ then _ else _) = entries K U i.1 c
    split_ifs with hi
    · rw [spread_word, ite_eq_left hi, symm_entries hU.1]
    · have hi2 := ((mem_kept_of h1 i.2).resolve_left hi).1
      obtain ⟨z, e⟩ := column_coefficients hU P hP i.1 hi2
      rw [symm_entries (K := K) hU.1 i.1 c]
      refine Eq.trans ?_ (e (Sum.inl c)).symm
      refine Finset.sum_congr rfl fun r _ => ?_
      rcases r with r | j
      · by_cases hr : r.1 ∈ Aᶜ \ (T ∪ Δ₁)
        · congr 1
          change spread K (word U _ c) r.1 = entries K U c r.1
          rw [spread_word, ite_eq_left (show r.1 ∈ kept A T Δ₂ Δ₁ from mem_union_right _ hr)]
        · rw [z r hr, mul_zero, mul_zero]
      · rfl
  · rfl

theorem entry_factor (hU : Labelled Λ₁ Λ₂ A T Δ₂ Δ₁ U)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (hP : core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1) (c c' : Fin s) :
    entries K U c c' =
      (fun k => bordered (entries K U) Λ₁ Λ₂ (Sum.inl c) (withBorder d (T ∪ Δ₁)ᶜ k)) ⬝ᵥ
        P.mulVec fun k => bordered (entries K U) Λ₁ Λ₂ (withBorder d (T ∪ Δ₂)ᶜ k) (Sum.inl c') := by
  obtain ⟨Q, q1, q2, q3⟩ := hU.2.2.2
  have hQ : Q = P := by
    calc Q = Q * (core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ * P) := by rw [hP, Matrix.mul_one]
      _ = P := by rw [← Matrix.mul_assoc, q2, Matrix.one_mul]
  subst hQ
  change bordered (entries K U) Λ₁ Λ₂ (Sum.inl c) (Sum.inl c') = _
  conv_lhs => rw [q3]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  rfl

theorem fits_word (h1 : Δ₁ ⊆ Aᶜ \ T) (h2 : Δ₂ ⊆ A \ T) (hU : Labelled Λ₁ Λ₂ A T Δ₂ Δ₁ U)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (hP : core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1)
    (hP' : P * core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ = 1) (c c' : Fin s) :
    Fits (entries K U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c c' (word U _ c) (word U _ c') := by
  unfold Fits
  rw [rowMap_word h1 h2 hU P hP, colMap_word h1 h2 hU P hP', ← entry_factor hU P hP]
  simp only [entries, Matrix.of_apply]
  split <;> simp

/-- Two matrices agree on the blocks stored in steps (i) to (ii-c). -/
def SameBase (A T Δ₂ Δ₁ : Finset (Fin s)) (U V : Fin s → Fin s → Bool) : Prop :=
  (∀ i ∈ kept A T Δ₂ Δ₁, ∀ j ∈ kept A T Δ₂ Δ₁, U i j = V i j) ∧
  (∀ c ∈ Δ₂, ∀ i ∈ kept A T Δ₂ Δ₁, U c i = V c i) ∧
  (∀ c ∈ Δ₁, ∀ i ∈ kept A T Δ₂ Δ₁, U c i = V c i) ∧
  (∀ c ∈ Δ₂, ∀ c' ∈ Δ₂, U c c' = V c c') ∧ (∀ c ∈ Δ₁, ∀ c' ∈ Δ₁, U c c' = V c c')

variable {V : Fin s → Fin s → Bool}

/-- Step (ii-d): the cross block costs nothing. -/
theorem cross_block (h1 : Δ₁ ⊆ Aᶜ \ T) (h2 : Δ₂ ⊆ A \ T) (hU : Labelled Λ₁ Λ₂ A T Δ₂ Δ₁ U)
    (hV : Labelled Λ₁ Λ₂ A T Δ₂ Δ₁ V) (h : SameBase A T Δ₂ Δ₁ U V)
    (c : Fin s) (hc : c ∈ Δ₂) (c' : Fin s) (hc' : c' ∈ Δ₁) : U c c' = V c c' := by
  obtain ⟨P, p1, -, -⟩ := hU.2.2.2
  obtain ⟨Q, q1, -, -⟩ := hV.2.2.2
  obtain ⟨z, e⟩ := row_coefficients hU P p1 c hc
  obtain ⟨-, e'⟩ := row_coefficients hV Q q1 c hc
  set p := Matrix.vecMul (fun k =>
      bordered (entries K U) Λ₁ Λ₂ (Sum.inl c) (withBorder d (T ∪ Δ₁)ᶜ k)) P with hp
  obtain ⟨b00, b20, b10, b22, b11⟩ := h
  have ent : ∀ i j, U i j = V i j → entries K U i j = entries K V i j := fun i j h => by
    simp [entries, h]
  have hcol : ∀ k : Fin s ⊕ Fin d, (∀ i, k = Sum.inl i → i ∈ kept A T Δ₂ Δ₁ ∨ i ∈ Δ₂ ∨ i ∈ Δ₁) →
      (p ⬝ᵥ fun r => bordered (entries K U) Λ₁ Λ₂ (withBorder d (T ∪ Δ₂)ᶜ r) k) =
      p ⬝ᵥ fun r => bordered (entries K V) Λ₁ Λ₂ (withBorder d (T ∪ Δ₂)ᶜ r) k := by
    intro k hk
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases r with r | j
    · by_cases hr : r.1 ∈ A \ (T ∪ Δ₂)
      · have hr' : r.1 ∈ kept A T Δ₂ Δ₁ := mem_union_left _ hr
        congr 1
        rcases k with i | j
        · change entries K U r.1 i = entries K V r.1 i
          refine ent _ _ ?_
          rcases hk i rfl with hi | hi | hi
          · exact b00 _ hr' _ hi
          · rw [hU.1, hV.1]; exact b20 _ hi _ hr'
          · rw [hU.1, hV.1]; exact b10 _ hi _ hr'
        · rfl
      · dsimp only; rw [z r hr, zero_mul, zero_mul]
    · congr 1
  have hrow : (fun k => bordered (entries K V) Λ₁ Λ₂ (Sum.inl c) (withBorder d (T ∪ Δ₁)ᶜ k)) =
      Matrix.vecMul p (core (entries K V) Λ₁ Λ₂ T Δ₂ Δ₁) := by
    funext k
    have hk : ∀ i, withBorder d (T ∪ Δ₁)ᶜ k = Sum.inl i → i ∈ kept A T Δ₂ Δ₁ ∨ i ∈ Δ₂ ∨ i ∈ Δ₁ := by
      intro i hi
      rcases k with k | j
      · obtain rfl : k.1 = i := Sum.inl.inj hi
        rcases mem_kept_of' (A := A) (Δ₂ := Δ₂) h2 k.2 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h.1)
      · cases hi
    refine Eq.trans ?_ ((e (withBorder d (T ∪ Δ₁)ᶜ k)).trans (hcol _ hk))
    rcases k with k | j
    · change entries K V c k.1 = entries K U c k.1
      refine (ent _ _ ?_).symm
      rcases mem_kept_of' (A := A) (Δ₂ := Δ₂) h2 k.2 with h | h
      · exact b20 _ hc _ h
      · exact b22 _ hc _ h.1
    · rfl
  have hq : Matrix.vecMul (fun k =>
      bordered (entries K V) Λ₁ Λ₂ (Sum.inl c) (withBorder d (T ∪ Δ₁)ᶜ k)) Q = p := by
    rw [hrow, Matrix.vecMul_vecMul, q1, Matrix.vecMul_one]
  rw [hq] at e'
  refine entries_inj (K := K) (Eq.trans (e (Sum.inl c')) (Eq.trans (hcol _ ?_) (e' (Sum.inl c')).symm))
  intro i hi
  obtain rfl : c' = i := Sum.inl.inj hi
  exact Or.inr (Or.inr hc')

/-- The stored blocks and the words determine the matrix. -/
theorem recover (h1 : Δ₁ ⊆ Aᶜ \ T) (h2 : Δ₂ ⊆ A \ T) (hU : Labelled Λ₁ Λ₂ A T Δ₂ Δ₁ U)
    (hV : Labelled Λ₁ Λ₂ A T Δ₂ Δ₁ V) (h : SameBase A T Δ₂ Δ₁ U V) :
    core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ = core (entries K V) Λ₁ Λ₂ T Δ₂ Δ₁ ∧
    (∀ P c x, rowMap (entries K U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c x =
      rowMap (entries K V) Λ₁ Λ₂ A T Δ₂ Δ₁ P c x) ∧
    (∀ P c x, colMap (entries K U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c x =
      colMap (entries K V) Λ₁ Λ₂ A T Δ₂ Δ₁ P c x) ∧
    ((∀ c ∈ T, word U (kept A T Δ₂ Δ₁) c = word V (kept A T Δ₂ Δ₁) c) → U = V) := by
  have cr := cross_block h1 h2 hU hV h
  obtain ⟨b00, b20, b10, b22, b11⟩ := h
  have ent : ∀ i j, U i j = V i j → entries K U i j = entries K V i j := fun i j h => by
    simp [entries, h]
  have big : ∀ i j, (i ∈ kept A T Δ₂ Δ₁ ∨ i ∈ Δ₂ ∨ i ∈ Δ₁) → (j ∈ kept A T Δ₂ Δ₁ ∨ j ∈ Δ₂ ∨ j ∈ Δ₁) →
      U i j = V i j := by
    rintro i j (hi | hi | hi) (hj | hj | hj)
    · exact b00 _ hi _ hj
    · rw [hU.1, hV.1]; exact b20 _ hj _ hi
    · rw [hU.1, hV.1]; exact b10 _ hj _ hi
    · exact b20 _ hi _ hj
    · exact b22 _ hi _ hj
    · exact cr _ hi _ hj
    · exact b10 _ hi _ hj
    · rw [hU.1, hV.1]; exact cr _ hj _ hi
    · exact b11 _ hi _ hj
  have mr : ∀ i ∈ (T ∪ Δ₂)ᶜ, i ∈ kept A T Δ₂ Δ₁ ∨ i ∈ Δ₂ ∨ i ∈ Δ₁ := fun i hi => by
    rcases mem_kept_of (Δ₂ := Δ₂) h1 hi with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h.1)
  have mc : ∀ i ∈ (T ∪ Δ₁)ᶜ, i ∈ kept A T Δ₂ Δ₁ ∨ i ∈ Δ₂ ∨ i ∈ Δ₁ := fun i hi => by
    rcases mem_kept_of' (Δ₁ := Δ₁) h2 hi with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h.1)
  have hcore : core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ = core (entries K V) Λ₁ Λ₂ T Δ₂ Δ₁ := by
    ext r k
    rcases r with r | j <;> rcases k with k | j'
    · exact ent _ _ (big _ _ (mr _ r.2) (mc _ k.2))
    all_goals rfl
  have hrow : ∀ P c x, rowMap (entries K U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c x =
      rowMap (entries K V) Λ₁ Λ₂ A T Δ₂ Δ₁ P c x := by
    intro P c x
    unfold rowMap
    congr 1
    funext i
    split_ifs with hi
    · rfl
    · congr 2
      funext k
      rcases k with k | j
      · exact ent _ _ (big _ _ (mc _ i.2) (mc _ k.2))
      · rfl
  have hcol : ∀ P c x, colMap (entries K U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c x =
      colMap (entries K V) Λ₁ Λ₂ A T Δ₂ Δ₁ P c x := by
    intro P c x
    unfold colMap
    congr 1
    funext i
    split_ifs with hi
    · rfl
    · congr 2
      funext k
      rcases k with k | j
      · exact ent _ _ (big _ _ (mr _ k.2) (mr _ i.2))
      · rfl
  refine ⟨hcore, hrow, hcol, fun hw => ?_⟩
  obtain ⟨P, p1, p2, -⟩ := hU.2.2.2
  have q1 := p1
  have q2 := p2
  rw [hcore] at q1 q2
  have rowT : ∀ c ∈ T, (fun k => bordered (entries K U) Λ₁ Λ₂ (Sum.inl c) (withBorder d (T ∪ Δ₁)ᶜ k)) =
      fun k => bordered (entries K V) Λ₁ Λ₂ (Sum.inl c) (withBorder d (T ∪ Δ₁)ᶜ k) := by
    intro c hc
    rw [← rowMap_word h1 h2 hU P p1, ← rowMap_word h1 h2 hV P q1, hw c hc, hrow]
  have colT : ∀ c ∈ T, (fun k => bordered (entries K U) Λ₁ Λ₂ (withBorder d (T ∪ Δ₂)ᶜ k) (Sum.inl c)) =
      fun k => bordered (entries K V) Λ₁ Λ₂ (withBorder d (T ∪ Δ₂)ᶜ k) (Sum.inl c) := by
    intro c hc
    rw [← colMap_word h1 h2 hU P p2, ← colMap_word h1 h2 hV P q2, hw c hc, hcol]
  have hT : ∀ c ∈ T, ∀ i, U c i = V c i := by
    intro c hc i
    by_cases hi : i ∈ T
    · refine entries_inj (K := K) ?_
      rw [entry_factor hU P p1, entry_factor hV P q1, rowT c hc, colT i hi]
    · by_cases h3 : i ∈ Δ₁
      · have h4 : i ∈ (T ∪ Δ₂)ᶜ := by
          have := @h1 i h3; have := @h2 i
          simp only [mem_union, mem_sdiff, mem_compl] at *; tauto
        rw [hU.1, hV.1]
        exact entries_inj (K := K) (congrFun (colT c hc) (Sum.inl ⟨i, h4⟩))
      · have h4 : i ∈ (T ∪ Δ₁)ᶜ := by simp [hi, h3]
        exact entries_inj (K := K) (congrFun (rowT c hc) (Sum.inl ⟨i, h4⟩))
  funext i j
  by_cases hi : i ∈ T
  · exact hT i hi j
  by_cases hj : j ∈ T
  · rw [hU.1, hV.1]; exact hT j hj i
  have cl : ∀ i ∉ T, i ∈ kept A T Δ₂ Δ₁ ∨ i ∈ Δ₂ ∨ i ∈ Δ₁ := fun i hi => by
    simp only [kept, mem_union, mem_sdiff, mem_compl]; tauto
  exact big _ _ (cl _ hi) (cl _ hj)

end

end FiniteMath.SymmCount
