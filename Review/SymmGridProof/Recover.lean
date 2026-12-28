module

public import Review.SymmCountEncodingProof.Encode

@[expose] public section

/-! # Recovering a matrix with `Aᵀ = εA` over a finite pool from its encoding -/

noncomputable section
namespace FiniteMath.SymmGrid
open Finset FiniteMath.SymmCount
open scoped Classical

variable {K : Type} [Field K] {s d : ℕ}

/-- A finite pool of field elements containing zero, closed under a sign `ε`. -/
structure Pool (K : Type) [Field K] where
  Sym : Type
  fin : Fintype Sym
  val : Sym → K
  inj : Function.Injective val
  zero : Sym
  val_zero : val zero = 0
  opp : Sym → Sym
  ε : K
  sq : ε * ε = 1
  val_opp : ∀ x, val (opp x) = ε * val x

instance (Γ : Pool K) : Fintype Γ.Sym := Γ.fin

variable {Γ : Pool K}

theorem Pool.opp_opp (Γ : Pool K) (x : Γ.Sym) : Γ.opp (Γ.opp x) = x := Γ.inj (by
  rw [Γ.val_opp, Γ.val_opp, ← mul_assoc, Γ.sq, one_mul])

/-- The matrix over `K` given by a table of symbols. -/
def entries (Γ : Pool K) (U : Fin s → Fin s → Γ.Sym) : Matrix (Fin s) (Fin s) K :=
  Matrix.of fun i j => Γ.val (U i j)

/-- The matrices with `Uᵀ = εU` for which (2), (3) and (4) of Lemma 4.1 hold with this label. -/
def Labelled (Γ : Pool K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (A T Δ₂ Δ₁ : Finset (Fin s))
    (U : Fin s → Fin s → Γ.Sym) : Prop :=
  (∀ i j, U i j = Γ.opp (U j i)) ∧
  (∀ c ∈ Δ₂, ∃ (α : Fin s → K) (β : Fin d → K), (∀ i ∉ A \ (T ∪ Δ₂), α i = 0) ∧
    (entries Γ U).row c = Matrix.vecMul α (entries Γ U) + Λ₁.mulVec β ∧
    Λ₂.row c = Matrix.vecMul α Λ₂) ∧
  (∀ c ∈ Δ₁, ∃ (α : Fin s → K) (β : Fin d → K), (∀ i ∉ Aᶜ \ (T ∪ Δ₁), α i = 0) ∧
    (entries Γ U).col c = (entries Γ U).mulVec α + Λ₂.mulVec β ∧
    Λ₁.row c = Matrix.vecMul α Λ₁) ∧
  ∃ P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K,
    core (entries Γ U) Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1 ∧ P * core (entries Γ U) Λ₁ Λ₂ T Δ₂ Δ₁ = 1 ∧
    bordered (entries Γ U) Λ₁ Λ₂ =
      (bordered (entries Γ U) Λ₁ Λ₂).submatrix id (withBorder d (T ∪ Δ₁)ᶜ) * P *
        (bordered (entries Γ U) Λ₁ Λ₂).submatrix (withBorder d (T ∪ Δ₂)ᶜ) id

/-- A word on `G`, extended by zero. -/
def spread (Γ : Pool K) {G : Finset (Fin s)} (x : ↥G → Γ.Sym) : Fin s → K :=
  fun i => if h : i ∈ G then Γ.val (x ⟨i, h⟩) else 0

/-- The row of an omitted index `c` at the columns of `Π`, as an affine function
of its word `x` on `G₀`. -/
def rowMap (Γ : Pool K) (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (c : Fin s) (x : ↥(kept A T Δ₂ Δ₁) → Γ.Sym) : ↥(T ∪ Δ₁)ᶜ ⊕ Fin d → K :=
  Sum.elim
    (fun i => if i.1 ∈ kept A T Δ₂ Δ₁ then spread Γ x i else
      Γ.ε * (Matrix.vecMul (fun k => bordered U Λ₁ Λ₂ (Sum.inl i.1) (withBorder d _ k)) P ⬝ᵥ
        Sum.elim (fun r => Γ.ε * spread Γ x r.1) (Λ₁ c)))
    (Λ₂ c)

/-- The column of an omitted index `c` at the rows of `Π`. -/
def colMap (Γ : Pool K) (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (c : Fin s) (x : ↥(kept A T Δ₂ Δ₁) → Γ.Sym) : ↥(T ∪ Δ₂)ᶜ ⊕ Fin d → K :=
  Sum.elim
    (fun i => Γ.ε * if i.1 ∈ kept A T Δ₂ Δ₁ then spread Γ x i else
      Sum.elim (fun r => spread Γ x r.1) (Λ₂ c) ⬝ᵥ
        P.mulVec (fun k => bordered U Λ₁ Λ₂ (withBorder d _ k) (Sum.inl i.1)))
    (Λ₁ c)

/-- The test at two omitted indices with words `x`, `x'`. -/
def Fits (Γ : Pool K) (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (c c' : Fin s) (x x' : ↥(kept A T Δ₂ Δ₁) → Γ.Sym) : Prop :=
  ∃ γ, rowMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x ⬝ᵥ P.mulVec (colMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x') = Γ.val γ

theorem entries_inj {U V : Fin s → Fin s → Γ.Sym} {i j i' j' : Fin s}
    (h : entries Γ U i j = entries Γ V i' j') : U i j = V i' j' := by
  exact Γ.inj h

section
variable {Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K} {A T Δ₂ Δ₁ : Finset (Fin s)}
  {U : Fin s → Fin s → Γ.Sym}

theorem row_coefficients (hU : Labelled Γ Λ₁ Λ₂ A T Δ₂ Δ₁ U)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (hP : core (entries Γ U) Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1) (c : Fin s) (hc : c ∈ Δ₂) :
    (∀ r : ↥(T ∪ Δ₂)ᶜ, r.1 ∉ A \ (T ∪ Δ₂) → Matrix.vecMul (fun k =>
      bordered (entries Γ U) Λ₁ Λ₂ (Sum.inl c) (withBorder d (T ∪ Δ₁)ᶜ k)) P (Sum.inl r) = 0) ∧
    ∀ k, bordered (entries Γ U) Λ₁ Λ₂ (Sum.inl c) k = Matrix.vecMul (fun k =>
      bordered (entries Γ U) Λ₁ Λ₂ (Sum.inl c) (withBorder d (T ∪ Δ₁)ᶜ k)) P ⬝ᵥ
        fun r => bordered (entries Γ U) Λ₁ Λ₂ (withBorder d (T ∪ Δ₂)ᶜ r) k := by
  obtain ⟨α, β, h0, e1, e2⟩ := hU.2.1 c hc
  obtain ⟨h1, h2⟩ := coefficients (bordered (entries Γ U) Λ₁ Λ₂) (withBorder d (T ∪ Δ₂)ᶜ)
    (withBorder_inj _) (withBorder d (T ∪ Δ₁)ᶜ) P hP
    (bordered (entries Γ U) Λ₁ Λ₂ (Sum.inl c)) (Sum.elim α β)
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

theorem column_coefficients (hU : Labelled Γ Λ₁ Λ₂ A T Δ₂ Δ₁ U)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (hP : P * core (entries Γ U) Λ₁ Λ₂ T Δ₂ Δ₁ = 1) (c : Fin s) (hc : c ∈ Δ₁) :
    (∀ r : ↥(T ∪ Δ₁)ᶜ, r.1 ∉ Aᶜ \ (T ∪ Δ₁) → P.mulVec (fun k =>
      bordered (entries Γ U) Λ₁ Λ₂ (withBorder d (T ∪ Δ₂)ᶜ k) (Sum.inl c)) (Sum.inl r) = 0) ∧
    ∀ k, bordered (entries Γ U) Λ₁ Λ₂ k (Sum.inl c) =
      (fun r => bordered (entries Γ U) Λ₁ Λ₂ k (withBorder d (T ∪ Δ₁)ᶜ r)) ⬝ᵥ P.mulVec (fun k =>
        bordered (entries Γ U) Λ₁ Λ₂ (withBorder d (T ∪ Δ₂)ᶜ k) (Sum.inl c)) := by
  obtain ⟨α, β, h0, e1, e2⟩ := hU.2.2.1 c hc
  obtain ⟨h1, h2⟩ := coefficients (bordered (entries Γ U) Λ₁ Λ₂).transpose
    (withBorder d (T ∪ Δ₁)ᶜ) (withBorder_inj _) (withBorder d (T ∪ Δ₂)ᶜ) P.transpose
    (by
      have := congrArg Matrix.transpose hP
      rw [Matrix.transpose_mul, Matrix.transpose_one] at this
      exact this)
    (fun k => bordered (entries Γ U) Λ₁ Λ₂ k (Sum.inl c)) (Sum.elim α β)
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
def word (U : Fin s → Fin s → Γ.Sym) (G : Finset (Fin s)) (c : Fin s) : ↥G → Γ.Sym := fun i => U c i

theorem spread_word (U : Fin s → Fin s → Γ.Sym) (G : Finset (Fin s)) (c i : Fin s) :
    spread Γ (word U G c) i = if i ∈ G then entries Γ U c i else 0 := by
  by_cases h : i ∈ G
  · rw [spread, dif_pos h, if_pos h]; rfl
  · rw [spread, dif_neg h, if_neg h]

theorem symm_entries (h : ∀ i j, U i j = Γ.opp (U j i)) (i j : Fin s) :
    entries Γ U i j = Γ.ε * entries Γ U j i := by
  simp only [entries, Matrix.of_apply]; rw [h i j, Γ.val_opp]

theorem rowMap_word (h1 : Δ₁ ⊆ Aᶜ \ T) (h2 : Δ₂ ⊆ A \ T) (hU : Labelled Γ Λ₁ Λ₂ A T Δ₂ Δ₁ U)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (hP : core (entries Γ U) Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1) (c : Fin s) :
    rowMap Γ (entries Γ U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c (word U _ c) =
      fun k => bordered (entries Γ U) Λ₁ Λ₂ (Sum.inl c) (withBorder d (T ∪ Δ₁)ᶜ k) := by
  funext k
  rcases k with i | j
  · change (if _ then _ else _) = entries Γ U c i.1
    split_ifs with hi
    · rw [spread_word, ite_eq_left hi]
    · have hi2 := ((mem_kept_of' h2 i.2).resolve_left hi).1
      obtain ⟨z, e⟩ := row_coefficients hU P hP i.1 hi2
      rw [symm_entries (Γ := Γ) hU.1 c i.1]
      refine congrArg (Γ.ε * ·) (Eq.trans ?_ (e (Sum.inl c)).symm)
      refine Finset.sum_congr rfl fun r _ => ?_
      rcases r with r | j
      · by_cases hr : r.1 ∈ A \ (T ∪ Δ₂)
        · congr 1
          change Γ.ε * spread Γ (word U _ c) r.1 = entries Γ U r.1 c
          rw [spread_word, ite_eq_left (show r.1 ∈ kept A T Δ₂ Δ₁ from mem_union_left _ hr),
            symm_entries (Γ := Γ) hU.1 r.1 c]
        · rw [z r hr, zero_mul, zero_mul]
      · rfl
  · rfl

theorem colMap_word (h1 : Δ₁ ⊆ Aᶜ \ T) (h2 : Δ₂ ⊆ A \ T) (hU : Labelled Γ Λ₁ Λ₂ A T Δ₂ Δ₁ U)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (hP : P * core (entries Γ U) Λ₁ Λ₂ T Δ₂ Δ₁ = 1) (c : Fin s) :
    colMap Γ (entries Γ U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c (word U _ c) =
      fun k => bordered (entries Γ U) Λ₁ Λ₂ (withBorder d (T ∪ Δ₂)ᶜ k) (Sum.inl c) := by
  funext k
  rcases k with i | j
  · change (Γ.ε * if _ then _ else _) = entries Γ U i.1 c
    split_ifs with hi
    · rw [spread_word, ite_eq_left hi, symm_entries hU.1 i.1 c]
    · have hi2 := ((mem_kept_of h1 i.2).resolve_left hi).1
      obtain ⟨z, e⟩ := column_coefficients hU P hP i.1 hi2
      rw [symm_entries (Γ := Γ) hU.1 i.1 c]
      refine congrArg (Γ.ε * ·) (Eq.trans ?_ (e (Sum.inl c)).symm)
      refine Finset.sum_congr rfl fun r _ => ?_
      rcases r with r | j
      · by_cases hr : r.1 ∈ Aᶜ \ (T ∪ Δ₁)
        · congr 1
          change spread Γ (word U _ c) r.1 = entries Γ U c r.1
          rw [spread_word, ite_eq_left (show r.1 ∈ kept A T Δ₂ Δ₁ from mem_union_right _ hr)]
        · rw [z r hr, mul_zero, mul_zero]
      · rfl
  · rfl

theorem entry_factor (hU : Labelled Γ Λ₁ Λ₂ A T Δ₂ Δ₁ U)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (hP : core (entries Γ U) Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1) (c c' : Fin s) :
    entries Γ U c c' =
      (fun k => bordered (entries Γ U) Λ₁ Λ₂ (Sum.inl c) (withBorder d (T ∪ Δ₁)ᶜ k)) ⬝ᵥ
        P.mulVec fun k => bordered (entries Γ U) Λ₁ Λ₂ (withBorder d (T ∪ Δ₂)ᶜ k) (Sum.inl c') := by
  obtain ⟨Q, q1, q2, q3⟩ := hU.2.2.2
  have hQ : Q = P := by
    calc Q = Q * (core (entries Γ U) Λ₁ Λ₂ T Δ₂ Δ₁ * P) := by rw [hP, Matrix.mul_one]
      _ = P := by rw [← Matrix.mul_assoc, q2, Matrix.one_mul]
  subst hQ
  change bordered (entries Γ U) Λ₁ Λ₂ (Sum.inl c) (Sum.inl c') = _
  conv_lhs => rw [q3]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  rfl

theorem fits_word (h1 : Δ₁ ⊆ Aᶜ \ T) (h2 : Δ₂ ⊆ A \ T) (hU : Labelled Γ Λ₁ Λ₂ A T Δ₂ Δ₁ U)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (hP : core (entries Γ U) Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1)
    (hP' : P * core (entries Γ U) Λ₁ Λ₂ T Δ₂ Δ₁ = 1) (c c' : Fin s) :
    Fits Γ (entries Γ U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c c' (word U _ c) (word U _ c') := by
  unfold Fits
  rw [rowMap_word h1 h2 hU P hP, colMap_word h1 h2 hU P hP', ← entry_factor hU P hP]
  exact ⟨_, rfl⟩

/-- Two matrices agree on the blocks stored in steps (i) to (ii-c). -/
def SameBase (A T Δ₂ Δ₁ : Finset (Fin s)) (U V : Fin s → Fin s → Γ.Sym) : Prop :=
  (∀ i ∈ kept A T Δ₂ Δ₁, ∀ j ∈ kept A T Δ₂ Δ₁, U i j = V i j) ∧
  (∀ c ∈ Δ₂, ∀ i ∈ kept A T Δ₂ Δ₁, U c i = V c i) ∧
  (∀ c ∈ Δ₁, ∀ i ∈ kept A T Δ₂ Δ₁, U c i = V c i) ∧
  (∀ c ∈ Δ₂, ∀ c' ∈ Δ₂, U c c' = V c c') ∧ (∀ c ∈ Δ₁, ∀ c' ∈ Δ₁, U c c' = V c c')

variable {V : Fin s → Fin s → Γ.Sym}

/-- Step (ii-d): the cross block costs nothing. -/
theorem cross_block (h1 : Δ₁ ⊆ Aᶜ \ T) (h2 : Δ₂ ⊆ A \ T) (hU : Labelled Γ Λ₁ Λ₂ A T Δ₂ Δ₁ U)
    (hV : Labelled Γ Λ₁ Λ₂ A T Δ₂ Δ₁ V) (h : SameBase A T Δ₂ Δ₁ U V)
    (c : Fin s) (hc : c ∈ Δ₂) (c' : Fin s) (hc' : c' ∈ Δ₁) : U c c' = V c c' := by
  obtain ⟨P, p1, -, -⟩ := hU.2.2.2
  obtain ⟨Q, q1, -, -⟩ := hV.2.2.2
  obtain ⟨z, e⟩ := row_coefficients hU P p1 c hc
  obtain ⟨-, e'⟩ := row_coefficients hV Q q1 c hc
  set p := Matrix.vecMul (fun k =>
      bordered (entries Γ U) Λ₁ Λ₂ (Sum.inl c) (withBorder d (T ∪ Δ₁)ᶜ k)) P with hp
  obtain ⟨b00, b20, b10, b22, b11⟩ := h
  have ent : ∀ i j, U i j = V i j → entries Γ U i j = entries Γ V i j := fun i j h => by
    simp [entries, h]
  have hcol : ∀ k : Fin s ⊕ Fin d, (∀ i, k = Sum.inl i → i ∈ kept A T Δ₂ Δ₁ ∨ i ∈ Δ₂ ∨ i ∈ Δ₁) →
      (p ⬝ᵥ fun r => bordered (entries Γ U) Λ₁ Λ₂ (withBorder d (T ∪ Δ₂)ᶜ r) k) =
      p ⬝ᵥ fun r => bordered (entries Γ V) Λ₁ Λ₂ (withBorder d (T ∪ Δ₂)ᶜ r) k := by
    intro k hk
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases r with r | j
    · by_cases hr : r.1 ∈ A \ (T ∪ Δ₂)
      · have hr' : r.1 ∈ kept A T Δ₂ Δ₁ := mem_union_left _ hr
        congr 1
        rcases k with i | j
        · change entries Γ U r.1 i = entries Γ V r.1 i
          refine ent _ _ ?_
          rcases hk i rfl with hi | hi | hi
          · exact b00 _ hr' _ hi
          · rw [hU.1, hV.1]; exact congrArg _ (b20 _ hi _ hr')
          · rw [hU.1, hV.1]; exact congrArg _ (b10 _ hi _ hr')
        · rfl
      · dsimp only; rw [z r hr, zero_mul, zero_mul]
    · congr 1
  have hrow : (fun k => bordered (entries Γ V) Λ₁ Λ₂ (Sum.inl c) (withBorder d (T ∪ Δ₁)ᶜ k)) =
      Matrix.vecMul p (core (entries Γ V) Λ₁ Λ₂ T Δ₂ Δ₁) := by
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
    · change entries Γ V c k.1 = entries Γ U c k.1
      refine (ent _ _ ?_).symm
      rcases mem_kept_of' (A := A) (Δ₂ := Δ₂) h2 k.2 with h | h
      · exact b20 _ hc _ h
      · exact b22 _ hc _ h.1
    · rfl
  have hq : Matrix.vecMul (fun k =>
      bordered (entries Γ V) Λ₁ Λ₂ (Sum.inl c) (withBorder d (T ∪ Δ₁)ᶜ k)) Q = p := by
    rw [hrow, Matrix.vecMul_vecMul, q1, Matrix.vecMul_one]
  rw [hq] at e'
  refine entries_inj (Γ := Γ) (Eq.trans (e (Sum.inl c')) (Eq.trans (hcol _ ?_) (e' (Sum.inl c')).symm))
  intro i hi
  obtain rfl : c' = i := Sum.inl.inj hi
  exact Or.inr (Or.inr hc')

/-- The stored blocks and the words determine the matrix. -/
theorem recover (h1 : Δ₁ ⊆ Aᶜ \ T) (h2 : Δ₂ ⊆ A \ T) (hU : Labelled Γ Λ₁ Λ₂ A T Δ₂ Δ₁ U)
    (hV : Labelled Γ Λ₁ Λ₂ A T Δ₂ Δ₁ V) (h : SameBase A T Δ₂ Δ₁ U V) :
    core (entries Γ U) Λ₁ Λ₂ T Δ₂ Δ₁ = core (entries Γ V) Λ₁ Λ₂ T Δ₂ Δ₁ ∧
    (∀ P c x, rowMap Γ (entries Γ U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c x =
      rowMap Γ (entries Γ V) Λ₁ Λ₂ A T Δ₂ Δ₁ P c x) ∧
    (∀ P c x, colMap Γ (entries Γ U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c x =
      colMap Γ (entries Γ V) Λ₁ Λ₂ A T Δ₂ Δ₁ P c x) ∧
    ((∀ c ∈ T, word U (kept A T Δ₂ Δ₁) c = word V (kept A T Δ₂ Δ₁) c) → U = V) := by
  have cr := cross_block h1 h2 hU hV h
  obtain ⟨b00, b20, b10, b22, b11⟩ := h
  have ent : ∀ i j, U i j = V i j → entries Γ U i j = entries Γ V i j := fun i j h => by
    simp [entries, h]
  have big : ∀ i j, (i ∈ kept A T Δ₂ Δ₁ ∨ i ∈ Δ₂ ∨ i ∈ Δ₁) → (j ∈ kept A T Δ₂ Δ₁ ∨ j ∈ Δ₂ ∨ j ∈ Δ₁) →
      U i j = V i j := by
    rintro i j (hi | hi | hi) (hj | hj | hj)
    · exact b00 _ hi _ hj
    · rw [hU.1, hV.1]; exact congrArg _ (b20 _ hj _ hi)
    · rw [hU.1, hV.1]; exact congrArg _ (b10 _ hj _ hi)
    · exact b20 _ hi _ hj
    · exact b22 _ hi _ hj
    · exact cr _ hi _ hj
    · exact b10 _ hi _ hj
    · rw [hU.1, hV.1]; exact congrArg _ (cr _ hj _ hi)
    · exact b11 _ hi _ hj
  have mr : ∀ i ∈ (T ∪ Δ₂)ᶜ, i ∈ kept A T Δ₂ Δ₁ ∨ i ∈ Δ₂ ∨ i ∈ Δ₁ := fun i hi => by
    rcases mem_kept_of (Δ₂ := Δ₂) h1 hi with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h.1)
  have mc : ∀ i ∈ (T ∪ Δ₁)ᶜ, i ∈ kept A T Δ₂ Δ₁ ∨ i ∈ Δ₂ ∨ i ∈ Δ₁ := fun i hi => by
    rcases mem_kept_of' (Δ₁ := Δ₁) h2 hi with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h.1)
  have hcore : core (entries Γ U) Λ₁ Λ₂ T Δ₂ Δ₁ = core (entries Γ V) Λ₁ Λ₂ T Δ₂ Δ₁ := by
    ext r k
    rcases r with r | j <;> rcases k with k | j'
    · exact ent _ _ (big _ _ (mr _ r.2) (mc _ k.2))
    all_goals rfl
  have hrow : ∀ P c x, rowMap Γ (entries Γ U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c x =
      rowMap Γ (entries Γ V) Λ₁ Λ₂ A T Δ₂ Δ₁ P c x := by
    intro P c x
    unfold rowMap
    congr 1
    funext i
    split_ifs with hi
    · rfl
    · congr 3
      funext k
      rcases k with k | j
      · exact ent _ _ (big _ _ (mc _ i.2) (mc _ k.2))
      · rfl
  have hcol : ∀ P c x, colMap Γ (entries Γ U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c x =
      colMap Γ (entries Γ V) Λ₁ Λ₂ A T Δ₂ Δ₁ P c x := by
    intro P c x
    unfold colMap
    congr 1
    funext i
    split_ifs with hi
    · rfl
    · congr 3
      funext k
      rcases k with k | j
      · exact ent _ _ (big _ _ (mr _ k.2) (mr _ i.2))
      · rfl
  refine ⟨hcore, hrow, hcol, fun hw => ?_⟩
  obtain ⟨P, p1, p2, -⟩ := hU.2.2.2
  have q1 := p1
  have q2 := p2
  rw [hcore] at q1 q2
  have rowT : ∀ c ∈ T, (fun k => bordered (entries Γ U) Λ₁ Λ₂ (Sum.inl c) (withBorder d (T ∪ Δ₁)ᶜ k)) =
      fun k => bordered (entries Γ V) Λ₁ Λ₂ (Sum.inl c) (withBorder d (T ∪ Δ₁)ᶜ k) := by
    intro c hc
    rw [← rowMap_word h1 h2 hU P p1, ← rowMap_word h1 h2 hV P q1, hw c hc, hrow]
  have colT : ∀ c ∈ T, (fun k => bordered (entries Γ U) Λ₁ Λ₂ (withBorder d (T ∪ Δ₂)ᶜ k) (Sum.inl c)) =
      fun k => bordered (entries Γ V) Λ₁ Λ₂ (withBorder d (T ∪ Δ₂)ᶜ k) (Sum.inl c) := by
    intro c hc
    rw [← colMap_word h1 h2 hU P p2, ← colMap_word h1 h2 hV P q2, hw c hc, hcol]
  have hT : ∀ c ∈ T, ∀ i, U c i = V c i := by
    intro c hc i
    by_cases hi : i ∈ T
    · refine entries_inj (Γ := Γ) ?_
      rw [entry_factor hU P p1, entry_factor hV P q1, rowT c hc, colT i hi]
    · by_cases h3 : i ∈ Δ₁
      · have h4 : i ∈ (T ∪ Δ₂)ᶜ := by
          have := @h1 i h3; have := @h2 i
          simp only [mem_union, mem_sdiff, mem_compl] at *; tauto
        rw [hU.1, hV.1]
        exact congrArg _ (entries_inj (Γ := Γ) (congrFun (colT c hc) (Sum.inl ⟨i, h4⟩)))
      · have h4 : i ∈ (T ∪ Δ₁)ᶜ := by simp [hi, h3]
        exact entries_inj (Γ := Γ) (congrFun (rowT c hc) (Sum.inl ⟨i, h4⟩))
  funext i j
  by_cases hi : i ∈ T
  · exact hT i hi j
  by_cases hj : j ∈ T
  · rw [hU.1, hV.1]; exact congrArg _ (hT j hj i)
  have cl : ∀ i ∉ T, i ∈ kept A T Δ₂ Δ₁ ∨ i ∈ Δ₂ ∨ i ∈ Δ₁ := fun i hi => by
    simp only [kept, mem_union, mem_sdiff, mem_compl]; tauto
  exact big _ _ (cl _ hi) (cl _ hj)

end

end FiniteMath.SymmGrid
