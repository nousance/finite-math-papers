module

public import Review.SymmCountControlProof.Basis
public import Review.SymmCountEncodingProof.Bordered

@[expose] public section

/-! # The tests of the encoding form a tame table -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Matrix
open scoped Classical

theorem tame_bordered {s d B : ℕ} (hB : 1 ≤ B) (hd : d ≤ s) (U : Matrix (Fin s) (Fin s) ℚ) (hU : IntB B U)
    (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℚ) (h₁ : Tame B (2*s) Λ₁) (h₂ : Tame B (2*s) Λ₂) :
    Tame (3*B) (8*s) (bordered U Λ₁ Λ₂) := by
  let E₁ : Matrix (Fin s ⊕ Fin d) (Fin s) ℚ := fromRows 1 0
  let E₂ : Matrix (Fin s ⊕ Fin d) (Fin d) ℚ := fromRows 0 1
  have t₁ : IntB B E₁ := by
    rintro (i | i) j
    · exact IntB.one hB i j
    · exact IntB.zero B (X := Fin d) (Y := Fin s) i j
  have t₂ : IntB B E₂ := by
    rintro (i | i) j
    · exact IntB.zero B (X := Fin s) (Y := Fin d) i j
    · exact IntB.one hB i j
  have e : bordered U Λ₁ Λ₂ = (fromBlocks U 0 0 0 + E₁ * Λ₂ * E₂ᵀ) + E₂ * Λ₁ᵀ * E₁ᵀ := by
    simp only [E₁, E₂, transpose_fromRows, fromRows_mul, mul_fromCols, bordered]
    ext (i | i) (j | j) <;> simp
  have h0 : IntB B (fromBlocks U 0 0 0 : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℚ) :=
    hU.blocks (IntB.zero _) (IntB.zero _) (IntB.zero _)
  rw [e]
  have := (h0.tame.add ((t₁.tame.mul hB h₂).mul hB t₂.tame.transpose)).add
    ((t₂.tame.mul hB h₁.transpose).mul hB t₁.tame.transpose)
  simp only [Fintype.card_fin] at this
  exact this.mono (by omega) (by omega)

/-- Rows which are linear in a binary word, in the entries of a tame matrix and in two basis rows. -/
theorem tame_lin {W J' J : Type} [Fintype J'] {s d B q : ℕ} (hB : 1 ≤ B) (hd : d ≤ s)
    (hJ : Fintype.card J' ≤ 2*s) (A₁ : Matrix W J ℚ) (E₀ : Matrix W J' ℚ) (S₁ : Matrix W (Fin s) ℚ)
    (S₂ : Matrix (Fin d) J' ℚ) (S₃ : Matrix (Fin s) J ℚ) (S₄ : Matrix (Fin d) J ℚ)
    (Λ Λ' : Matrix (Fin s) (Fin d) ℚ) (Q : Matrix J' (Fin s) ℚ) (h1 : IntB B A₁) (h2 : IntB B E₀)
    (h3 : IntB B S₁) (h4 : IntB B S₂) (h5 : IntB B S₃) (h6 : IntB B S₄) (h₁ : Tame B (2*s) Λ)
    (h₂ : Tame B (2*s) Λ') (hQ : Tame (3*B) q Q) :
    Tame (5*B) (11*s+q) (A₁ + (E₀ + S₁ * Λ * S₂) * Q * S₃ + S₁ * Λ' * S₄) := by
  have a := h2.tame.add ((h3.tame.mul hB h₁).mul hB h4.tame)
  have b := ((a.mono (by omega : B+B ≤ 3*B) le_rfl).mul (by omega) hQ).mul (by omega)
    (h5.mono (by omega : B ≤ 3*B)).tame
  have c := (h1.tame.add b).add ((h3.tame.mul hB h₂).mul hB h6.tame)
  simp only [Fintype.card_fin] at c
  exact c.mono (by omega) (by omega)

variable {s d : ℕ}

/-- The table of all tests between two labels. -/
def testTable (U : Matrix (Fin s) (Fin s) ℚ) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℚ)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) ℚ)
    (c c' : Fin s) : Matrix (↥(kept A T Δ₂ Δ₁) → Bool) (↥(kept A T Δ₂ Δ₁) → Bool) ℚ :=
  (Matrix.of fun x => rowMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x) * P *
    (Matrix.of fun x => colMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x)ᵀ

theorem testTable_apply (U : Matrix (Fin s) (Fin s) ℚ) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℚ)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) ℚ)
    (c c' : Fin s) (x x' : ↥(kept A T Δ₂ Δ₁) → Bool) :
    testTable U Λ₁ Λ₂ A T Δ₂ Δ₁ P c c' x x' =
      rowMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x ⬝ᵥ P.mulVec (colMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x') := by
  rw [testTable, Matrix.mul_assoc]; rfl

theorem intB_spread {B : ℕ} (hB : 1 ≤ B) (G : Finset (Fin s)) (x : ↥G → Bool) (i : Fin s) :
    ∃ z : ℤ, spread ℚ x i = z ∧ |z| ≤ B := by
  have hB' : (1:ℤ) ≤ B := by exact_mod_cast hB
  unfold spread
  split_ifs
  · exact ⟨1, by simp, by simpa using hB'⟩
  · exact ⟨0, by simp, by simp⟩
  · exact ⟨0, by simp, by simp⟩

theorem card_border_le (hd : d ≤ s) (G : Finset (Fin s)) : Fintype.card (↥G ⊕ Fin d) ≤ 2*s := by
  have := card_le_univ G
  rw [Fintype.card_fin] at this
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega

theorem tame_table {B : ℕ} (hB : 1 ≤ B) (hd : d ≤ s) (U : Matrix (Fin s) (Fin s) ℚ) (hU : IntB B U)
    (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℚ) (h₁ : Tame B (2*s) Λ₁) (h₂ : Tame B (2*s) Λ₂)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) ℚ)
    (p1 : core U Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1) (p2 : P * core U Λ₁ Λ₂ T Δ₂ Δ₁ = 1) (c c' : Fin s) :
    Tame (5*B) (76*s) (testTable U Λ₁ Λ₂ A T Δ₂ Δ₁ P c c') := by
  have hB3 : 1 ≤ 3*B := by omega
  have tb := tame_bordered hB hd U hU Λ₁ Λ₂ h₁ h₂
  have c1 := card_border_le (d := d) hd (T ∪ Δ₁)ᶜ
  have c2 := card_border_le (d := d) hd (T ∪ Δ₂)ᶜ
  have tP : Tame (3*B) (10*s) P := by
    have := (tb.submatrix (withBorder d (T ∪ Δ₂)ᶜ) (withBorder d (T ∪ Δ₁)ᶜ)).inv_of_equiv hB3
      (G := P) p1 p2
    exact this.mono le_rfl (by omega)
  let K := kept A T Δ₂ Δ₁
  let S₁ : Fin s → Matrix (↥K → Bool) (Fin s) ℚ := fun c => Matrix.of fun _ i => if i = c then 1 else 0
  have hS₁ : ∀ c, IntB B (S₁ c) := fun c => IntB.bool hB fun _ i => i = c
  -- helpers indexed by a set of ordinary indices followed by the border
  let S₂ : ∀ G : Finset (Fin s), Matrix (Fin d) (↥G ⊕ Fin d) ℚ := fun G =>
    Matrix.of fun j k => if k = Sum.inr j then 1 else 0
  have hS₂ : ∀ G, IntB B (S₂ G) := fun G => IntB.bool hB fun j k => k = Sum.inr j
  let S₃ : ∀ G : Finset (Fin s), Matrix (Fin s) (↥G ⊕ Fin d) ℚ := fun G =>
    Matrix.of fun i k => if ∃ h : i ∈ G, i ∉ K ∧ k = Sum.inl ⟨i, h⟩ then 1 else 0
  have hS₃ : ∀ G, IntB B (S₃ G) := fun G =>
    IntB.bool hB fun (i : Fin s) (k : ↥G ⊕ Fin d) => ∃ h : i ∈ G, i ∉ K ∧ k = Sum.inl ⟨i, h⟩
  let E₀ : ∀ G : Finset (Fin s), Matrix (↥K → Bool) (↥G ⊕ Fin d) ℚ := fun G =>
    Matrix.of fun x => Sum.elim (fun r => spread ℚ x r.1) (fun _ => 0)
  have hE₀ : ∀ G, IntB B (E₀ G) := by
    rintro G x (r | j)
    · exact intB_spread hB K x r.1
    · exact ⟨0, by simp [E₀], by simp⟩
  let A₁ : ∀ G : Finset (Fin s), Matrix (↥K → Bool) (↥G ⊕ Fin d) ℚ := fun G =>
    Matrix.of fun x => Sum.elim (fun r => if r.1 ∈ K then spread ℚ x r.1 else 0) (fun _ => 0)
  have hA₁ : ∀ G, IntB B (A₁ G) := by
    rintro G x (r | j)
    · by_cases h : r.1 ∈ K
      · simpa [A₁, h] using intB_spread hB K x r.1
      · exact ⟨0, by simp [A₁, h], by simp⟩
    · exact ⟨0, by simp [A₁], by simp⟩
  have mS : ∀ (Λ : Matrix (Fin s) (Fin d) ℚ) (c : Fin s) (G : Finset (Fin s)) (x : ↥K → Bool)
      (k : ↥G ⊕ Fin d), (S₁ c * Λ * S₂ G) x k = Sum.elim (fun _ => 0) (Λ c) k := by
    intro Λ c G x k
    have e1 : ∀ j, (S₁ c * Λ) x j = Λ c j := fun j => by
      simp [Matrix.mul_apply, S₁]
    rw [Matrix.mul_apply]
    simp only [e1]
    rcases k with r | j
    · simp [S₂]
    · simp only [S₂, Matrix.of_apply, Sum.inr.injEq, mul_ite, mul_one, mul_zero, Sum.elim_inr]
      simp
  have mW : ∀ (Λ : Matrix (Fin s) (Fin d) ℚ) (c : Fin s) (G : Finset (Fin s)) (x : ↥K → Bool),
      (E₀ G + S₁ c * Λ * S₂ G) x = Sum.elim (fun r => spread ℚ x r.1) (Λ c) := by
    intro Λ c G x
    ext k
    rw [Matrix.add_apply, mS]
    rcases k with r | j <;> simp [E₀]
  have mR : ∀ (Λ Λ' : Matrix (Fin s) (Fin d) ℚ) (c : Fin s) (G G' : Finset (Fin s))
      (Q : Matrix (↥G' ⊕ Fin d) (Fin s) ℚ) (x : ↥K → Bool),
      (A₁ G + (E₀ G' + S₁ c * Λ * S₂ G') * Q * S₃ G + S₁ c * Λ' * S₂ G) x =
        Sum.elim (fun i : ↥G => if i.1 ∈ K then spread ℚ x i else
          Sum.elim (fun r : ↥G' => spread ℚ x r.1) (Λ c) ⬝ᵥ (fun k => Q k i.1)) (Λ' c) := by
    intro Λ Λ' c G G' Q x
    ext k
    rw [Matrix.add_apply, Matrix.add_apply, mS, Matrix.mul_apply]
    rcases k with r | j
    · have e2 : ∀ i, S₃ G i (Sum.inl r) = if i = r.1 then (if r.1 ∈ K then 0 else 1) else 0 := by
        intro i
        by_cases h : i = r.1
        · subst h
          by_cases h' : r.1 ∈ K
          · have : ¬ ∃ h : r.1 ∈ G, r.1 ∉ K ∧ (Sum.inl r : ↥G ⊕ Fin d) = Sum.inl ⟨r.1, h⟩ :=
              fun ⟨_, h1, _⟩ => h1 h'
            exact (ite_eq_right this).trans (by simp [h'])
          · have : ∃ h : r.1 ∈ G, r.1 ∉ K ∧ (Sum.inl r : ↥G ⊕ Fin d) = Sum.inl ⟨r.1, h⟩ :=
              ⟨r.2, h', rfl⟩
            exact (ite_eq_left this).trans (by simp [h'])
        · have : ¬ ∃ h : i ∈ G, i ∉ K ∧ (Sum.inl r : ↥G ⊕ Fin d) = Sum.inl ⟨i, h⟩ := by
            rintro ⟨h1, -, h2⟩; exact h (congrArg Subtype.val (Sum.inl.inj h2)).symm
          exact (ite_eq_right this).trans (by simp only [h, ite_false])
      simp only [e2, mul_ite, mul_zero, mul_one, sum_ite_eq', mem_univ, ite_true]
      by_cases h : r.1 ∈ K
      · simp [A₁, h]
      · simp only [A₁, h, Matrix.of_apply, Sum.elim_inl, ite_false, zero_add, add_zero]
        rw [Matrix.mul_apply, mW]; rfl
    · have e2 : ∀ i, S₃ G i (Sum.inr j) = 0 := by intro i; simp [S₃]
      simp [e2, A₁]
  -- rows
  let QR : Matrix (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) (Fin s) ℚ :=
    Pᵀ * ((bordered U Λ₁ Λ₂).submatrix Sum.inl (withBorder d (T ∪ Δ₁)ᶜ))ᵀ
  have tQR : Tame (3*B) (20*s) QR :=
    (tP.transpose.mul hB3 (tb.submatrix _ _).transpose).mono le_rfl (by omega)
  have eR : (Matrix.of fun x => rowMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x) =
      A₁ (T ∪ Δ₁)ᶜ + (E₀ (T ∪ Δ₂)ᶜ + S₁ c * Λ₁ * S₂ (T ∪ Δ₂)ᶜ) * QR * S₃ (T ∪ Δ₁)ᶜ +
        S₁ c * Λ₂ * S₂ (T ∪ Δ₁)ᶜ := by
    ext x k
    rw [mR]
    change rowMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x k = _
    unfold rowMap
    rcases k with r | j
    · simp only [Sum.elim_inl]
      congr 1
      rw [dotProduct_comm]
      congr 1
      ext k
      simp only [QR, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
        Matrix.submatrix_apply]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    · rfl
  have tR : Tame (5*B) (31*s) (Matrix.of fun x => rowMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x) := by
    rw [eR]
    exact (tame_lin hB hd c2 _ _ _ _ _ _ Λ₁ Λ₂ QR (hA₁ _) (hE₀ _) (hS₁ c) (hS₂ _) (hS₃ _) (hS₂ _)
      h₁ h₂ tQR).mono le_rfl (by omega)
  -- columns
  let QC : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (Fin s) ℚ :=
    P * (bordered U Λ₁ Λ₂).submatrix (withBorder d (T ∪ Δ₂)ᶜ) Sum.inl
  have tQC : Tame (3*B) (20*s) QC :=
    (tP.mul hB3 (tb.submatrix _ _)).mono le_rfl (by omega)
  have eC : (Matrix.of fun x => colMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x) =
      A₁ (T ∪ Δ₂)ᶜ + (E₀ (T ∪ Δ₁)ᶜ + S₁ c' * Λ₂ * S₂ (T ∪ Δ₁)ᶜ) * QC * S₃ (T ∪ Δ₂)ᶜ +
        S₁ c' * Λ₁ * S₂ (T ∪ Δ₂)ᶜ := by
    ext x k
    rw [mR]
    change colMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x k = _
    unfold colMap
    rcases k with r | j
    · simp only [Sum.elim_inl]
      congr 1
    · rfl
  have tC : Tame (5*B) (31*s) (Matrix.of fun x => colMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x) := by
    rw [eC]
    exact (tame_lin hB hd c1 _ _ _ _ _ _ Λ₂ Λ₁ QC (hA₁ _) (hE₀ _) (hS₁ c') (hS₂ _) (hS₃ _) (hS₂ _)
      h₂ h₁ tQC).mono le_rfl (by omega)
  have := (tR.mul (by omega) (tP.mono (by omega : 3*B ≤ 5*B) le_rfl)).mul (by omega) tC.transpose
  exact this.mono le_rfl (by omega)

end FiniteMath.SymmCount
