module

public import Review.SymmGridProof.Field
public import Review.SymmGridProof.Label

@[expose] public section

/-! # The tests of the encoding form a controlled table over the field -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset Matrix FiniteMath.SymmCount
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] {l : ℕ} {b : Module.Basis (Fin l) ℚ K} {Γ : Pool K}

theorem tame_bordered {s d B N : ℕ} (hB : 1 ≤ B) (hd : d ≤ s) (hN : s*l ≤ N) (U : Matrix (Fin s) (Fin s) K)
    (hU : IntK b B U) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (h₁ : TameK b B N Λ₁) (h₂ : TameK b B N Λ₂) :
    TameK b (3*B) (6*N) (bordered U Λ₁ Λ₂) := by
  let E₁ : Matrix (Fin s ⊕ Fin d) (Fin s) K := fromRows 1 0
  let E₂ : Matrix (Fin s ⊕ Fin d) (Fin d) K := fromRows 0 1
  have t₁ : IntK b B E₁ := by
    rintro (i | i) j
    · exact IntK.one hB i j
    · exact IntK.zero B (X := Fin d) (Y := Fin s) i j
  have t₂ : IntK b B E₂ := by
    rintro (i | i) j
    · exact IntK.zero B (X := Fin s) (Y := Fin d) i j
    · exact IntK.one hB i j
  have e : bordered U Λ₁ Λ₂ = (fromBlocks U 0 0 0 + E₁ * Λ₂ * E₂ᵀ) + E₂ * Λ₁ᵀ * E₁ᵀ := by
    simp only [E₁, E₂, transpose_fromRows, fromRows_mul, mul_fromCols, bordered]
    ext (i | i) (j | j) <;> simp
  have h0 : IntK b B (fromBlocks U 0 0 0 : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) K) :=
    hU.blocks (IntK.zero _) (IntK.zero _) (IntK.zero _)
  have hN' : d*l ≤ N := (Nat.mul_le_mul_right l hd).trans hN
  rw [e]
  have := (h0.tame.add ((t₁.tame.mul hB h₂).mul hB t₂.tame.transpose)).add
    ((t₂.tame.mul hB h₁.transpose).mul hB t₁.tame.transpose)
  simp only [Fintype.card_fin] at this
  exact this.mono (by omega) (by omega)

theorem tame_lin {W J' J : Type} [Fintype J'] {s d B q N : ℕ} (hB : 1 ≤ B) (hd : d ≤ s) (hN : s*l ≤ N)
    (hJ : Fintype.card J' ≤ 2*s) (A₁ : Matrix W J K) (E₀ : Matrix W J' K) (S₁ : Matrix W (Fin s) K)
    (S₂ : Matrix (Fin d) J' K) (S₃ : Matrix (Fin s) J K) (S₄ : Matrix (Fin d) J K)
    (Λ Λ' : Matrix (Fin s) (Fin d) K) (Q : Matrix J' (Fin s) K) (h1 : IntK b B A₁) (h2 : IntK b B E₀)
    (h3 : IntK b B S₁) (h4 : IntK b B S₂) (h5 : IntK b B S₃) (h6 : IntK b B S₄) (h₁ : TameK b B N Λ)
    (h₂ : TameK b B N Λ') (hQ : TameK b (3*B) q Q) :
    TameK b (5*B) (9*N+q) (A₁ + (E₀ + S₁ * Λ * S₂) * Q * S₃ + S₁ * Λ' * S₄) := by
  have a := h2.tame.add ((h3.tame.mul hB h₁).mul hB h4.tame)
  have c := ((a.mono (by omega : B+B ≤ 3*B) le_rfl).mul (by omega) hQ).mul (by omega)
    (h5.mono (by omega : B ≤ 3*B)).tame
  have e := (h1.tame.add c).add ((h3.tame.mul hB h₂).mul hB h6.tame)
  have hN' : d*l ≤ N := (Nat.mul_le_mul_right l hd).trans hN
  have hJ' : Fintype.card J' * l ≤ 2*N := (Nat.mul_le_mul_right l hJ).trans (by rw [Nat.mul_assoc]; omega)
  simp only [Fintype.card_fin] at e
  exact e.mono (by omega) (by omega)

variable {s d : ℕ}

/-- The table of all tests between two labels. -/
def testTable (Γ : Pool K) (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (c c' : Fin s) : Matrix (↥(kept A T Δ₂ Δ₁) → Γ.Sym) (↥(kept A T Δ₂ Δ₁) → Γ.Sym) K :=
  (Matrix.of fun x => rowMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x) * P *
    (Matrix.of fun x => colMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x)ᵀ

theorem testTable_apply (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (c c' : Fin s) (x x' : ↥(kept A T Δ₂ Δ₁) → Γ.Sym) :
    testTable Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c c' x x' =
      rowMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x ⬝ᵥ P.mulVec (colMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x') := by
  rw [testTable, Matrix.mul_assoc]; rfl

/-- The pool and the sign act by integer matrices of size at most `B`. -/
def Pool.Int (Γ : Pool K) (b : Module.Basis (Fin l) ℚ K) (B : ℕ) : Prop :=
  (∀ x, IntB B (reg b (Γ.val x))) ∧ IntB B (reg b Γ.ε)

theorem intB_spread {B : ℕ} (hΓ : Γ.Int b B) (G : Finset (Fin s)) (x : ↥G → Γ.Sym) (i : Fin s) :
    IntB B (reg b (spread Γ x i)) := by
  obtain ⟨γ, h⟩ := spread_mem x i
  rw [h]; exact hΓ.1 γ

theorem intB_spread' {B : ℕ} (hΓ : Γ.Int b B) (G : Finset (Fin s)) (x : ↥G → Γ.Sym) (i : Fin s) :
    IntB B (reg b (Γ.ε * spread Γ x i)) := by
  obtain ⟨γ, h⟩ := spread_mem x i
  rw [h, ← Γ.val_opp]; exact hΓ.1 _

theorem tame_table {B N : ℕ} (hB : 1 ≤ B) (hd : d ≤ s) (hN : s*l ≤ N) (hΓ : Γ.Int b B) (U : Matrix (Fin s) (Fin s) K) (hU : IntK b B U)
    (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (h₁ : TameK b B N Λ₁) (h₂ : TameK b B N Λ₂)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (p1 : core U Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1) (p2 : P * core U Λ₁ Λ₂ T Δ₂ Δ₁ = 1) (c c' : Fin s) :
    TameK b (5*B) (62*N) (testTable Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c c') := by
  have hB3 : 1 ≤ 3*B := by omega
  have tb := tame_bordered hB hd hN U hU Λ₁ Λ₂ h₁ h₂
  have c1 := card_border_le (d := d) hd (T ∪ Δ₁)ᶜ
  have c2 := card_border_le (d := d) hd (T ∪ Δ₂)ᶜ
  have n1 : Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) * l ≤ 2*N := (Nat.mul_le_mul_right l c1).trans (by rw [Nat.mul_assoc]; omega)
  have n2 : Fintype.card (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) * l ≤ 2*N := (Nat.mul_le_mul_right l c2).trans (by rw [Nat.mul_assoc]; omega)
  have tP : TameK b (3*B) (8*N) P := by
    have := (tb.submatrix (withBorder d (T ∪ Δ₂)ᶜ) (withBorder d (T ∪ Δ₁)ᶜ)).inv_of_equiv hB3
      (G := P) p1 p2
    exact this.mono le_rfl (by have := Nat.mul_le_mul_right l c2; rw [Nat.mul_assoc] at this; omega)
  let G₀ := kept A T Δ₂ Δ₁
  let S₁ : Fin s → Matrix (↥G₀ → Γ.Sym) (Fin s) K := fun c => Matrix.of fun _ i => if i = c then 1 else 0
  have hS₁ : ∀ c, IntK b B (S₁ c) := fun c => IntK.bool hB fun _ i => i = c
  -- helpers indexed by a set of ordinary indices followed by the border
  let S₂ : ∀ G : Finset (Fin s), Matrix (Fin d) (↥G ⊕ Fin d) K := fun G =>
    Matrix.of fun j k => if k = Sum.inr j then 1 else 0
  have hS₂ : ∀ G, IntK b B (S₂ G) := fun G => IntK.bool hB fun j k => k = Sum.inr j
  let S₃ : ∀ G : Finset (Fin s), Matrix (Fin s) (↥G ⊕ Fin d) K := fun G =>
    Matrix.of fun i k => if ∃ h : i ∈ G, i ∉ G₀ ∧ k = Sum.inl ⟨i, h⟩ then Γ.ε else 0
  have hS₃ : ∀ G, IntK b B (S₃ G) := by
    intro G i k
    by_cases h : ∃ h : i ∈ G, i ∉ G₀ ∧ k = Sum.inl ⟨i, h⟩
    · rw [show S₃ G i k = Γ.ε from ite_eq_left h]; exact hΓ.2
    · rw [show S₃ G i k = 0 from ite_eq_right h]; exact intB_reg_zero B
  -- the words, possibly with the sign
  let wd : Bool → (↥G₀ → Γ.Sym) → Fin s → K := fun o x i => if o then Γ.ε * spread Γ x i else spread Γ x i
  have hwd : ∀ o x i, IntB B (reg b (wd o x i)) := by
    rintro (_ | _) x i
    · exact intB_spread hΓ G₀ x i
    · exact intB_spread' hΓ G₀ x i
  let E₀ : Bool → ∀ G : Finset (Fin s), Matrix (↥G₀ → Γ.Sym) (↥G ⊕ Fin d) K := fun o G =>
    Matrix.of fun x => Sum.elim (fun r => wd o x r.1) (fun _ => 0)
  have hE₀ : ∀ o G, IntK b B (E₀ o G) := by
    rintro o G x (r | j)
    · exact hwd o x r.1
    · exact intB_reg_zero B
  let A₁ : Bool → ∀ G : Finset (Fin s), Matrix (↥G₀ → Γ.Sym) (↥G ⊕ Fin d) K := fun o G =>
    Matrix.of fun x => Sum.elim (fun r => if r.1 ∈ G₀ then wd o x r.1 else 0) (fun _ => 0)
  have hA₁ : ∀ o G, IntK b B (A₁ o G) := by
    rintro o G x (r | j)
    · by_cases h : r.1 ∈ G₀
      · rw [show A₁ o G x (Sum.inl r) = wd o x r.1 from ite_eq_left h]; exact hwd o x r.1
      · rw [show A₁ o G x (Sum.inl r) = 0 from ite_eq_right h]; exact intB_reg_zero B
    · exact intB_reg_zero B
  have mS : ∀ (Λ : Matrix (Fin s) (Fin d) K) (c : Fin s) (G : Finset (Fin s)) (x : ↥G₀ → Γ.Sym)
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
  have mW : ∀ (o : Bool) (Λ : Matrix (Fin s) (Fin d) K) (c : Fin s) (G : Finset (Fin s)) (x : ↥G₀ → Γ.Sym),
      (E₀ o G + S₁ c * Λ * S₂ G) x = Sum.elim (fun r => wd o x r.1) (Λ c) := by
    intro o Λ c G x
    ext k
    rw [Matrix.add_apply, mS]
    rcases k with r | j <;> simp [E₀]
  have mR : ∀ (o o' : Bool) (Λ Λ' : Matrix (Fin s) (Fin d) K) (c : Fin s) (G G' : Finset (Fin s))
      (Q : Matrix (↥G' ⊕ Fin d) (Fin s) K) (x : ↥G₀ → Γ.Sym),
      (A₁ o G + (E₀ o' G' + S₁ c * Λ * S₂ G') * Q * S₃ G + S₁ c * Λ' * S₂ G) x =
        Sum.elim (fun i : ↥G => if i.1 ∈ G₀ then wd o x i else
          Γ.ε * (Sum.elim (fun r : ↥G' => wd o' x r.1) (Λ c) ⬝ᵥ (fun k => Q k i.1))) (Λ' c) := by
    intro o o' Λ Λ' c G G' Q x
    ext k
    rw [Matrix.add_apply, Matrix.add_apply, mS, Matrix.mul_apply]
    rcases k with r | j
    · have e2 : ∀ i, S₃ G i (Sum.inl r) = if i = r.1 then (if r.1 ∈ G₀ then 0 else Γ.ε) else 0 := by
        intro i
        by_cases h : i = r.1
        · subst h
          by_cases h' : r.1 ∈ G₀
          · have : ¬ ∃ h : r.1 ∈ G, r.1 ∉ G₀ ∧ (Sum.inl r : ↥G ⊕ Fin d) = Sum.inl ⟨r.1, h⟩ :=
              fun ⟨_, h1, _⟩ => h1 h'
            exact (ite_eq_right this).trans (by simp [h'])
          · have : ∃ h : r.1 ∈ G, r.1 ∉ G₀ ∧ (Sum.inl r : ↥G ⊕ Fin d) = Sum.inl ⟨r.1, h⟩ :=
              ⟨r.2, h', rfl⟩
            exact (ite_eq_left this).trans (by simp [h'])
        · have : ¬ ∃ h : i ∈ G, i ∉ G₀ ∧ (Sum.inl r : ↥G ⊕ Fin d) = Sum.inl ⟨i, h⟩ := by
            rintro ⟨h1, -, h2⟩; exact h (congrArg Subtype.val (Sum.inl.inj h2)).symm
          exact (ite_eq_right this).trans (by simp only [h, ite_false])
      simp only [e2, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
      by_cases h : r.1 ∈ G₀
      · simp [A₁, h]
      · simp only [A₁, h, Matrix.of_apply, Sum.elim_inl, ite_false, zero_add, add_zero]
        rw [Matrix.mul_apply, mW, mul_comm]; rfl
    · have e2 : ∀ i, S₃ G i (Sum.inr j) = 0 := by intro i; simp [S₃]
      simp [e2, A₁]
  -- rows
  let QR : Matrix (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) (Fin s) K :=
    Pᵀ * ((bordered U Λ₁ Λ₂).submatrix Sum.inl (withBorder d (T ∪ Δ₁)ᶜ))ᵀ
  have tQR : TameK b (3*B) (16*N) QR :=
    (tP.transpose.mul hB3 (tb.submatrix _ _).transpose).mono le_rfl (by omega)
  have eR : (Matrix.of fun x => rowMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x) =
      A₁ false (T ∪ Δ₁)ᶜ + (E₀ true (T ∪ Δ₂)ᶜ + S₁ c * Λ₁ * S₂ (T ∪ Δ₂)ᶜ) * QR * S₃ (T ∪ Δ₁)ᶜ +
        S₁ c * Λ₂ * S₂ (T ∪ Δ₁)ᶜ := by
    ext x k
    rw [mR]
    change rowMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x k = _
    unfold rowMap
    rcases k with r | j
    · simp only [Sum.elim_inl]
      refine if_congr Iff.rfl rfl (congrArg (Γ.ε * ·) ?_)
      rw [dotProduct_comm]
      congr 1
      ext k
      simp only [QR, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
        Matrix.submatrix_apply]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    · rfl
  have tR : TameK b (5*B) (25*N) (Matrix.of fun x => rowMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x) := by
    rw [eR]
    exact (tame_lin hB hd hN c2 _ _ _ _ _ _ Λ₁ Λ₂ QR (hA₁ _ _) (hE₀ _ _) (hS₁ c) (hS₂ _) (hS₃ _) (hS₂ _)
      h₁ h₂ tQR).mono le_rfl (by omega)
  -- columns
  let QC : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (Fin s) K :=
    P * (bordered U Λ₁ Λ₂).submatrix (withBorder d (T ∪ Δ₂)ᶜ) Sum.inl
  have tQC : TameK b (3*B) (16*N) QC :=
    (tP.mul hB3 (tb.submatrix _ _)).mono le_rfl (by omega)
  have eC : (Matrix.of fun x => colMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x) =
      A₁ true (T ∪ Δ₂)ᶜ + (E₀ false (T ∪ Δ₁)ᶜ + S₁ c' * Λ₂ * S₂ (T ∪ Δ₁)ᶜ) * QC * S₃ (T ∪ Δ₂)ᶜ +
        S₁ c' * Λ₁ * S₂ (T ∪ Δ₂)ᶜ := by
    ext x k
    rw [mR]
    change colMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x k = _
    unfold colMap
    rcases k with r | j
    · simp only [Sum.elim_inl]
      by_cases h : r.1 ∈ kept A T Δ₂ Δ₁
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h]; rfl
    · rfl
  have tC : TameK b (5*B) (25*N) (Matrix.of fun x => colMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x) := by
    rw [eC]
    exact (tame_lin hB hd hN c1 _ _ _ _ _ _ Λ₂ Λ₁ QC (hA₁ _ _) (hE₀ _ _) (hS₁ c') (hS₂ _) (hS₃ _) (hS₂ _)
      h₂ h₁ tQC).mono le_rfl (by omega)
  have := (tR.mul (by omega) (tP.mono (by omega : 3*B ≤ 5*B) le_rfl)).mul (by omega) tC.transpose
  exact this.mono le_rfl (by omega)

end FiniteMath.SymmGrid
