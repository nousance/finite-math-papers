module

public import Review.SymmCountControlProof.Lists

@[expose] public section

/-! # The cost of the families in the encoding -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Matrix
open scoped Classical

variable {s d : ℕ}

theorem kept_sub₁ {A T Δ₂ Δ₁ : Finset (Fin s)} (h1 : Δ₁ ⊆ Aᶜ \ T) {i : Fin s}
    (hi : i ∈ kept A T Δ₂ Δ₁) : i ∈ (T ∪ Δ₁)ᶜ := by
  rw [kept, Finset.mem_union] at hi
  rw [Finset.mem_compl, Finset.mem_union]
  rintro (h | h)
  · rcases hi with hi | hi
    · exact (Finset.mem_sdiff.1 hi).2 (Finset.mem_union_left _ h)
    · exact (Finset.mem_sdiff.1 hi).2 (Finset.mem_union_left _ h)
  · rcases hi with hi | hi
    · exact (Finset.mem_compl.1 (Finset.mem_sdiff.1 (h1 h)).1) (Finset.mem_sdiff.1 hi).1
    · exact (Finset.mem_sdiff.1 hi).2 (Finset.mem_union_right _ h)

theorem kept_sub₂ {A T Δ₂ Δ₁ : Finset (Fin s)} (h2 : Δ₂ ⊆ A \ T) {i : Fin s}
    (hi : i ∈ kept A T Δ₂ Δ₁) : i ∈ (T ∪ Δ₂)ᶜ := by
  rw [kept, Finset.mem_union] at hi
  rw [Finset.mem_compl, Finset.mem_union]
  rintro (h | h)
  · rcases hi with hi | hi
    · exact (Finset.mem_sdiff.1 hi).2 (Finset.mem_union_left _ h)
    · exact (Finset.mem_sdiff.1 hi).2 (Finset.mem_union_left _ h)
  · rcases hi with hi | hi
    · exact (Finset.mem_sdiff.1 hi).2 (Finset.mem_union_right _ h)
    · exact (Finset.mem_compl.1 (Finset.mem_sdiff.1 hi).1) (Finset.mem_sdiff.1 (h2 h)).1

/-- Read a word off the kept coordinates. -/
def readOff (K G : Finset (Fin s)) (d : ℕ) : (↥G ⊕ Fin d → ℚ) →ₗ[ℚ] (Fin s → ℚ) where
  toFun v i := if h : i ∈ G ∧ i ∈ K then v (Sum.inl ⟨i, h.1⟩) else 0
  map_add' v w := by ext i; by_cases h : i ∈ G ∧ i ∈ K <;> simp [h]
  map_smul' t v := by ext i; by_cases h : i ∈ G ∧ i ∈ K <;> simp [h]

theorem spread_inj {K : Finset (Fin s)} {x y : ↥K → Bool} (h : spread ℚ x = spread ℚ y) : x = y := by
  funext i
  have := congrFun h i.1
  simp only [spread, i.2, dite_eq_left] at this
  cases ha : x i <;> cases hb : y i <;> simp_all

theorem spread_binary {K : Finset (Fin s)} (x : ↥K → Bool) (i : Fin s) :
    spread ℚ x i = 0 ∨ spread ℚ x i = 1 := by
  unfold spread; split_ifs <;> simp

theorem readOff_row (U : Matrix (Fin s) (Fin s) ℚ) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℚ)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (h1 : Δ₁ ⊆ Aᶜ \ T)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) ℚ) (c : Fin s)
    (x : ↥(kept A T Δ₂ Δ₁) → Bool) :
    readOff (kept A T Δ₂ Δ₁) (T ∪ Δ₁)ᶜ d (rowMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x) = spread ℚ x := by
  ext i
  change (if h : i ∈ (T ∪ Δ₁)ᶜ ∧ i ∈ kept A T Δ₂ Δ₁ then
    rowMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x (Sum.inl ⟨i, h.1⟩) else 0) = _
  by_cases h : i ∈ kept A T Δ₂ Δ₁
  · rw [dite_eq_left ⟨kept_sub₁ h1 h, h⟩]
    exact ite_eq_left h
  · rw [dite_eq_right (fun h' => h h'.2)]
    simp only [spread, h, dite_false]

theorem readOff_col (U : Matrix (Fin s) (Fin s) ℚ) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℚ)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (h2 : Δ₂ ⊆ A \ T)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) ℚ) (c : Fin s)
    (x : ↥(kept A T Δ₂ Δ₁) → Bool) :
    readOff (kept A T Δ₂ Δ₁) (T ∪ Δ₂)ᶜ d (colMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x) = spread ℚ x := by
  ext i
  change (if h : i ∈ (T ∪ Δ₂)ᶜ ∧ i ∈ kept A T Δ₂ Δ₁ then
    colMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x (Sum.inl ⟨i, h.1⟩) else 0) = _
  by_cases h : i ∈ kept A T Δ₂ Δ₁
  · rw [dite_eq_left ⟨kept_sub₂ h2 h, h⟩]
    exact ite_eq_left h
  · rw [dite_eq_right (fun h' => h h'.2)]
    simp only [spread, h, dite_false]

theorem height_zero : height 0 = 1 := by simp [height]

theorem bound_pow (hs : 1 ≤ s) :
    ((((76*s+3*s).factorial * (6*(s+2))^(76*s+3*s) : ℕ)) : ℝ) ≤ ((s:ℝ)+2)^((869:ℝ)*s) := by
  have h1 : (76*s+3*s).factorial * (6*(s+2))^(76*s+3*s) ≤ (s+2)^(869*s) := by
    have e : 76*s+3*s = 79*s := by ring
    rw [e]
    calc _ ≤ (79*s)^(79*s) * (6*(s+2))^(79*s) := Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
      _ = ((79*s)*(6*(s+2)))^(79*s) := (mul_pow _ _ _).symm
      _ ≤ ((s+2)^11)^(79*s) := by
          refine Nat.pow_le_pow_left ?_ _
          calc (79*s)*(6*(s+2)) ≤ 2^9 * ((s+2)*(s+2)) := by nlinarith
            _ ≤ (s+2)^9 * ((s+2)*(s+2)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
            _ = _ := by ring
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have h2 : ((s:ℝ)+2)^((869:ℝ)*s) = (((s+2)^(869*s) : ℕ) : ℝ) := by
    rw [show (869:ℝ)*s = ((869*s : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; push_cast; rfl
  rw [h2]; exact_mod_cast h1

/-- The bound for the families of one label, at one `s` where the rectangle theorem holds. -/
theorem tuple_card {β B η : ℝ} (hs : 1 ≤ s) (hd : 2*d ≤ s) (hR : RectangleAt β 869 B s) (hB : 0 ≤ B)
    (h0 : 0 < η) (h1 : η ≤ 1) (hη : (s:ℝ)^(-β) ≤ η/4)
    (U : Matrix (Fin s) (Fin s) ℚ) (hU : IntB (s+2) U)
    (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℚ) (t₁ : Tame (s+2) (2*s) Λ₁) (t₂ : Tame (s+2) (2*s) Λ₂)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (hΔ₂ : Δ₂ ⊆ A \ T) (hΔ₁ : Δ₁ ⊆ Aᶜ \ T)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) ℚ)
    (p1 : core U Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1) (p2 : P * core U Λ₁ Λ₂ T Δ₂ Δ₁ = 1) (l : ℕ)
    (hl : (s:ℝ) * 2^(kept A T Δ₂ Δ₁).card * η^l < 1) :
    (((univ : Finset (↥T → ↥(kept A T Δ₂ Δ₁) → Bool)).filter fun x =>
        ∀ c c' : ↥T, c.1 < c'.1 → Fits U Λ₁ Λ₂ A T Δ₂ Δ₁ P c.1 c'.1 (x c) (x c')).card : ℝ) ≤
      2^T.card * (Real.sqrt (2*s/η *
        (2:ℝ)^((Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) : ℝ) + 2*(B * (s:ℝ)^(1-β)))))^T.card *
          ((2:ℝ)^(kept A T Δ₂ Δ₁).card)^l := by
  have cW : (Fintype.card (↥(kept A T Δ₂ Δ₁) → Bool) : ℝ) = 2^(kept A T Δ₂ Δ₁).card := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]; push_cast; rfl
  have b0 := card_border_le (d := d) (by omega : d ≤ s) (T ∪ Δ₁)ᶜ
  rw [← cW] at hl ⊢
  refine family_card hs T (fun a b => Fits U Λ₁ Λ₂ A T Δ₂ Δ₁ P a.1 b.1 a.2 b.2) η _ h0 h1
    (Real.one_le_rpow one_le_two (by positivity)) ?_ l hl Fintype.card_pos
  intro c c' S S' hS hS' hd'
  have tt := tame_table (by omega : 1 ≤ s+2) (by omega : d ≤ s) U hU Λ₁ Λ₂ t₁ t₂ A T Δ₂ Δ₁ P p1 p2 c c'
  set F := testTable U Λ₁ Λ₂ A T Δ₂ Δ₁ P c c' with hF
  have rk : ∀ v : ℚ, (F - Matrix.of fun _ _ => v).rank ≤ 3*s := by
    intro v
    let R : Matrix (↥(kept A T Δ₂ Δ₁) → Bool) (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) ℚ :=
      Matrix.of fun x => rowMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x
    let C : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(kept A T Δ₂ Δ₁) → Bool) ℚ :=
      P * (Matrix.of fun x => colMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x)ᵀ
    have e : F - Matrix.of (fun _ _ => v) = Matrix.fromCols R (Matrix.of fun _ (_ : Unit) => (1:ℚ)) *
        Matrix.fromRows C (Matrix.of fun (_ : Unit) _ => -v) := by
      rw [Matrix.fromCols_mul_fromRows]
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, hF, testTable, Matrix.mul_assoc, Matrix.of_apply, R, C]
      rw [sub_eq_add_neg]
      congr 1
      simp [Matrix.mul_apply]
    rw [e]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
    rw [Fintype.card_sum, Fintype.card_unit]; omega
  refine pair_bound hR hη (rowMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c) (colMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c') P _ p1
    (readOff (kept A T Δ₂ Δ₁) (T ∪ Δ₁)ᶜ d) (readOff (kept A T Δ₂ Δ₁) (T ∪ Δ₂)ᶜ d)
    ?_ ?_ ?_ ?_ F (testTable_apply _ _ _ _ _ _ _ _ _ _) ?_ ?_ S S' hS hS' ?_
  · intro x y h
    rw [readOff_row _ _ _ _ _ _ _ hΔ₁, readOff_row _ _ _ _ _ _ _ hΔ₁] at h
    exact spread_inj h
  · intro x y h
    rw [readOff_col _ _ _ _ _ _ _ hΔ₂, readOff_col _ _ _ _ _ _ _ hΔ₂] at h
    exact spread_inj h
  · intro x i; rw [readOff_row _ _ _ _ _ _ _ hΔ₁]; exact spread_binary x i
  · intro x i; rw [readOff_col _ _ _ _ _ _ _ hΔ₂]; exact spread_binary x i
  · intro v _
    have : ((F - Matrix.of fun _ _ => v).rank : ℝ) ≤ 3*s := by exact_mod_cast rk v
    have h3 : (3:ℝ)*s ≤ 869*s := by gcongr; norm_num
    exact this.trans h3
  · intro v hv n I J
    by_cases hz : ((F - Matrix.of fun _ _ => v).submatrix I J).det = 0
    · rw [hz, height_zero]
      exact Real.one_le_rpow (by linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]) (by positivity)
    · have hn := (minor_le_rank _ I J hz).trans (rk v)
      have iv : IntB (s+2) (-(Matrix.of fun _ _ => v) :
          Matrix (↥(kept A T Δ₂ Δ₁) → Bool) (↥(kept A T Δ₂ Δ₁) → Bool) ℚ) := by
        refine IntB.neg fun i j => ?_
        rcases hv with rfl | rfl
        · exact ⟨0, by simp, by rw [abs_zero]; push_cast; omega⟩
        · exact ⟨1, by simp, by rw [abs_one]; push_cast; omega⟩
      have t3 := tt.add iv.tame
      rw [← sub_eq_add_neg] at t3
      have := (t3.mono (by omega : 5*(s+2) + (s+2) ≤ 6*(s+2)) (by omega : 76*s+0 ≤ 76*s)).height
        (by omega) (3*s) n I J hn
      exact this.trans (bound_pow hs)
  · refine hd'.trans (le_of_eq ?_)
    congr 2
    refine filter_congr fun q _ => ?_
    rw [hF, testTable_apply]; rfl

end FiniteMath.SymmCount
