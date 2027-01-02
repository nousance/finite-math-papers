module

public import Review.ExpansionRectProof.StripBridge
public import Review.ExpansionProof.OneWideLong

@[expose] public section

/-! # The padding of rows, for arbitrary real matrices and for the random one -/

noncomputable section
namespace FiniteMath.Verification.ExpansionRectSteps

open Filter Module Finset FiniteMath.Boundary
open scoped Classical Matrix

variable {m n l k s t a h r : ℕ} {ρ δ : ℝ}

theorem append_vecMul (M : Matrix (Fin (m+r)) (Fin n) ℝ) (u : Fin m → ℝ) :
    Fin.append u (0 : Fin r → ℝ) ᵥ* M = u ᵥ* M.submatrix (Fin.castAdd r) id := by
  ext j
  change ∑ i, Fin.append u (0 : Fin r → ℝ) i * M i j = ∑ i, u i * M (Fin.castAdd r i) j
  rw [Fin.sum_univ_add]
  simp

theorem support_append (u : Fin m → ℝ) :
    support (Fin.append u (0 : Fin r → ℝ)) = (support u).map (Fin.castAddEmb r) := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [support]
  · simp [support, Fin.ext_iff]
    intro j _
    have := j.isLt
    omega

theorem card_append (u : Fin m → ℝ) :
    (support (Fin.append u (0 : Fin r → ℝ))).card = (support u).card := by
  rw [support_append, card_map]

/-- Appending rows raises the rank by at most their number. -/
theorem rank_append (M : Matrix (Fin (m+r)) (Fin n) ℝ) :
    M.rank ≤ (M.submatrix (Fin.castAdd r) id).rank + r := by
  let A := M.submatrix (Fin.castAdd r) id
  let B := M.submatrix (Fin.natAdd m) id
  let U := Submodule.span ℝ (Set.range A.row)
  let V := Submodule.span ℝ (Set.range B.row)
  have hB : B.rank ≤ r := by simpa using B.rank_le_card_height
  have hle : Submodule.span ℝ (Set.range M.row) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact (le_sup_left : U ≤ U ⊔ V) (Submodule.subset_span ⟨i, rfl⟩)
    · exact (le_sup_right : V ≤ U ⊔ V) (Submodule.subset_span ⟨i, rfl⟩)
  have hr := Submodule.finrank_mono hle
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hu : finrank ℝ U = A.rank := Matrix.finrank_span_range_row A
  have hv : finrank ℝ V = B.rank := Matrix.finrank_span_range_row B
  rw [Matrix.finrank_span_range_row] at hr
  change M.rank ≤ A.rank + r
  omega

theorem long_append (M : Matrix (Fin (m+r)) (Fin n) ℝ)
    (h : LongRelation t s (M.submatrix (Fin.castAdd r) id)) : LongRelation (t+r) s M := by
  obtain ⟨hr, u, hu, hs⟩ := h
  exact ⟨(rank_append M).trans (Nat.add_le_add_right hr r), Fin.append u 0,
    by rw [append_vecMul, hu], by rwa [card_append]⟩

theorem probability_pad (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) {t' : ℕ} (ht : t ≤ t') :
    probability (t+a) n ρ δ (LongRelation t s) ≤ probability (t'+a) n ρ δ (LongRelation t' s) := by
  rw [probability_eq, probability_eq]
  exact OneSide.longEvent_mono_rows hρ (pos_nonneg hρ' hδ) (neg_nonneg hρ' hδ) (pos_neg_sum ρ δ) ht

theorem long_anti {s' : ℕ} (h : s ≤ s') (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : LongRelation t s' A) : LongRelation t s A := by
  obtain ⟨hr, u, hu, hs⟩ := hA
  exact ⟨hr, u, hu, h.trans_lt hs⟩

/-- Finitely many defects share the constants. -/
theorem long_uniform {θ : ℝ} (hh : 0 < h) (hθ : (1/2:ℝ)^h < θ) (T : ℝ) (H : ℕ) :
    ∃ (s₀ : ℕ) (c ε : ℝ), 0 < c ∧ c < θ ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ a t : ℕ, 1 ≤ a → a ≤ H → t+h ≤ n →
        ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ T →
          probability (t+a) n ρ δ (LongRelation t s₀) ≤ c^n := by
  induction H with
  | zero =>
    obtain ⟨c, hc, hc'⟩ := exists_between ((by positivity : (0:ℝ) < (1/2)^h).trans hθ)
    exact ⟨0, c, 1, hc, hc', one_pos, le_rfl, Eventually.of_forall fun n a t h₁ h₂ => by omega⟩
  | succ H ih =>
    obtain ⟨s₁, c₁, ε₁, hc₁, hc₁', hε₁, hε₁', h₁⟩ := ih
    obtain ⟨s₂, c₂, ε₂, _, hc₂, hc₂', hε₂, h₂⟩ :=
      OneSide.wide_long (H+1) h (Nat.succ_pos H) hh T hθ
    refine ⟨max s₁ s₂, max c₁ c₂, min ε₁ ε₂, lt_max_of_lt_left hc₁, max_lt hc₁' hc₂',
      lt_min hε₁ hε₂, (min_le_left _ _).trans hε₁', ?_⟩
    filter_upwards [h₁, h₂, Square.eventually_bias_small T] with n hn₁ hn₂ hsmall a t ha ha' ht ρ δ hρ hρ' hδ
    obtain ⟨hρ₁, hρ₂⟩ := le_min_iff.mp hρ'
    have hd := hsmall δ hδ
    rcases Nat.lt_or_ge H a with h' | h'
    · obtain rfl : a = H+1 := by omega
      refine (probability_mono hρ (hρ₁.trans hε₁') hd (long_anti (le_max_right s₁ s₂))).trans ?_
      rw [probability_eq]
      exact (hn₂ t ht ρ δ hρ hρ₂ hδ).trans (pow_le_pow_left₀ hc₂.le (le_max_right _ _) n)
    · refine (probability_mono hρ (hρ₁.trans hε₁') hd (long_anti (le_max_left s₁ s₂))).trans ?_
      exact (hn₁ a t ha h' ht ρ δ hρ hρ₁ hδ).trans (pow_le_pow_left₀ hc₁.le (le_max_left _ _) n)

/-- No space of codimension at least h is listed when 2^(−h) < θ. -/
theorem not_listed {θ : ℝ} (hθ : (1/2:ℝ)^h < θ) (ha : h ≤ a) (D : Bool)
    (V : Submodule ℝ (Fin m → ℝ)) : ¬ Listed D θ a V := by
  intro hV
  have hl : ExpansionRectLocal.Admissible D θ a V := hV
  have hl := (Boundary.Verification.Rectangles.FiniteSum.admissible_iff V).mp hl
  have h₁ := hl.2.1
  have h₂ : θ ≤ Expansion.fair V := hl.2.2
  have hcount : ((Core.accepted V).card : ℝ) ≤ (2 : ℝ) ^ finrank ℝ V := by
    exact_mod_cast Core.card_le V
  have : Expansion.fair V ≤ (1/2:ℝ)^h := by
    unfold Expansion.fair
    rw [div_le_iff₀ (by positivity)]
    refine hcount.trans ?_
    have he : (2:ℝ)^m = 2^h * 2^(m-h) := by rw [← pow_add]; congr 1; omega
    rw [he, ← mul_assoc, ← mul_pow, show (1/2:ℝ)*2 = 1 by norm_num, one_pow, one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

end FiniteMath.Verification.ExpansionRectSteps
end
