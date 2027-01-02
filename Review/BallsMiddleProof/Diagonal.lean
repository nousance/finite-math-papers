module

public import Review.BallsOuterProof.Outer
public import Review.BallsMiddleProof.Upper
public import Review.BallsMiddleProof.Lower

@[expose] public section

/-! # Tables of diagonal blocks, and all degrees together -/

noncomputable section
namespace BallsMid
open Finset BallsMove BallsFin
open BallsStab (Full)
open scoped Classical

/-- If all rows lie in full blocks the table consists of diagonal blocks. -/
theorem diagonal {d : ℕ} (hd : 0 < d) (n : ℕ) : ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    Fintype.card ι = n → ∀ X : Board ι, Regular X d → (∀ i, Full X d i) →
      ∃ e f : ι ≃ Fin n, ∀ i j, X i j = true ↔ (e i : ℕ) / d = (f j : ℕ) / d := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ι _ _ hn X hX hf
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact ⟨Fintype.equivFinOfCardEq hn, Fintype.equivFinOfCardEq hn, fun i => hι.elim i⟩
    · obtain ⟨Y, e, f, hs⟩ := split hn hX (hf i₀)
      have hdn : d ≤ n := by rw [← hn, ← hX.1 i₀]; exact card_le_univ _
      have hY : Regular Y d := adj_regular.mp ((same_regular hs).mp hX)
      have h0 : #{i | ¬ Full Y d i} = 0 := by
        rw [← adj_nonfull hd, ← same_nonfull hs, card_eq_zero, filter_eq_empty_iff]
        exact fun i _ => not_not.mpr (hf i)
      have hfY : ∀ i, Full Y d i := by
        intro i
        by_contra hn
        rw [card_eq_zero, filter_eq_empty_iff] at h0
        exact h0 (mem_univ i) hn
      obtain ⟨e', f', h'⟩ := ih (n - d) (by omega) (Fin (n - d)) (Fintype.card_fin _) Y hY hfY
      let g : Fin d ⊕ Fin (n - d) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
      have g1 (a : Fin d) : (g (.inl a) : ℕ) / d = 0 := by
        simp [g, Nat.div_eq_of_lt a.isLt]
      have g2 (b : Fin (n - d)) : (g (.inr b) : ℕ) / d = b / d + 1 := by
        have : (g (.inr b) : ℕ) = d + b := by simp [g]
        rw [this, Nat.add_div_left _ hd]
      refine ⟨(e.trans ((Equiv.refl _).sumCongr e')).trans g,
        (f.trans ((Equiv.refl _).sumCongr f')).trans g, fun i j => ?_⟩
      rw [hs i j]
      simp only [Equiv.trans_apply]
      rcases e i with a | a <;> rcases f j with b | b
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, g1]; simp [adj]
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, g1, g2]; simp [adj]
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, g1, g2]; simp [adj]
      · simp only [Equiv.sumCongr_apply, Sum.map_inr, g2, Nat.add_right_cancel_iff]
        exact h' a b

lemma blocks_full {ι : Type} [Fintype ι] [DecidableEq ι] {X : Board ι} {d : ℕ} (hd : 0 < d)
    (hX : Regular X d) (hb : Blocks X) (i : ι) : Full X d i := by
  have : (row X i).Nonempty := by rw [← card_pos, hX.1]; exact hd
  obtain ⟨j, hj⟩ := this
  unfold Full
  rw [← hX.2 j]
  congr 1; ext i'
  rw [mem_filter, mem_col, ← mem_row]
  constructor
  · rintro ⟨-, h⟩; rw [h]; exact hj
  · intro h
    exact ⟨mem_univ _, (hb i' i).resolve_right fun hn => disjoint_left.mp hn h hj⟩

theorem blocks_iff {n d : ℕ} (hd : 0 < d) {X : Board (Fin n)} (hX : Regular X d) :
    Blocks X ↔ d ∣ n ∧ ∃ e f : Equiv.Perm (Fin n),
      ∀ i j, X i j = true ↔ (e i : ℕ) / d = (f j : ℕ) / d := by
  constructor
  · intro hb
    have := FiniteMath.Verification.RegularBalls.blocks_dvd X d hd hX hb
    rw [Fintype.card_fin] at this
    exact ⟨this, diagonal hd n (Fin n) (Fintype.card_fin n) X hX (blocks_full hd hX hb)⟩
  · rintro ⟨-, e, f, h⟩ i i'
    by_cases c : (e i : ℕ) / d = (e i' : ℕ) / d
    · left; ext j; rw [mem_row, mem_row, h, h, c]
    · right
      rw [disjoint_left]; intro j hj hj'
      rw [mem_row, h] at hj hj'
      exact c (hj.trans hj'.symm)

/-- (8) for one table, with equality. -/
theorem one_table {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) {X : Board (Fin n)} (hX : Regular X d) :
    (#(changes X d) : ℝ) ≤ bound n d ∧ ((#(changes X d) : ℝ) = bound n d ↔ Blocks X) := by
  have h : 2 * d ^ 2 * #(changes X d) ≤ Fintype.card (Fin n) * (Fintype.card (Fin n) - d) *
      (Nat.choose (2 * d) d - 1) ^ 2 := FiniteMath.Verification.RegularBalls.radius_one X d hd hX
  have h' : 2 * d ^ 2 * #(changes X d) = Fintype.card (Fin n) * (Fintype.card (Fin n) - d) *
      (Nat.choose (2 * d) d - 1) ^ 2 ↔ Blocks X :=
    FiniteMath.Verification.RegularBalls.radius_one_eq X d hd hX
  rw [Fintype.card_fin] at h h'
  have c1 : 1 ≤ (2 * d).choose d := Nat.choose_pos (by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have e : ((n * (n - d) * ((2 * d).choose d - 1) ^ 2 : ℕ) : ℝ) = 2 * d ^ 2 * bound n d := by
    push_cast [Nat.cast_sub hn, Nat.cast_sub c1]; unfold bound; field_simp
  constructor
  · have h := (Nat.cast_le (α := ℝ)).mpr h
    rw [e] at h; push_cast at h
    exact le_of_mul_le_mul_left h (by positivity)
  · rw [← h', ← Nat.cast_inj (R := ℝ), e]; push_cast
    exact (mul_right_inj' (by positivity)).symm

theorem top_eq {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) : (top n d : ℝ) = bound n d ↔ d ∣ n := by
  constructor
  · intro h
    obtain ⟨X, hX, hm⟩ := top_mem hd hn
    rw [← hm] at h
    exact ((blocks_iff hd hX).mp ((one_table hd hn hX).2.mp h)).1
  · intro h
    refine le_antisymm (top_upper hd hn) ?_
    obtain ⟨X, hX, hm⟩ := FiniteMath.Verification.RegularBalls.extremizer n d hd h
    have hX' : Regular X d := hX
    have hm' : 2 * d ^ 2 * #(changes X d) = n * (n - d) * (Nat.choose (2 * d) d - 1) ^ 2 := hm
    have hb : Blocks X := (FiniteMath.Verification.RegularBalls.radius_one_eq X d hd hX).mp
      (by rw [Fintype.card_fin]; exact hm)
    rw [← (one_table hd hn hX').2.mpr hb]
    exact_mod_cast top_ge hX'

/-- (9) in the middle range. -/
theorem middle : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n d : ℕ, n < 3 * d → 2 * d < n →
    c * ((n : ℝ) ^ 2 / d ^ 3 * Real.exp (BallsCor.G n d)) ≤ top n d ∧
      (top n d : ℝ) ≤ C * ((n : ℝ) ^ 2 / d ^ 3 * Real.exp (BallsCor.G n d)) := by
  obtain ⟨C, C0, hC⟩ := upper
  refine ⟨Real.exp (-20) / 4 / 27, C, by positivity, C0, fun n d h1 h2 => ?_⟩
  have h1' : (n : ℝ) < 3 * d := by exact_mod_cast h1
  have h2' : (2 * d : ℝ) < n := by exact_mod_cast h2
  have h : Mid n d := ⟨by linarith, by linarith⟩
  have n0 := h.n0
  have d0 : (0 : ℝ) < d := by linarith
  have T0 := TT_pos h
  have ex := Real.exp_pos (BallsCor.G n d)
  have lo : (n : ℝ) ^ 2 / d ^ 3 * Real.exp (BallsCor.G n d) ≤ 27 * TT n d := by
    unfold TT
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) n0]
    have := pow_le_pow_left₀ n0.le h1'.le 3
    nlinarith
  have up : TT n d ≤ (n : ℝ) ^ 2 / d ^ 3 * Real.exp (BallsCor.G n d) := by
    unfold TT
    rw [div_mul_eq_mul_div, div_le_div_iff₀ n0 (by positivity)]
    have := pow_le_pow_left₀ d0.le (by linarith : (d : ℝ) ≤ n) 3
    nlinarith
  constructor
  · obtain ⟨X, hX, hm⟩ := lower h
    calc _ ≤ Real.exp (-20) / 4 / 27 * (27 * TT n d) := by gcongr
      _ = Real.exp (-20) / 4 * TT n d := by ring
      _ ≤ #(changes X d) := hm
      _ ≤ _ := by exact_mod_cast top_ge hX
  · obtain ⟨X, hX, hm⟩ := top_mem (n := n) (d := d) (by exact_mod_cast d0) (by omega)
    rw [← hm]
    exact (hC hX h).trans (by gcongr)

end BallsMid
