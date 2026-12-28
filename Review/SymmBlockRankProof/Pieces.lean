module

public import Review.SymmBlockRankProof.Tight

@[expose] public section

/-! # Appendix A.5: rectangles of a part of a heavy set, seeds and pieces -/

noncomputable section
namespace FiniteMath.SymmBlockRank
open Finset Module Matrix FiniteMath.SymmCount FiniteMath.SymmName
open scoped Classical

variable {s : ℕ}

/-- `heavy_rect` for every nonempty part of the heavy set. -/
theorem part_rect {β B : ℝ} (hs : 1 ≤ s) (hR : RectangleAt β 869 B s) (L : ℕ)
    (hη : (s:ℝ)^(-β) ≤ (2:ℝ)⁻¹^L/4) (U : Board s) (hU : U ∈ pivots s) (X : Finset (Cube s))
    (Y : Finset (Cube s)) (hY : Y ⊆ heavy U L X) (hH : Y.Nonempty) :
    ∃ X' ⊆ Y, ∃ Y' ⊆ X, X'.Nonempty ∧ Y'.Nonempty ∧
      (Y.card : ℝ) ≤ (2:ℝ)^(B * (s:ℝ)^(1-β)) * X'.card ∧
      (X.card : ℝ) ≤ (2:ℝ)^(B * (s:ℝ)^(1-β)) * Y'.card ∧
      ∀ x ∈ X', ∀ x' ∈ X', ∀ y ∈ Y', ∀ y' ∈ Y',
        (value x - value x') ⬝ᵥ (rational U)⁻¹.mulVec (value y - value y') = 0 := by
  obtain ⟨-, hgood, hunit⟩ := mem_filter.1 hU
  have sym := hgood.1
  have hinv : rational U * (rational U)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
  have hV : IntB (s+2) (Matrix.of fun x : Cube s => value x) :=
    IntB.bool (by omega) fun (x : Cube s) i => x i = true
  have hUi : IntB (s+2) (rational U) := IntB.bool (by omega) fun i j => U i j = true
  have tt : Tame (s+2) (3*s) (cubeTable U) := by
    have := (hV.tame.mul (by omega) (hUi.tame.inv (by omega) hinv)).mul (by omega) hV.tame.transpose
    simp only [Fintype.card_fin] at this
    exact this.mono le_rfl (by omega)
  have rk : ∀ v : ℚ, (cubeTable U - Matrix.of fun _ _ => v).rank ≤ 3*s := by
    intro v
    rw [sub_eq_add_neg]
    refine (rank_sum_le _ _).trans ?_
    have r1 : (cubeTable U).rank ≤ s := by
      rw [cubeTable, Matrix.mul_assoc]
      refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
      rw [Fintype.card_fin]
    have r2 : (-(Matrix.of fun _ _ => v) : Matrix (Cube s) (Cube s) ℚ).rank ≤ 1 := by
      have : (-(Matrix.of fun _ _ => v) : Matrix (Cube s) (Cube s) ℚ) =
          (Matrix.of fun _ (_ : Unit) => (1:ℚ)) * (Matrix.of fun (_ : Unit) _ => -v) := by
        ext x y; simp [Matrix.mul_apply]
      rw [this]
      exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))
    omega
  have hXne : X.Nonempty := (hH.mono hY).mono (filter_subset _ _)
  obtain ⟨X', h1, Y', h2, n1, n2, l1, l2, v, hv⟩ := pair_rect hR hη (cubeTable U) (by
    intro v _
    have : ((cubeTable U - Matrix.of fun _ _ => v).rank : ℝ) ≤ 3*s := by exact_mod_cast rk v
    have h3 : (3:ℝ)*s ≤ 869*s := by gcongr; norm_num
    exact this.trans h3) (by
    intro v hv n I J
    by_cases hz : ((cubeTable U - Matrix.of fun _ _ => v).submatrix I J).det = 0
    · rw [hz, height_zero]
      exact Real.one_le_rpow (by linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]) (by positivity)
    · have hn := (minor_le_rank _ I J hz).trans (rk v)
      have iv : IntB (s+2) (-(Matrix.of fun _ _ => v) : Matrix (Cube s) (Cube s) ℚ) := by
        refine IntB.neg fun i j => ?_
        rcases hv with rfl | rfl
        · exact ⟨0, by simp, by rw [abs_zero]; push_cast; omega⟩
        · exact ⟨1, by simp, by rw [abs_one]; push_cast; omega⟩
      have t3 := tt.add iv.tame
      rw [← sub_eq_add_neg] at t3
      have := (t3.mono (by omega : (s+2) + (s+2) ≤ 6*(s+2)) (by omega : 3*s+0 ≤ 76*s)).height
        (by omega) (3*s) n I J hn
      exact this.trans (bound_pow hs)) Y X hH hXne (by
    have e : ((Y ×ˢ X).filter fun q => cubeTable U q.1 q.2 = 0 ∨ cubeTable U q.1 q.2 = 1).card
        = ∑ y ∈ Y, (X.filter fun x => Compatible U x y).card := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun y _ => ?_
      rw [card_filter]
      refine sum_congr rfl fun x _ => ?_
      have : (cubeTable U y x = 0 ∨ cubeTable U y x = 1) ↔ Compatible U x y := by
        rw [cubeTable_apply, ← compatible_symm sym y x]; rfl
      simp only [this]
    rw [e]
    push_cast
    calc (2:ℝ)⁻¹^L/2 * (Y.card * X.card) ≤ ∑ _y ∈ Y, (2:ℝ)⁻¹^L * X.card := by
          rw [sum_const, nsmul_eq_mul]
          have : (0:ℝ) ≤ (2:ℝ)⁻¹^L * (Y.card * X.card) := by positivity
          linarith
      _ ≤ _ := sum_le_sum fun y hy => (mem_filter.1 (hY hy)).2.le)
  refine ⟨X', h1, Y', h2, n1, n2, l1, l2, fun x hx x' hx' y hy y' hy' => ?_⟩
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, ← cubeTable_apply,
    ← cubeTable_apply, ← cubeTable_apply, ← cubeTable_apply, hv _ hx _ hy, hv _ hx' _ hy,
    hv _ hx _ hy', hv _ hx' _ hy']
  simp


/-- A piece of the heavy set with its orthogonal partner. -/
def Piece (U : Board s) (a : ℝ) (X P : Finset (Cube s)) : Prop :=
  P.Nonempty ∧ ∃ Q, Q.Nonempty ∧ (X.card : ℝ) ≤ (2:ℝ)^a * Q.card ∧ Orth U P Q

theorem part_piece {β B : ℝ} (hs : 1 ≤ s) (hR : RectangleAt β 869 B s) (L : ℕ)
    (hη : (s:ℝ)^(-β) ≤ (2:ℝ)⁻¹^L/4) (U : Board s) (hU : U ∈ pivots s) (X : Finset (Cube s))
    (Y : Finset (Cube s)) (hY : Y ⊆ heavy U L X) (hH : Y.Nonempty) :
    ∃ P ⊆ Y, Piece U (B * (s:ℝ)^(1-β)) X P ∧ (Y.card : ℝ) ≤ (2:ℝ)^(B * (s:ℝ)^(1-β)) * P.card := by
  obtain ⟨P, p1, Q, -, n1, n2, l1, l2, h⟩ := part_rect hs hR L hη U hU X Y hY hH
  exact ⟨P, p1, ⟨n1, Q, n2, l2, diffs_orth _ _ _ h⟩, l1⟩

/-- Geometric decay of the unused part. -/
theorem pieces_step {a : ℝ} (a0 : 0 ≤ a) (U : Board s) (X H : Finset (Cube s))
    (h : ∀ Y ⊆ H, Y.Nonempty → ∃ P ⊆ Y, Piece U a X P ∧ (Y.card : ℝ) ≤ (2:ℝ)^a * P.card) (k : ℕ) :
    ∃ F : Finset (Finset (Cube s)), F.card ≤ k ∧ (∀ P ∈ F, P ⊆ H ∧ Piece U a X P) ∧
      ((H \ F.biUnion id).card : ℝ) ≤ (1 - (2:ℝ)^(-a))^k * H.card := by
  have q0 : (0:ℝ) < (2:ℝ)^(-a) := by positivity
  have q1 : (2:ℝ)^(-a) ≤ 1 := by
    rw [Real.rpow_neg two_pos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow one_le_two a0)
  induction k with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨F, f1, f2, f3⟩ := ih
    set Y := H \ F.biUnion id with hYd
    rcases Y.eq_empty_or_nonempty with h0 | h0
    · refine ⟨F, by omega, f2, ?_⟩
      rw [← hYd, h0, card_empty, Nat.cast_zero]
      have : 0 ≤ 1 - (2:ℝ)^(-a) := by linarith
      positivity
    · obtain ⟨P, p1, p2, p3⟩ := h Y sdiff_subset h0
      refine ⟨insert P F, (card_insert_le _ _).trans (by omega), fun P' hP' => ?_, ?_⟩
      · rcases mem_insert.1 hP' with rfl | h1
        · exact ⟨p1.trans sdiff_subset, p2⟩
        · exact f2 P' h1
      · have e : H \ (insert P F).biUnion id = Y \ P := by
          ext x; simp only [hYd, biUnion_insert, mem_sdiff, mem_union, id]; tauto
        rw [e, card_sdiff_of_subset p1, Nat.cast_sub (card_le_card p1)]
        have p4 : (2:ℝ)^(-a) * Y.card ≤ P.card := by
          rw [Real.rpow_neg two_pos.le, inv_mul_le_iff₀ (by positivity)]; exact p3
        calc (Y.card:ℝ) - P.card ≤ (1 - (2:ℝ)^(-a)) * Y.card := by linarith
          _ ≤ (1 - (2:ℝ)^(-a)) * ((1 - (2:ℝ)^(-a))^k * H.card) := by
              apply mul_le_mul_of_nonneg_left f3; linarith
          _ = _ := by ring

theorem pieces_cover (hs : 1 ≤ s) {a : ℝ} (a0 : 0 ≤ a) (U : Board s) (X H : Finset (Cube s))
    (h : ∀ Y ⊆ H, Y.Nonempty → ∃ P ⊆ Y, Piece U a X P ∧ (Y.card : ℝ) ≤ (2:ℝ)^a * P.card) :
    ∃ F : Finset (Finset (Cube s)), (F.card : ℝ) ≤ (2:ℝ)^a * (s+1) ∧ (∀ P ∈ F, P ⊆ H ∧ Piece U a X P) ∧
      H ⊆ F.biUnion id := by
  have q0 : (0:ℝ) < (2:ℝ)^(-a) := by positivity
  have p1 : 1 ≤ (2:ℝ)^a := Real.one_le_rpow one_le_two a0
  have q1 : (2:ℝ)^(-a) ≤ 1 := by
    rw [Real.rpow_neg two_pos.le]; exact inv_le_one_of_one_le₀ p1
  set k := ⌈(2:ℝ)^a * s⌉₊ with hk
  have k1 : (2:ℝ)^a * s ≤ k := Nat.le_ceil _
  have k2 : (k:ℝ) < (2:ℝ)^a * s + 1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨F, f1, f2, f3⟩ := pieces_step a0 U X H h k
  refine ⟨F, ?_, f2, ?_⟩
  · have : (F.card : ℝ) ≤ k := by exact_mod_cast f1
    nlinarith
  · rw [← sdiff_eq_empty_iff_subset, ← card_eq_zero]
    have h1 : (1 - (2:ℝ)^(-a))^k ≤ Real.exp (-s) := by
      calc (1 - (2:ℝ)^(-a))^k ≤ (Real.exp (-(2:ℝ)^(-a)))^k := by
            refine pow_le_pow_left₀ (by linarith) ?_ k
            have := Real.add_one_le_exp (-(2:ℝ)^(-a)); linarith
        _ = Real.exp (-((2:ℝ)^(-a) * k)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ _ := by
            refine Real.exp_le_exp.2 (neg_le_neg ?_)
            rw [Real.rpow_neg two_pos.le, le_inv_mul_iff₀ (by positivity)]; exact k1
    have h2 : (H.card:ℝ) ≤ (2:ℝ)^s := by
      have := card_le_univ H
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
      exact_mod_cast this
    have h3 : Real.exp (-s) * (2:ℝ)^s < 1 := by
      have e2 : (2:ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
      rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one, show Real.exp (s:ℝ) = (Real.exp 1)^s by
        rw [← Real.exp_nat_mul, mul_one]]
      exact pow_lt_pow_left₀ e2 (by norm_num) (by omega)
    have h4 : ((H \ F.biUnion id).card : ℝ) < 1 := by
      calc _ ≤ _ := f3
        _ ≤ Real.exp (-s) * (2:ℝ)^s := by gcongr
        _ < 1 := h3
    have : (H \ F.biUnion id).card < 1 := by exact_mod_cast h4
    omega

/-- The words compatible with the recorded entries. -/
def cand {R : ℕ} (U : Board s) (S : Finset (Fin R)) (z : Fin R → Cube s) : Finset (Cube s) :=
  univ.filter fun x => ∀ i ∈ S, Compatible U (z i) x

/-- Few recorded entries leave only heavy ones. -/
theorem seeds {R L : ℕ} (hL : 1 ≤ L) (hR : s + L < L*R) {U : Board s} (hU : U ∈ pivots s)
    (z : Fin R → Cube s) (hz : ∀ i j, i < j → Compatible U (z i) (z j)) :
    ∃ S : Finset (Fin R), L * S.card ≤ s ∧ ∀ i ∉ S, z i ∈ heavy U L (cand U S z) := by
  have sym := (pivot_facts hU).1
  have hc : ∀ i j, i ≠ j → Compatible U (z i) (z j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hz i j h
    · exact (compatible_symm sym _ _).1 (hz j i h)
  let 𝒮 : Finset (Finset (Fin R)) := univ.filter fun S => L*S.card ≤ s ∧ (cand U S z).card * 2^(L*S.card) ≤ 2^s
  have h0 : (∅ : Finset (Fin R)) ∈ 𝒮 := by
    refine mem_filter.2 ⟨mem_univ _, by simp, ?_⟩
    have := card_le_univ (cand U ∅ z)
    simpa using this
  obtain ⟨S, hS, hmax⟩ := exists_max_image 𝒮 card ⟨_, h0⟩
  obtain ⟨-, s1, s2⟩ := mem_filter.1 hS
  refine ⟨S, s1, fun i hi => ?_⟩
  have mem : ∀ (T : Finset (Fin R)) j, j ∉ T → z j ∈ cand U T z := fun T j hj =>
    mem_filter.2 ⟨mem_univ _, fun k hk => hc k j fun h => hj (h ▸ hk)⟩
  by_contra hlight
  have hl : ((cand U S z).filter fun x => Compatible U x (z i)).card * 2^L ≤ (cand U S z).card := by
    have h1 : ¬ ((2:ℝ)⁻¹^L * (cand U S z).card < (((cand U S z).filter fun x => Compatible U x (z i)).card : ℝ)) :=
      fun h => hlight (mem_filter.2 ⟨mem S i hi, h⟩)
    push Not at h1
    rw [inv_pow, le_inv_mul_iff₀ (by positivity)] at h1
    rw [mul_comm]; exact_mod_cast h1
  have e : cand U (insert i S) z = (cand U S z).filter fun x => Compatible U x (z i) := by
    ext x
    simp only [cand, mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp]
    rw [compatible_symm sym (z i) x]; tauto
  have c1 : (insert i S).card = S.card + 1 := card_insert_of_notMem hi
  have b : (cand U (insert i S) z).card * 2^(L*(S.card+1)) ≤ 2^s := by
    calc _ = ((cand U (insert i S) z).card * 2^L) * 2^(L*S.card) := by rw [Nat.mul_succ, pow_add]; ring
      _ ≤ (cand U S z).card * 2^(L*S.card) := by rw [e]; exact Nat.mul_le_mul_right _ hl
      _ ≤ _ := s2
  by_cases hle : L*(S.card+1) ≤ s
  · have := hmax (insert i S) (mem_filter.2 ⟨mem_univ _, by rw [c1]; exact hle, by rw [c1]; exact b⟩)
    omega
  · push Not at hle
    have hlt : (insert i S).card < (univ : Finset (Fin R)).card := by
      rw [c1, card_univ, Fintype.card_fin]
      by_contra h
      push Not at h
      have := Nat.mul_le_mul_left L h
      rw [Nat.mul_succ] at this
      omega
    obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card hlt
    have pos : 1 ≤ (cand U (insert i S) z).card := card_pos.2 ⟨_, mem _ j hj⟩
    have : 2^(L*(S.card+1)) ≤ 2^s := le_trans (Nat.le_mul_of_pos_left _ pos) b
    exact absurd ((Nat.pow_le_pow_iff_right (by norm_num)).1 this) (not_le.2 hle)

/-- A common value on a large part. -/
theorem pigeon {α β : Type} (S : Finset α) (hS : S.Nonempty) (T : Finset β) (f : α → β) (hf : ∀ x ∈ S, f x ∈ T) {N : ℝ}
    (hN : (T.card : ℝ) ≤ N) : ∃ b ∈ T, ∃ S' ⊆ S, (∀ x ∈ S', f x = b) ∧ S'.Nonempty ∧
      (S.card : ℝ) ≤ N * S'.card := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨b, hb, hmax⟩ := exists_max_image T (fun b => (S.filter fun x => f x = b).card) ⟨_, hf x hx⟩
  have main : (S.card : ℝ) ≤ N * (S.filter fun x => f x = b).card := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := T) hf]
    push_cast
    calc _ ≤ ∑ _c ∈ T, ((S.filter fun x => f x = b).card : ℝ) := sum_le_sum fun c hc => by exact_mod_cast hmax c hc
      _ = T.card * ((S.filter fun x => f x = b).card : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  refine ⟨b, hb, _, filter_subset _ _, fun x hx => (mem_filter.1 hx).2, ?_, main⟩
  rw [nonempty_iff_ne_empty]
  intro h
  rw [h, card_empty, Nat.cast_zero, mul_zero] at main
  have : (0:ℝ) < S.card := by exact_mod_cast card_pos.2 ⟨x, hx⟩
  linarith

end FiniteMath.SymmBlockRank
