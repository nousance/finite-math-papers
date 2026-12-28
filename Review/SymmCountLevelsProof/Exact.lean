module

public import Review.SymmCountLevelsProof.Level

@[expose] public section

/-! # The count of one exact rank, with explicit losses -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Matrix
open scoped Classical

variable {s : ℕ}

/-- Heavy sets have at most `s/2` bits, up to the loss of the rectangle. -/
theorem heavy_half (hs : 1 ≤ s) {β B : ℝ} (hR : RectangleAt β 869 B s) (L : ℕ)
    (hη : (s:ℝ)^(-β) ≤ (2:ℝ)⁻¹^L/4) (U : Board s) (hU : U ∈ pivots s) (X : Finset (Cube s)) (h : ℝ)
    (hX : (2:ℝ)^h ≤ (heavy U L X).card) : h ≤ s/2 + B * (s:ℝ)^(1-β) := by
  have p0 : (0:ℝ) < (2:ℝ)^h := by positivity
  have hne : (heavy U L X).Nonempty := card_pos.1 (by exact_mod_cast p0.trans_le hX)
  obtain ⟨X', x1, Y', y1, n1, n2, l1, l2, orth⟩ := heavy_rect hs hR L hη U hU X hne
  obtain ⟨-, -, hunit⟩ := mem_filter.1 hU
  have hinv : rational U * (rational U)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
  have hor := diffs_orth _ _ _ orth
  obtain ⟨P₁, p1, p2⟩ := basis_matrix (diffs X') _ rfl
  obtain ⟨P₂, p3, p4⟩ := basis_matrix (diffs Y') _ rfl
  have o : P₁ᵀ * ((rational U)⁻¹ * P₂) = 0 := by
    ext i j
    have i1 : (fun k => P₁ k i) ∈ diffs X' := by
      rw [← p2]; exact ⟨Pi.single i 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
    have i2 : (fun k => P₂ k j) ∈ diffs Y' := by
      rw [← p4]; exact ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
    exact hor _ i1 _ i2
  have r := Matrix.rank_add_rank_le_card_of_mul_eq_zero o
  have r2 : P₂.rank ≤ ((rational U)⁻¹ * P₂).rank := by
    have := Matrix.rank_mul_le_right (rational U) ((rational U)⁻¹ * P₂)
    rwa [← Matrix.mul_assoc, hinv, Matrix.one_mul] at this
  rw [Matrix.rank_transpose, Fintype.card_fin, p1] at r
  rw [p3] at r2
  have c : X'.card * Y'.card ≤ 2^s := by
    calc _ ≤ 2 ^ Module.finrank ℚ (diffs X') * 2 ^ Module.finrank ℚ (diffs Y') :=
          Nat.mul_le_mul (card_le_diffs _) (card_le_diffs _)
      _ = 2 ^ (Module.finrank ℚ (diffs X') + Module.finrank ℚ (diffs Y')) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  have c' : (X'.card : ℝ) * Y'.card ≤ (2:ℝ)^(s:ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast c
  set t := B * (s:ℝ)^(1-β)
  have hXle : ((heavy U L X).card : ℝ) ≤ X.card := by exact_mod_cast card_le_card (filter_subset _ _)
  have a1 := hX.trans l1
  have a2 := hX.trans (hXle.trans l2)
  have : (2:ℝ)^(h+h) ≤ (2:ℝ)^(t+t+s) := by
    calc (2:ℝ)^(h+h) = (2:ℝ)^h * (2:ℝ)^h := Real.rpow_add two_pos _ _
      _ ≤ ((2:ℝ)^t * X'.card) * ((2:ℝ)^t * Y'.card) := by gcongr
      _ = ((2:ℝ)^t * (2:ℝ)^t) * (X'.card * Y'.card) := by ring
      _ ≤ ((2:ℝ)^t * (2:ℝ)^t) * (2:ℝ)^(s:ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  have := (Real.rpow_le_rpow_left_iff one_lt_two).1 this
  linarith

/-- The leading term `F(n,t) = max (t²/2) (nt/2 - t²/8)`. -/
def lead (n t : ℝ) : ℝ := max (t^2/2) (n*t/2 - t^2/8)

theorem level_exponent {n s R j t a e Q μ l : ℝ} (hR : R = n - s) (R0 : 0 ≤ R) (s0 : 0 ≤ s)
    (t0 : 0 ≤ t) (j0 : 0 ≤ j) (hj : j ≤ s/2 + t) :
    (R + s*l) + (j+1)*R + (2*μ + (s^2/2 - (j - t - a - 1)*s/4 + e*s + Q)) ≤
      lead n s + (2*R + s*l + 2*μ + (t+a+1)*s/4 + e*s + Q + t*R) := by
  have h1 : s^2/2 ≤ lead n s := le_max_left _ _
  have h2 : n*s/2 - s^2/8 ≤ lead n s := le_max_right _ _
  have key : s^2/2 + j*(R - s/4) ≤ lead n s + t*R := by
    rcases le_total (R - s/4) 0 with h | h
    · nlinarith [mul_nonneg t0 R0, mul_nonpos_of_nonneg_of_nonpos j0 h]
    · have h3 : j*(R - s/4) ≤ (s/2+t)*(R - s/4) := mul_le_mul_of_nonneg_right hj h
      have h4 : 0 ≤ t*(s/4) := by positivity
      subst hR; nlinarith
  nlinarith

theorem exact_param (n : ℕ) (hsn : s ≤ n) (hollow : Bool) (hs : 1 ≤ s) {β B Q a μ : ℝ} {M e : ℕ}
    (hR : RectangleAt β 869 B s) (hB : 0 ≤ B) (ha : 0 ≤ a) (L : ℕ) (hL : 1 ≤ L)
    (hη : (s:ℝ)^(-β) ≤ (2:ℝ)⁻¹^L/4) (hQ : NamedAt s Q) (hC : CatalogueAt s M e a)
    (hM : (M:ℝ) ≤ (2:ℝ)^μ) :
    ((family n s hollow true).card : ℝ) ≤
      (2:ℝ)^(lead n s + (n + s + (2*((n:ℝ)-s) + s*((s:ℝ)/L+1) + 2*μ +
        (B*(s:ℝ)^(1-β)+a+1)*s/4 + e*s + Q + B*(s:ℝ)^(1-β)*((n:ℝ)-s)))) := by
  set t := B*(s:ℝ)^(1-β) with ht
  have t0 : 0 ≤ t := by positivity
  set R := n - s with hRdef
  have Rr : (R:ℝ) = n - s := by rw [hRdef, Nat.cast_sub hsn]
  set W := lead n s + (2*((n:ℝ)-s) + s*((s:ℝ)/L+1) + 2*μ + (t+a+1)*s/4 + e*s + Q + t*((n:ℝ)-s)) with hW
  let lev : ℕ → Finset (Board s) := fun j => (pivots s).filter fun U => Nat.log 2 (heavyMax U L) = j
  have hmaxle : ∀ U, heavyMax U L ≤ 2^s := fun U => Finset.sup_le fun X _ => by
    have := card_le_univ (heavy U L X); simpa using this
  have cov : pivots s ⊆ (range (s+1)).biUnion lev := by
    intro U hU
    refine mem_biUnion.2 ⟨Nat.log 2 (heavyMax U L), mem_range.2 (Nat.lt_succ_of_le ?_),
      mem_filter.2 ⟨hU, rfl⟩⟩
    calc _ ≤ Nat.log 2 (2^s) := Nat.log_mono_right (hmaxle U)
      _ = s := Nat.log_pow (by norm_num) s
  have each : ∀ j, ∑ U ∈ lev j, (lists U R : ℝ) ≤ (2:ℝ)^W := by
    intro j
    rcases (lev j).eq_empty_or_nonempty with h0 | ⟨U₀, h0⟩
    · rw [h0, sum_empty]; positivity
    have attain : ∀ U ∈ lev j, ∃ X, (2:ℝ)^(j:ℝ) ≤ (heavy U L X).card := by
      intro U hU
      obtain ⟨-, hj⟩ := mem_filter.1 hU
      obtain ⟨X, -, hX⟩ := exists_mem_eq_sup (univ : Finset (Finset (Cube s))) univ_nonempty
        (fun X => (heavy U L X).card)
      refine ⟨X, ?_⟩
      have h1 : 2^j ≤ heavyMax U L := by
        rw [← hj]; exact Nat.pow_log_le_self 2 (by have := one_le_heavyMax U L hL; omega)
      rw [Real.rpow_natCast]
      have h2 : heavyMax U L = (heavy U L X).card := hX
      rw [← h2]; exact_mod_cast h1
    obtain ⟨X₀, hX₀⟩ := attain U₀ h0
    have hj := heavy_half hs hR L hη U₀ (mem_filter.1 h0).1 X₀ j hX₀
    have lc := level_card hs hR L hη hQ hC (j:ℝ) (by linarith)
    have cl : ((lev j).card : ℝ) ≤ (2:ℝ)^(2*μ + ((s:ℝ)^2/2 - (j - t - a - 1)*s/4 + e*s + Q)) := by
      have h1 : ((lev j).card : ℝ) ≤
          (((pivots s).filter fun U => ∃ X, (2:ℝ)^(j:ℝ) ≤ (heavy U L X).card).card : ℝ) :=
        Nat.cast_le.2 (card_le_card fun U hU => mem_filter.2 ⟨(mem_filter.1 hU).1, attain U hU⟩)
      refine (h1.trans lc).trans ?_
      rw [Real.rpow_add two_pos (2*μ)]
      gcongr
      calc (M:ℝ)^2 ≤ ((2:ℝ)^μ)^2 := by gcongr
        _ = (2:ℝ)^(2*μ) := by rw [mul_comm, Real.rpow_mul two_pos.le]; norm_num
    have per : ∀ U ∈ lev j, (lists U R : ℝ) ≤ (2:ℝ)^(((R:ℝ) + s*((s:ℝ)/L+1)) + (j+1)*R) := by
      intro U hU
      obtain ⟨hUp, hj'⟩ := mem_filter.1 hU
      refine (greedy U hUp L hL R).trans ?_
      rw [Real.rpow_add two_pos _ ((j+1)*R)]
      gcongr
      have h1 : heavyMax U L ≤ 2^(j+1) := by
        rw [← hj']; exact (Nat.lt_pow_succ_log_self (by norm_num) _).le
      calc (heavyMax U L : ℝ)^R ≤ ((2:ℝ)^(j+1))^R := by gcongr; exact_mod_cast h1
        _ = (2:ℝ)^(((j:ℝ)+1)*R) := by
          rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]; congr 1; exact_mod_cast (Real.rpow_natCast 2 (j+1)).symm
    calc ∑ U ∈ lev j, (lists U R : ℝ) ≤ (lev j).card * (2:ℝ)^(((R:ℝ) + s*((s:ℝ)/L+1)) + (j+1)*R) := by
          refine (sum_le_sum per).trans ?_
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2:ℝ)^(2*μ + ((s:ℝ)^2/2 - (j - t - a - 1)*s/4 + e*s + Q)) *
          (2:ℝ)^(((R:ℝ) + s*((s:ℝ)/L+1)) + (j+1)*R) := by gcongr
      _ = (2:ℝ)^(((R:ℝ) + s*((s:ℝ)/L+1)) + (j+1)*R +
          (2*μ + ((s:ℝ)^2/2 - (j - t - a - 1)*s/4 + e*s + Q))) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          rw [hW, ← Rr]
          exact level_exponent (n := n) Rr (by positivity) (by positivity) t0 (by positivity) hj
  have tot : ∑ U ∈ pivots s, (lists U R : ℝ) ≤ (s+1) * (2:ℝ)^W := by
    calc _ ≤ ∑ U ∈ (range (s+1)).biUnion lev, (lists U R : ℝ) :=
          sum_le_sum_of_subset_of_nonneg cov fun _ _ _ => by positivity
      _ ≤ ∑ j ∈ range (s+1), ∑ U ∈ lev j, (lists U R : ℝ) := by
          refine le_of_eq (sum_biUnion fun i _ j _ hij => ?_)
          exact disjoint_left.2 fun U h1 h2 => hij ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
      _ ≤ ∑ _j ∈ range (s+1), (2:ℝ)^W := sum_le_sum fun j _ => each j
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have ps : ((family n s hollow true).card : ℝ) ≤ (n.choose s : ℝ) * ∑ U ∈ pivots s, (lists U R : ℝ) := by
    exact_mod_cast pivot_sum n s hollow
  have ch : (n.choose s : ℝ) ≤ (2:ℝ)^(n:ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.choose_le_two_pow n s
  have s2 : (s:ℝ)+1 ≤ (2:ℝ)^(s:ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := s))
  calc _ ≤ (n.choose s : ℝ) * ((s+1) * (2:ℝ)^W) := ps.trans (by gcongr)
    _ ≤ (2:ℝ)^(n:ℝ) * ((2:ℝ)^(s:ℝ) * (2:ℝ)^W) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; rw [hW]; ring

end FiniteMath.SymmCount
