module

public import Review.SymmBlockRankProof.Pivot
public import Review.SymmBiasProof.Schur

@[expose] public section

/-! # A power of the number of lists, summed over pivots -/

noncomputable section
namespace FiniteMath.SymmText
open Finset Matrix FiniteMath.SymmCount FiniteMath.SymmBlockRank
open scoped Classical

variable {s : ℕ}

/-- If `lR ≤ s/4`, the `l`-th powers of the numbers of lists sum to about `2^(s²/2)`. -/
theorem weight_sum {β B K : ℝ} {L R : ℕ} (hp : Params β B K s L) (hB : 0 ≤ B) {l Λ w : ℝ}
    (l0 : 0 ≤ l) (lΛ : l ≤ Λ) (lR : l*R ≤ s/4) (P : Finset (Board s)) (hP : P ⊆ pivots s) (m : Board s → ℝ)
    (hm : ∀ U ∈ P, m U ≤ (lists U R : ℝ)^l * (2:ℝ)^w) :
    ∑ U ∈ P, m U ≤ (2:ℝ)^((s:ℝ)^2/2 + w + (8+2*Λ)*(K*(s*omega s)*s)) := by
  obtain ⟨hs, hR, hL, hη, hseed, hloss, -, hu, M, e, a, Q, μ, hQ, hC, a0, hM, ha, he, hQu, hμ⟩ := hp
  set u := K*(s*omega s) with hudef
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have R0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
  set t := B*(s:ℝ)^(1-β) with ht
  have t0 : 0 ≤ t := by positivity
  set W := (s:ℝ)^2/2 + w + (7+2*Λ)*(u*s) with hW
  let lev : ℕ → Finset (Board s) := fun j => P.filter fun U => Nat.log 2 (heavyMax U L) = j
  have hmaxle : ∀ U, heavyMax U L ≤ 2^s := fun U => Finset.sup_le fun X _ => by
    have := card_le_univ (heavy U L X); simpa using this
  have cov : P ⊆ (range (s+1)).biUnion lev := by
    intro U hU
    refine mem_biUnion.2 ⟨Nat.log 2 (heavyMax U L), mem_range.2 (Nat.lt_succ_of_le ?_),
      mem_filter.2 ⟨hU, rfl⟩⟩
    calc _ ≤ Nat.log 2 (2^s) := Nat.log_mono_right (hmaxle U)
      _ = s := Nat.log_pow (by norm_num) s
  have each : ∀ j, ∑ U ∈ lev j, m U ≤ (2:ℝ)^W := by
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
    have hj := heavy_half hs hR L hη U₀ (hP (mem_filter.1 h0).1) X₀ j hX₀
    have lc := level_card hs hR L hη hQ hC (j:ℝ) (by linarith)
    have cl : ((lev j).card : ℝ) ≤ (2:ℝ)^(2*μ + ((s:ℝ)^2/2 - (j - t - a - 1)*s/4 + e*s + Q)) := by
      have h1 : ((lev j).card : ℝ) ≤
          (((pivots s).filter fun U => ∃ X, (2:ℝ)^(j:ℝ) ≤ (heavy U L X).card).card : ℝ) :=
        Nat.cast_le.2 (card_le_card fun U hU => mem_filter.2 ⟨hP (mem_filter.1 hU).1, attain U hU⟩)
      refine (h1.trans lc).trans ?_
      rw [Real.rpow_add two_pos (2*μ)]
      gcongr
      calc (M:ℝ)^2 ≤ ((2:ℝ)^μ)^2 := by gcongr
        _ = (2:ℝ)^(2*μ) := by rw [mul_comm, Real.rpow_mul two_pos.le]; norm_num
    have per : ∀ U ∈ lev j, m U ≤ (2:ℝ)^((((R:ℝ) + s*((s:ℝ)/L+1)) + (j+1)*R)*l + w) := by
      intro U hU
      obtain ⟨hUp, hj'⟩ := mem_filter.1 hU
      refine (hm U hUp).trans ?_
      rw [Real.rpow_add two_pos _ w]
      gcongr
      rw [Real.rpow_mul two_pos.le]
      gcongr
      refine (greedy U (hP hUp) L hL R).trans ?_
      rw [Real.rpow_add two_pos _ ((j+1)*R)]
      gcongr
      have h1 : heavyMax U L ≤ 2^(j+1) := by
        rw [← hj']; exact (Nat.lt_pow_succ_log_self (by norm_num) _).le
      calc (heavyMax U L : ℝ)^R ≤ ((2:ℝ)^(j+1))^R := by gcongr; exact_mod_cast h1
        _ = (2:ℝ)^(((j:ℝ)+1)*R) := by
          rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]; congr 1; exact_mod_cast (Real.rpow_natCast 2 (j+1)).symm
    calc ∑ U ∈ lev j, m U ≤ (lev j).card * (2:ℝ)^((((R:ℝ) + s*((s:ℝ)/L+1)) + (j+1)*R)*l + w) := by
          refine (sum_le_sum per).trans ?_
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2:ℝ)^(2*μ + ((s:ℝ)^2/2 - (j - t - a - 1)*s/4 + e*s + Q)) *
          (2:ℝ)^((((R:ℝ) + s*((s:ℝ)/L+1)) + (j+1)*R)*l + w) := by gcongr
      _ = (2:ℝ)^(2*μ + ((s:ℝ)^2/2 - (j - t - a - 1)*s/4 + e*s + Q) +
          ((((R:ℝ) + s*((s:ℝ)/L+1)) + (j+1)*R)*l + w)) := by
          rw [← Real.rpow_add two_pos]
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
          have Λ0 : 0 ≤ Λ := l0.trans lΛ
          have h1 : (j:ℝ)*(l*R) ≤ j*(s/4) := by gcongr
          have h2 : l*(s*((s:ℝ)/L+1)) ≤ Λ*(s*(u+u)) := by gcongr
          have h3 : t*s ≤ u*s := by gcongr
          have h4 : a*s ≤ u*s := by gcongr
          have h5 : (e:ℝ)*s ≤ u*s := by gcongr
          have h6 : (s:ℝ) ≤ u*s := by nlinarith
          rw [hW]
          have e1 : (((R:ℝ) + s*((s:ℝ)/L+1)) + (j+1)*R)*l + w = 2*(l*R) + l*(s*((s:ℝ)/L+1)) + j*(l*R) + w := by ring
          have e2 : ((j:ℝ) - t - a - 1)*s/4 = j*(s/4) - t*s/4 - a*s/4 - s/4 := by ring
          rw [e1, e2]
          have e3 : (7+2*Λ)*(u*s) = 7*(u*s) + Λ*(s*(u+u)) := by ring
          rw [e3]
          linarith
  have m1 : ∀ j ∈ range (s+1), ∑ U ∈ lev j, m U ≤ (2:ℝ)^W := fun j _ => each j
  have dis : ∑ U ∈ P, m U = ∑ j ∈ range (s+1), ∑ U ∈ lev j, m U := by
    rw [← sum_biUnion]
    · refine sum_congr (subset_antisymm cov ?_) fun _ _ => rfl
      exact biUnion_subset.2 fun j _ => filter_subset _ _
    · intro i _ j _ hij
      exact disjoint_left.2 fun U h h' => hij ((mem_filter.1 h).2.symm.trans (mem_filter.1 h').2)
  rw [dis]
  refine (sum_le_sum m1).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have h2 : ((s+1 : ℕ):ℝ) ≤ (2:ℝ)^(s:ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := s)))
  calc ((s+1 : ℕ):ℝ) * (2:ℝ)^W ≤ (2:ℝ)^(s:ℝ) * (2:ℝ)^W := by gcongr
    _ = (2:ℝ)^(s + W) := by rw [← Real.rpow_add two_pos]
    _ ≤ _ := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have h6 : (s:ℝ) ≤ u*s := by nlinarith
      rw [hW]; nlinarith

/-- The number of lists never exceeds the half exponent by much. -/
theorem lists_max {β B K : ℝ} {L R : ℕ} (hp : Params β B K s L) (hB : 0 ≤ B) (U : Board s) (hU : U ∈ pivots s) :
    (lists U R : ℝ) ≤ (2:ℝ)^((s:ℝ)*R/2 + 3*(K*(s*omega s)*(s+R))) := by
  obtain ⟨hs, hR, hL, hη, hseed, hloss, -, hu, -⟩ := hp
  set u := K*(s*omega s) with hudef
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have R0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
  obtain ⟨X, -, hX⟩ := exists_mem_eq_sup (univ : Finset (Finset (Cube s))) univ_nonempty
    (fun X => (heavy U L X).card)
  have hX : heavyMax U L = (heavy U L X).card := hX
  have pos : (0:ℝ) < heavyMax U L := by exact_mod_cast one_le_heavyMax U L hL
  have h1 := heavy_half hs hR L hη U hU X (Real.logb 2 (heavyMax U L)) (by
    rw [Real.rpow_logb two_pos (by norm_num) pos, hX])
  have h2 : (heavyMax U L : ℝ) ≤ (2:ℝ)^((s:ℝ)/2 + u) := by
    rw [← Real.logb_le_iff_le_rpow one_lt_two pos]; linarith
  calc (lists U R : ℝ) ≤ (2:ℝ) ^ ((R:ℝ) + s * ((s:ℝ) / L + 1)) * (heavyMax U L : ℝ) ^ R := greedy U hU L hL R
    _ ≤ (2:ℝ) ^ ((R:ℝ) + s * ((s:ℝ) / L + 1)) * ((2:ℝ)^((s:ℝ)/2 + u)) ^ R := by gcongr
    _ = (2:ℝ)^((R:ℝ) + s * ((s:ℝ) / L + 1) + ((s:ℝ)/2+u)*R) := by
      rw [Real.rpow_add two_pos _ (((s:ℝ)/2+u)*R), Real.rpow_mul two_pos.le, Real.rpow_natCast _ R]
    _ ≤ _ := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have a1 : (s:ℝ)*((s:ℝ)/L) ≤ s*u := by gcongr
      have a2 : (s:ℝ)*1 ≤ s*u := by gcongr
      have a3 : (R:ℝ)*1 ≤ R*u := by gcongr
      have a4 : 0 ≤ R*u := by positivity
      have a5 : 0 ≤ s*u := by positivity
      nlinarith

/-- Any invertible principal block of order equal to the rank determines the matrix. -/
theorem at_of_unit {n : ℕ} {X : Board n} (sX : ∀ i j, X i j = X j i) (hr : (rational X).rank = s)
    (f : Fin s → Fin n) (hU : IsUnit ((rational X).submatrix f f)) : At f X := by
  refine ⟨sX, hU, ?_⟩
  set A := rational X with hA
  have e : A.submatrix (Sum.elim f id) (Sum.elim f id) =
      fromBlocks (A.submatrix f f) (A.submatrix f id) (A.submatrix id f) A := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl
  have h1 := SymmBias.rank_schur (A.submatrix f f) (A.submatrix f id) (A.submatrix id f) A hU
  have h2 := rank_submatrix_le A (Sum.elim f id) (Sum.elim f id)
  rw [e, h1, hr, Fintype.card_fin] at h2
  have h3 : (A - A.submatrix id f * (A.submatrix f f)⁻¹ * A.submatrix f id).rank = 0 := by omega
  rw [← Matrix.finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h3
  exact sub_eq_zero.1 (Matrix.toLin'.injective (h3.trans (map_zero _).symm))

end FiniteMath.SymmText
