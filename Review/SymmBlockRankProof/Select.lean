module

public import Review.SymmBlockRankProof.Scale

@[expose] public section

/-! # Appendix A.2: a pivot with many completions -/

noncomputable section
namespace FiniteMath.SymmBlockRank
open Finset Module Matrix FiniteMath.SymmCount
open scoped Classical

variable {s : ℕ}

theorem two_min {x a b l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (x0 : 0 ≤ x) (ha : x ≤ (2:ℝ)^a) (hb : x ≤ (2:ℝ)^b) :
    x ≤ (2:ℝ)^(l*a + (1-l)*b) := by
  rcases le_total a b with h | h
  · exact ha.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith))
  · exact hb.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith))

/-- The level sum when no pivot is used more than `2^q` times. -/
theorem level_sum (hs : 1 ≤ s) {β B Q a μ : ℝ} {M e : ℕ} {R : ℕ} (hR0 : 1 ≤ R) (hR4 : (s:ℝ)/4 ≤ R)
    (hR : RectangleAt β 869 B s) (hB : 0 ≤ B) (ha : 0 ≤ a) (L : ℕ) (hL : 1 ≤ L)
    (hη : (s:ℝ)^(-β) ≤ (2:ℝ)⁻¹^L/4) (hQ : NamedAt s Q) (hC : CatalogueAt s M e a)
    (hM : (M:ℝ) ≤ (2:ℝ)^μ) (P : Finset (Board s)) (hP : P ⊆ pivots s) (m : Board s → ℝ) (m0 : ∀ U, 0 ≤ m U)
    (m1 : ∀ U, m U ≤ lists U R) (q : ℝ) (m2 : ∀ U ∈ P, m U ≤ (2:ℝ)^q) :
    ∑ U ∈ P, m U ≤ (2:ℝ)^((s:ℝ)^2/2 + (1 - s/(4*R))*q + (s + 2*(R:ℝ) + s*((s:ℝ)/L+1) + 2*μ +
        (B*(s:ℝ)^(1-β)+a+1)*s/4 + e*s + Q)) := by
  have R0 : (0:ℝ) < R := by exact_mod_cast hR0
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  set t := B*(s:ℝ)^(1-β) with ht
  have t0 : 0 ≤ t := by positivity
  set l := (s:ℝ)/(4*R) with hl
  have l0 : 0 ≤ l := by positivity
  have l1 : l ≤ 1 := by rw [hl, div_le_one (by positivity)]; linarith
  have lR : l*R = s/4 := by rw [hl]; field_simp
  set W := (s:ℝ)^2/2 + (1-l)*q + (2*(R:ℝ) + s*((s:ℝ)/L+1) + 2*μ + (t+a+1)*s/4 + e*s + Q) with hW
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
    have per : ∀ U ∈ lev j, m U ≤ (2:ℝ)^(l*(((R:ℝ) + s*((s:ℝ)/L+1)) + (j+1)*R) + (1-l)*q) := by
      intro U hU
      obtain ⟨hUp, hj'⟩ := mem_filter.1 hU
      refine two_min l0 l1 (m0 U) ((m1 U).trans ((greedy U (hP hUp) L hL R).trans ?_)) (m2 U hUp)
      rw [Real.rpow_add two_pos _ ((j+1)*R)]
      gcongr
      have h1 : heavyMax U L ≤ 2^(j+1) := by
        rw [← hj']; exact (Nat.lt_pow_succ_log_self (by norm_num) _).le
      calc (heavyMax U L : ℝ)^R ≤ ((2:ℝ)^(j+1))^R := by gcongr; exact_mod_cast h1
        _ = (2:ℝ)^(((j:ℝ)+1)*R) := by
          rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]; congr 1; exact_mod_cast (Real.rpow_natCast 2 (j+1)).symm
    calc ∑ U ∈ lev j, m U ≤ (lev j).card * (2:ℝ)^(l*(((R:ℝ) + s*((s:ℝ)/L+1)) + (j+1)*R) + (1-l)*q) := by
          refine (sum_le_sum per).trans ?_
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2:ℝ)^(2*μ + ((s:ℝ)^2/2 - (j - t - a - 1)*s/4 + e*s + Q)) *
          (2:ℝ)^(l*(((R:ℝ) + s*((s:ℝ)/L+1)) + (j+1)*R) + (1-l)*q) := by gcongr
      _ = (2:ℝ)^(2*μ + ((s:ℝ)^2/2 - (j - t - a - 1)*s/4 + e*s + Q) +
          (l*(((R:ℝ) + s*((s:ℝ)/L+1)) + (j+1)*R) + (1-l)*q)) := by
          rw [← Real.rpow_add two_pos]
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have x0 : 0 ≤ 2*(R:ℝ) + s*((s:ℝ)/L+1) := by positivity
          have x1 : l*(2*(R:ℝ) + s*((s:ℝ)/L+1)) ≤ 2*(R:ℝ) + s*((s:ℝ)/L+1) := by nlinarith
          have x2 : l*(((R:ℝ) + s*((s:ℝ)/L+1)) + (j+1)*R) = l*(2*(R:ℝ) + s*((s:ℝ)/L+1)) + j*(s/4) := by
            rw [← lR]; ring
          rw [hW, x2]
          linarith
  have s2 : (s:ℝ)+1 ≤ (2:ℝ)^(s:ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := s))
  calc _ ≤ ∑ U ∈ (range (s+1)).biUnion lev, m U :=
          sum_le_sum_of_subset_of_nonneg cov fun U _ _ => m0 U
      _ ≤ ∑ j ∈ range (s+1), ∑ U ∈ lev j, m U := by
          refine le_of_eq (sum_biUnion fun i _ j _ hij => ?_)
          exact disjoint_left.2 fun U h1 h2 => hij ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
      _ ≤ ∑ _j ∈ range (s+1), (2:ℝ)^W := sum_le_sum fun j _ => each j
      _ = (s+1) * (2:ℝ)^W := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (2:ℝ)^(s:ℝ) * (2:ℝ)^W := by gcongr
      _ = _ := by rw [← Real.rpow_add two_pos]; congr 1; rw [hW]; ring

/-- Every pivot has at most `2^(R s/2 + ...)` lists. -/
theorem lists_le (hs : 1 ≤ s) {β B : ℝ} (R : ℕ) (hR : RectangleAt β 869 B s) (L : ℕ) (hL : 1 ≤ L)
    (hη : (s:ℝ)^(-β) ≤ (2:ℝ)⁻¹^L/4) {U : Board s} (hU : U ∈ pivots s) :
    (lists U R : ℝ) ≤ (2:ℝ)^((R:ℝ)*(s/2) + (R + s*((s:ℝ)/L+1) + R*(B*(s:ℝ)^(1-β)))) := by
  have h1 : (heavyMax U L : ℝ) ≤ (2:ℝ)^((s:ℝ)/2 + B*(s:ℝ)^(1-β)) := by
    obtain ⟨X, -, hX⟩ := exists_mem_eq_sup (univ : Finset (Finset (Cube s))) univ_nonempty
      (fun X => (heavy U L X).card)
    have h2 : heavyMax U L = (heavy U L X).card := hX
    have p : (0:ℝ) < heavyMax U L := by exact_mod_cast one_le_heavyMax U L hL
    have h3 : (2:ℝ)^(Real.logb 2 (heavyMax U L)) = heavyMax U L := Real.rpow_logb two_pos (by norm_num) p
    have := heavy_half hs hR L hη U hU X (Real.logb 2 (heavyMax U L)) (by rw [h3, h2])
    rw [← h3]; exact Real.rpow_le_rpow_of_exponent_le one_le_two this
  refine (greedy U hU L hL R).trans ?_
  calc _ ≤ (2:ℝ)^((R:ℝ) + s*((s:ℝ)/L+1)) * ((2:ℝ)^((s:ℝ)/2 + B*(s:ℝ)^(1-β)))^R := by gcongr
    _ = _ := by
        rw [← Real.rpow_natCast ((2:ℝ)^_) R, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
        congr 1; ring

/-- Two exceptional sets leave a good pivot. -/
theorem good_pivot {P : Finset (Board s)} (m : Board s → ℝ) (p r : Board s → Prop) {N : ℝ}
    (h1 : ∑ U ∈ P.filter p, m U < N/2) (h2 : ∑ U ∈ P.filter r, m U < N/2) (m0 : ∀ U, 0 ≤ m U)
    (h : N ≤ ∑ U ∈ P, m U) : ∃ U ∈ P, ¬ p U ∧ ¬ r U := by
  by_contra hcon
  push Not at hcon
  have cov : P ⊆ P.filter p ∪ P.filter r := by
    intro U hU
    by_cases hp : p U
    · exact mem_union_left _ (mem_filter.2 ⟨hU, hp⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hU, hcon U hU hp⟩)
  have a1 : ∑ U ∈ P, m U ≤ ∑ U ∈ P.filter p ∪ P.filter r, m U :=
    sum_le_sum_of_subset_of_nonneg cov fun U _ _ => m0 U
  have a2 := sum_union_inter (s₁ := P.filter p) (s₂ := P.filter r) (f := m)
  have a3 : 0 ≤ ∑ U ∈ P.filter p ∩ P.filter r, m U := sum_nonneg fun U _ => m0 U
  linarith

/-- The number of pivots that fail a restriction. -/
theorem fails_card (hs : 1 ≤ s) (w : ℝ) : (((pivots s).filter fun U => Fails w U).card : ℝ) ≤
    (2:ℝ)^(3*(s:ℝ)^2/8 + (2*(s*scaleT s) + 11*s) - w/2) := by
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h1 : (((pivots s).filter fun U => Fails w U).card : ℝ) ≤ (((syms s).filter fun U => Fails w U).card : ℝ) :=
    Nat.cast_le.2 (card_le_card fun U hU => by
      obtain ⟨a, b⟩ := mem_filter.1 hU
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (pivot_facts a).1⟩, b⟩)
  refine (h1.trans (few_bad hs w)).trans ?_
  have e1 : ((6*s:ℕ)^s:ℝ) ≤ (2:ℝ)^((3 + scaleT s)*s) := by
    rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]
    gcongr
    rw [Real.rpow_add two_pos, scaleT, Real.rpow_logb two_pos (by norm_num) (by linarith)]
    have : (2:ℝ)^(3:ℝ) = 8 := by rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [this]; push_cast; linarith
  have e2 : (s:ℝ)+1 ≤ (2:ℝ)^(s:ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := s))
  have e3 : (3:ℝ) ≤ (2:ℝ)^(2*(s:ℝ)) := by
    calc (3:ℝ) ≤ (2:ℝ)^(2:ℝ) := by rw [show (2:ℝ)^(2:ℝ) = 4 by rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  calc _ ≤ (2:ℝ)^(2*(s:ℝ)) * (((2:ℝ)^((3 + scaleT s)*s))^2 * ((2:ℝ)^(s:ℝ))^2 * (2:ℝ)^(room s w)) := by gcongr
    _ = _ := by
        rw [← Real.rpow_natCast ((2:ℝ)^((3 + scaleT s)*s)), ← Real.rpow_natCast ((2:ℝ)^(s:ℝ)), ← Real.rpow_mul two_pos.le,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; rw [room]; push_cast; ring

end FiniteMath.SymmBlockRank
