module

public import Review.SquaresRouteProof.Choose

@[expose] public section

/-! # The third row -/

noncomputable section
namespace SquaresRt
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresCt
open scoped Classical

lemma rich_numbers {n q : ℕ} {L l ε : ℝ} (n0 : 0 < n) (hl : l = Real.log n) (hε : 0 < ε) (l1 : 1 ≤ l) (Ln : L ≤ n) (hL : 3000 / ε * l ^ 6 ≤ L)
    (big : 64 * l ≤ ε * n) (q1 : L / 4 ≤ Real.log q) (q2 : Real.log q ≤ 3 * L / 4) (q0 : 0 < q) (hs : sig q ≤ Real.exp (ε / (32 * l) * Real.log q)) :
    Real.exp (n * l + 2 * n) * (Real.exp L * (2 ^ n * q * sig q ^ n * Real.exp (-(ε * n / (8 * l) / 2 * Real.log q)))) ≤ Real.exp (-(4 / 5 * n)) := by
  have qr : (0 : ℝ) < q := by exact_mod_cast q0
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have l0 : 0 < l := by linarith
  have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  obtain ⟨y, hy⟩ : ∃ y, y = Real.log q := ⟨_, rfl⟩
  rw [← hy] at q1 q2 hs ⊢
  have qe : (q : ℝ) = Real.exp y := by rw [hy, Real.exp_log qr]
  calc _ ≤ Real.exp (n * l + 2 * n) * (Real.exp L * (Real.exp 1 ^ n * Real.exp y * Real.exp (ε / (32 * l) * y) ^ n * Real.exp (-(ε * n / (8 * l) / 2 * y)))) := by
        rw [qe]
        have := sig_nonneg q
        gcongr
    _ = Real.exp (n * l + 2 * n + (L + (n * 1 + y + n * (ε / (32 * l) * y) + -(ε * n / (8 * l) / 2 * y)))) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        obtain ⟨z, hz⟩ : ∃ z, z = ε * n / (32 * l) := ⟨_, rfl⟩
        have e1 : (n : ℝ) * (ε / (32 * l) * y) = z * y := by rw [hz]; ring
        have e2 : ε * n / (8 * l) / 2 * y = 2 * z * y := by rw [hz]; field_simp; ring
        rw [e1, e2]
        have z2 : 2 ≤ z := by rw [hz, le_div_iff₀ (by positivity)]; linarith
        have L0 : 0 ≤ L := le_trans (by positivity) hL
        have y0 : 0 ≤ y := by linarith
        have h1 : z / 2 * (L / 4) ≤ (z - 1) * y := mul_le_mul (by linarith) q1 (by linarith) (by linarith)
        have h2 : (n : ℝ) * (10 * l) ≤ z / 2 * (L / 4) := by
          have l2 : l ^ 2 ≤ l ^ 6 := pow_le_pow_right₀ l1 (by norm_num)
          have : 2560 * l ^ 2 / ε ≤ L := by
            refine le_trans ?_ hL
            rw [div_mul_eq_mul_div]; gcongr; norm_num
          calc (n : ℝ) * (10 * l) = z / 2 * (2560 * l ^ 2 / ε / 4) := by rw [hz]; field_simp; norm_num
            _ ≤ _ := by gcongr
        have h3 : (n : ℝ) ≤ n * l := le_mul_of_one_le_right nr.le l1
        nlinarith

lemma gcd_val {q : ℕ} [NeZero q] (x : ℤ) : Nat.gcd q (x : ZMod q).val = Nat.gcd q x.natAbs := by
  apply Nat.dvd_antisymm
  · have h1 := Nat.gcd_dvd_left q (x : ZMod q).val
    exact Nat.dvd_gcd h1 (Int.natCast_dvd.1 ((dvd_val h1 x).1 (Nat.gcd_dvd_right _ _)))
  · have h1 := Nat.gcd_dvd_left q x.natAbs
    exact Nat.dvd_gcd h1 ((dvd_val h1 x).2 (Int.natCast_dvd.2 (Nat.gcd_dvd_right _ _)))

def rr (ε : ℝ) (n : ℕ) : ℝ := ε * n / (8 * Real.log n)

theorem rich_rare {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) (hε1 : ε ≤ 1) : Negl η fun n _ _ X => ∃ q : ℕ, 0 < q ∧ ell n / 4 ≤ Real.log q ∧
    Real.log q ≤ 3 * ell n / 4 ∧ sig q ≤ Real.exp (ε / (32 * Real.log n) * Real.log q) ∧ Rch (η / 8) (rr ε n) (SquaresLn.tr X) q := by
  obtain ⟨n₁, H1⟩ := ratio hη
  obtain ⟨n₂, H2⟩ := log_scale (3000 / ε)
  refine negl_count _ (max n₁ (max n₂ 1)) fun n hn p p1 p2 a ha => ?_
  obtain ⟨a1, a2⟩ := H2 n (by omega)
  have n0 : 0 < n := by omega
  have k1 : 3000 ≤ 3000 / ε := by rw [le_div_iff₀ hε]; linarith
  have l1 : 1 ≤ Real.log n := by linarith
  have l6 : Real.log n ≤ Real.log n ^ 6 := le_self_pow₀ l1 (by norm_num)
  have L1 : 3000 / ε * Real.log n ≤ ell n := le_trans (by gcongr) a2
  have L0 : 3000 ≤ ell n := by nlinarith
  have PW := ell_pow n
  have Ln : ell n ≤ n := by conv_rhs => rw [← PW]
                            exact le_self_pow₀ (by linarith) (by norm_num)
  have big : 64 * Real.log n ≤ ε * n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at L1
    have : ell n * ε ≤ n * ε := by gcongr
    nlinarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ⌊Real.exp (ell n)⌋₊ := ⟨_, rfl⟩
  have Q1 : (Q : ℝ) ≤ Real.exp (ell n) := hQ ▸ Nat.floor_le (Real.exp_pos _).le
  let good : ℕ → Prop := fun q => 0 < q ∧ ell n / 4 ≤ Real.log q ∧ Real.log q ≤ 3 * ell n / 4 ∧ sig q ≤ Real.exp (ε / (32 * Real.log n) * Real.log q)
  let I : Finset ℕ := (Icc 1 Q).filter good
  have cI : (#I : ℝ) ≤ Real.exp (ell n) := by
    refine le_trans (Nat.cast_le.2 ((card_filter_le _ _).trans (le_of_eq (Nat.card_Icc _ _)))) ?_
    rw [Nat.add_sub_cancel]; exact Q1
  refine (H1 n (by omega) p p1 p2 a ha fun c => ∃ q : ℕ, 0 < q ∧ ell n / 4 ≤ Real.log q ∧ Real.log q ≤ 3 * ell n / 4 ∧ sig q ≤ Real.exp (ε / (32 * Real.log n) * Real.log q) ∧
    Rch (η / 8) (rr ε n) c q).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have pe := pay_exists (n := n) (show 0 ≤ p by linarith) (show p ≤ 1 by linarith) a I (fun c => ∃ q : ℕ, 0 < q ∧ ell n / 4 ≤ Real.log q ∧ Real.log q ≤ 3 * ell n / 4 ∧
    sig q ≤ Real.exp (ε / (32 * Real.log n) * Real.log q) ∧ Rch (η / 8) (rr ε n) c q) (fun q c => Rch (η / 8) (rr ε n) c q) (by
      rintro c ⟨q, g1, g2, g3, g4, g5⟩
      refine ⟨q, mem_filter.2 ⟨mem_Icc.2 ⟨g1, hQ ▸ Nat.le_floor ?_⟩, g1, g2, g3, g4⟩, g5⟩
      rw [← Real.log_le_iff_le_exp (by exact_mod_cast g1)]; linarith)
  rcases I.eq_empty_or_nonempty with e | ne
  · rw [e, sum_empty] at pe
    have h : ∀ x : ℝ, x ≤ 0 → Real.exp (n * Real.log n + 2 * n) * x ≤ Real.exp (-(4 / 5 * n)) := fun x hx =>
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hx).trans (Real.exp_pos _).le
    exact h _ pe
  have J0 : (0 : ℝ) < #I := by exact_mod_cast ne.card_pos
  calc _ ≤ Real.exp (n * Real.log n + 2 * n) * ∑ q ∈ I, pay (n := n) p a (fun c => Rch (η / 8) (rr ε n) c q) := by gcongr
    _ = ∑ q ∈ I, Real.exp (n * Real.log n + 2 * n) * pay (n := n) p a (fun c => Rch (η / 8) (rr ε n) c q) := mul_sum _ _ _
    _ ≤ ∑ _q ∈ I, Real.exp (-(4 / 5 * n)) / #I := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨-, g1, g2, g3, g4⟩ := mem_filter.1 hq
        rw [le_div_iff₀ J0]
        have h := rich_pay (d := a) n0 g1 hη hη1 p1 p2 (ρ := rr ε n)
        have b0 : 0 ≤ (2 : ℝ) ^ n * q * sig q ^ n * Real.exp (-(rr ε n / 2 * Real.log q)) := by
          have := sig_nonneg q; positivity
        calc _ ≤ Real.exp (n * Real.log n + 2 * n) * (2 ^ n * q * sig q ^ n * Real.exp (-(rr ε n / 2 * Real.log q))) * Real.exp (ell n) := by gcongr
          _ = Real.exp (n * Real.log n + 2 * n) * (Real.exp (ell n) * (2 ^ n * q * sig q ^ n * Real.exp (-(rr ε n / 2 * Real.log q)))) := by ring
          _ ≤ _ := rich_numbers n0 rfl hε l1 Ln a2 big g2 g3 g1 g4
    _ = _ := by rw [sum_const, nsmul_eq_mul]; field_simp

/-- Every pair of rows has a third row with a small common divisor. -/
def SelW {n : ℕ} (ε : ℝ) (X : Table n n) : Prop :=
  ∀ u : Fin n → ℤ, SquaresLn.Rel X u → ∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ (Int.gcd (u i - u j) (u i - u k) : ℝ) ≤ Real.exp (ε * n)

theorem sel_rare {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) (hε1 : ε ≤ 1) : Negl η fun _ _ _ X => ¬ SelW ε X := by
  obtain ⟨n₂, H2⟩ := log_scale (3000 / ε ^ 2)
  refine negl_mono (negl_or (rich_rare hη hη1 hε hε1) (negl_or (heavy_rare hη hη1) (class_rare hη hη1))) (max n₂ 8) fun n hn p p1 p2 a ha X reg core hE => ?_
  obtain ⟨a1, a2⟩ := H2 n (by omega)
  have n0 : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have n8 : (8 : ℝ) ≤ n := by exact_mod_cast (by omega : 8 ≤ n)
  have k0 : 3000 / ε ≤ 3000 / ε ^ 2 := by gcongr; nlinarith
  have k1 : 3000 ≤ 3000 / ε := by rw [le_div_iff₀ hε]; linarith
  have l1 : 1 ≤ Real.log n := by linarith
  have l6 : Real.log n ≤ Real.log n ^ 6 := le_self_pow₀ l1 (by norm_num)
  have L1 : 3000 / ε ^ 2 * Real.log n ≤ ell n := le_trans (by gcongr) a2
  have L0 : 3000 / ε ^ 2 ≤ ell n := le_trans (le_mul_of_one_le_right (by positivity) l1) L1
  have PW := ell_pow n
  have SQ := ell_sqrt n
  obtain ⟨L, hL⟩ : ∃ L, L = ell n := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
  have L10 : L ≤ L ^ 10 := le_self_pow₀ (by rw [hL]; linarith) (by norm_num)
  by_contra hc
  push Not at hc
  obtain ⟨c1, c2, c3⟩ := hc
  unfold SelW at hE
  push Not at hE
  obtain ⟨u, hu, i, j, ij, fail⟩ := hE
  obtain ⟨v, hv, -, -, vb, vu⟩ := SquaresLn.vectors (by omega) reg (core_good n0 ha core)
  have inj := SquaresLn.rel_injective (by omega) reg (core_good n0 ha core) hu
  have N0 : (u i - u j).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (sub_ne_zero.2 fun h => ij (inj h))
  have NB : Real.log ((u i - u j).natAbs : ℕ) ≤ 2 * n * l := by
    obtain ⟨e, he, h⟩ := vu u hu
    have h2 := vb i j
    have h3 : (((u i - u j).natAbs : ℕ) : ℝ) = |((v i - v j : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, h i j]
      rcases he with rfl | rfl <;> simp
      exact abs_sub_comm _ _
    rw [hl, Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero N0), h3]
    exact h2
  have θ0 : 0 < ε / (32 * l) := by rw [hl]; positivity
  have ee : 0 < ε ^ 2 := by positivity
  rw [← hL, ← hl] at a2 L1
  rw [← hL] at PW
  rw [← hl] at a1 l1 l6
  rw [← hL] at SQ L0
  have L1' : 3000 * l ≤ L * ε ^ 2 := by rwa [div_mul_eq_mul_div, div_le_iff₀ ee] at L1
  have L1'' : 3000 * l ≤ L * ε := by nlinarith [show 0 < L by linarith]
  have Lp : 0 < L := by linarith
  have thL : 4 ≤ ε / (32 * l) * (L / 4) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have sq1 : 3000 * l ≤ Real.sqrt n * ε ^ 2 := by rw [SQ]; exact L1'.trans (by gcongr)
  have nn : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt nr.le).symm
  have s0 : 0 < Real.sqrt n := Real.sqrt_pos.2 nr
  have ne3000 : 3000 * l ≤ n * ε ^ 2 := by
    refine sq1.trans ?_
    gcongr
    conv_rhs => rw [nn]
    exact le_mul_of_one_le_left s0.le (Real.one_le_sqrt.2 (by linarith))
  obtain ⟨q, q0, q1, q2, q3, q4⟩ := choose_modulus (n := n) (N := (u i - u j).natAbs) n0 N0 (fun k => (u i - u k).natAbs) (L := L) (ρ := ε * n / (8 * l)) (θ := ε / (32 * l))
    (A := (n - 2) * (ε * n)) (B := 2 * n * l) Lp (by positivity) θ0 thL (by
      have each : ∀ k, (if k ≠ i ∧ k ≠ j then ε * n else 0) ≤ Real.log (Nat.gcd (u i - u j).natAbs (u i - u k).natAbs) := by
        intro k
        split_ifs with h
        · have := fail k h.1 h.2
          have h0 : (0 : ℝ) < Nat.gcd (u i - u j).natAbs (u i - u k).natAbs := (Real.exp_pos _).trans this
          exact (Real.le_log_iff_exp_le h0).2 this.le
        · exact Real.log_natCast_nonneg _
      refine le_trans ?_ (sum_le_sum fun k _ => each k)
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have c : n - 2 ≤ #{k : Fin n | k ≠ i ∧ k ≠ j} := by
        have : (univ : Finset (Fin n)) \ {i, j} ⊆ univ.filter fun k => k ≠ i ∧ k ≠ j := by
          intro k hk
          rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hk
          exact mem_filter.2 ⟨mem_univ _, hk.2⟩
        have h2 := card_le_card this
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair ij] at h2
        exact h2
      have c' : (n : ℝ) - 2 ≤ #{k : Fin n | k ≠ i ∧ k ≠ j} := by
        have := (Nat.cast_le (α := ℝ)).2 c
        rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
      gcongr) NB (by
      intro P hP hbig
      by_contra h
      have h := not_lt.1 h
      refine absurd (c3 u hu P hP (by rw [← hL]; exact hbig) (u i)) (not_lt.2 ?_)
      rw [← hl]
      calc (n : ℝ) / l ^ 2 ≤ ε * n / (8 * l) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : 8 ≤ ε * l := by
              have := k0.trans a1
              rw [div_le_iff₀ hε] at this; linarith
            calc (n : ℝ) * (8 * l) ≤ n * (ε * l * l) := by gcongr
              _ = _ := by ring
        _ ≤ _ := h
        _ ≤ _ := by
            refine Nat.cast_le.2 (card_le_card fun k hk => mem_fl.2 ⟨mem_univ _, ?_⟩)
            have := Int.natCast_dvd.2 (mem_fl.1 hk).2
            rwa [← neg_sub, dvd_neg] at this) (by
      intro P hP hs
      have P0 : (0 : ℝ) < P := s0.trans hs
      have h1 : l / 2 ≤ Real.log P := by
        have := Real.log_le_log s0 hs.le
        rwa [Real.log_sqrt nr.le, ← hl] at this
      have h2 : 256 / ε ≤ Real.sqrt P := by
        apply Real.le_sqrt_of_sq_le
        refine le_trans ?_ hs.le
        rw [SQ]
        have e1 : (3000 / ε ^ 2) ^ 2 ≤ L ^ 2 := by gcongr
        have e2 : L ^ 2 ≤ L ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have e3 : (256 / ε) ^ 2 ≤ (3000 / ε ^ 2) ^ 2 := by
          gcongr ?_ ^ 2
          rw [div_le_div_iff₀ hε ee]; nlinarith
        linarith
      calc 4 / Real.sqrt P ≤ 4 / (256 / ε) := by gcongr
        _ = ε / (32 * l) * (l / 2) := by field_simp; norm_num
        _ ≤ _ := by gcongr) (by
      have e1 : ε * n / (8 * l) * (2 * n * l) = ε * n * n / 4 := by field_simp; ring
      have e2 : Real.sqrt n * (4 / (ε / (32 * l))) * n ≤ ε * n * n / 8 := by
        have : Real.sqrt n * (4 / (ε / (32 * l))) ≤ ε * n / 8 := by
          have h : 4 / (ε / (32 * l)) = 128 * l / ε := by field_simp; norm_num
          rw [h]
          have : 128 * l / ε ≤ ε * Real.sqrt n / 8 := by
            rw [div_le_iff₀ hε]; linarith
          calc _ ≤ Real.sqrt n * (ε * Real.sqrt n / 8) := by gcongr
            _ = ε * (Real.sqrt n * Real.sqrt n) / 8 := by ring
            _ = _ := by rw [← nn]
        calc _ ≤ ε * n / 8 * n := by gcongr
          _ = _ := by ring
      have e3 : L / 4 * n ≤ ε * n * n / 8 := by
        have : L * 2 ≤ ε * n := by
          have h1 : 1 * L ≤ (L * ε) * L := by gcongr; linarith
          have h2 : L ^ 3 ≤ n := by rw [← PW]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
          have h3 : ε * L ^ 3 ≤ ε * n := by gcongr
          have h4 : L * 2 ≤ ε * L ^ 3 := by
            have : 2 ≤ (L * ε) * L := by nlinarith
            calc L * 2 ≤ L * ((L * ε) * L) := by gcongr
              _ = _ := by ring
          linarith
        nlinarith
      have e4 : ε * n * n / 2 ≤ (n - 2) * (ε * n) := by
        have : 0 ≤ ε * n := by positivity
        nlinarith
      rw [e1, add_mul]; linarith)
  haveI : NeZero q := ⟨q0.ne'⟩
  have q2' : 2 ≤ q := by
    by_contra h
    have : q = 1 := by omega
    rw [this] at q1; simp at q1; linarith
  have qexp : (q : ℝ) ≤ Real.exp (3 * L / 4) := (Real.log_le_iff_le_exp (by exact_mod_cast q0)).1 q2
  have hT : T (η / 8) (fun k => (u k : ZMod q)) ≤ 2 / q := by
    by_contra h
    have h := not_le.1 h
    refine c2 u hu q q2' (Or.inl ?_) ⟨inferInstance, h, lt_of_le_of_lt ?_ h⟩
    · rw [SQ]; exact qexp.trans (Real.exp_le_exp.2 (by linarith))
    · rw [← hL, Real.exp_neg, ← one_div]
      calc 1 / Real.exp L ≤ 1 / Real.exp (3 * L / 4) := by gcongr; linarith
        _ ≤ 1 / q := one_div_le_one_div_of_le (by exact_mod_cast q0) qexp
        _ ≤ _ := by gcongr; norm_num
  refine c1 q q0 (by rw [← hL]; exact q1) (by rw [← hL]; exact q2) (by rw [← hl]; exact q4) ⟨inferInstance, fun k => ((u k - u i : ℤ) : ZMod q), ?_, ?_, ?_⟩
  · unfold Rich rr
    rw [← hl]; simp only [gcd_val]
    refine q3.trans (le_of_eq (sum_congr rfl fun k _ => ?_))
    rw [← Int.natAbs_neg, neg_sub]
  · obtain ⟨⟨c₀, h⟩, -⟩ := hu
    refine ⟨((c₀ - u i * a : ℤ) : ZMod q), fun k => ?_⟩
    have e : ∑ m, (u m - u i) * SquaresLn.bi (X m k) = c₀ - u i * a := by
      simp only [sub_mul, sum_sub_distrib, h k, ← mul_sum]
      rw [SquaresLn.col_int (d := a) reg k]
    rw [← e]; push_cast
    refine sum_congr rfl fun m _ => ?_
    show (if X m k then _ else _) = _
    unfold SquaresLn.bi; split_ifs <;> simp
  · have : (fun k => ((u k - u i : ℤ) : ZMod q)) = fun k => (u k : ZMod q) + (-(u i : ZMod q)) := by funext k; push_cast; ring
    rw [this, T_translate]; exact hT

end SquaresRt
