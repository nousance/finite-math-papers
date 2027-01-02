module

public import Review.SquaresFarProof.Pairs
public import Review.SquaresFarProof.Lines

@[expose] public section

/-! # The core at the endpoints -/

noncomputable section
namespace SquaresFar
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresRt SquaresCt MarginMatch
open SquaresSh (hh sizes Narrow Few)
open scoped Classical Real

/-- Each mixed column gives two disagreements. -/
lemma mixed_ham {n : ℕ} (X : Table n n) (ρ : Fin 3 ↪ Fin n) : 2 * #{k | weight3 ρ X k = 1 ∨ weight3 ρ X k = 2} = ham (X (ρ 1)) (X (ρ 0)) + ham (X (ρ 2)) (X (ρ 0)) + ham (X (ρ 2)) (X (ρ 1)) := by
  unfold ham
  simp only [card_filter]
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [weight3, Fin.sum_univ_three]
  rcases X (ρ 0) k <;> rcases X (ρ 1) k <;> rcases X (ρ 2) k <;> simp

/-- The scale of the error. -/
def RR (n : ℕ) : ℝ := Real.sqrt (n * Real.log n)

/-- The exceptional events. -/
def Exc (z v q q' : ℝ) : Ev := fun n p a X => Crowded p X ∨ (¬ Crowded p X ∧ Missing 1 p z q X) ∨ (¬ Crowded p X ∧ Missing 2 p v q' X) ∨
  (∃ u, SquaresLn.Rel X u ∧ Narrow u) ∨ (∃ u, SquaresLn.Rel X u ∧ ¬ Few u) ∨ Other a X

lemma exc_rare {η z v q q' : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (z0 : 0 < z) (v0 : 0 < v) (hq : z ^ 2 / 2 < q) (q1 : q < 1) (hq' : v ^ 2 < q') (q1' : q' < 1) : Negl η (Exc z v q q') :=
  negl_or (crowd_rare hη hη1) (negl_or (missing_rare hη hη1 z0 one_pos (by push_cast; linarith) q1) (negl_or (missing_rare hη hη1 v0 two_pos (by push_cast; linarith) q1')
    (negl_or (SquaresSh.gap_rare hη hη1) (negl_or (SquaresSh.few_rare hη hη1) (others_rare hη hη1)))))

/-- The marked triples. -/
def Trip {n : ℕ} (G W : ℕ) (ρ : Fin 3 ↪ Fin n) (X : Table n n) : Prop :=
  MarkedW (2 * n ^ 5) G ρ X ∧ W ≤ #{k | weight3 ρ X k = 1 ∨ weight3 ρ X k = 2}

lemma find_triple {n a : ℕ} {p z v q q' : ℝ} {X : Table n n} (reg : Reg a a X) (ha : (a : ℝ) = p * n) (h0 : 0 < hh n) (h8 : 16 * hh n ≤ n) (z0 : 0 ≤ z) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (nE : ¬ Exc z v q q' n p a X) (o : Ori X)
    (cr : (z + 2) * (p * (1 - p)) * Real.sqrt (n * Real.log n) ≤ rho n p) (big : 10 * (Real.sqrt n * Real.log n ^ 21) * (2 * Real.exp (q' * Real.log n)) < n) :
    ∃ ρ : Fin 3 ↪ Fin n, Trip ⌈Real.exp (Real.sqrt n)⌉₊ ⌈3 * (p * (1 - p)) * n + (z + 2 * v) * (p * (1 - p)) * RR n⌉₊ ρ X := by
  unfold Exc at nE
  push Not at nE
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := nE
  obtain ⟨u, w, hu, hw, i₀, j₀, -, d1, d2⟩ := o
  have dia : ∃ l m, u l ≠ u m := by
    by_contra hc
    push Not at hc
    have := hu.2 0 (fun l l' => by rw [hc l l', sub_self])
    simp at this
  obtain ⟨i, j, k, ij, ki, kj, wd, g, f1, f2, f3⟩ := triple reg ha h0 h8 z0 p0 p1 dia (e4 u hu) (e5 u hu) (e2 e1) (e3 e1) cr big
  have inj : Function.Injective ![i, j, k] := by
    intro x y e
    fin_cases x <;> fin_cases y <;> simp at e ⊢ <;> first | exact ij e | exact ij e.symm | exact ki e | exact ki e.symm | exact kj e | exact kj e.symm
  refine ⟨⟨![i, j, k], inj⟩, ⟨u, w, hu, hw, wd, fun l m => (d2 l m).trans (wd i₀ j₀), ?_⟩, ?_⟩
  · have g0 : 0 < Int.gcd (u i - u j) (u i - u k) := by
      refine Nat.pos_of_ne_zero fun h => ?_
      have := (Int.gcd_eq_zero_iff.1 h).1
      obtain ⟨l, m, hlm⟩ := dia
      have w := wd l m
      rw [this, abs_zero, mul_zero] at w
      exact hlm (sub_eq_zero.1 (abs_nonpos_iff.1 w))
    have : (Int.gcd (u i - u j) (u i - u k) : ℝ) ≤ Real.exp (Real.sqrt n) := by
      rw [← Real.log_le_iff_le_exp (by exact_mod_cast g0)]; exact g
    exact_mod_cast this.trans (Nat.le_ceil _)
  · refine Nat.ceil_le.2 ?_
    have m := (Nat.cast_inj (R := ℝ)).2 (mixed_ham X ⟨![i, j, k], inj⟩)
    push_cast at m
    have f1 : farLo n p z ≤ ham (X j) (X i) := f1.1
    have f2 : farLo n p v ≤ ham (X k) (X i) := f2.1
    have f3 : farLo n p v ≤ ham (X k) (X j) := f3.1
    have m : 2 * (#{l | weight3 ⟨![i, j, k], inj⟩ X l = 1 ∨ weight3 ⟨![i, j, k], inj⟩ X l = 2} : ℝ) = ham (X j) (X i) + ham (X k) (X i) + ham (X k) (X j) := m
    unfold farLo at f1 f2 f3
    unfold RR
    linarith

lemma end_numbers {ε₀ : ℝ} (e0 : 0 < ε₀) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (n : ℝ) ^ 3 * (6 * (4 * ((⌈Real.exp (Real.sqrt n)⌉₊ : ℝ) * (n * (n * (2 * n ^ 5)))) + 2) * (n + 1) ^ 2) ≤ Real.exp (ε₀ * RR n) := by
  obtain ⟨n₂, H2⟩ := sizes (max 1000 (max (40 / ε₀) ((2 / ε₀) ^ 2))) (le_trans (by norm_num) (le_max_left _ _))
  refine ⟨max n₂ 1, fun n hn => ?_⟩
  obtain ⟨s1, -, -, s4⟩ := H2 n (by omega)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
  have R : RR n = Real.sqrt n * Real.sqrt l := by unfold RR; rw [Real.sqrt_mul n0.le, hl]
  rw [← hl] at s1 s4
  have nl : (n : ℝ) = Real.exp l := by rw [hl, Real.exp_log n0]
  have l1 : 1000 ≤ l := (le_max_left _ _).trans s1
  have l2 : 40 / ε₀ ≤ max 1000 (max (40 / ε₀) ((2 / ε₀) ^ 2)) := (le_max_left _ _).trans (le_max_right _ _)
  have l3 : (2 / ε₀) ^ 2 ≤ l := ((le_max_right _ _).trans (le_max_right _ _)).trans s1
  have l0 : 0 < l := by linarith
  have sn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have b1 : 2 / ε₀ ≤ Real.sqrt l := Real.le_sqrt_of_sq_le l3
  have b2 : 1 ≤ Real.sqrt l := Real.one_le_sqrt.2 (by linarith)
  have c1 : Real.sqrt n ≤ ε₀ / 2 * RR n := by
    rw [div_le_iff₀ e0] at b1
    rw [R]
    calc _ = Real.sqrt n * 1 := (mul_one _).symm
      _ ≤ Real.sqrt n * (Real.sqrt l * ε₀ / 2) := by gcongr; linarith
      _ = _ := by ring
  have c2 : 20 * l ≤ ε₀ / 2 * RR n := by
    have : 40 / ε₀ * l ≤ Real.sqrt n := by
      refine le_trans ?_ s4
      gcongr
      exact le_self_pow₀ (by linarith) (by norm_num)
    rw [div_mul_eq_mul_div, div_le_iff₀ e0] at this
    rw [R]
    calc 20 * l ≤ Real.sqrt n * 1 * ε₀ / 2 := by linarith
      _ ≤ Real.sqrt n * Real.sqrt l * ε₀ / 2 := by gcongr
      _ = _ := by ring
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (Real.sqrt n) := ⟨_, rfl⟩
  have e1 : 1 ≤ e := he ▸ Real.one_le_exp sn
  rw [← he]
  have g : (⌈e⌉₊ : ℝ) ≤ 2 * e := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have en : 1 ≤ e * n ^ 7 := one_le_mul_of_one_le_of_one_le e1 (one_le_pow₀ n1)
  have big : (432 : ℝ) ≤ Real.exp l := by linarith [Real.add_one_le_exp l]
  calc _ ≤ (n : ℝ) ^ 3 * (6 * (4 * ((2 * e) * (n * (n * (2 * n ^ 5)))) + 2 * (e * n ^ 7)) * (n + n) ^ 2) := by gcongr; linarith
    _ = 432 * (n : ℝ) ^ 12 * e := by ring
    _ ≤ Real.exp l * Real.exp l ^ 12 * Real.exp (Real.sqrt n) := by rw [he, ← nl]; gcongr; linarith
    _ = Real.exp (l + (12 : ℕ) * l + Real.sqrt n) := by rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := by apply Real.exp_le_exp.2; push_cast; linarith

/-- The deviations at the endpoints. -/
lemma choose_uv {t : ℝ} (t0 : 0 < t) (t1 : t < 2 * Real.sqrt 2) : ∃ z v q q' : ℝ, 0 < z ∧ z ≤ 2 ∧ 0 < v ∧ t < z + 2 * v ∧ z ^ 2 / 2 < q ∧ q < 1 ∧ v ^ 2 < q' ∧ q' < 1 / 2 := by
  have s2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have sq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s22 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (1 + t / (2 * Real.sqrt 2)) / 2 := ⟨_, rfl⟩
  have r1 : t / (2 * Real.sqrt 2) < 1 := by rw [div_lt_one (by positivity)]; exact t1
  have r0 : 0 < t / (2 * Real.sqrt 2) := by positivity
  have θ0 : 0 < θ := by linarith
  have θ1 : θ < 1 := by linarith
  have θ2 : θ ^ 2 < 1 := by nlinarith
  refine ⟨Real.sqrt 2 * θ, Real.sqrt 2 * θ / 2, (θ ^ 2 + 1) / 2, (θ ^ 2 / 2 + 1 / 2) / 2, by positivity, by nlinarith, by positivity, ?_, ?_, by linarith, ?_, by linarith⟩
  · have : t / (2 * Real.sqrt 2) < θ := by linarith
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  · rw [mul_pow, sq2]; linarith
  · rw [div_pow, mul_pow, sq2]; linarith

theorem end_core {η t : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (t0 : 0 < t) (t1 : t < 2 * Real.sqrt 2) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → Real.binEntropy p - mu p ≤ t * (p * (1 - p)) * Real.log 3 * RR n / n → ∀ a : ℕ, (a : ℝ) = p * n →
      prob n a (Core p) ≤ Real.exp (-(n * Real.binEntropy p) - c * RR n) := by
  obtain ⟨z, v, q, q', z0, z2, v0, zt, hq, q1, hq', q1'⟩ := choose_uv t0 t1
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (z + 2 * v - t) * (η / 2) * Real.log 3 := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; have : 0 < z + 2 * v - t := by linarith
                        positivity
  obtain ⟨c₁, c1, n₁, H1⟩ := exc_rare hη hη1 z0 v0 hq q1 hq' (by linarith)
  obtain ⟨n₂, H2⟩ := sizes 1000 (by norm_num)
  obtain ⟨n₃, H3⟩ := log_power (show 0 < 1 / 2 - q' by linarith) 21
  obtain ⟨n₄, H4⟩ := end_numbers (show 0 < κ / 2 by positivity)
  obtain ⟨c, hc⟩ : ∃ c, c = min c₁ (κ / 2) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  refine ⟨c / 2, by positivity, max n₁ (max n₂ (max n₃ (max n₄ (max ⌈(8 / c) ^ 2⌉₊ 2)))), fun n hn p p1 p2 hH a ha => ?_⟩
  have H1 := H1 n (by omega) p p1 p2 a ha
  obtain ⟨s1, -, s3, s4⟩ := H2 n (by omega)
  have H3 := H3 n (by omega)
  have H4 := H4 n (by omega)
  have hc8 : (⌈(8 / c) ^ 2⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈(8 / c) ^ 2⌉₊ ≤ n)
  have n2 : 2 ≤ n := by omega
  clear H2 hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have p0 : 0 < p := by linarith
  have p3 : p < 1 := by linarith
  have s0 : 0 < p * (1 - p) := mul_pos p0 (by linarith)
  have sη : η / 2 ≤ p * (1 - p) := by nlinarith
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
  have R : RR n = Real.sqrt n * Real.sqrt l := by unfold RR; rw [Real.sqrt_mul n0.le, hl]
  have l0 : 0 < l := by rw [hl]; linarith
  have ln : l ≤ n := by rw [hl]; linarith [Real.log_le_sub_one_of_pos n0]
  have sn0 : 0 < Real.sqrt n := Real.sqrt_pos.2 n0
  have snn := Real.mul_self_sqrt n0.le
  have sl1 : 1 ≤ Real.sqrt l := Real.one_le_sqrt.2 (by rw [hl]; linarith)
  have sll : Real.sqrt l ≤ l := by
    have := Real.mul_self_sqrt l0.le
    nlinarith
  have R0 : 0 < RR n := by rw [R]; positivity
  have Rn : RR n ≤ n := by
    rw [R]
    calc _ ≤ Real.sqrt n * Real.sqrt n := by gcongr
      _ = n := snn
  -- the numbers of h
  have hf : (hh n : ℝ) ≤ n / l ^ 2 := by rw [hl]; exact Nat.floor_le (by positivity)
  have l1000 : 1000 ≤ l := by rw [hl]; exact s1
  have l100 : 1000 * l ^ 100 ≤ n := by rw [hl]; exact s3
  have l50 : 1000 * l ^ 50 ≤ Real.sqrt n := by rw [hl]; exact s4
  have h16 : 16 * hh n ≤ n := by
    have : (n : ℝ) / l ^ 2 ≤ n / 16 := by gcongr; nlinarith
    have : (16 * hh n : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have h0 : 0 < hh n := by
    refine Nat.floor_pos.2 ?_
    rw [← hl, one_le_div (by positivity)]
    have : l ^ 2 ≤ l ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [pow_pos l0 100]
  have cr : (z + 2) * (p * (1 - p)) * Real.sqrt (n * Real.log n) ≤ rho n p := by
    unfold rho
    rw [← hl, le_div_iff₀ (by positivity), Real.sqrt_mul n0.le]
    have a3 : l ^ 3 ≤ l ^ 50 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : (z + 2) * (Real.sqrt l * l ^ 2) ≤ Real.sqrt n := by
      calc _ ≤ 4 * (l * l ^ 2) := by gcongr; linarith
        _ = 4 * l ^ 3 := by ring
        _ ≤ 1000 * l ^ 50 := by have := pow_pos l0 50
                                linarith
        _ ≤ _ := l50
    calc _ = p * (1 - p) * Real.sqrt n * ((z + 2) * (Real.sqrt l * l ^ 2)) := by ring
      _ ≤ p * (1 - p) * Real.sqrt n * Real.sqrt n := by gcongr
      _ = _ := by rw [mul_assoc, snn]
  have big : 10 * (Real.sqrt n * Real.log n ^ 21) * (2 * Real.exp (q' * Real.log n)) < n := by
    rw [← hl] at H3 ⊢
    have es : Real.sqrt n = Real.exp (l / 2) := by rw [Real.exp_half, hl, Real.exp_log n0]
    have a1 : 20 * l ^ 21 < 21 * l ^ 30 := by
      have := pow_le_pow_right₀ (show 1 ≤ l by linarith) (show 21 ≤ 30 by norm_num)
      have := pow_pos l0 30
      linarith
    have a2 : 20 * l ^ 21 * Real.exp (q' * l) < Real.sqrt n := by
      calc _ < Real.exp ((1 / 2 - q') * l) * Real.exp (q' * l) := by gcongr; exact a1.trans_le H3
        _ = _ := by rw [← Real.exp_add, es]; congr 1; ring
    calc _ = Real.sqrt n * (20 * l ^ 21 * Real.exp (q' * l)) := by ring
      _ < Real.sqrt n * Real.sqrt n := by gcongr
      _ = n := snn
  -- the main count
  let S : Table n n → Prop := fun X => Core p X ∧ ¬ Exc z v q q' n p a X ∧ Ori X
  let T : Table n n → Prop := fun X => (Core p X ∧ Exc z v q q' n p a X) ∨ S X
  have cT : ∀ X, Core p X → Ori X → T X := by
    intro X hX o
    by_cases b1 : Exc z v q q' n p a X
    · exact Or.inl ⟨hX, b1⟩
    · exact Or.inr ⟨hX, b1, o⟩
  have t0 : prob n a (Core p) ≤ prob n a T + prob n a (fun X => T (tr X)) :=
    pr_or fun X reg hX => (ori_or n2 reg (core_good (by omega) ha hX)).imp (cT X hX) (cT _ (core_tr hX))
  have t1' : prob n a (fun X => T (tr X)) = prob n a T := pr_tr T
  have t2 : prob n a T ≤ prob n a (fun X => Core p X ∧ Exc z v q q' n p a X) + prob n a S := pr_or fun X _ h => h
  have b4 : prob n a S ≤ Real.exp (-(n * Real.binEntropy p) - κ / 2 * RR n) := by
    apply MarginGain.Answer.pr_bound (Real.exp_pos _).le
    obtain ⟨Rg, hR⟩ : ∃ R, R = #{Y : Table n n | MarginLowRank.Answer.Regular a a Y} := ⟨_, rfl⟩
    have RR' : #{X : Table n n | Reg a a X} = Rg := by
      rw [hR]; congr 1; ext X; simp only [mem_filter, mem_univ, true_and]; exact (MarginLowRank.Answer.reg_same a a X).symm
    rw [RR']
    obtain ⟨G, hG⟩ : ∃ G, G = ⌈Real.exp (Real.sqrt n)⌉₊ := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W, W = ⌈3 * (p * (1 - p)) * n + (z + 2 * v) * (p * (1 - p)) * RR n⌉₊ := ⟨_, rfl⟩
    let Sρ : (Fin 3 ↪ Fin n) → Finset (Table n n) := fun ρ => univ.filter fun X => MarginLowRank.Answer.Regular a a X ∧ S X ∧ Trip G W ρ X
    have each : ∀ ρ, #(Sρ ρ) * 3 ^ W ≤ 6 * (4 * (G * (n * (n * (2 * n ^ 5)))) + 2) * (n + 1) ^ 2 * Rg := by
      intro ρ
      rw [hR]
      exact survivors_wide ρ (Sρ ρ) (fun X hX => (mem_filter.1 hX).2.1) (fun X hX => core_good (by omega) ha (mem_filter.1 hX).2.2.1.1)
        (fun X hX => (mem_filter.1 hX).2.2.2.1) (fun X hX h => (mem_filter.1 hX).2.2.1.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        fun X hX => (mem_filter.1 hX).2.2.2.2
    have sub : ({X : Table n n | Reg a a X ∧ S X} : Finset _) ⊆ univ.biUnion Sρ := by
      intro X hX
      obtain ⟨-, reg, hS⟩ := mem_filter.1 hX
      obtain ⟨ρ, h⟩ := find_triple reg ha h0 h16 z0.le p0.le p3.le hS.2.1 hS.2.2 cr big
      rw [← hG, ← hW] at h
      exact mem_biUnion.2 ⟨ρ, mem_univ _, mem_filter.2 ⟨mem_univ _, (MarginLowRank.Answer.reg_same a a X).2 reg, hS, h⟩⟩
    have cρ : (Fintype.card (Fin 3 ↪ Fin n) : ℝ) ≤ (n : ℝ) ^ 3 := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      exact_mod_cast Nat.descFactorial_le_pow n 3
    have pw : Real.exp (n * Real.binEntropy p + κ * RR n) ≤ (3 : ℝ) ^ W := by
      have w1 : 3 * (p * (1 - p)) * n + (z + 2 * v) * (p * (1 - p)) * RR n ≤ W := by rw [hW]; exact Nat.le_ceil _
      calc _ ≤ Real.exp (W * Real.log 3) := by
            apply Real.exp_le_exp.2
            refine le_trans ?_ (mul_le_mul_of_nonneg_right w1 l3.le)
            rw [le_div_iff₀ n0] at hH
            have k1 : κ * RR n ≤ (z + 2 * v - t) * (p * (1 - p)) * Real.log 3 * RR n := by
              rw [hκ]
              have : 0 ≤ z + 2 * v - t := by linarith
              gcongr
            have : (3 * (p * (1 - p)) * n + (z + 2 * v) * (p * (1 - p)) * RR n) * Real.log 3 = mu p * n + (z + 2 * v - t) * (p * (1 - p)) * Real.log 3 * RR n + t * (p * (1 - p)) * Real.log 3 * RR n := by unfold mu; ring
            rw [this]
            linarith
        _ = _ := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    rw [← hG] at H4
    have tot : (#{X : Table n n | Reg a a X ∧ S X} : ℝ) * (3 : ℝ) ^ W ≤ Real.exp (κ / 2 * RR n) * Rg := by
      calc _ ≤ (∑ ρ, (#(Sρ ρ) : ℝ)) * (3 : ℝ) ^ W := by
            gcongr; exact_mod_cast (card_le_card sub).trans card_biUnion_le
        _ = ∑ ρ, (#(Sρ ρ) : ℝ) * (3 : ℝ) ^ W := by rw [sum_mul]
        _ ≤ ∑ _ρ : Fin 3 ↪ Fin n, (6 * (4 * ((G : ℝ) * (n * (n * (2 * n ^ 5)))) + 2) * (n + 1) ^ 2 * Rg) := sum_le_sum fun ρ _ => by exact_mod_cast each ρ
        _ = (Fintype.card (Fin 3 ↪ Fin n) : ℝ) * (6 * (4 * ((G : ℝ) * (n * (n * (2 * n ^ 5)))) + 2) * (n + 1) ^ 2 * Rg) := by rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ 3 * (6 * (4 * ((G : ℝ) * (n * (n * (2 * n ^ 5)))) + 2) * (n + 1) ^ 2 * Rg) := by gcongr
        _ = (n : ℝ) ^ 3 * (6 * (4 * ((G : ℝ) * (n * (n * (2 * n ^ 5)))) + 2) * (n + 1) ^ 2) * Rg := by ring
        _ ≤ _ := by gcongr
    have tot2 := (mul_le_mul_of_nonneg_left pw (Nat.cast_nonneg #{X : Table n n | Reg a a X ∧ S X})).trans tot
    have e : Real.exp (-(n * Real.binEntropy p) - κ / 2 * RR n) * Real.exp (n * Real.binEntropy p + κ * RR n) = Real.exp (κ / 2 * RR n) := by
      rw [← Real.exp_add]; congr 1; ring
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos (n * Real.binEntropy p + κ * RR n))
    calc _ ≤ Real.exp (κ / 2 * RR n) * Rg := by refine le_trans (le_of_eq ?_) tot2; congr!
      _ = _ := by rw [← e]; ring
  obtain ⟨K, hK⟩ : ∃ x, x = -(n * Real.binEntropy p) := ⟨_, rfl⟩
  rw [← hK] at H1 b4 ⊢
  have cc1 : c ≤ c₁ := hc ▸ min_le_left _ _
  have cc2 : c ≤ κ / 2 := hc ▸ min_le_right _ _
  have w1 : Real.exp (K - c₁ * n) ≤ Real.exp (K - c * RR n) := by gcongr
  have w2 : Real.exp (K - κ / 2 * RR n) ≤ Real.exp (K - c * RR n) := by gcongr
  have four : (4 : ℝ) ≤ Real.exp (c / 2 * RR n) := by
    have a1 : 8 / c ≤ Real.sqrt n := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans hc8)
    have a2 : 8 / c ≤ RR n := a1.trans (by rw [R]; exact le_mul_of_one_le_right sn0.le sl1)
    rw [div_le_iff₀ c0] at a2
    linarith [Real.add_one_le_exp (c / 2 * RR n)]
  calc _ ≤ 4 * Real.exp (K - c * RR n) := by linarith
    _ ≤ Real.exp (c / 2 * RR n) * Real.exp (K - c * RR n) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end SquaresFar
