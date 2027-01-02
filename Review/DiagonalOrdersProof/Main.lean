module

public import Review.DiagonalOrdersProof.Bound
public import Review.DiagonalOrdersProof.Sum
public import Review.DiagonalOrdersProof.Values

@[expose] public section

/-! # Display (all-orders) -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalOrders
open Finset DiagonalExpansion DiagonalFormal
open scoped Nat Classical

variable {n : ℕ}

/-- The value of G. -/
theorem evz_G {T : Matrix (Fin n) (Fin n) ℝ} {m : ℕ} {A r l : ℝ} (H : Good T m A r) (l1 : 1 < l) (lr : l * r < 1) {G : PowerSeries ℝ}
    (G0 : PowerSeries.coeff 0 G = 1) (hG : D G = tg (blk T) * G) (hB : ∃ c, Bd l G c) {z : ℝ} (hz : z ∈ Set.Ioo 0 l) : Gf T z = evz z G := by
  have r0 := H.r0
  have l0 : 0 ≤ l := by linarith
  obtain ⟨v, μ, μ0, v1, v2, tv⟩ := svd T
  have tge := tg_eq v2 v1 tv
  have μr : ∀ l, μ l ≤ r ^ 2 := by
    intro t
    have h := H.op (v t)
    have a2 : ∑ j, v t j ^ 2 = 1 := by
      have := v1 t t; rw [if_pos rfl] at this; rw [← this]; exact sum_congr rfl fun i _ => pow_two _
    have a1 : ∑ i, (∑ j, T i j * v t j) ^ 2 = μ t := by
      calc _ = ∑ j, v t j * ∑ i, T i j * ∑ k, T i k * v t k := by
            simp only [mul_sum]; rw [sum_comm]
            refine sum_congr rfl fun i _ => ?_
            rw [pow_two, sum_mul_sum]
            exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
        _ = μ t * ∑ j, v t j ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [tv]; ring
        _ = _ := by rw [a2, mul_one]
    rwa [a1, a2, mul_one] at h
  have z0 := hz.1
  have pos : ∀ t, 0 < 1 - z ^ 2 * μ t := by
    intro t
    have h1 : z ^ 2 * μ t ≤ z ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left (μr t) (by positivity)
    have h2 : z * r ≤ l * r := mul_le_mul_of_nonneg_right hz.2.le r0.le
    have h3 : 0 ≤ z * r := mul_nonneg hz.1.le r0.le
    have h4 : (z * r) ^ 2 < 1 := by nlinarith
    nlinarith
  have pp : 0 < ∏ t, (1 - z ^ 2 * μ t) := prod_pos fun t _ => pos t
  have hG' : D G = (∑ t, tl (μ t)) * G := by rw [← tge]; exact hG
  set ψ := phi l0 z0.le hz.2.le with hψ
  have key : evz z G * evz z G * ∏ t, (1 - z ^ 2 * μ t) = 1 := by
    have h : (⟨G, hB⟩ : Sl l l0) * ⟨G, hB⟩ * ∏ t, (1 - μ t • (⟨PowerSeries.X, X_mem l0⟩ : Sl l l0) ^ 2) = 1 := by
      apply Subtype.ext
      have := G_sq G0 hG'
      simpa [fl] using this
    have h' := congrArg ψ h
    rw [map_mul, map_mul, map_prod, map_one] at h'
    simp only [map_sub, map_one, hψ, phi_smul, map_pow, phi_X, smul_eq_mul] at h'
    refine Eq.trans ?_ h'
    change evz z G * evz z G * _ = evz z G * evz z G * _
    congr 1
    exact prod_congr rfl fun t _ => by ring
  have ge1 : 1 ≤ evz z G := by
    have nn := G_nonneg G0 hG' (fun k => by
      rw [map_sum]; refine sum_nonneg fun t _ => ?_
      rw [tl, PowerSeries.coeff_mk]; split_ifs
      · exact le_rfl
      · exact pow_nonneg (μ0 t) _) (by rw [map_sum]; exact sum_eq_zero fun l _ => by simp [tl])
    obtain ⟨c, hc⟩ := hB
    have S : Summable fun k => PowerSeries.coeff k G * z ^ k := by
      refine Summable.of_norm_bounded (hc.summable' l0) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg z0.le k)]
      have := pow_le_pow_left₀ z0.le hz.2.le k
      gcongr
    have := S.sum_le_tsum {0} (fun k _ => mul_nonneg (nn k) (pow_nonneg z0.le k))
    rw [sum_singleton, G0, pow_zero, mul_one] at this; exact this
  rw [Gf, det_eq v1 tv]
  have e : (∏ t, (1 - z ^ 2 * μ t)) ^ (-(1 / 2) : ℝ) * (∏ t, (1 - z ^ 2 * μ t)) ^ (-(1 / 2) : ℝ) * ∏ t, (1 - z ^ 2 * μ t) = 1 := by
    nth_rw 3 [← Real.rpow_one (∏ t, (1 - z ^ 2 * μ t))]
    rw [← Real.rpow_add pp, ← Real.rpow_add pp]; norm_num
  have e1 := mul_right_cancel₀ pp.ne' (e.trans key.symm)
  exact (mul_self_inj (Real.rpow_nonneg pp.le _) (by linarith)).mp e1

theorem Rj_order {V : Type*} [Fintype V] {b : V → V → PowerSeries ℝ} (hb : ∀ u v, PowerSeries.coeff 0 (b u v) = 0) (j i : ℕ) (hi : i < j) :
    PowerSeries.coeff i (Rj b j) = 0 := by
  rw [Rj, if_neg (by omega), map_sum]
  exact sum_eq_zero fun h _ => part_order hb _ _ _ (by omega)

/-- The theorem for m ≥ 1, with elementary hypotheses. -/
theorem main_pos {A r : ℝ} (A0 : 0 < A) (r0 : 0 < r) (r1 : r < 1) (Hp : ℕ → Polynomial ℝ) (hH : ∀ i k : ℕ, (Hp i).eval (k : ℝ) = hs i k) (l : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ) (T : Matrix (Fin n) (Fin n) ℝ), 1 ≤ m → Good T m A r →
    |pf T - ∑ j ∈ range (l + 1), ∑ i ∈ range (l + 1 - j), 1 / (n : ℝ) ^ i * opv (Hp i) (fun z => Gf T z * Rj (Bz T z) j)| ≤ c * m / (n : ℝ) ^ (l + 2) := by
  set q := 1 + (1 - r) / 4 with hq
  have q1 : 1 < q := by linarith
  have q0 : 0 < q := by linarith
  set L := q * q with hL
  have L1 : 1 < L := by nlinarith
  have Lr : L * r < 1 := by
    have h1 : L ≤ 1 + 3 / 4 * (1 - r) := by rw [hL, hq]; nlinarith
    have h2 : L * r ≤ (1 + 3 / 4 * (1 - r)) * r := mul_le_mul_of_nonneg_right h1 r0.le
    nlinarith
  set C := cst A r L with hC
  have C1 : 1 ≤ C := by
    rw [hC, cst]; have : 0 < 1 - L * r := by linarith
    have : 0 < A * L + 2 * A ^ 2 * L ^ 2 / (1 - L * r) := by positivity
    linarith
  have C0 : 0 < C := by linarith
  have cg0 : 0 < grow C := by have := grow_ge C0.le; linarith
  set Cj := 82944 * C ^ 3 with hCj
  have Cj0 : 0 < Cj := by positivity
  set δ := min (1 - 1 / q) (1 / (2 * Cj)) with hδ
  have δ0 : 0 < δ := by
    refine lt_min ?_ (by positivity)
    rw [sub_pos, div_lt_one (by linarith)]; exact q1
  have δ2 : δ * Cj ≤ 1 / 2 := by
    calc _ ≤ 1 / (2 * Cj) * Cj := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  set a := L * A / (1 - L * r) with ha
  have a0 : 0 ≤ a := by have : 0 < 1 - L * r := by linarith
                        positivity
  set b := 2 * C * grow C + grow C with hb
  obtain ⟨c, c0, hc⟩ := sum_all q1 δ0 (min_le_left _ _) a0 Cj0.le δ2 (b := b) (by positivity) l
  refine ⟨c, c0, fun n m T hm H => ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast H.mn
  have Zn : ∑ i, wt T m i ≤ 2 * n := (wt_sum H).trans (by linarith)
  have PR := fun K => pre H L1.le Lr K
  have tg0 : PowerSeries.coeff 0 (tg (blk T)) = 0 := by
    rw [tg, map_smul, map_sum, sum_eq_zero (fun i _ => by simp [B]), smul_zero]
  obtain ⟨G, G0, hG⟩ := exists_solution (tg (blk T)) tg0
  have GB := fun K => G_bounds (PR K) Zn G0 hG
  have bG : Bd L G (grow C) := fun K => (GB K).2.1
  have bG1 : Bd L (G - 1) (C * grow C * (∑ i, wt T m i) / n) := fun K => (GB K).2.2.2.1
  have bB : ∀ a b, Bd L (B (blk T) a b) (C / n) := fun a b K => (PR K).ent a b
  have hB0 : ∀ u v, PowerSeries.coeff 0 (B (blk T) u v) = 0 := fun u v => by simp [B]
  have h0 : ∀ i, ∑ j, blk T i j = 0 := blk_row H
  set F : ℕ → PowerSeries ℝ := fun j => G * Rj (B (blk T)) j with hF
  have F0 : F 0 = G := by simp [hF, Rj]
  have bF : ∀ j, 1 ≤ j → Bd L (F j) (b * (m / n * (Cj * j / n) ^ j)) := by
    intro j hj K
    refine (bG.mul (by positivity) (excess H L1.le Lr j hj) K).trans ?_
    have : grow C ≤ b := by rw [hb]; have : 0 < 2 * C * grow C := by positivity
                            linarith
    gcongr
  have bF' : ∀ j, ∃ c, Bd L (F j) c := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [F0]; exact ⟨_, bG⟩
    · exact ⟨_, bF j hj⟩
  have main := hc n m (pk T) F H.n1 hm ?_ ?_ ?_ bF ?_
  · -- the values
    have e1 : ∑ k ∈ range (n + 1), om n k * pk T k = pf T := by
      have := permanent (RingHom.id ℝ) H.n1 T 1
      simp only [RingHom.id_apply, one_mul, one_pow, mul_one] at this
      rw [pf, this]
    rw [e1] at main
    have e2 : ∀ j, ∑' k, Ws (l + 1 - j) n k * PowerSeries.coeff k (F j) =
        ∑ i ∈ range (l + 1 - j), 1 / (n : ℝ) ^ i * opv (Hp i) (fun z => Gf T z * Rj (Bz T z) j) := by
      intro j
      have hg : ∀ z ∈ Set.Ioo 0 L, Gf T z * Rj (Bz T z) j = evz z (F j) := by
        intro z hz
        have L0 : 0 ≤ L := by linarith
        rw [evz_G H L1 Lr G0 hG ⟨_, bG⟩ hz, ← evz_Rj L0 hz.1.le hz.2.le (fun a b => ⟨_, bB a b⟩) j]
        have hR : ∃ c, Bd L (Rj (B (blk T)) j) c := by
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · exact ⟨1, by simpa [Rj] using Bd.one⟩
          · exact ⟨_, excess H L1.le Lr j hj⟩
        exact (map_mul (phi L0 hz.1.le hz.2.le) ⟨G, _, bG⟩ ⟨_, hR⟩).symm
      have ho := fun i => opv_eq L1 (bF' j) hg (Hp i)
      simp only [(ho _).2]
      simp only [hH]
      have e3 : ∀ k, Ws (l + 1 - j) n k * PowerSeries.coeff k (F j) = ∑ i ∈ range (l + 1 - j), 1 / (n : ℝ) ^ i * (hs i k * PowerSeries.coeff k (F j)) := by
        intro k; rw [Ws, sum_mul]; exact sum_congr rfl fun i _ => by ring
      simp only [e3]
      have S : ∀ i, Summable fun k => 1 / (n : ℝ) ^ i * (hs i k * PowerSeries.coeff k (F j)) := by
        intro i
        have := (ho i).1
        simp only [hH] at this
        exact this.mul_left _
      rw [Summable.tsum_finsetSum fun i _ => S i]
      exact sum_congr rfl fun i _ => tsum_mul_left
    rw [sum_congr rfl fun j _ => e2 j] at main
    exact main
  · intro k _
    have h1 := formal (blk T) (blk_symm T) h0 G0 hG k
    rw [pk, M, show mon 0 * P1 = P1 by simp [mon], h1, mul_sum]
  · intro j k hk
    rw [hF]
    simp only []
    rw [PowerSeries.coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    rw [Rj_order hB0 j x.2 (by have := mem_antidiagonal.mp hx; omega), mul_zero]
  · rw [F0]
    intro K
    refine (bG1 K).trans ?_
    have hZ := wt_sum H
    calc _ ≤ C * grow C * (2 * m) / n := by gcongr
      _ = 2 * C * grow C * (m / n) := by ring
      _ ≤ _ := by rw [hb]; gcongr; linarith
  · intro k hk
    refine (tail H L1.le Lr hk).trans ?_
    have : L * (A * √m) / (1 - L * r) ≤ a * √n := by
      have : 0 < 1 - L * r := by linarith
      calc _ = a * √m := by rw [ha]; ring
        _ ≤ _ := by gcongr
    gcongr

/-- The rule for B = 0. -/
theorem Rj_zero {V : Type*} [Fintype V] (j : ℕ) (hj : 1 ≤ j) : Rj (fun _ _ : V => (0 : ℝ)) j = 0 := by
  rw [Rj, if_neg (by omega)]
  refine sum_eq_zero fun h _ => ?_
  rw [part]
  rw [sum_eq_zero, smul_zero]
  intro π _
  refine sum_eq_zero fun μ hμ => sum_eq_zero fun i _ => ?_
  obtain ⟨u0, hu0⟩ : (univ.filter fun u => u < μ u).Nonempty := card_pos.mp (by rw [pairs_card (mem_filter.mp hμ).2]; omega)
  exact prod_eq_zero hu0 rfl

/-- The sum of the orders for T = 0. -/
theorem zero_case (Hp : ℕ → Polynomial ℝ) (hH : ∀ i k : ℕ, (Hp i).eval (k : ℝ) = hs i k) (l : ℕ) :
    ∑ j ∈ range (l + 1), ∑ i ∈ range (l + 1 - j), 1 / (n : ℝ) ^ i * opv (Hp i) (fun z => Gf (0 : Matrix (Fin n) (Fin n) ℝ) z * Rj (Bz (0 : Matrix (Fin n) (Fin n) ℝ) z) j) = 1 := by
  have g1 : ∀ z, Gf (0 : Matrix (Fin n) (Fin n) ℝ) z = 1 := fun z => by simp [Gf]
  have b0 : ∀ z, Bz (0 : Matrix (Fin n) (Fin n) ℝ) z = fun _ _ => 0 := by
    intro z
    have : blk (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by simp [blk]
    rw [Bz, this]; simp; rfl
  have o1 : ∀ i, opv (Hp i) (fun _ => 1) = hs i 0 := by
    intro i
    rw [(opv_eq (s := 2) (by norm_num) ⟨1, Bd.one⟩ (fun z _ => (evz_one z).symm) (Hp i)).2, tsum_eq_single 0 (fun k hk => by
      rw [PowerSeries.coeff_one, if_neg hk, mul_zero]), hH]; simp
  have o0 : ∀ i, opv (Hp i) (fun _ => 0) = 0 := by
    intro i
    have : ∀ z : ℝ, (0 : ℝ) = evz z 0 := fun z => by simp [evz]
    rw [(opv_eq (s := 2) (f := 0) (by norm_num) ⟨0, fun K => by simp⟩ (fun z _ => this z) (Hp i)).2]; simp
  rw [sum_range_succ']
  have h1 : ∀ j ∈ range l, ∑ i ∈ range (l + 1 - (j + 1)), 1 / (n : ℝ) ^ i * opv (Hp i) (fun z => Gf (0 : Matrix (Fin n) (Fin n) ℝ) z * Rj (Bz (0 : Matrix (Fin n) (Fin n) ℝ) z) (j + 1)) = 0 := by
    intro j _
    refine sum_eq_zero fun i _ => ?_
    simp only [b0, Rj_zero (j + 1) (by omega), mul_zero, o0]
  rw [sum_eq_zero h1, zero_add, Nat.sub_zero, sum_range_succ']
  have h2 : ∀ z, Rj (Bz (0 : Matrix (Fin n) (Fin n) ℝ) z) 0 = 1 := fun z => by simp [Rj]
  simp only [g1, h2, mul_one, o1, hs_none, mul_zero, sum_const_zero, zero_add, hs_zero]; simp

end DiagonalOrders
