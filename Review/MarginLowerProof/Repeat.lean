module

public import Review.MarginCostProof.Answer
public import Review.MarginLowRankProof.Answer

@[expose] public section

/-! # Repeating one row

Tables whose first k + 1 rows agree. Their number is compared with the number
of all regular tables by the probabilities of the line sums. -/

noncomputable section
namespace MarginLower
open Finset Filter MarginLowRank MarginLowRank.Answer
open scoped Real Topology Classical

/-- The probability of a row with a ones under independent entries. -/
def rowWeight (p : ℝ) (n a : ℕ) : ℝ := p ^ a * (1 - p) ^ (n - a)

lemma weight_collapse {M n a : ℕ} (p : ℝ) (t : Fin n → ℕ) (ht : ∀ j, t j ≤ M)
    (hs : ∑ j, t j = a * M) : ∏ j, (p ^ t j * (1 - p) ^ (M - t j)) = rowWeight p n a ^ M := by
  have e : ∑ j, (M - t j) = (n - a) * M := by
    have : ∑ j, (M - t j) + ∑ j, t j = n * M := by
      rw [← sum_add_distrib, sum_congr rfl fun j _ => Nat.sub_add_cancel (ht j)]; simp
    rw [Nat.sub_mul]; omega
  unfold rowWeight
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, hs, e, mul_pow, pow_mul, pow_mul]

lemma count_card {M n a : ℕ} (t : Fin n → ℕ) :
    MarginCost.count M a t = (#{Y : Table M n | (∀ i, ∑ j, (Y i j).toNat = a) ∧
      ∀ j, ∑ i, (Y i j).toNat = t j} : ℝ) := by
  unfold MarginCost.count
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  exact filter_congr fun _ _ => Iff.rfl

lemma count_reg {M n a : ℕ} (c : ℕ) :
    MarginCost.count M a (fun _ : Fin n => c) = (#{Y : Table M n | Reg a c Y} : ℝ) := by
  rw [count_card]
  congr 2
  exact filter_congr fun _ _ => Iff.rfl

/-- Extending every row of weight a by all completions. -/
lemma repeat_count {k M n a c : ℕ} {N : ℝ}
    (h : ∀ x : Fin n → Bool, ∑ j, (x j).toNat = a →
      (∀ j, (k + 1) * (x j).toNat ≤ c) ∧
      N ≤ MarginCost.count M a (fun j => c - (k + 1) * (x j).toNat)) :
    (n.choose a : ℝ) * N ≤ #{Y : Table (k + 1 + M) n | Reg a c Y ∧
      k ≤ k + 1 + M - (real Y).rank} := by
  rw [← card_rows, ← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ (fun x => MarginCost.count M a (fun j => c - (k + 1) * (x j).toNat)) N
    fun x hx => (h x (by simpa using hx)).2).trans ?_
  simp only [count_card]
  rw [← Nat.cast_sum, ← card_sigma]
  norm_cast
  apply card_le_card_of_injOn (fun q => Fin.append (fun _ : Fin (k + 1) => q.1) q.2)
  · rintro ⟨x, P⟩ hP
    simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hP ⊢
    obtain ⟨hx, hP1, hP2⟩ := hP
    refine ⟨⟨fun i => ?_, fun j => ?_⟩, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using hx
      · simpa using hP1 i
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hP2 j, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul]
      have := (h x hx).1 j
      omega
    · have h1 := rank_le_rows (Fin.append (fun _ : Fin (k + 1) => x) P : Table (k + 1 + M) n)
      have h2 : univ.image (Fin.append (fun _ : Fin (k + 1) => x) P) ⊆ insert x (univ.image P) := by
        intro y hy
        obtain ⟨i, -, rfl⟩ := mem_image.1 hy
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [Fin.append_left]; exact mem_insert_self _ _
        · rw [Fin.append_right]; exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
      have h3 := (card_le_card h2).trans (card_insert_le _ _)
      have h4 : #(univ.image P) ≤ M := card_image_le.trans (by simp)
      omega
  · rintro ⟨x, P⟩ _ ⟨x', P'⟩ _ h
    have e1 : x = x' := by
      have := congrFun h (Fin.castAdd M 0); simpa using this
    subst e1
    have e2 : P = P' := by
      funext i; have := congrFun h (Fin.natAdd (k + 1) i); simpa using this
    subst e2; rfl

/-- A binomial coefficient in the dense range is exponentially large. -/
theorem choose_growth {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ κ > 0, ∃ n₀ : ℕ, ∀ n a : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → (a : ℝ) = p * n →
      Real.exp (κ * n) ≤ n.choose a := by
  have l0 : 0 < -Real.log (1 - η) := neg_pos.2 (Real.log_neg (by linarith) (by linarith))
  set κ := -Real.log (1 - η) / 2 with hκ
  have κ0 : 0 < κ := by positivity
  obtain ⟨N₀, h0⟩ := MarginCost.central_rate hη one_pos
  obtain ⟨N₁, h1⟩ := eventually_atTop.1 (MarginCost.eventually_sqrt_le_exp κ0 (Real.exp_pos (-1)))
  refine ⟨κ, κ0, max (max N₀ N₁) 1, ?_⟩
  intro n a hn p p1 p2 ha
  have hn0 : 0 < n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn0
  have pe : p = a / n := by rw [ha]; field_simp
  have C := h0 n a (by omega) (by rw [ha]; gcongr) (by rw [ha]; gcongr)
  rw [← pe] at C
  have R := h1 n (by omega)
  have W := MarginCost.width_pos hη p1 p2 hn0
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith
    exact_mod_cast this
  have q : 1 - p = (n - a : ℕ) / n := by rw [pe, Nat.cast_sub an]; field_simp
  have cen : MarginCost.central n a = n.choose a * rowWeight p n a := by
    unfold MarginCost.central rowWeight; rw [q, pe]; ring
  have rw1 : rowWeight p n a ≤ Real.exp (-(2 * κ * n)) := by
    have e : Real.exp (-(2 * κ * n)) = (1 - η) ^ n := by
      rw [hκ, show -(2 * (-Real.log (1 - η) / 2) * (n : ℝ)) = n * Real.log (1 - η) by ring,
        Real.exp_natCast_mul, Real.exp_log (by linarith)]
    rw [e]
    calc rowWeight p n a ≤ (1 - η) ^ a * (1 - η) ^ (n - a) := by
          unfold rowWeight
          apply mul_le_mul (pow_le_pow_left₀ (by linarith) p2 _)
            (pow_le_pow_left₀ (by linarith) (by linarith) _) (pow_nonneg (by linarith) _)
            (pow_nonneg (by linarith) _)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have lowc : Real.exp (-(κ * n)) ≤ MarginCost.central n a := by
    refine le_trans ?_ C
    rw [← div_eq_mul_inv, le_div_iff₀ W, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
    exact (MarginCost.width_le p n).trans R
  rw [cen] at lowc
  have ch : (0 : ℝ) ≤ n.choose a := Nat.cast_nonneg _
  have : Real.exp (-(κ * n)) ≤ n.choose a * Real.exp (-(2 * κ * n)) :=
    lowc.trans (by gcongr)
  calc Real.exp (κ * n) = Real.exp (-(κ * n)) * Real.exp (2 * κ * n) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ n.choose a * Real.exp (-(2 * κ * n)) * Real.exp (2 * κ * n) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; simp

lemma log_sq_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, 4 * (Real.log m ^ 2 + 1) ≤ δ * Real.sqrt m := by
  have h : Tendsto (fun x : ℝ => (x ^ 4) * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
  have lg : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h3 := (h.comp lg).eventually (gt_mem_nhds (show 0 < (δ / 8) ^ 2 by positivity))
  filter_upwards [h3, lg.eventually_ge_atTop 1, eventually_ge_atTop 1] with m a b m1
  have m0 : (0 : ℝ) < m := by exact_mod_cast m1
  simp only [Function.comp, Real.exp_neg, Real.exp_log m0] at a
  rw [← div_eq_mul_inv, div_lt_iff₀ m0] at a
  have : Real.log m ^ 2 ≤ δ / 8 * Real.sqrt m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt m0.le]
    calc (Real.log m ^ 2) ^ 2 = Real.log m ^ 4 := by ring
      _ ≤ _ := a.le
  nlinarith

/-- The demands left by k + 1 copies of one row. -/
lemma repeat_sums {k M n a c : ℕ} {η p : ℝ} (p1 : η ≤ p) (p2 : p ≤ 1 - η) (pp : 0 < p)
    (ha : (a : ℝ) = p * n) (hc : (c : ℝ) = p * (k + 1 + M : ℕ))
    (room1 : (k : ℝ) + 1 ≤ η * (k + 1 + M : ℕ)) (room2 : (k : ℝ) + 1 ≤ η * M)
    (x : Fin n → Bool) (hx : ∑ j, (x j).toNat = a) :
    (∀ j, (k + 1) * (x j).toNat ≤ c) ∧
    (∀ j, |((c - (k + 1) * (x j).toNat : ℕ) : ℝ) - p * M| ≤ k + 1) ∧
    (∀ j, c - (k + 1) * (x j).toNat ≤ M) ∧ ∑ j, (c - (k + 1) * (x j).toNat) = a * M := by
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have big : ((k + 1 : ℕ) : ℝ) ≤ c := by
    rw [hc]; push_cast at room1 ⊢
    have : η * ((k : ℝ) + 1 + M) ≤ p * (k + 1 + M) := by gcongr
    linarith
  have big' : k + 1 ≤ c := by exact_mod_cast big
  have le1 : ∀ j, (k + 1) * (x j).toNat ≤ c := by
    intro j; cases x j
    · simp
    · simp; omega
  have dev : ∀ j, |((c - (k + 1) * (x j).toNat : ℕ) : ℝ) - p * M| ≤ k + 1 := by
    intro j
    rw [Nat.cast_sub (le1 j), hc]
    have q0 : 0 ≤ 1 - p := by nlinarith
    cases x j
    · simp only [Bool.toNat_false, mul_zero, Nat.cast_zero, sub_zero]
      push_cast
      rw [show p * ((k : ℝ) + 1 + M) - p * M = p * (k + 1) by ring, abs_of_nonneg (by positivity)]
      nlinarith
    · simp only [Bool.toNat_true, mul_one]
      push_cast
      rw [show p * ((k : ℝ) + 1 + M) - (k + 1) - p * M = -((1 - p) * (k + 1)) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
      nlinarith
  refine ⟨le1, dev, ?_, ?_⟩
  · intro j
    have h := (abs_le.1 (dev j)).2
    have : ((c - (k + 1) * (x j).toNat : ℕ) : ℝ) ≤ M := by
      have : p * M ≤ (1 - η) * M := by gcongr
      linarith
    exact_mod_cast this
  · have h1 : ∑ j, (c - (k + 1) * (x j).toNat) + (k + 1) * a = n * c := by
      rw [← hx, mul_sum, ← sum_add_distrib, sum_congr rfl fun j _ => Nat.sub_add_cancel (le1 j)]
      simp
    have h2 : n * c = a * (k + 1 + M) := by
      have : ((n * c : ℕ) : ℝ) = (a * (k + 1 + M) : ℕ) := by
        rw [Nat.cast_mul, Nat.cast_mul, ha, hc]; ring
      exact_mod_cast this
    have h3 : a * (k + 1 + M) = a * M + (k + 1) * a := by ring
    omega

lemma exponent_cost {C w ε κ r : ℝ} {n k : ℕ} (hε : 0 < ε) (κ0 : 0 < κ) (C0 : 0 < C)
    (n0 : (0 : ℝ) < n) (hr : r = ε * κ / 6) (G : Real.exp (κ * n) ≤ C)
    (cenlow : Real.exp (-(r * n)) ≤ C * w) (kr : (1 : ℝ) ≤ k) :
    C ^ (-((1 + ε) * k)) ≤ C * w ^ (k + 1) * (Real.exp (-(r * n)) * Real.exp (-(r * n))) := by
  have r0 : 0 < r := by rw [hr]; positivity
  have b1 : (C * w) ^ (k + 1) * (C ^ k)⁻¹ = C * w ^ (k + 1) := by
    rw [mul_pow, pow_succ C k]; field_simp
  have b2 : Real.exp (-(r * n)) ^ (k + 1) ≤ (C * w) ^ (k + 1) :=
    pow_le_pow_left₀ (Real.exp_pos _).le cenlow _
  have b3 : C ^ (-(ε * k)) ≤ Real.exp (-(κ * n)) ^ (ε * k) := by
    rw [Real.rpow_neg C0.le, ← Real.inv_rpow C0.le]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) G
  have b4 : Real.exp (-(κ * n)) ^ (ε * k) ≤
      Real.exp (-(r * n)) ^ (k + 1) * (Real.exp (-(r * n)) * Real.exp (-(r * n))) := by
    rw [← Real.exp_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    push_cast
    have e : κ * n * (ε * k) = 6 * (r * n) * k := by rw [hr]; ring
    have rn : 0 < r * n := by positivity
    nlinarith
  calc C ^ (-((1 + ε) * k)) = (C ^ k)⁻¹ * C ^ (-(ε * k)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg C0.le, ← Real.rpow_add C0]; congr 1; ring
    _ ≤ (C ^ k)⁻¹ * (Real.exp (-(r * n)) ^ (k + 1) * (Real.exp (-(r * n)) * Real.exp (-(r * n)))) := by
        gcongr; exact b3.trans b4
    _ ≤ (C ^ k)⁻¹ * ((C * w) ^ (k + 1) * (Real.exp (-(r * n)) * Real.exp (-(r * n)))) := by gcongr
    _ = _ := by rw [← b1]; ring

lemma one_le_width {η p : ℝ} {n : ℕ} (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (h : 1 ≤ η * n) : 1 ≤ MarginCost.width p n := by
  unfold MarginCost.width
  rw [Real.one_le_sqrt]
  have v := MarginCost.variance_lower hη p1 p2
  have p3 := Real.two_le_pi
  calc (1 : ℝ) ≤ 2 * 2 * (1 / 2) * (η * n) := by linarith
    _ ≤ 2 * π * (1 / 2) * (η * n) := by gcongr
    _ = 2 * π * (η * (1 / 2)) * n := by ring
    _ ≤ _ := by gcongr

lemma norma_mono {p : ℝ} {M m n : ℕ} (W : 0 < MarginCost.width p M) (h : M ≤ m)
    (wn : 1 ≤ MarginCost.width p n) (p0 : 0 ≤ p) (q0 : 0 ≤ 1 - p) :
    MarginCost.norma p m n ≤ MarginCost.norma p M n := by
  unfold MarginCost.norma
  have a1 : (MarginCost.width p m)⁻¹ ≤ (MarginCost.width p M)⁻¹ := by
    apply inv_anti₀ W
    unfold MarginCost.width
    apply Real.sqrt_le_sqrt
    have : (M : ℝ) ≤ m := by exact_mod_cast h
    have := Real.pi_pos
    gcongr
  have a2 : (MarginCost.width p n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ wn
  have a3 : 0 ≤ (MarginCost.width p n)⁻¹ := by unfold MarginCost.width; positivity
  have a4 : 0 ≤ (MarginCost.width p m)⁻¹ := by unfold MarginCost.width; positivity
  have a5 : 0 ≤ (MarginCost.width p M)⁻¹ := a4.trans a1
  exact mul_le_mul (pow_le_pow_left₀ a4 a1 n) (pow_le_pow_of_le_one a3 a2 h)
    (pow_nonneg a3 _) (pow_nonneg a5 _)

set_option maxHeartbeats 1000000 in
/-- Lower bound for the tail at small deficiency. -/
theorem tail_small {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ Real.log m ^ 2 →
        (n.choose a : ℝ) ^ (-((1 + ε) * k)) ≤ pr m n a c (fun Y => k ≤ deficiency Y) := by
  obtain ⟨κ, κ0, n₀, hκ⟩ := choose_growth hη hη1
  set r := ε * κ / 6 with hr
  have r0 : 0 < r := by positivity
  obtain ⟨M₀, hu⟩ := MarginCost.Answer.cost_upper hη r0
  obtain ⟨δ, d0, M₁, hl⟩ := MarginCost.Answer.cost_lower hη r0
  obtain ⟨N₀, hc0⟩ := MarginCost.central_rate hη one_pos
  obtain ⟨N₁, hs1⟩ := eventually_atTop.1 (MarginCost.eventually_sqrt_le_exp r0 (Real.exp_pos (-1)))
  obtain ⟨N₂, hs2⟩ := eventually_atTop.1 (log_sq_small (show 0 < min δ (min 1 η) by positivity))
  obtain ⟨N₃, hs3⟩ := exists_nat_ge (1 / η)
  refine ⟨max (max (max (2 * M₀) (2 * M₁)) (max N₀ N₁)) (max (max N₂ N₃) (max n₀ 4)), ?_⟩
  intro m n hm hmn p p1 p2 a c ha hc k k1 kl
  have m4 : 4 ≤ m := by omega
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn0 : 0 < n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn0
  have mn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have pp : 0 < p := by linarith
  have qq : 0 < 1 - p := by linarith
  have L := hs2 m (by omega)
  have dm1 : min δ (min 1 η) ≤ δ := min_le_left _ _
  have dm2 : min δ (min 1 η) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have dm3 : min δ (min 1 η) ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  have s0 : 0 < Real.sqrt m := Real.sqrt_pos.2 m0
  have ss : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt m0.le
  have sm : 2 * Real.sqrt m ≤ m := by
    have : 2 ≤ Real.sqrt m := by
      apply Real.le_sqrt_of_sq_le
      have : (4 : ℝ) ≤ m := by exact_mod_cast m4
      linarith
    nlinarith
  have k1' : (k : ℝ) + 1 ≤ Real.log m ^ 2 + 1 := by linarith
  have kd : 4 * ((k : ℝ) + 1) ≤ δ * Real.sqrt m := by
    have : min δ (min 1 η) * Real.sqrt m ≤ δ * Real.sqrt m := by gcongr
    linarith
  have ke : 4 * ((k : ℝ) + 1) ≤ η * Real.sqrt m := by
    have : min δ (min 1 η) * Real.sqrt m ≤ η * Real.sqrt m := by gcongr
    linarith
  have k2 : 4 * ((k : ℝ) + 1) ≤ Real.sqrt m := by nlinarith
  have km : 4 * (k + 1) ≤ m := by
    have : ((4 * (k + 1) : ℕ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ m by omega)
  have M2 : k + 1 + M ≤ 2 * M := by omega
  have Mr : ((k + 1 + M : ℕ) : ℝ) ≤ 2 * M := by exact_mod_cast M2
  have M0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have sM : Real.sqrt (k + 1 + M : ℕ) ≤ 2 * Real.sqrt M := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt M0.le]; linarith
  have room1 : (k : ℝ) + 1 ≤ η * (k + 1 + M : ℕ) := by nlinarith
  have room2 : (k : ℝ) + 1 ≤ η * M := by nlinarith
  have near : (k : ℝ) + 1 ≤ δ * Real.sqrt M := by
    have : δ * Real.sqrt (k + 1 + M : ℕ) ≤ δ * (2 * Real.sqrt M) := by gcongr
    have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have pe : p = a / n := by rw [ha]; field_simp
  have an := weight_pos hη p1 p2 hn0 ha
  set C : ℝ := (n.choose a : ℝ) with hC
  have C0 : 0 < C := by rw [hC]; exact_mod_cast Nat.choose_pos an.2.le
  have G := hκ n a (by omega) p p1 p2 ha
  set w := rowWeight p n a with hw
  have w0 : 0 < w := by rw [hw]; unfold rowWeight; positivity
  have q : 1 - p = (n - a : ℕ) / n := by rw [pe, Nat.cast_sub an.2.le]; field_simp
  have cen : MarginCost.central n a = C * w := by
    rw [hw]; unfold MarginCost.central rowWeight; rw [q, pe]; ring
  have ccm : c ≤ k + 1 + M := by
    have : (c : ℝ) ≤ (k + 1 + M : ℕ) := by rw [hc]; nlinarith
    exact_mod_cast this
  -- all regular tables
  have all : MarginCost.count (k + 1 + M) a (fun _ : Fin n => c) * w ^ (k + 1 + M) ≤
      MarginCost.norma p (k + 1 + M) n * Real.exp (r * n) := by
    have h := hu (k + 1 + M) n (by omega) hmn p p1 p2 (fun _ => a) (fun _ => c)
    rw [MarginCost.Answer.prob_count, weight_collapse p _ (fun _ => ccm) (by
      have : ((n * c : ℕ) : ℝ) = (a * (k + 1 + M) : ℕ) := by
        rw [Nat.cast_mul, Nat.cast_mul, ha, hc]; ring
      simpa using (by exact_mod_cast this : n * c = a * (k + 1 + M))),
      MarginCost.Answer.B_eq p _ _ pp.le (by linarith)] at h
    exact h
  -- the normalizers
  have W1 := MarginCost.width_pos hη p1 p2 (show 0 < M by omega)
  have wn1 : 1 ≤ MarginCost.width p n := by
    apply one_le_width hη p1 p2
    rw [div_le_iff₀ hη] at hs3
    have : (N₃ : ℝ) ≤ n := by exact_mod_cast (by omega : N₃ ≤ n)
    calc (1 : ℝ) ≤ N₃ * η := hs3
      _ ≤ n * η := by gcongr
      _ = _ := mul_comm _ _
  have NN : MarginCost.norma p (k + 1 + M) n ≤ MarginCost.norma p M n :=
    norma_mono W1 (by omega) wn1 pp.le qq.le
  -- the completions of a repeated row
  set N := MarginCost.norma p (k + 1 + M) n * Real.exp (-(r * n)) / w ^ M with hN
  have norm0 := MarginCost.norma_nonneg p (k + 1 + M) n
  have N0 : 0 ≤ N := by positivity
  have rep : C * N ≤ #{Y : Table (k + 1 + M) n | Reg a c Y ∧ k ≤ k + 1 + M - (real Y).rank} := by
    apply repeat_count
    intro x hx
    obtain ⟨le1, dev, tM, ts⟩ := repeat_sums (p := p) (η := η) p1 p2 (by linarith) ha hc
      room1 room2 x hx
    refine ⟨le1, ?_⟩
    have h := hl M n (by omega) (by omega) p p1 p2 a ha _ ts (fun j => (dev j).trans near)
    rw [MarginCost.Answer.prob_count, weight_collapse p _ tM ts,
      MarginCost.Answer.B_eq p _ _ pp.le (by linarith)] at h
    rw [hN, div_le_iff₀ (by positivity)]
    refine le_trans ?_ h
    gcongr
  -- the quotient
  have e1 : pr (k + 1 + M) n a c (fun Y => k ≤ deficiency Y) =
      (#{Y : Table (k + 1 + M) n | Reg a c Y ∧ k ≤ k + 1 + M - (real Y).rank} : ℝ) /
        #{Y : Table (k + 1 + M) n | Reg a c Y} := by
    unfold pr; simp only [reg_same]; rfl
  have e2 : MarginCost.count (k + 1 + M) a (fun _ : Fin n => c) =
      (#{Y : Table (k + 1 + M) n | Reg a c Y} : ℝ) := count_reg c
  obtain ⟨Y₀, r1, -⟩ := exists_few hη hη1 p1 p2 (m := k + 1 + M) hn0 ha hc
  have pos : (0 : ℝ) < #{Y : Table (k + 1 + M) n | Reg a c Y} := by
    exact_mod_cast card_pos.2 ⟨Y₀, by simpa using r1⟩
  rw [e2] at all
  rw [e1, le_div_iff₀ pos]
  refine le_trans ?_ rep
  -- the exponent
  have cenlow : Real.exp (-(r * n)) ≤ C * w := by
    have h := hc0 n a (by omega) (by rw [ha]; gcongr) (by rw [ha]; gcongr)
    rw [← pe, cen] at h
    refine le_trans ?_ h
    have R := hs1 n (by omega)
    rw [← div_eq_mul_inv, le_div_iff₀ (by linarith), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _),
      mul_comm]
    exact (MarginCost.width_le p n).trans R
  have kr : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have main := exponent_cost (C := C) (w := w) (n := n) hε κ0 C0 (by linarith) hr G cenlow kr
  have all' : (#{Y : Table (k + 1 + M) n | Reg a c Y} : ℝ) ≤
      MarginCost.norma p (k + 1 + M) n * Real.exp (r * n) / w ^ (k + 1 + M) := by
    rw [le_div_iff₀ (by positivity)]; exact all
  calc _ ≤ (C * w ^ (k + 1) * (Real.exp (-(r * n)) * Real.exp (-(r * n)))) *
        (MarginCost.norma p (k + 1 + M) n * Real.exp (r * n) / w ^ (k + 1 + M)) :=
        mul_le_mul main all' pos.le (by positivity)
    _ = C * N := by
        have : Real.exp (-(r * n)) * Real.exp (r * n) = 1 := by rw [← Real.exp_add]; simp
        rw [hN, pow_add w (k + 1) M]
        field_simp
        linear_combination (MarginCost.norma p (k + 1 + M) n) * this

end MarginLower
