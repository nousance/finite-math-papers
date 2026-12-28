module

public import Review.CliqueTopologyProof.OrderLaw

@[expose] public section

/-! # The least number of points of a topology with a given number of open sets

The upper bound uses the theorem on the interval with the parameters for `2z`. The lower bound counts
the graphs on `n` vertices, for the largest `n` that leaves room for few exceptions. -/

noncomputable section
namespace CliqueTopology

open Finset Filter Real
open scoped Classical Topology
open CliqueCounts (logSize logLog logSize_top logLog_top spectrum)
open CliqueCounts.Build (level checks stride)

/-- The least number of points of a topology with exactly `k` open sets. -/
def leastPoints (k : ℕ) : ℕ := sInf {n | k ∈ T n}

/-- The least number of vertices of a graph with exactly `k` cliques. -/
def leastVertices (k : ℕ) : ℕ := sInf {n | k ∈ spectrum n}

theorem chain_mem (n : ℕ) : n+1 ∈ T₀ n := by
  rw [T₀_eq]
  exact ⟨inferInstance, chain_count n⟩

theorem T₀_T (n : ℕ) : T₀ n ⊆ T n := fun _ ⟨t, _, h⟩ => ⟨t, h⟩

theorem T_le {n k : ℕ} (h : k ∈ T n) : k ≤ 2^n := by
  obtain ⟨t, rfl⟩ := h
  refine (Set.ncard_le_card _).trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]

/-- The least numbers exist. -/
theorem attained {k : ℕ} (hk : 1 ≤ k) :
    IsLeast {n | k ∈ T n} (leastPoints k) ∧ IsLeast {n | k ∈ spectrum n} (leastVertices k) := by
  have h := chain_mem (k-1)
  rw [Nat.sub_add_cancel hk] at h
  exact ⟨⟨Nat.sInf_mem ⟨k-1, T₀_T _ h⟩, fun _ hn => Nat.sInf_le hn⟩,
    ⟨Nat.sInf_mem ⟨k-1, T₀_sub _ h⟩, fun _ hn => Nat.sInf_le hn⟩⟩

theorem least_le {n k : ℕ} (h : k ∈ T₀ n) : ∀ m ∈ [leastPoints, leastVertices], m k ≤ n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro m (rfl | rfl)
  · exact Nat.sInf_le (T₀_T n h)
  · exact Nat.sInf_le (T₀_sub n h)

/-- If `n` points or fewer are enough for some `k > n`, then `k` is the number of cliques of a graph
on `n` vertices. -/
theorem mem_of_least {n k : ℕ} (hn : n < k) (hk : 2 ≤ k) :
    ∀ m ∈ [leastPoints, leastVertices], m k ≤ n → k ∈ spectrum n := by
  obtain ⟨⟨a, -⟩, ⟨b, -⟩⟩ := attained (k := k) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro m (rfl | rfl) h
  · rcases Nat.eq_zero_or_pos (leastPoints k) with h0 | h0
    · rw [h0] at a
      have := T_le a
      omega
    · rcases T_sub h0 a with h' | h'
      · exact CliqueCounts.pad h hn h'
      · have := h'.2
        omega
  · exact CliqueCounts.pad h hn b

/-! ## The denominators -/

/-- The main part of the denominators, `u - v` for `x = L`. -/
def gap (x : ℝ) : ℝ := logb 2 x - logb 2 (logb 2 x)

theorem gap_near {x y : ℝ} (hx : 2 ≤ x) (h1 : x ≤ y) (h2 : y ≤ x+1) :
    gap y ≤ gap x + 1 ∧ gap x ≤ gap y + 1 := by
  have up {a b : ℝ} (ha : 1 ≤ a) (h1 : a ≤ b) (h2 : b ≤ a+1) :
      logb 2 a ≤ logb 2 b ∧ logb 2 b ≤ logb 2 a + 1 := by
    refine ⟨logb_le_logb_of_le one_lt_two (by linarith) h1, ?_⟩
    calc logb 2 b ≤ logb 2 (a*2) := logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
      _ = _ := by rw [logb_mul (by linarith) two_ne_zero, logb_self_eq_one one_lt_two]
  obtain ⟨a1, a2⟩ := up (by linarith) h1 h2
  have hl : 1 ≤ logb 2 x := by
    rw [le_logb_iff_rpow_le one_lt_two (by linarith), rpow_one]
    exact hx
  obtain ⟨b1, b2⟩ := up hl a1 a2
  unfold gap
  constructor <;> linarith

theorem gap_small : ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ 600 ≤ gap x ∧ 10*(gap x + 516)^2 ≤ x := by
  have sq : ∀ᶠ x : ℝ in atTop, (logb 2 x)^2 ≤ x/40 := by
    have h : Tendsto (fun x : ℝ => (logb 2 x)^2 / x) atTop (𝓝 0) := by
      simpa using tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 2 one_ne_zero
    filter_upwards [h.eventually_lt_const (show (0:ℝ) < 1/40 by norm_num), eventually_gt_atTop 0]
      with x h' hp
    have := (div_lt_iff₀ hp).mp h'
    linarith
  have t : Tendsto (logb 2) atTop atTop := tendsto_logb_atTop one_lt_two
  filter_upwards [sq, t.eventually sq, t.eventually (eventually_ge_atTop 1200),
    eventually_ge_atTop 2] with x h1 h2 h3 h4
  have v0 : 0 ≤ logb 2 (logb 2 x) := logb_nonneg one_lt_two (by linarith)
  have v1 : logb 2 (logb 2 x) ≤ logb 2 x/2 := by
    by_contra! h
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ logb 2 x/2) h.le 2]
  unfold gap
  refine ⟨h4, by linarith, ?_⟩
  have : (logb 2 x - logb 2 (logb 2 x) + 516)^2 ≤ (2*logb 2 x)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith

/-- The change of the denominator in the upper bound. -/
theorem upper_change {Q X y w w' : ℝ} (hy : 0 ≤ y) (h1 : y ≤ X) (h2 : X ≤ y+1) (hQ : X ≤ Q)
    (hw : 600 ≤ w') (near : w' ≤ w+1) (h : 2*(Q+1)*(w-222) ≤ X^2) : Q ≤ y^2/(2*(w'-517)) := by
  rw [le_div_iff₀ (by linarith)]
  have a : X^2 ≤ (y+1)^2 := pow_le_pow_left₀ (by linarith) h2 2
  have b : Q*(w'-517) ≤ Q*(w-516) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- The change of the denominator in the lower bound. -/
theorem lower_change {x y w w' : ℝ} (hx : 2 ≤ x) (hw : 0 ≤ w) (small : 10*(w+516)^2 ≤ x)
    (h1 : x ≤ y) (h2 : y ≤ x+1) (near : w ≤ w'+1) :
    y^2/(2*(w'+517)) + (x+2) ≤ x^2/(2*(w+515)) := by
  have a : y^2/(2*(w'+517)) ≤ (x+1)^2/(2*(w+516)) :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ (by linarith) h2 2) (by linarith) (by linarith)
  refine (add_le_add_left a _).trans ?_
  rw [div_add' _ _ _ (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
  have p : w+515 ≤ (w+516)^2 := by nlinarith
  have q : (w+516)*(w+515) ≤ (w+516)^2 := by nlinarith
  have r : (2*x+1)*(w+515) + 2*(x+2)*((w+516)*(w+515)) ≤ x^2 := by
    have r1 := mul_le_mul_of_nonneg_left p (by linarith : 0 ≤ 2*x+1)
    have r2 := mul_le_mul_of_nonneg_left q (by linarith : 0 ≤ 2*(x+2))
    have r3 := mul_le_mul_of_nonneg_left small (by linarith : 0 ≤ 4*x+5)
    nlinarith
  nlinarith

/-- The numbers `L` of all `k` between `2^z` and `2^(z+1)` are within one of `log z`. -/
theorem logs_near {z k : ℕ} (hz : 1 ≤ z) (h1 : 2^z ≤ k) (h2 : k < 2^(z+1)) :
    (z:ℝ) ≤ logb 2 k ∧ logb 2 k < z+1 ∧
    logSize z ≤ logb 2 (logb 2 k) ∧ logb 2 (logb 2 k) ≤ logSize z + 1 := by
  have z0 : (1:ℝ) ≤ z := by exact_mod_cast hz
  have k0 : (0:ℝ) < k := by exact_mod_cast (Nat.two_pow_pos z).trans_le h1
  have a : (z:ℝ) ≤ logb 2 k := by
    rw [le_logb_iff_rpow_le one_lt_two k0, rpow_natCast]
    exact_mod_cast h1
  have b : logb 2 k < z+1 := by
    rw [logb_lt_iff_lt_rpow one_lt_two k0]
    exact_mod_cast h2
  refine ⟨a, b, logb_le_logb_of_le one_lt_two (by linarith) a, ?_⟩
  calc logb 2 (logb 2 k) ≤ logb 2 (z*2) :=
        logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
    _ = _ := by rw [logb_mul (by linarith) two_ne_zero, logb_self_eq_one one_lt_two]; rfl

/-- The corollary on the least number of points, with `L` for `log log k` and `gap L` for `u - v`. -/
theorem least_points : ∃ C : ℝ, ∀ᶠ z : ℕ in atTop, ∀ m ∈ [leastPoints, leastVertices],
    (∀ k : ℕ, 2^z ≤ k → k < 2^(z+1) →
      (m k : ℝ) ≤ logb 2 k + (logb 2 (logb 2 k))^2/(2*(gap (logb 2 (logb 2 k)) - C))) ∧
    ({k : ℕ | 2^z ≤ k ∧ k < 2^(z+1) ∧
      ¬logb 2 k + (logb 2 (logb 2 k))^2/(2*(gap (logb 2 (logb 2 k)) + C)) ≤ (m k : ℝ)}.ncard : ℝ)
        ≤ 2^z/z := by
  have twice : Tendsto (fun z : ℕ => 2*z) atTop atTop :=
    tendsto_atTop_mono (fun z => show z ≤ 2*z by omega) tendsto_id
  have ratio : ∀ᶠ n : ℕ in atTop, (logSize n)^2 ≤ n := by
    have : Tendsto (fun n : ℕ => (logSize n)^2 / (n:ℝ)) atTop (nhds 0) := by
      simpa [logSize, Function.comp_def] using
        (tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 2 one_ne_zero).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [this.eventually_lt_const zero_lt_one, eventually_gt_atTop 0] with n h hn
    exact ((div_lt_one (by positivity : (0:ℝ) < n)).mp h).le
  refine ⟨517, ?_⟩
  filter_upwards [eventually_ge_atTop 3, logSize_top.eventually (eventually_forall_ge_atTop.mpr gap_small),
    twice.eventually budget_bound, twice.eventually CliqueCounts.Build.works, twice.eventually ratio,
    ratio, eventually_forall_ge_atTop.mpr lower_bound] with z hz small cost works sq₂ sq₁ low m hm
  have z0 : (3:ℝ) ≤ z := by exact_mod_cast hz
  have pow : 2*z < 2^z := by
    clear * - hz
    induction z, hz using Nat.le_induction with
    | base => norm_num
    | succ j hj ih => rw [pow_succ]; omega
  have double : logSize (2*z) = logSize z + 1 := by
    unfold logSize
    rw [Nat.cast_mul, mul_comm, logb_mul (by linarith) (by norm_num), Nat.cast_ofNat,
      logb_self_eq_one one_lt_two]
  obtain ⟨x2, w0, wx⟩ := small _ le_rfl
  constructor
  · -- the upper bound
    intro k h1 h2
    obtain ⟨l1, -, l3, l4⟩ := logs_near (by omega) h1 h2
    obtain ⟨-, w1, -⟩ := small _ l3
    change 2*((orderBudget (2*z):ℝ)+1)*(gap (logSize (2*z)) - 222) ≤ (logSize (2*z))^2 at cost
    have lev : level (2*z) ≤ orderBudget (2*z) := by
      have (a b c l o : ℕ) : l ≤ a + 2*(l+o) + b + c + 647 := by omega
      exact this ..
    have lev' : logSize (2*z) ≤ orderBudget (2*z) :=
      (Nat.le_ceil _).trans (by exact_mod_cast lev)
    have near := gap_near (by linarith) (l4.trans_eq double.symm) (by linarith)
    have b0 : (0:ℝ) ≤ orderBudget (2*z) := Nat.cast_nonneg _
    have room : orderBudget (2*z) ≤ z := by
      have : 2*((orderBudget (2*z):ℝ)+1) ≤ 2*z := by
        refine le_trans (le_mul_of_one_le_right (by linarith) (by linarith [near.2])) (cost.trans ?_)
        exact_mod_cast sq₂
      have : (orderBudget (2*z):ℝ) ≤ z := by linarith
      exact_mod_cast this
    have hN : 0 < level (2*z) := by
      rcases Nat.eq_zero_or_pos (level (2*z)) with h | h
      · have := works.1
        rw [h] at this
        omega
      · exact h
    have hlog : Nat.log 2 k = z := (Nat.log_eq_iff (.inl (by omega))).mpr ⟨h1, h2⟩
    have mem : k ∈ T₀ (z + orderBudget (2*z)) :=
      interval_mem works.2.2.1 works.2.2.2 hN works.2.1.le (le_trans (by omega) works.1)
        (by omega) (by rw [hlog]; rfl)
    have le : (m k : ℝ) ≤ z + orderBudget (2*z) := by exact_mod_cast least_le mem m hm
    have change := upper_change (by linarith) (l4.trans_eq double.symm) (by linarith) lev' w1
      near.2 cost
    linarith
  · -- the lower bound
    set x := logSize z with hx
    have base := lower_change x2 (by linarith) wx le_rfl (by linarith) (by linarith)
    set φ := x^2/(2*(gap x+515)) with hφ
    have φ0 : x+2 ≤ φ := le_trans (le_add_of_nonneg_left (by positivity)) base
    have φ1 : φ ≤ z := by
      refine le_trans (div_le_self (by positivity) (by linarith)) sq₁
    have n0 : 0 ≤ z+φ-x-1 := by linarith
    obtain ⟨n, hn⟩ : ∃ n, n = ⌊z+φ-x-1⌋₊ := ⟨_, rfl⟩
    have n1 : (n:ℝ) ≤ z+φ-x-1 := hn ▸ Nat.floor_le n0
    have n2 : z+φ-x-1 < (n:ℝ)+1 := hn ▸ Nat.lt_floor_add_one _
    have n3 : z ≤ n := hn ▸ Nat.le_floor (by linarith)
    have n4 : n ≤ 2*z := by
      have : (n:ℝ) ≤ 2*z := by linarith
      exact_mod_cast this
    have few : (#(spectrum n):ℝ) ≤ 2^z/z := by
      have pos : (0:ℝ) < #(spectrum n) := by
        exact_mod_cast card_pos.mpr ⟨_, T₀_sub n (chain_mem n)⟩
      obtain ⟨d0, d1⟩ := low n n3 (n - logb 2 #(spectrum n)) (by linarith)
      change (logSize n)^2 ≤ 2*(n - logb 2 #(spectrum n))*(gap (logSize n)+514) at d1
      have s1 : x ≤ logSize n :=
        logb_le_logb_of_le one_lt_two (by linarith) (by exact_mod_cast n3)
      have s2 : logSize n ≤ x+1 := by
        rw [hx, ← double]
        exact logb_le_logb_of_le one_lt_two (by linarith [show (z:ℝ) ≤ n by exact_mod_cast n3])
          (by exact_mod_cast n4)
      have near := gap_near x2 s1 s2
      have : φ ≤ n - logb 2 #(spectrum n) := by
        rw [hφ, div_le_iff₀ (by linarith)]
        calc x^2 ≤ (logSize n)^2 := pow_le_pow_left₀ (by linarith) s1 2
          _ ≤ _ := d1
          _ ≤ 2*(n - logb 2 #(spectrum n))*(gap x+515) :=
              mul_le_mul_of_nonneg_left (by linarith [near.1]) (by linarith)
          _ = _ := by ring
      have : logb 2 #(spectrum n) ≤ z - x := by linarith
      rw [logb_le_iff_le_rpow one_lt_two pos, rpow_sub two_pos, rpow_natCast, hx, logSize,
        rpow_logb two_pos (by norm_num) (by linarith)] at this
      exact this
    refine le_trans ?_ few
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (Finset.finite_toSet _))
    rintro k ⟨h1, h2, h3⟩
    refine mem_coe.mpr (mem_of_least (by omega) (by omega) m hm ?_)
    by_contra! hlt
    refine h3 ?_
    obtain ⟨-, l2, l3, l4⟩ := logs_near (by omega) h1 h2
    have change := lower_change x2 (by linarith) wx l3 l4 (gap_near x2 l3 l4).2
    have : (n:ℝ)+1 ≤ m k := by exact_mod_cast hlt
    linarith

end CliqueTopology
