module

public import Review.SquaresFarProof.Law
public import Review.SquaresSharpProof.Gap

@[expose] public section

/-! # Exposing a positive fraction of the rows -/

noncomputable section
namespace SquaresFar
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt
open scoped Classical Real

lemma norma_wide {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {M s n : ℕ} (hM : 0 < M) (hn : 0 < n) :
    norma p M n ≤ Real.exp (n * (s / M : ℝ)) * width p n ^ s * norma p (M + s) n := by
  have q0 : 0 < 1 - p := sub_pos.2 p1
  have Mr : (0 : ℝ) < M := by exact_mod_cast hM
  have wpos : ∀ N : ℕ, 0 < N → 0 < width p N := by
    intro N hN
    have : (0 : ℝ) < N := by exact_mod_cast hN
    have := Real.pi_pos
    unfold width; exact Real.sqrt_pos.2 (by positivity)
  have wM := wpos M hM
  have wm := wpos (M + s) (by omega)
  have wn := wpos n hn
  have ratio : width p (M + s) ≤ Real.exp (s / M : ℝ) * width p M := by
    have := Real.pi_pos
    unfold width
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    have e : ((M + s : ℕ) : ℝ) = (1 + s / M) * M := by push_cast; field_simp
    have h1 : (1 + s / M : ℝ) ≤ Real.exp (s / M : ℝ) ^ 2 := by
      have a := Real.add_one_le_exp (s / M : ℝ)
      have b : (1 : ℝ) ≤ Real.exp (s / M : ℝ) := Real.one_le_exp (by positivity)
      nlinarith
    rw [e]
    calc _ = (1 + s / M : ℝ) * (2 * π * (p * (1 - p)) * M) := by ring
      _ ≤ _ := by gcongr
  have a1 : (width p M)⁻¹ ≤ Real.exp (s / M : ℝ) * (width p (M + s))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ wm, inv_mul_eq_div, div_le_iff₀ wM]; exact ratio
  have a2 : (width p n)⁻¹ ^ M = (width p n) ^ s * (width p n)⁻¹ ^ (M + s) := by
    rw [pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ wn.ne', one_pow, mul_one]
  unfold norma
  rw [a2]
  calc _ ≤ (Real.exp (s / M : ℝ) * (width p (M + s))⁻¹) ^ n * ((width p n) ^ s * (width p n)⁻¹ ^ (M + s)) := by gcongr
    _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]; ring

/-- The number of rows of weight d times the weight of one of them. -/
lemma central_two {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {n d : ℕ} (hn : 0 < n) (hd : (d : ℝ) = p * n) :
    n.choose d * MarginLower.rowWeight p n d * width p n ≤ 2 := by
  have nr : (0 : ℝ) < n := by exact_mod_cast hn
  have d0 : 0 < d := by
    have : (0 : ℝ) < d := by rw [hd]; positivity
    exact_mod_cast this
  have dn : d < n := by
    have : (d : ℝ) < n := by rw [hd]; exact mul_lt_of_lt_one_left nr p1
    exact_mod_cast this
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le dn.le
  have b0 : 0 < b := by omega
  have cw := central_width d0 b0
  have pe : p = d / (d + b : ℕ) := by rw [hd]; field_simp
  have cen : central (d + b) d = (d + b).choose d * MarginLower.rowWeight p (d + b) d := by
    unfold central MarginLower.rowWeight
    have e : (((d + b - d : ℕ) : ℝ) / ((d + b : ℕ) : ℝ)) = 1 - p := by
      rw [pe, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq nr.ne', Nat.add_sub_cancel_left]; push_cast; ring
    rw [e, ← pe]; ring
  rw [← pe, cen] at cw
  rw [cw]
  have up : ∀ N, 0 < N → Stirling.stirlingSeq N ≤ Stirling.stirlingSeq 1 := by
    intro N hN
    have := Stirling.stirlingSeq'_antitone (Nat.zero_le (N - 1))
    simpa [Nat.sub_add_cancel hN] using this
  have lo : ∀ N, 0 < N → Real.sqrt π ≤ Stirling.stirlingSeq N := fun N hN => Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have sp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have two : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have sp2 : (17 / 10 : ℝ) ≤ Real.sqrt π := by rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.pi_gt_three]
  have one : Stirling.stirlingSeq 1 ≤ 3 := by
    rw [Stirling.stirlingSeq_one, div_le_iff₀ (by positivity)]
    linarith [Real.exp_one_lt_d9]
  calc _ ≤ Stirling.stirlingSeq (d + b) * Real.sqrt π / (Real.sqrt π * Real.sqrt π) := by
        have := lo (d + b) (by omega)
        have := lo d d0
        have := lo b b0
        have : 0 ≤ Stirling.stirlingSeq (d + b) := by linarith
        gcongr <;> linarith
    _ = Stirling.stirlingSeq (d + b) / Real.sqrt π := by field_simp
    _ ≤ 3 / (17 / 10) := by
        have := (up (d + b) (by omega)).trans one
        gcongr
    _ ≤ 2 := by norm_num

/-- Exposing at most half of the rows. -/
theorem expose_wide {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
    ∀ (U : Finset (Fin n)) (Ev : Finset ({i // i ∈ U} → Fin n → Bool)), 2 * #U ≤ n →
      (#{X : Table n n | Reg a a X ∧ (fun i : {i // i ∈ U} => X i) ∈ Ev} : ℝ) ≤ (#{X : Table n n | Reg a a X} : ℝ) *
        (#Ev * (MarginLower.rowWeight p n a * width p n) ^ #U * Real.exp ((2 * ε + 1) * n)) := by
  obtain ⟨M₁, H1⟩ := regular_lower hη hε
  obtain ⟨M₂, H2⟩ := rest_any hη hε
  refine ⟨2 * max (max M₁ M₂) 1, fun n hn p p1 p2 a ha U Ev hU => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = n - #U := ⟨_, rfl⟩
  have ms : M + #U = n := by omega
  have cardM : Fintype.card {i // i ∉ U} = M := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hM]
  let σ : Fin M ≃ {i // i ∉ U} := (Fintype.equivFinOfCardEq cardM).symm
  have p0 : 0 < p := by linarith
  have p3 : p < 1 := by linarith
  have q0 : 0 < 1 - p := by linarith
  obtain ⟨ω, hω⟩ : ∃ x, x = MarginLower.rowWeight p n a := ⟨_, rfl⟩
  have ω0 : 0 < ω := by rw [hω]; unfold MarginLower.rowWeight; positivity
  have cnt := expose_count (a := a) (c := fun _ => a) U σ Ev (fun _ _ => True) (B := norma p M n * Real.exp (ε * n) / ω ^ M) (fun A hA hc => by
    rw [le_div_iff₀ (by positivity), hω]; exact H2 M n (by omega) (by omega) p p1 p2 a _ _) (by have := norma_nonneg p M n; positivity)
  have low := H1 n n (by omega) le_rfl p p1 p2 a a ha ha
  rw [← hω, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at low
  have sh := norma_wide p0 p3 (M := M) (s := #U) (n := n) (by omega) (by omega)
  rw [ms] at sh
  have W0 : 0 ≤ width p n := Real.sqrt_nonneg _
  have E : Real.exp (n * (#U / M : ℝ)) ≤ Real.exp n := by
    apply Real.exp_le_exp.2
    have M0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have : (#U : ℝ) ≤ M := by exact_mod_cast (by omega : #U ≤ M)
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by rwa [div_le_one M0])
  obtain ⟨Tt, hT⟩ : ∃ x, x = (#{X : Table n n | Reg a a X} : ℝ) := ⟨_, rfl⟩
  have T0 : 0 ≤ Tt := by rw [hT]; exact Nat.cast_nonneg _
  rw [← hT] at low ⊢
  rw [← hω]
  have N0 := norma_nonneg p n n
  refine (Nat.cast_le.2 (card_le_card fun X hX => ?_)).trans (cnt.trans ?_)
  · obtain ⟨-, reg, h⟩ := SquaresRt.mem_flt.1 hX
    exact SquaresRt.mem_flt.2 ⟨mem_univ _, reg, h, trivial⟩
  calc _ ≤ #Ev * ((Real.exp n * width p n ^ #U * (Tt * ω ^ n * Real.exp (ε * n))) * Real.exp (ε * n) / ω ^ M) := by
        gcongr
        exact sh.trans (by gcongr)
    _ = _ := by
        rw [show (2 * ε + 1) * (n : ℝ) = n + ε * n + ε * n by ring, Real.exp_add, Real.exp_add, mul_pow]
        rw [show ω ^ n = ω ^ M * ω ^ #U by rw [← pow_add, ms]]
        field_simp

/-- A crude form of Hoeffding's inequality. -/
lemma tail {n : ℕ} {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (v : Fin n → ℝ) (hv : ∀ j, |v j| ≤ 1) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ n) :
    ∑ x : Fin n → Bool, (if t < ∑ j, xi p (x j) * v j then wt p x else 0) ≤ Real.exp (-(t ^ 2 / (8 * n))) := by
  by_cases n0 : n = 0
  · subst n0
    simp only [univ_eq_empty, sum_empty, not_lt.2 t0, ite_false, sum_const_zero]; positivity
  have nr : (0 : ℝ) < n := by positivity
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = t / (4 * n) := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by rw [hθ]; positivity
  have θ1 : θ ≤ 1 / 4 := by rw [hθ, div_le_iff₀ (by positivity)]; linarith
  let W : Fin n → ℝ := fun j => -(θ * v j)
  have aW : ∀ j, |W j| ≤ θ := fun j => by
    simp only [W]; rw [abs_neg, abs_mul, abs_of_nonneg θ0]; exact mul_le_of_le_one_right θ0 (hv j)
  have low : ∀ x : Fin n → Bool, Real.exp (θ * ∑ j, xi p (x j) * v j - 2 * (n * θ ^ 2)) ≤ Lr p W x := by
    intro x
    have e : θ * ∑ j, xi p (x j) * v j - 2 * (n * θ ^ 2) = ∑ j, (θ * (xi p (x j) * v j) - 2 * θ ^ 2) := by
      rw [sum_sub_distrib, mul_sum]; simp; ring
    unfold Lr
    rw [e, Real.exp_sum]
    refine prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j _ => ?_
    obtain ⟨u, hu⟩ : ∃ u, u = W j * xi p (x j) := ⟨_, rfl⟩
    have e2 : θ * (xi p (x j) * v j) = -u := by rw [hu]; simp only [W]; ring
    have u1 : |u| ≤ θ := by rw [hu, abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (xi_le p0 p1 _)).trans (aW j)
    have u2 := (abs_le.1 (u1.trans θ1)).2
    rw [e2, ← hu, ← Real.le_log_iff_exp_le (by linarith)]
    have h := Real.abs_log_sub_add_sum_range_le (x := u) (by linarith) 1
    rw [sum_range_one] at h
    have h2 : |u| ^ (1 + 1) / (1 - |u|) ≤ 2 * θ ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have a : |u| ^ (1 + 1) ≤ θ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) u1 2
      have : θ ^ 2 * 1 ≤ θ ^ 2 * (2 * (1 - |u|)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h3 := (abs_le.1 (h.trans h2)).1
    norm_num at h3
    linarith
  have key : ∑ x : Fin n → Bool, (if t < ∑ j, xi p (x j) * v j then wt p x else 0) * Real.exp (θ * t - 2 * (n * θ ^ 2)) ≤ 1 := by
    rw [← Lr_one p W]
    refine sum_le_sum fun x _ => ?_
    have w0 := wt_nonneg p0 p1 x
    split_ifs with h
    · refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) (low x)) w0
      have := mul_le_mul_of_nonneg_left h.le θ0
      linarith
    · rw [zero_mul]; exact mul_nonneg w0 (Lr_nonneg p0 p1 (fun j => (aW j).trans (by linarith)) x)
  rw [← sum_mul, ← le_div_iff₀ (Real.exp_pos _), one_div, ← Real.exp_neg] at key
  refine key.trans (Real.exp_le_exp.2 (le_of_eq ?_))
  rw [hθ]; field_simp; ring

/-- Both signs. -/
lemma tail_two {n : ℕ} {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (y : Fin n → Bool) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ n) :
    ∑ x : Fin n → Bool, (if t < |inn p y x| then wt p x else 0) ≤ 2 * Real.exp (-(t ^ 2 / (8 * n))) := by
  have a := tail p0 p1 (fun j => xi p (y j)) (fun j => xi_le p0 p1 _) t0 t1
  have b := tail p0 p1 (fun j => -xi p (y j)) (fun j => by rw [abs_neg]; exact xi_le p0 p1 _) t0 t1
  refine le_trans ?_ ((add_le_add a b).trans (le_of_eq (two_mul _).symm))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have w0 := wt_nonneg p0 p1 x
  have e1 : ∑ j, xi p (x j) * xi p (y j) = inn p y x := sum_congr rfl fun j _ => mul_comm _ _
  have e2 : ∑ j, xi p (x j) * -xi p (y j) = -inn p y x := by
    unfold inn; rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [e1, e2]
  by_cases h : t < |inn p y x|
  · rw [ite_eq_left h]
    rcases lt_abs.1 h with h | h <;> rw [ite_eq_left h] <;> split_ifs <;> linarith
  · rw [ite_eq_right h]; split_ifs <;> linarith

end SquaresFar
