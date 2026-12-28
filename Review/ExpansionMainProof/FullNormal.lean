module

public import Review.ExpansionMainProof.FoldAtoms
public import Review.ExpansionMainProof.SpanAll
public import Review.ExpansionProof.SignRank

@[expose] public section

/-! # The normal of `n-1` random sign vectors has full support and a small atom -/

noncomputable section
namespace FiniteMath.Boundary.Objection

open Filter Finset Known Topology
open scoped Classical Matrix

variable {r d m n : ℕ}

def pick (t : Fin d → Fin n) (x : SignArray r n) : SignArray r d := fun i j => x i (t j)

theorem share_columns {t : Fin d → Fin n} (ht : Function.Injective t) (P : SignArray r d → Prop) :
    share r d P = share r n (fun x => P (pick t x)) := by
  rw [share_eq_prob, share_eq_prob,
    ← prob_subSample (by norm_num) Function.injective_id ht fun y => P (decode y)]
  rfl

theorem share_exists {ι : Type} [Fintype ι] (P : ι → SignArray r n → Prop) :
    share r n (fun x => ∃ i, P i x) ≤ ∑ i, share r n (P i) := by
  unfold share
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  refine le_trans (card_le_card fun x hx => ?_) card_biUnion_le
  obtain ⟨i, hi⟩ : ∃ i, P i x := by simpa only [mem_filter, mem_univ, true_and] using hx
  exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨mem_univ x, hi⟩⟩

/-- The chance that `n` random sign vectors of length `n` are dependent. -/
def sing (n : ℕ) : ℝ := share n n fun x => ¬ LinearIndependent ℝ (rows x)

def Regular (x : SignArray m (m+1)) : Prop :=
  ∀ i : Fin (m+1), LinearIndependent ℝ (rows (pick i.succAbove x))

theorem unit_of_free {x : SignArray n n} (hx : LinearIndependent ℝ (rows x)) : IsUnit (signMatrix x) :=
  Matrix.linearIndependent_row_iff_isUnit.mp hx

theorem zero_of_mulVec {x : SignArray n n} (hx : LinearIndependent ℝ (rows x)) {u : Fin n → ℝ}
    (hu : ∀ k, ∑ i, sign (x k) i * u i = 0) : u = 0 := by
  apply Matrix.mulVec_injective_of_isUnit (unit_of_free hx)
  rw [Matrix.mulVec_zero]
  exact funext hu

theorem kernel_zero {x : SignArray m (m+1)} (hx : Regular x) {u : Fin (m+1) → ℝ}
    (hu : ∀ k, ∑ i, sign (x k) i * u i = 0) {i : Fin (m+1)} (hi : u i = 0) : u = 0 := by
  have h0 : (fun j => u (i.succAbove j)) = 0 := by
    refine zero_of_mulVec (hx i) fun k => ?_
    have := hu k
    rw [Fin.sum_univ_succAbove _ i, hi, mul_zero, zero_add] at this
    exact this
  funext j
  by_cases hj : j = i
  · rw [hj, hi]
    rfl
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun h0 k

theorem exists_kernel (x : SignArray m (m+1)) :
    ∃ w : Fin (m+1) → ℝ, w ≠ 0 ∧ ∀ k, ∑ i, sign (x k) i * w i = 0 := by
  have h := LinearMap.ker_ne_bot_of_finrank_lt (f := (signMatrix x).mulVecLin) (by simp)
  obtain ⟨w, hw, h0⟩ := (Submodule.ne_bot_iff _).mp h
  exact ⟨w, h0, fun k => congrFun (LinearMap.mem_ker.mp hw) k⟩

theorem exists_normal {x : SignArray m (m+1)} (hx : Regular x) :
    ∃ v : Fin (m+1) → ℝ, ∑ i, v i ^ 2 = 1 ∧ (∀ i, v i ≠ 0) ∧
      ∀ u : Fin (m+1) → ℝ, (∀ k, ∑ i, sign (x k) i * u i = 0) ↔ ∃ t : ℝ, u = t • v := by
  obtain ⟨w, h0, hw⟩ := exists_kernel x
  have hs : 0 < ∑ i, w i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ i, by positivity [show w i ≠ 0 from hi]⟩
  set s := ∑ i, w i ^ 2 with hsd
  have hq : 0 < (Real.sqrt s)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  have hk (t : ℝ) (k) : ∑ i, sign (x k) i * (t • w) i = 0 := by
    calc _ = t * ∑ i, sign (x k) i * w i := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
      _ = 0 := by rw [hw k, mul_zero]
  have hne (i) : ((Real.sqrt s)⁻¹ • w) i ≠ 0 := by
    intro hi
    apply h0
    have := kernel_zero hx (hk _) hi
    exact (smul_eq_zero.mp this).resolve_left hq.ne'
  refine ⟨(Real.sqrt s)⁻¹ • w, ?_, hne, fun u => ⟨fun hu => ?_, ?_⟩⟩
  · calc _ = ((Real.sqrt s)⁻¹)^2 * s := by
          rw [hsd, mul_sum]
          exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]
      _ = 1 := by rw [inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
  · set v := (Real.sqrt s)⁻¹ • w with hv
    refine ⟨u 0 / v 0, ?_⟩
    have hz : u - (u 0 / v 0) • v = 0 := by
      refine kernel_zero hx (fun k => ?_) (i := 0) ?_
      · calc _ = ∑ i, sign (x k) i * u i - (u 0 / v 0) * ∑ i, sign (x k) i * v i := by
              rw [mul_sum, ← sum_sub_distrib]
              exact sum_congr rfl fun i _ => by
                rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                ring
          _ = 0 := by rw [hu k, hk _ k, mul_zero, sub_zero]
      · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hne 0), sub_self]
    exact sub_eq_zero.mp hz
  · rintro ⟨t, rfl⟩ k
    rw [smul_smul]
    exact hk _ k

/-! ## The size of the atom -/

/-- The number of further rows that make the square matrix singular. -/
def closing (x : SignArray m (m+1)) : ℕ :=
  (univ.filter fun a : Signs (m+1) =>
    ¬ LinearIndependent ℝ (rows (Fin.cons a x : SignArray (m+1) (m+1)))).card

theorem atom_le {x : SignArray m (m+1)} {v : Fin (m+1) → ℝ} (h0 : v ≠ 0)
    (hv : ∀ k, ∑ i, sign (x k) i * v i = 0) : atom v * 2^(m+1) ≤ closing x := by
  rw [atom, div_mul_cancel₀ _ (by positivity), Nat.cast_le]
  refine card_le_card fun a ha => mem_filter.mpr ⟨mem_univ a, fun hf => h0 ?_⟩
  refine zero_of_mulVec hf fun k => ?_
  refine Fin.cases ?_ (fun k => ?_) k
  · exact (mem_filter.mp ha).2
  · exact hv k

theorem sum_closing (m : ℕ) : ∑ x : SignArray m (m+1), closing x =
    (univ.filter fun z : SignArray (m+1) (m+1) => ¬ LinearIndependent ℝ (rows z)).card := by
  simp only [closing, card_filter]
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m+1) => Signs (m+1)), Fintype.sum_prod_type_right]
  rfl

theorem markov {q : ℝ} (hq : 0 < q) :
    share m (m+1) (fun x => q * 2^(m+1) < closing x) ≤ sing (m+1) / q := by
  rw [le_div_iff₀ hq]
  have h : ((univ.filter fun x : SignArray m (m+1) => q * 2^(m+1) < closing x).card : ℝ) *
      (q * 2^(m+1)) ≤
      ((univ.filter fun z : SignArray (m+1) (m+1) => ¬ LinearIndependent ℝ (rows z)).card : ℝ) := by
    rw [← sum_closing, ← nsmul_eq_mul, ← sum_const, Nat.cast_sum]
    calc _ ≤ ∑ x ∈ univ.filter (fun x : SignArray m (m+1) => q * 2^(m+1) < closing x), (closing x : ℝ) :=
          sum_le_sum fun x hx => (mem_filter.mp hx).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
  unfold sing share
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ = ((univ.filter fun x : SignArray m (m+1) => q * 2^(m+1) < closing x).card : ℝ) *
        (q * 2^(m+1)) * 2^(m*(m+1)) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
      refine congrArg (fun k : ℕ => (k:ℝ) * 2^(m*(m+1))) (congrArg card ?_)
      ext x
      simp only [mem_filter]

theorem irregular_share (m : ℕ) :
    share m (m+1) (fun x => ¬ Regular x) ≤ (m+1) * sing m := by
  calc _ ≤ share m (m+1) (fun x => ∃ i : Fin (m+1), ¬ LinearIndependent ℝ (rows (pick i.succAbove x))) :=
        share_mono fun x hx => not_forall.mp hx
    _ ≤ _ := share_exists _
    _ = ∑ _i : Fin (m+1), sing m := sum_congr rfl fun i _ =>
        (share_columns Fin.succAbove_right_injective fun x => ¬ LinearIndependent ℝ (rows x)).symm
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rfl

theorem absorb_mul {q s : ℝ} (hq : 0 ≤ q) (hs : q < s) (K L : ℝ) :
    ∀ᶠ n : ℕ in atTop, L * (((n:ℝ)^2 + K) * q^n) ≤ s^n := by
  obtain ⟨t, hqt, hts⟩ := exists_between hs
  have ht : 0 < t := hq.trans_lt hqt
  have h0 : 0 < s := ht.trans hts
  have hr : |t/s| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one h0]
    exact hts
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 hr).const_mul |L|
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one, absorb hq hqt |K|] with n hn ha
  rw [pow_zero, one_mul, div_pow, ← mul_div_assoc, div_le_one (by positivity)] at hn
  calc _ ≤ |L| * (((n:ℝ)^2 + |K|) * q^n) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq n)]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq n)) (abs_nonneg L)
        exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg (n:ℝ))])
    _ ≤ |L| * t^n := mul_le_mul_of_nonneg_left ha (abs_nonneg L)
    _ ≤ _ := hn

theorem sing_bound : ∀ᶠ n : ℕ in atTop, sing n ≤ 0.51^n := by
  obtain ⟨c, hc, hc', h⟩ := sign_rank_one
  filter_upwards [h, absorb_mul (q := 1/2) (s := 0.51) (by norm_num) (by norm_num) 1 2] with n hn ha
  refine le_trans ?_ ha
  have h1 : sing n = fairRankProb n (fun r => r < n) := by
    unfold sing share fairRankProb
    refine congrArg (fun k : ℕ => (k:ℝ) / 2^(n*n)) (congrArg card ?_)
    ext x
    simp only [mem_filter, mem_univ, true_and, rank_lt_iff]
  have h2 := (abs_le.mp hn.1).2
  have h3 : c^n ≤ (1/2:ℝ)^n := pow_le_pow_left₀ hc.le hc'.le n
  have h4 : 2 * (n.choose 2 : ℝ) ≤ (n:ℝ)^2 := by
    have : 2 * n.choose 2 ≤ n^2 := by
      rw [Nat.choose_two_right]
      refine (Nat.mul_div_le _ _).trans ?_
      rw [pow_two]
      exact Nat.mul_le_mul le_rfl (by omega)
    exact_mod_cast this
  have h5 := mul_le_mul_of_nonneg_right h4 (show (0:ℝ) ≤ (1/2)^n by positivity)
  rw [h1]
  linarith [show (0:ℝ) < (1/2)^n by positivity]

theorem good_share : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n = m+1 →
    1 - 0.95^n ≤ share m (m+1) (fun x => Regular x ∧ (closing x : ℝ) ≤ 0.55^(m+1) * 2^(m+1)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp sing_bound
  filter_upwards [eventually_ge_atTop (N+2),
    absorb_mul (q := 51/55) (s := 0.95) (by norm_num) (by norm_num) 1 2] with n hn ha m hm
  subst hm
  have h1 := hN m (by omega)
  have h2 := hN (m+1) (by omega)
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  rw [share_not]
  have hbad : share m (m+1) (fun x => ¬ (Regular x ∧ (closing x : ℝ) ≤ 0.55^(m+1) * 2^(m+1))) ≤
      0.95^(m+1) := by
    calc _ ≤ share m (m+1) (fun x => ¬ Regular x ∨ (0.55:ℝ)^(m+1) * 2^(m+1) < closing x) := by
          refine share_mono fun x hx => ?_
          rw [not_and_or, not_le] at hx
          exact hx
      _ ≤ _ := share_or _ _
      _ ≤ (m+1) * 0.51^m + 0.51^(m+1) / 0.55^(m+1) := by
          refine add_le_add ((irregular_share m).trans
            (mul_le_mul_of_nonneg_left h1 (by positivity))) ((markov (by positivity)).trans ?_)
          exact div_le_div_of_nonneg_right h2 (by positivity)
      _ ≤ 2 * ((((m+1:ℕ):ℝ)^2 + 1) * (51/55)^(m+1)) := by
          have e1 : (0.51:ℝ)^(m+1) / 0.55^(m+1) = (51/55)^(m+1) := by rw [← div_pow]; norm_num
          have e2 : (0.51:ℝ)^m ≤ 2 * (51/55)^(m+1) := by
            have : (0.51:ℝ)^m ≤ (51/55)^m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
            rw [pow_succ]
            linarith [show (0:ℝ) < (51/55)^m by positivity]
          have hp : (0:ℝ) < (51/55)^(m+1) := by positivity
          rw [e1]
          push_cast
          have e3 : ((m:ℝ)+1) * 0.51^m ≤ (m+1) * (2 * (51/55)^(m+1)) :=
            mul_le_mul_of_nonneg_left e2 (by positivity)
          nlinarith [mul_pos hp (show (0:ℝ) < m by linarith), mul_pos hp hp, sq_nonneg (m:ℝ),
            mul_nonneg hp.le (sq_nonneg (m:ℝ))]
      _ ≤ _ := ha
  linarith

end FiniteMath.Boundary.Objection
end
