module

public import Review.LostGaussProof.Rule
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

/-!
# Nodes in the coordinates given by elementary symmetric polynomials
-/

noncomputable section
open Finset
open scoped Classical
namespace FiniteMath.LostGauss

variable {r : ℕ}

abbrev Poly (r : ℕ) := MvPolynomial (Fin r) ℝ

/-- The product of the differences. -/
def gaps (r : ℕ) : Poly r := ∏ i, ∏ j ∈ Ioi i, (MvPolynomial.X j - MvPolynomial.X i)

theorem gaps_ne (r : ℕ) : gaps r ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun e => (Finset.mem_Ioi.mp hj).ne' (MvPolynomial.X_injective e)

theorem gaps_zero {t : Fin r → ℝ} (h : ¬ Function.Injective t) : MvPolynomial.eval t (gaps r) = 0 := by
  obtain ⟨i, j, e, ne⟩ : ∃ i j, t i = t j ∧ i ≠ j := by
    simpa [Function.Injective] using h
  wlog lt : i < j generalizing i j
  · exact this j i e.symm ne.symm (lt_of_le_of_ne (not_lt.mp lt) ne.symm)
  rw [gaps, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_Ioi.mpr lt) (by simp [e])

theorem gaps_degree (k : Fin r) : (gaps r).degreeOf k + 1 ≤ r := by
  have h1 : (gaps r).degreeOf k ≤ ∑ i : Fin r, ∑ j ∈ Ioi i,
      ((if k = j then 1 else 0) + if k = i then 1 else 0) := by
    refine (MvPolynomial.degreeOf_prod_le _ _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (MvPolynomial.degreeOf_prod_le _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have : (MvPolynomial.X j - MvPolynomial.X i : Poly r) =
        MvPolynomial.X j + MvPolynomial.C (-1) * MvPolynomial.X i := by simp [sub_eq_add_neg]
    rw [this]
    refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.degreeOf_X]; exact Nat.le_add_right _ _
    · refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
      rw [MvPolynomial.degreeOf_X]; exact Nat.le_add_left _ _
  have h2 : ∑ i : Fin r, ∑ j ∈ Ioi i, ((if k = j then 1 else 0) + if k = i then 1 else 0) =
      (Iio k).card + (Ioi k).card := by
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_Ioi, Finset.sum_const,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.mem_univ, if_true]
    congr 1
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1
    ext i; simp
  rw [h2, Fin.card_Iio, Fin.card_Ioi] at h1
  have := k.2
  omega

theorem esymm_degree (n : ℕ) (k : Fin r) : (MvPolynomial.esymm (Fin r) ℝ n).degreeOf k ≤ 1 := by
  rw [MvPolynomial.esymm]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s _ => ?_)
  refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
  simp only [MvPolynomial.degreeOf_X, Finset.sum_ite_eq]
  split_ifs <;> simp

variable (u : Fin r → ℝ) (c : ℝ)

/-- f at the point u + c·(e₁, ..., e_r). -/
def pulled (f : Poly r) : Poly r := MvPolynomial.aeval
  (fun i : Fin r => MvPolynomial.C (u i) + MvPolynomial.C c * MvPolynomial.esymm (Fin r) ℝ (i+1)) f

/-- The point u + c·(e₁(t), ..., e_r(t)). -/
def place (t : Fin r → ℝ) : Fin r → ℝ :=
  fun i => u i + c * MvPolynomial.eval t (MvPolynomial.esymm (Fin r) ℝ (i+1))

theorem pulled_eval (f : Poly r) (t : Fin r → ℝ) :
    MvPolynomial.eval t (pulled u c f) = MvPolynomial.eval (place u c t) f := by
  rw [pulled, ← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext i
  simp [place, MvPolynomial.coe_aeval_eq_eval]

theorem pulled_degree (f : Poly r) (k : Fin r) : (pulled u c f).degreeOf k ≤ f.totalDegree := by
  rw [pulled, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
  refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun i => m i) fun i _ => ?_) ?_
  · refine (MvPolynomial.degreeOf_pow_le _ _ _).trans ?_
    refine (Nat.mul_le_mul_left (m i) ?_).trans (le_of_eq (mul_one _))
    refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.degreeOf_C]; exact zero_le_one
    · exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (esymm_degree _ k)
  · refine le_trans (le_of_eq ?_) (MvPolynomial.le_totalDegree hm)
    exact (Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)).symm

theorem pulled_zero (c0 : c ≠ 0) {f : Poly r} (h : pulled u c f = 0) : f = 0 := by
  let f' : Poly r := MvPolynomial.aeval
    (fun i : Fin r => MvPolynomial.C (u i) + MvPolynomial.C c * MvPolynomial.X i) f
  have e : (MvPolynomial.esymmAlgHom (Fin r) ℝ r f' : Poly r) = pulled u c f := by
    rw [MvPolynomial.esymmAlgHom_apply]
    simp only [f']
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, pulled]
    congr 2
    funext i
    simp
  have z : f' = 0 := MvPolynomial.esymmAlgHom_fin_injective ℝ (le_refl r)
    (Subtype.ext (by rw [e, h, map_zero]; rfl))
  refine MvPolynomial.funext fun y => ?_
  have := congrArg (MvPolynomial.eval fun i => c⁻¹ * (y i - u i)) z
  rw [map_zero] at this ⊢
  rw [← this]
  simp only [f']
  rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext i
  simp [mul_inv_cancel_left₀ c0]

/-- A polynomial in the coordinates that is nonnegative on the cube and vanishes at all lists of
different nodes is zero. -/
theorem nodes_detect {M : ℕ} {f : Poly r} (df : f.totalDegree ≤ 2*M+1) (c0 : c ≠ 0)
    (pos : ∀ t : Fin r → ℝ, (∀ i, |t i| ≤ 1) → 0 ≤ MvPolynomial.eval (place u c t) f)
    (zero : ∀ k : Fin r → ℕ, (∀ i, k i < M+r) → Function.Injective k →
      MvPolynomial.eval (place u c fun i => node (M+r) (k i)) f = 0) : f = 0 := by
  refine pulled_zero u c c0 ?_
  rcases Nat.eq_zero_or_pos r with rfl | r0
  · refine MvPolynomial.funext fun t => ?_
    rw [pulled_eval, map_zero, ← zero Fin.elim0 (fun i => i.elim0) fun i => i.elim0]
    congr 2
  let q := M+r
  have q0 : 0 < q := by omega
  let Q : Poly r := pulled u c f * gaps r^2
  have dQ (k : Fin r) : Q.degreeOf k < 2*q := by
    have h1 := MvPolynomial.degreeOf_mul_le k (pulled u c f) (gaps r^2)
    have h2 := pulled_degree u c f k
    have h3 := MvPolynomial.degreeOf_pow_le k (gaps r) 2
    have h4 := gaps_degree k
    change (pulled u c f * gaps r^2).degreeOf k < 2*(M+r)
    omega
  have evQ (t) : MvPolynomial.eval t Q =
      MvPolynomial.eval (place u c t) f * MvPolynomial.eval t (gaps r)^2 := by
    rw [map_mul, map_pow, pulled_eval]
  obtain ⟨a, ha⟩ := product_rule Q
  have start : total q Q = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [evQ]
    by_cases inj : Function.Injective fun i => node q (k i)
    · rw [zero k (fun i => Finset.mem_range.mp (Fintype.mem_piFinset.mp hk i))
        fun i j e => inj (by simp only [e]), zero_mul]
    · rw [gaps_zero inj]; ring
  have a0 : a = 0 := by rw [← ha q dQ, start, zero_div]
  have van (j : ℕ) (k : Fin r → ℕ) (hk : ∀ i, k i < q*3^j) :
      MvPolynomial.eval (fun i => node (q*3^j) (k i)) Q = 0 := by
    have big : q ≤ q*3^j := Nat.le_mul_of_pos_right _ (by positivity)
    have n0 : ((q*3^j : ℕ):ℝ)^r ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : q*3^j ≠ 0))
    have := ha (q*3^j) fun i => (dQ i).trans_le (by omega)
    rw [a0, div_eq_zero_iff] at this
    have := this.resolve_right n0
    refine (Finset.sum_eq_zero_iff_of_nonneg fun t _ => ?_).mp this k
      (Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (hk i))
    rw [evQ]
    exact mul_nonneg (pos _ fun i => node_bound _ _) (sq_nonneg _)
  have Q0 : Q = 0 := by
    refine MvPolynomial.funext_set (fun _ => nodes q) (fun _ => nodes_infinite q0) fun t ht => ?_
    rw [map_zero]
    choose j k hk e using fun i => ht i (Set.mem_univ i)
    let J := univ.sup j
    choose k' hk' e' using fun i => raise q0 (hk i) (J - j i)
    have eJ (i) : j i + (J - j i) = J := Nat.add_sub_of_le (Finset.le_sup (Finset.mem_univ i))
    simp only [eJ] at hk' e'
    have := van J k' hk'
    rwa [show (fun i => node (q*3^J) (k' i)) = t from funext fun i => by rw [e', ← e]] at this
  exact (mul_eq_zero.mp Q0).resolve_right (pow_ne_zero 2 (gaps_ne r))

/-- Different sets of r numbers have different elementary symmetric functions. -/
theorem sets_differ {S S' : Finset ℝ} (hS : S.card = r) (hS' : S'.card = r)
    (h : ∀ i : Fin r, S.val.esymm (i+1) = S'.val.esymm (i+1)) : S = S' := by
  have all (j : ℕ) (hj : j ≤ r) : S.val.esymm j = S'.val.esymm j := by
    rcases j with _ | j
    · simp [Multiset.esymm]
    · exact h ⟨j, hj⟩
  have e : (S.val.map fun a => Polynomial.X + Polynomial.C a).prod =
      (S'.val.map fun a => Polynomial.X + Polynomial.C a).prod := by
    rw [Multiset.prod_X_add_C_eq_sum_esymm, Multiset.prod_X_add_C_eq_sum_esymm]
    change ∑ j ∈ range (S.card+1), _ * Polynomial.X^(S.card - j) =
      ∑ j ∈ range (S'.card+1), _ * Polynomial.X^(S'.card - j)
    rw [hS, hS']
    exact Finset.sum_congr rfl fun j hj => by
      rw [all j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have root (S : Finset ℝ) (a : ℝ) :
      (S.val.map fun a => Polynomial.X + Polynomial.C a).prod.eval (-a) = 0 ↔ a ∈ S := by
    change (∏ b ∈ S, (Polynomial.X + Polynomial.C b)).eval (-a) = 0 ↔ _
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨b, hb, e⟩
      have : a = b := by simp at e; linarith
      rwa [this]
    · exact fun ha => ⟨a, ha, by simp⟩
  ext a
  rw [← root S, ← root S', e]

theorem place_set (t : Fin r → ℝ) (inj : Function.Injective t) (i : Fin r) :
    place u c t i = u i + c * (univ.image t).val.esymm (i+1) := by
  rw [place, ← MvPolynomial.coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Finset.image_val_of_injOn inj.injOn]

theorem gauss (M : ℕ) {U : Set (Fin r → ℝ)} (hU : IsOpen U) (ne : U.Nonempty) :
    ∃ Ω ⊆ U, IsOpen Ω ∧ ∃ Y : Finset (Fin r → ℝ), Y.card = (M+r).choose r ∧
      (Y : Set (Fin r → ℝ)) ⊆ Ω ∧ ∀ f : Poly r, f.totalDegree ≤ 2*M+1 →
        (∀ z ∈ Ω, 0 ≤ MvPolynomial.eval z f) → (∀ z ∈ Y, MvPolynomial.eval z f = 0) → f = 0 := by
  obtain ⟨u, hu⟩ := ne
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.mp hU u hu
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin r → ℝ) 1).exists_bound_of_continuousOn
    (f := fun t => fun i : Fin r => MvPolynomial.eval t (MvPolynomial.esymm (Fin r) ℝ (i+1)))
    (continuous_pi fun i => MvPolynomial.continuous_eval _).continuousOn
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  let c := ε / (B+1)
  have c0 : 0 < c := by positivity
  have inside (t : Fin r → ℝ) (ht : ∀ i, |t i| ≤ 1) : place u c t ∈ Metric.ball u ε := by
    have h1 := hB t (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ht))
    have h2 : place u c t - u = c • fun i : Fin r =>
        MvPolynomial.eval t (MvPolynomial.esymm (Fin r) ℝ (i+1)) := by
      funext i; simp [place]
    rw [mem_ball_iff_norm, h2, norm_smul, Real.norm_of_nonneg c0.le]
    calc _ ≤ c * B := mul_le_mul_of_nonneg_left h1 c0.le
      _ < c * (B+1) := mul_lt_mul_of_pos_left (by linarith) c0
      _ = ε := by simp only [c]; field_simp
  let A := (range (M+r)).image (node (M+r))
  have cA : A.card = M+r := by
    rw [Finset.card_image_of_injOn fun j hj k hk h => node_inj (Finset.mem_range.mp hj)
      (Finset.mem_range.mp hk) h, Finset.card_range]
  let v (S : Finset ℝ) : Fin r → ℝ := fun i => u i + c * S.val.esymm (i+1)
  have vplace (t : Fin r → ℝ) (inj : Function.Injective t) : place u c t = v (univ.image t) :=
    funext fun i => place_set u c t inj i
  refine ⟨Metric.ball u ε, hε, Metric.isOpen_ball, (A.powersetCard r).image v, ?_, ?_,
    fun f df pos zero => ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_powersetCard, cA]
    intro S hS S' hS' e
    refine sets_differ (Finset.mem_powersetCard.mp hS).2 (Finset.mem_powersetCard.mp hS').2 fun i => ?_
    exact mul_left_cancel₀ c0.ne' (add_left_cancel (congrFun e i))
  · intro z hz
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp hS
    let t : Fin r → ℝ := S.orderEmbOfFin card
    have inj : Function.Injective t := (S.orderEmbOfFin card).injective
    have im : univ.image t = S := by
      refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        exact S.orderEmbOfFin_mem card i
      · rw [Finset.card_image_of_injective _ inj, card, Finset.card_univ, Fintype.card_fin]
    rw [← im, ← vplace t inj]
    refine inside t fun i => ?_
    obtain ⟨k, _, e⟩ := Finset.mem_image.mp (sub (S.orderEmbOfFin_mem card i))
    change |S.orderEmbOfFin card i| ≤ 1
    rw [← e]
    exact node_bound _ _
  · refine nodes_detect u c df c0.ne' (fun t ht => pos _ (inside t ht)) fun k hk inj => zero _ ?_
    have inj' : Function.Injective fun i => node (M+r) (k i) :=
      fun i j e => inj (node_inj (hk i) (hk j) e)
    rw [vplace _ inj']
    refine Finset.mem_image_of_mem v (Finset.mem_powersetCard.mpr ⟨fun a ha => ?_, ?_⟩)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (hk i))
    · rw [Finset.card_image_of_injective _ inj', Finset.card_univ, Fintype.card_fin]

end FiniteMath.LostGauss
