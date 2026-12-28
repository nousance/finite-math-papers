module

public import Review.LostNearProof.Grid
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-!
# A nonnegative polynomial with many zeros
-/

noncomputable section
open Finset
open scoped Classical Topology Matrix
namespace FiniteMath.LostRandom

variable {r : ℕ}

theorem line_poly (Q : Poly r) (x v : Fin r → ℝ) :
    ∃ p : Polynomial ℝ, ∀ t, p.eval t = MvPolynomial.eval (x + t • v) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ := hq
    exact ⟨p' + q', by simp [hp, hq]⟩
  | mul_X p j hp =>
    obtain ⟨p', hp⟩ := hp
    exact ⟨p' * (Polynomial.C (x j) + Polynomial.X * Polynomial.C (v j)), fun t => by
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, hp,
        map_mul, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]⟩

/-- A + tB vanishes to second order in t along a line. -/
theorem second_order (A B : Poly r) (x v : Fin r → ℝ) (hA : MvPolynomial.eval x A = 0)
    (hB : ∑ i, v i * MvPolynomial.eval x (MvPolynomial.pderiv i A) + MvPolynomial.eval x B = 0) :
    ∃ s : Polynomial ℝ, ∀ t, MvPolynomial.eval (x + t • v) A + t * MvPolynomial.eval (x + t • v) B =
      t^2 * s.eval t := by
  obtain ⟨p, hp⟩ := line_poly A x v
  obtain ⟨q, hq⟩ := line_poly B x v
  let u := p + Polynomial.X * q
  have u0 : u.coeff 0 = 0 := by
    have := hp 0
    simp only [zero_smul, add_zero, hA] at this
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [u, this]
  have u1 : u.coeff 1 = 0 := by
    have h1 : p.derivative.eval 0 = ∑ i, v i * MvPolynomial.eval x (MvPolynomial.pderiv i A) := by
      have e := line_deriv A x v 0
      rw [← funext hp] at e
      have := (p.hasDerivAt 0).unique e
      simpa using this
    have h2 : p.derivative.eval 0 = p.coeff 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp
    have h3 : q.coeff 0 = MvPolynomial.eval x B := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hq]
      simp
    have : u.coeff 1 = p.coeff 1 + q.coeff 0 := by
      simp [u, Polynomial.coeff_X_mul]
    rw [this, h3, ← h2, h1, hB]
  obtain ⟨s, hs⟩ := (Polynomial.X_pow_dvd_iff (n := 2)).mpr fun d hd => by
    interval_cases d
    · exact u0
    · exact u1
  refine ⟨s, fun t => ?_⟩
  rw [← hp, ← hq]
  have := congrArg (Polynomial.eval t) hs
  simpa [u] using this

abbrev Left (r n : ℕ) := {q : Fin r → ℕ // inX n q}

theorem remaining_finite (n : ℕ) : Finite (Left r n) := by
  refine (Set.finite_coe_iff (s := {q : Fin r → ℕ | inX n q})).mpr ?_
  refine Set.Finite.subset (Set.Finite.pi' fun _ : Fin r => Set.finite_Iic n) fun q hq i => ?_
  have := inX_bound hq i
  exact Set.mem_Iic.mpr (by omega)

instance (r n : ℕ) : Fintype (Left r n) :=
  @Fintype.ofFinite _ (remaining_finite n)

abbrev upto (r n : ℕ) : Submodule ℝ (Poly r) := MvPolynomial.restrictTotalDegree (Fin r) ℝ n

/-- Far away the polynomial with coefficient one dominates when the others are small. -/
theorem far_pos {ι : Type*} [Fintype ι] (P : Option ι → Poly r) {n : ℕ} (dP : ∀ o, P o ∈ upto r n)
    {R : ℝ} (R1 : 1 ≤ R) (hR : ∀ z, R ≤ ‖z‖ → (‖z‖/2)^n ≤ MvPolynomial.eval z (P none)) :
    ∀ᶠ d in 𝓝 (0 : ι → ℝ), ∀ z, R ≤ ‖z‖ →
      0 < MvPolynomial.eval z (comb P fun o => o.elim 1 d) := by
  choose C C0 hC using fun o => growth ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp (dP o))
  have k : Continuous fun d : ι → ℝ => ∑ o, |d o| * C (some o) := by fun_prop
  have k0 : ∑ o, |(0 : ι → ℝ) o| * C (some o) < (1/2:ℝ)^n := by
    simp only [Pi.zero_apply, abs_zero, zero_mul, Finset.sum_const_zero]; positivity
  filter_upwards [k.continuousAt.eventually (gt_mem_nhds k0)] with d ht z hz
  have z1 := R1.trans hz
  rw [comb_eval, Fintype.sum_option]
  simp only [Option.elim, one_mul]
  have h1 : -(∑ o, |d o| * C (some o)) * ‖z‖^n ≤ ∑ o, d o * MvPolynomial.eval z (P (some o)) := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun o _ => ?_
    have h2 := abs_le.mp (le_of_eq_of_le (abs_mul (d o) (MvPolynomial.eval z (P (some o))))
      (mul_le_mul_of_nonneg_left (hC (some o) z z1) (abs_nonneg _)))
    rw [mul_assoc]; exact h2.1
  have h3 : (‖z‖/2)^n = (1/2:ℝ)^n * ‖z‖^n := by rw [← mul_pow]; ring_nf
  have h4 := hR z hz
  rw [h3] at h4
  have h5 : 0 < ((1/2:ℝ)^n - ∑ o, |d o| * C (some o)) * ‖z‖^n :=
    mul_pos (sub_pos.mpr ht) (pow_pos (by linarith) n)
  linarith

theorem near_pos {ι : Type*} [Fintype ι] (P : ι → Poly r) {c₀ : ι → ℝ} {x : Fin r → ℝ}
    (h : 0 < MvPolynomial.eval x (comb P c₀)) :
    ∃ ε > 0, ∀ᶠ c in 𝓝 c₀, ∀ z ∈ Metric.ball x ε, 0 < MvPolynomial.eval z (comb P c) := by
  have : ∀ᶠ p : (ι → ℝ) × (Fin r → ℝ) in 𝓝 (c₀, x), 0 < MvPolynomial.eval p.2 (comb P p.1) :=
    (comb_cont P).continuousAt.eventually (lt_mem_nhds h)
  rw [nhds_prod_eq] at this
  obtain ⟨A, hA, B, hB, h⟩ := Filter.eventually_prod_iff.mp this
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.mp hB
  exact ⟨ε, ε0, hA.mono fun c hc z hz => h hc (hε z hz)⟩

theorem many_grid {κ : ℕ} {α : Fin r → ℕ → ℝ} (hα : ∀ i, StrictMono (α i))
    {U : Set (Fin r → ℝ)} (hU : IsOpen U) (inU : ∀ q : Fin r → ℕ, (∀ i, q i < κ) → spot α q ∈ U) :
    ∃ f : Poly r, f.totalDegree ≤ 2*κ ∧ ∃ y : Left r (2*κ) → Fin r → ℝ,
      Function.Injective y ∧ (∀ j, y j ∈ U) ∧ (∀ z, 0 ≤ MvPolynomial.eval z f) ∧
      (∀ z, MvPolynomial.eval z f = 0 ↔ ∃ j, z = y j) ∧
      (∀ j v, v ≠ 0 → 0 < bend f (y j) v) ∧ ∀ a, ∃ Q ∈ upto r (2*κ), tip y Q = a := by
  have lt (j : Left r (2*κ)) (i) : j.1 i < κ := by have := inX_bound j.2 i; omega
  have αi (i) : Function.Injective (α i) := (hα i).injective
  let f0 := full α κ
  let g := extra α (2*κ)
  let x (j : Left r (2*κ)) := spot α j.1
  let v (j : Left r (2*κ)) (i : Fin r) : ℝ := -(MvPolynomial.eval (x j) (MvPolynomial.pderiv i g) / slope α κ j.1 i)
  let y (t : ℝ) (j : Left r (2*κ)) : Fin r → ℝ := x j + t • v j
  have cy : Continuous y := by
    refine continuous_pi fun j => ?_
    simp only [y]
    fun_prop
  have y0 : y 0 = x := by funext j; simp [y]
  -- values and derivatives of f0 + t g
  have sec (k : Left r (2*κ) × Option (Fin r)) : ∃ s : Polynomial ℝ, ∀ t,
      tip (y t) f0 k + t * tip (y t) g k = t^2 * s.eval t := by
    obtain ⟨j, o⟩ := k
    cases o with
    | none =>
      refine second_order f0 g (x j) (v j) (full_spot α κ j.1 (lt j)) ?_
      rw [Finset.sum_eq_zero fun i _ => by rw [full_first α κ j.1 (lt j), mul_zero], zero_add]
      exact extra_zero α j.2
    | some i =>
      refine second_order (MvPolynomial.pderiv i f0) (MvPolynomial.pderiv i g) (x j) (v j)
        (full_first α κ j.1 (lt j) i) ?_
      have (k : Fin r) := full_second α κ j.1 (lt j) i k
      simp only [f0, x, this, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have := (slope_pos α κ αi j.1 i).ne'
      simp only [v, x]
      field_simp
      ring
  choose s hs using sec
  have ind (a) : ∃ Q ∈ upto r (2*κ), tip x Q = a := by
    obtain ⟨Q, dQ, hQ⟩ := grid α hα (2*κ) (fun q => if h : inX (2*κ) q then a (⟨q, h⟩, none) else 0)
      fun q i => if h : inX (2*κ) q then a (⟨q, h⟩, some i) else 0
    refine ⟨Q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr dQ, funext fun ⟨j, o⟩ => ?_⟩
    have := hQ j.1 j.2
    simp only [j.2, dite_true] at this
    cases o with
    | none => exact this.1
    | some i => exact this.2 i
  obtain ⟨b, hb, N, cN, hN⟩ := correct (upto r (2*κ)) ind
  let σ (t : ℝ) (k : Left r (2*κ) × Option (Fin r)) : ℝ := (s k).eval t
  let δ (t : ℝ) : Left r (2*κ) × Option (Fin r) → ℝ := N (y t) *ᵥ σ t
  have cδ (k) : ContinuousAt (fun t => δ t k) 0 := by
    simp only [δ, Matrix.mulVec, dotProduct]
    refine tendsto_finsetSum _ fun l _ => ContinuousAt.mul ?_ ?_
    · have : ContinuousAt (fun t => N (y t)) 0 :=
        ContinuousAt.comp (f := y) (g := N) (by rw [y0]; exact cN) cy.continuousAt
      exact ((continuous_apply l).comp (continuous_apply k)).continuousAt.comp this
    · exact (Polynomial.continuous (s l)).continuousAt
  let P : Option (Option (Left r (2*κ) × Option (Fin r))) → Poly r := fun o => o.elim f0 fun o => o.elim g b
  let c (t : ℝ) : Option (Option (Left r (2*κ) × Option (Fin r))) → ℝ :=
    fun o => o.elim 1 fun o => o.elim t fun k => -(t^2 * δ t k)
  let e (t : ℝ) : Option (Option (Left r (2*κ) × Option (Fin r))) → ℝ :=
    fun o => o.elim 0 fun o => o.elim 1 fun k => -(t * δ t k)
  have cc : ContinuousAt c 0 := by
    refine continuousAt_pi.mpr fun o => ?_
    rcases o with _ | _ | k
    · exact continuousAt_const
    · exact continuousAt_id
    · exact ((continuousAt_id.pow 2).mul (cδ k)).neg
  have ce : ContinuousAt e 0 := by
    refine continuousAt_pi.mpr fun o => ?_
    rcases o with _ | _ | k
    · exact continuousAt_const
    · exact continuousAt_const
    · exact (continuousAt_id.mul (cδ k)).neg
  have c0 : comb P (c 0) = f0 := by simp [comb, Fintype.sum_option, P, c]
  have e0 : comb P (e 0) = g := by simp [comb, Fintype.sum_option, P, e]
  have dP (o) : P o ∈ upto r (2*κ) := by
    rcases o with _ | _ | k
    · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (full_degree α κ)
    · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (extra_degree α _)
    · exact hb k
  have ce_eval (t : ℝ) (z) : MvPolynomial.eval z (comb P (c t)) =
      MvPolynomial.eval z f0 + t * MvPolynomial.eval z (comb P (e t)) := by
    simp only [comb_eval, Fintype.sum_option, P, c, e, Option.elim, one_mul, zero_mul, zero_add,
      mul_add, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun k _ => by ring
  -- the jets of the corrected polynomial vanish
  have ty : Filter.Tendsto y (𝓝 0) (𝓝 x) := by rw [← y0]; exact cy.continuousAt
  have jets : ∀ᶠ t in 𝓝 (0:ℝ), tip (y t) (comb P (c t)) = 0 := by
    filter_upwards [ty.eventually hN] with t ht
    funext k
    have h1 := congrFun (ht (σ t)) k
    rw [tip_comb, Finset.sum_apply] at h1
    rw [tip_comb, Finset.sum_apply]
    simp only [Fintype.sum_option, P, c, Option.elim, Pi.smul_apply, smul_eq_mul, one_mul,
      Pi.zero_apply] at h1 ⊢
    rw [← add_assoc, hs]
    have : ∑ l, -(t^2 * δ t l) * tip (y t) (b l) k = -(t^2 * σ t k) := by
      rw [← h1, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by simp only [δ]; ring
    rw [this]
    simp [σ]
  let W (t : ℝ) (z : Fin r → ℝ) : Prop :=
    0 < MvPolynomial.eval z (comb P (c t)) ∨ ∃ j, z = y t j
  have low : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have bow (q : Fin r → Fin κ) : ∃ ρ > 0, ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ z ∈ Metric.ball (spot α fun i => q i) ρ, W t z := by
    by_cases hq : inX (2*κ) fun i => (q i : ℕ)
    · let j : Left r (2*κ) := ⟨_, hq⟩
      obtain ⟨ε, ε0, hε⟩ := bowl_near P (c₀ := c 0) (x := x j)
        (by rw [c0]; exact full_bend α κ αi j.1 (lt j))
      refine ⟨ε, ε0, low ?_⟩
      have inb : ∀ᶠ t in 𝓝 (0:ℝ), y t j ∈ Metric.ball (x j) ε :=
        (((continuous_apply j).tendsto x).comp ty).eventually (Metric.ball_mem_nhds _ ε0)
      filter_upwards [cc.eventually (hε ε le_rfl), jets, inb] with t h1 h2 h3 z hz
      by_cases k : z = y t j
      · exact .inr ⟨j, k⟩
      · exact .inl (h1.2 (y t j) h3 (congrFun h2 (j, none)) (fun i => congrFun h2 (j, some i)) z hz k)
    · have pos : 0 < MvPolynomial.eval (spot α fun i => (q i : ℕ)) (comb P (e 0)) := by
        rw [e0]; exact extra_pos α hα hq
      obtain ⟨ε, ε0, hε⟩ := near_pos P pos
      refine ⟨ε, ε0, ?_⟩
      filter_upwards [low (ce.eventually hε), self_mem_nhdsWithin] with t h1 t0 z hz
      left
      rw [ce_eval]
      exact add_pos_of_nonneg_of_pos (full_nonneg α κ z) (mul_pos t0 (h1 z hz))
  choose ρ ρ0 hρ using bow
  -- far away the first polynomial dominates
  obtain ⟨R, R1, hR⟩ := full_growth α κ
  have far : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, R ≤ ‖z‖ → 0 < MvPolynomial.eval z (comb P (c t)) := by
    have k : Filter.Tendsto (fun t o => c t (some o)) (𝓝 0) (𝓝 0) := by
      have k0 : (fun o => c 0 (some o)) = 0 := by funext o; cases o <;> simp [c]
      rw [← k0]
      exact tendsto_pi_nhds.mpr fun o => (continuous_apply (some o)).continuousAt.comp cc
    refine (k.eventually (far_pos P dP R1 hR)).mono fun t ht z hz => ?_
    have := ht z hz
    rwa [show (fun o : Option (Option (Left r (2*κ) × Option (Fin r))) =>
      o.elim 1 fun o => c t (some o)) = c t from funext fun o => by cases o <;> rfl] at this
  let K : Set (Fin r → ℝ) := Metric.closedBall 0 R \
    ⋃ q : Fin r → Fin κ, Metric.ball (spot α fun i => q i) (ρ q)
  have hK : IsCompact K := (isCompact_closedBall 0 R).diff (isOpen_iUnion fun _ => Metric.isOpen_ball)
  have hK0 : ∀ z ∈ K, 0 < MvPolynomial.eval z (comb P (c 0)) := by
    rintro z ⟨_, nz⟩
    rw [c0]
    refine lt_of_le_of_ne (full_nonneg α κ z) fun e => nz ?_
    obtain ⟨q, rfl⟩ := full_zero α κ z e.symm
    exact Set.mem_iUnion.mpr ⟨q, Metric.mem_ball_self (ρ0 q)⟩
  have all : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z, W t z := by
    filter_upwards [low (cc.eventually (away P hK hK0)), low far, Filter.eventually_all.mpr hρ]
      with t h1 h2 h3 z
    by_cases k : R ≤ ‖z‖
    · exact .inl (h2 z k)
    · by_cases m : z ∈ K
      · exact .inl (h1 z m)
      · have : z ∈ ⋃ q : Fin r → Fin κ, Metric.ball (spot α fun i => q i) (ρ q) := by
          by_contra n
          exact m ⟨mem_closedBall_zero_iff.mpr (not_le.mp k).le, n⟩
        obtain ⟨q, hq⟩ := Set.mem_iUnion.mp this
        exact h3 q z hq
  have bends : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j : Left r (2*κ), ∀ v, v ≠ 0 → 0 < bend (comb P (c t)) (y t j) v := by
    refine Filter.eventually_all.mpr fun j => ?_
    have h := bend_near P (c₀ := c 0) (x := x j) (by rw [c0]; exact full_bend α κ αi j.1 (lt j))
    have : Filter.Tendsto (fun t => (c t, y t j)) (𝓝 0) (𝓝 (c 0, x j)) :=
      Filter.Tendsto.prodMk_nhds cc (((continuous_apply j).tendsto x).comp ty)
    exact this.eventually h
  have inside : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j : Left r (2*κ), y t j ∈ U := Filter.eventually_all.mpr fun j =>
    (((continuous_apply j).tendsto x).comp ty).eventually (hU.mem_nhds (inU j.1 (lt j)))
  have sep : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j j' : Left r (2*κ), j ≠ j' → y t j ≠ y t j' := by
    refine Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun j' => ?_
    by_cases k : j = j'
    · exact Filter.Eventually.of_forall fun _ h => absurd k h
    · have ne : x j ≠ x j' := fun h => k (Subtype.ext (funext fun i => αi i (congrFun h i)))
      have h1 := ((continuous_apply j).tendsto x).comp ty
      have h2 := ((continuous_apply j').tendsto x).comp ty
      exact ((h1.prodMk_nhds h2).eventually (isClosed_diagonal.isOpen_compl.mem_nhds ne)).mono
        fun _ h _ => h
  obtain ⟨t, h1, h2, h3, h4, h5, h6⟩ := (all.and ((jets.filter_mono low).and
    ((bends.filter_mono low).and ((inside.filter_mono low).and ((sep.filter_mono low).and
      ((ty.eventually hN).filter_mono low)))))).exists
  have z0 (j) : MvPolynomial.eval (y t j) (comb P (c t)) = 0 := congrFun h2 (j, none)
  refine ⟨comb P (c t), (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (comb_mem _ dP _), y t,
    fun j j' h => by by_contra k; exact h5 j j' k h, h4, fun z => ?_, fun z => ⟨fun h => ?_, ?_⟩, h3,
    fun a => ⟨_, comb_mem _ hb _, h6 a⟩⟩
  · rcases h1 z with h | ⟨j, rfl⟩
    · exact h.le
    · rw [z0]
  · exact (h1 z).resolve_left (by rw [h]; exact lt_irrefl _)
  · rintro ⟨j, rfl⟩
    exact z0 j

end FiniteMath.LostRandom
