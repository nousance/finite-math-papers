module

public import Review.LostTypicalProof.Low
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.ENat.Lattice

@[expose] public section

/-!
# Group sizes that identify a given mixture
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology
namespace FiniteMath.LostTypical
open LostTypes

variable {r : ℕ}

theorem all_separate {ι : Type*} [Fintype ι] (G : Subgroup (Equiv.Perm ι)) (x y : Types G)
    (h : x ≠ y) : ∃ f : C(Types G, ℝ), f x ≠ f y := by
  obtain ⟨p, rfl⟩ := typeOf_surjective G x
  obtain ⟨q, rfl⟩ := typeOf_surjective G y
  obtain ⟨P, iP, nP⟩ := invariant_separates G p.1 q.1
    fun ⟨σ, hσ, k⟩ => h (Quotient.sound ⟨σ, hσ, k⟩)
  obtain ⟨f, _, ef⟩ := poly_shown G P iP
  exact ⟨f, by rwa [ef, ef]⟩

instance {ι : Type*} [Fintype ι] (G : Subgroup (Equiv.Perm ι)) : T2Space (Types G) := by
  refine ⟨fun x y h => ?_⟩
  obtain ⟨f, hf⟩ := all_separate G x y h
  obtain ⟨u, v, hu, hv, xu, yv, d⟩ := t2_separation hf
  exact ⟨f ⁻¹' u, f ⁻¹' v, hu.preimage f.continuous, hv.preimage f.continuous, xu, yv,
    d.preimage f⟩

instance {ι : Type*} [Fintype ι] (G : Subgroup (Equiv.Perm ι)) :
    MeasurableSingletonClass (Types G) := ⟨fun x => isClosed_singleton.measurableSet⟩

theorem identifies_iff {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)} {n : ℕ}
    {μ : Measure (Types G)} [IsProbabilityMeasure μ] : identifies G n μ ↔
      ∀ ν : Measure (Types G), IsProbabilityMeasure ν →
        (∀ f ∈ shown G n, ∫ t, f t ∂ν = ∫ t, f t ∂μ) → ν = μ := by
  constructor
  · intro h ν hν k
    exact h ν hν ((reports_iff G n ν μ).mpr k)
  · intro h ν hν k
    exact h ν hν ((reports_iff G n ν μ).mp k)

theorem identifies_mono {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)} {m n : ℕ}
    {μ : Measure (Types G)} [IsProbabilityMeasure μ] (hmn : m ≤ n) (h : identifies G m μ) :
    identifies G n μ := by
  rw [identifies_iff] at h ⊢
  exact fun ν hν k => h ν hν fun f hf => k f ((shown_report G).mono hmn hf)

/-- The least group size that identifies the mixture. -/
def size {ι : Type*} [Fintype ι] (G : Subgroup (Equiv.Perm ι)) (μ : Measure (Types G)) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : identifies G n μ), (n : ℕ∞)

theorem size_le {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)} {n : ℕ}
    {μ : Measure (Types G)} (h : identifies G n μ) : size G μ ≤ n := iInf₂_le n h

theorem lt_size {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)} {n : ℕ}
    {μ : Measure (Types G)} [IsProbabilityMeasure μ] (h : ¬ identifies G n μ) :
    (n:ℕ∞) < size G μ := by
  have : ((n+1 : ℕ) : ℕ∞) ≤ size G μ := by
    refine le_iInf₂ fun m hm => ?_
    refine Nat.cast_le.mpr ?_
    by_contra k
    exact h (identifies_mono (by omega) hm)
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) this

variable {h : ℕ}

/-- The mixture with weight w i at the type of p i. -/
def blend {ι : Type*} [Fintype ι] (G : Subgroup (Equiv.Perm ι)) (p : Fin h → Simplex ι)
    (w : Fin h → ℝ) : Measure (Types G) := mix (fun i => typeOf G (p i)) w

theorem upper {n : ℕ} (p : Fin h → Simplex (Fin (r+1))) {w : Fin h → ℝ} (hw : ∀ i, 0 < w i)
    (tw : ∑ i, w i = 1) {F : (Fin r → ℝ) → ℝ} (hF : F ∈ low r n)
    (pos : ∀ q : Simplex (Fin (r+1)), 0 ≤ F (place q.1))
    (zero : ∀ q : Simplex (Fin (r+1)), F (place q.1) = 0 ↔ ∃ i, place q.1 = place (p i).1)
    (sep : ∀ i, ∃ g ∈ low r n, g (place (p i).1) = 1 ∧
      ∀ j, place (p j).1 ≠ place (p i).1 → g (place (p j).1) = 0) :
    identifies ⊤ n (blend ⊤ p w) := by
  have : IsProbabilityMeasure (blend ⊤ p w) := mix_law _ hw tw
  refine identifies_iff.mpr fun ν hν k => ?_
  obtain ⟨f, hf, ef⟩ := low_shown hF
  refine identified (fun i => typeOf ⊤ (p i)) hw tw hf (fun t => ?_) (fun t => ?_) (fun i => ?_) k
  · obtain ⟨q, rfl⟩ := typeOf_surjective _ t
    rw [ef]; exact pos q
  · obtain ⟨q, rfl⟩ := typeOf_surjective _ t
    rw [ef, zero]
    exact exists_congr fun i => ⟨place_inj, place_type⟩
  · obtain ⟨g, hg, g1, g0⟩ := sep i
    obtain ⟨g', hg', eg⟩ := low_shown hg
    refine ⟨g', hg', by rw [eg, g1], fun j hj => ?_⟩
    rw [eg]
    exact g0 j fun k => hj (place_inj k)

theorem lower {n : ℕ} (p : Fin h → Simplex (Fin (r+1))) {w : Fin h → ℝ} (hw : ∀ i, 0 < w i)
    (tw : ∑ i, w i = 1) (C : Set (Simplex (Fin (r+1)))) (hC : ∀ i, p i ∈ C)
    (H : ∀ g ∈ low r n, (∀ q ∈ C, 0 ≤ g (place q.1)) → (∀ i, g (place (p i).1) = 0) →
      ∀ q ∈ C, g (place q.1) = 0)
    {z : Simplex (Fin (r+1))} (hz : z ∈ C) (nz : ∀ i, place z.1 ≠ place (p i).1) :
    ¬ identifies ⊤ n (blend ⊤ p w) := by
  have : IsProbabilityMeasure (blend ⊤ p w) := mix_law _ hw tw
  intro k
  rw [identifies_iff] at k
  have fin := (shown_report (⊤ : Subgroup (Equiv.Perm (Fin (r+1))))).finite n
  obtain ⟨ν, hν, ne, e⟩ := confused (A := shown ⊤ n)
    ((shown_report ⊤).mono (Nat.zero_le n) (shown_report ⊤).one) (typeOf ⊤ '' C)
    (fun i => typeOf ⊤ (p i)) (fun i => ⟨p i, hC i, rfl⟩) hw tw (by
      rintro f hf h1 h2 _ ⟨q, hq, rfl⟩
      obtain ⟨g, hg, eg⟩ := shown_low hf
      rw [eg]
      exact H g hg (fun q hq => by rw [← eg]; exact h1 _ ⟨q, hq, rfl⟩)
        (fun i => by rw [← eg]; exact h2 i) q hq) ⟨z, hz, rfl⟩ fun i hi => nz i (place_type hi)
  exact ne (k ν hν e)

/-- One coordinate with different values at the types separates them linearly. -/
theorem separate_by (i : Fin r) {n : ℕ} (hn : (h-1) * (i+2) ≤ n) (u : Fin h → Fin r → ℝ)
    (inj : Function.Injective fun j => u j i) (j : Fin h) :
    ∃ g ∈ low r n, g (u j) = 1 ∧ ∀ k, u k ≠ u j → g (u k) = 0 := by
  let q := Lagrange.basis univ (fun j => u j i) j
  refine ⟨fun e => q.eval (e i), low_mono ?_ (low_poly i q), ?_, fun k hk => ?_⟩
  · have : q.natDegree = h - 1 := by
      have := Lagrange.natDegree_basis (s := univ) (v := fun j => u j i) inj.injOn (Finset.mem_univ j)
      simpa using this
    rw [this]; exact hn
  · exact Lagrange.eval_basis_self inj.injOn (Finset.mem_univ j)
  · have ne : j ≠ k := fun e => hk (by rw [e])
    exact Lagrange.eval_basis_of_ne (v := fun j => u j i) ne (Finset.mem_univ k)

/-- Part 2 of Theorem 6.1 when the values of e₂ are different. -/
theorem interpolate (hr : 1 ≤ r) (hh : 1 ≤ h) (p : Fin h → Simplex (Fin (r+1))) {w : Fin h → ℝ}
    (hw : ∀ i, 0 < w i) (tw : ∑ i, w i = 1)
    (inj : Function.Injective fun j => place (p j).1 ⟨0, hr⟩) :
    identifies ⊤ (max (4*h) (2*(r+1))) (blend ⊤ p w) := by
  let o : Fin r := ⟨0, hr⟩
  let u (j : Fin h) : ℝ := place (p j).1 o
  let q (i : Fin r) : Polynomial ℝ := Lagrange.interpolate univ u fun j => place (p j).1 i
  have hq (i : Fin r) (j : Fin h) : (q i).eval (u j) = place (p j).1 i :=
    Lagrange.eval_interpolate_at_node _ inj.injOn (Finset.mem_univ j)
  have dq (i : Fin r) : (q i).natDegree ≤ h - 1 := by
    have := Lagrange.degree_interpolate_le (s := univ) (v := u) (fun j => place (p j).1 i) inj.injOn
    refine Polynomial.natDegree_le_of_degree_le ?_
    rwa [Finset.card_univ, Fintype.card_fin] at this
  set n := max (4*h) (2*(r+1)) with hn
  let F : (Fin r → ℝ) → ℝ := fun e => ∏ j, (e o - u j)^2 + ∑ i, (e i - (q i).eval (e o))^2
  have hF : F ∈ low r n := by
    refine (low r n).add_mem (x := fun e => ∏ j, (e o - u j)^2)
      (y := fun e => ∑ i, (e i - (q i).eval (e o))^2) ?_ (low_sum _ fun i _ => ?_)
    · refine low_mono ?_ (low_prod univ (n := fun _ => 2*2) fun j _ => low_pow
        ((low r 2).sub_mem (low_coord o) (low_const 2 (u j))) 2)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    · have le1 : (i:ℕ)+2 ≤ n/2 := by have := i.2; omega
      have le2 : (q i).natDegree * ((o:ℕ)+2) ≤ n/2 := by
        have := dq i
        simp only [o]; omega
      exact low_mono (by omega) (low_pow ((low r (n/2)).sub_mem (low_mono le1 (low_coord i))
        (low_mono le2 (low_poly o (q i)))) 2)
  refine upper p hw tw hF (fun q => ?_) (fun z => ?_) (fun j => ?_)
  · exact add_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have a : 0 ≤ ∏ j, (place z.1 o - u j)^2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
    have c : 0 ≤ ∑ i, (place z.1 i - (q i).eval (place z.1 o))^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    constructor
    · intro k
      have a0 : ∏ j, (place z.1 o - u j)^2 = 0 := by linarith
      have c0 : ∑ i, (place z.1 i - (q i).eval (place z.1 o))^2 = 0 := by linarith
      obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp a0
      have hj' : place z.1 o = u j := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hj)
      refine ⟨j, funext fun i => ?_⟩
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp c0 i (Finset.mem_univ i)
      rw [sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this), hj', hq]
    · rintro ⟨j, hj⟩
      simp only [F, hj]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [u]), zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [show place (p j).1 o = u j from rfl, hq]
      simp
  · refine separate_by o ?_ (fun j => place (p j).1) inj j
    simp only [o]; omega

/-- Along the last coordinate a polynomial of weight below 2b is affine. -/
theorem affine_last {n : ℕ} (hr : 1 ≤ r) (hn : n < 2*(r+1)) {g : (Fin r → ℝ) → ℝ} (hg : g ∈ low r n)
    (e : Fin r → ℝ) : ∃ a c : ℝ, ∀ t, g (Function.update e ⟨r-1, by omega⟩ t) = a + c * t := by
  obtain ⟨Q, hQ, eQ⟩ := hg
  let l : Fin r := ⟨r-1, by omega⟩
  have mono (m : Fin r →₀ ℕ) (hm : m ∈ Q.support) : ∃ a c : ℝ, ∀ t,
      Q.coeff m * ∏ i, (Function.update e l t) i ^ m i = a + c * t := by
    have h1 : m l * (r+1) ≤ mass m := by
      have := Finset.single_le_sum (f := fun i : Fin r => m i * ((i:ℕ)+2)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)
      refine le_trans (le_of_eq ?_) this
      simp only [l]
      congr 1; omega
    have h2 : m l ≤ 1 := by
      by_contra k
      have : 2 * (r+1) ≤ m l * (r+1) := Nat.mul_le_mul_right _ (by omega)
      have := hQ m hm
      omega
    have h3 (t : ℝ) : ∏ i, (Function.update e l t) i ^ m i = t ^ m l * ∏ i ∈ univ.erase l, e i ^ m i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    set s := ∏ i ∈ univ.erase l, e i ^ m i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with k | k
    · exact ⟨Q.coeff m * s, 0, fun t => by rw [h3, k]; ring⟩
    · exact ⟨0, Q.coeff m * s, fun t => by rw [h3, k]; ring⟩
  choose! a c hac using mono
  refine ⟨∑ m ∈ Q.support, a m, ∑ m ∈ Q.support, c m, fun t => ?_⟩
  rw [eQ, MvPolynomial.eval_eq', Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m hm => hac m hm t

/-- Part 3 of Theorem 6.1 when one type is interior. -/
theorem split_atom (hr : 1 ≤ r) (p : Fin h → Simplex (Fin (r+1))) {w : Fin h → ℝ}
    (hw : ∀ i, 0 < w i) (tw : ∑ i, w i = 1) (j : Fin h) (inj : Function.Injective (p j).1)
    (pos : ∀ i, 0 < (p j).1 i) {n : ℕ} (hn : n < 2*(r+1)) :
    ¬ identifies ⊤ n (blend ⊤ p w) := by
  let l : Fin r := ⟨r-1, by omega⟩
  let x := place (p j).1
  let y (t : ℝ) : Fin r → ℝ := Function.update x l (x l + t)
  have cy : Continuous y := by
    refine continuous_pi fun i => ?_
    by_cases k : i = l
    · subst k; simp only [y, Function.update_self]; fun_prop
    · simp only [y, Function.update_of_ne k]; fun_prop
  have y0 : y 0 = x := by simp [y]
  have yinj : Function.Injective y := fun s t h => by
    have := congrFun h l
    simpa [y] using this
  have near : ∀ᶠ t in 𝓝 (0:ℝ), ∃ q : Simplex (Fin (r+1)), place q.1 = y t :=
    (cy.tendsto 0).eventually (by rw [y0]; exact place_nearby (p j) inj pos)
  have near' : ∀ᶠ t in 𝓝 (0:ℝ), ∃ q : Simplex (Fin (r+1)), place q.1 = y (-t) := by
    have := (continuous_neg (G := ℝ)).tendsto 0
    rw [neg_zero] at this
    exact this.eventually near
  have avoid : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, y t ≠ place (p i).1 := by
    refine Filter.eventually_all.mpr fun i => ?_
    by_cases k : ∃ s, y s = place (p i).1
    · obtain ⟨s, hs⟩ := k
      rcases le_or_gt s 0 with s0 | s0
      · filter_upwards [self_mem_nhdsWithin] with t ht e
        have : t = s := yinj (e.trans hs.symm)
        exact absurd (this ▸ ht : (0:ℝ) < s) (not_lt.mpr s0)
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds s0)] with t ht e
        have : t = s := yinj (e.trans hs.symm)
        exact absurd (this ▸ ht : s < s) (lt_irrefl _)
    · exact Filter.Eventually.of_forall fun t ht => k ⟨t, ht⟩
  obtain ⟨t, ⟨q, hq⟩, ⟨q', hq'⟩, av⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
    ((near'.filter_mono nhdsWithin_le_nhds).and avoid)).exists
  refine lower p hw tw (Set.range p ∪ {q, q'}) (fun i => .inl ⟨i, rfl⟩) ?_ (z := q) (by simp)
    fun i => by rw [hq]; exact av i
  intro g hg h1 h2
  obtain ⟨a, c, hac⟩ := affine_last hr hn hg x
  have e0 : g x = a + c * x l := by rw [← hac, Function.update_eq_self]
  have e1 : g (place q.1) = a + c * (x l + t) := by rw [hq]; exact hac _
  have e2 : g (place q'.1) = a + c * (x l + -t) := by rw [hq']; exact hac _
  have g0 : g x = 0 := h2 j
  have n1 := h1 q (by simp)
  have n2 := h1 q' (by simp)
  rintro z (⟨i, rfl⟩ | rfl | rfl)
  · exact h2 i
  · linarith
  · linarith

end FiniteMath.LostTypical
