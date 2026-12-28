module

public import Review.BlocksErrorProof.First
public import Review.BlocksErrorProof.Norm
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Order.Chebyshev

set_option linter.unusedSectionVars false
@[expose] public section

/-! # From short groups to long ones -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι] {μ ν : Measure (ι → ℝ)}

/-- The signs of the differences of moments, as a functional on polynomials. -/
def signs (μ ν : Measure (ι → ℝ)) : MvPolynomial ι ℝ →ₗ[ℝ] ℝ where
  toFun f := ∑ m ∈ f.support, f.coeff m * SignType.sign (moment μ ν fun i => m i)
  map_add' f g := by
    have h : ∀ (f : MvPolynomial ι ℝ) (S : Finset (ι →₀ ℕ)), f.support ⊆ S →
        ∑ m ∈ f.support, f.coeff m * (SignType.sign (moment μ ν fun i => m i) : ℝ) =
        ∑ m ∈ S, f.coeff m * (SignType.sign (moment μ ν fun i => m i) : ℝ) := fun f S hS =>
      Finset.sum_subset hS fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
    rw [h _ _ (MvPolynomial.support_add (p := f) (q := g)),
      h f _ (Finset.subset_union_left (s₂ := g.support)),
      h g _ (Finset.subset_union_right (s₁ := f.support)), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => add_mul (f.coeff m) (g.coeff m) _
  map_smul' c f := by
    rw [Finset.sum_subset (MvPolynomial.support_smul (a := c) (f := f)) fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul], smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => mul_assoc c (f.coeff m) _

theorem signs_le (f : MvPolynomial ι ℝ) : |signs μ ν f| ≤ nrm f := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rcases SignType.sign (moment μ ν fun i => m i) <;> simp

theorem prod_X {n : ℕ} (x : Fin n → ι) : ∏ j, (MvPolynomial.X (x j) : MvPolynomial ι ℝ) =
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (count x)) 1 := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  unfold count
  rw [← Finset.prod_fiberwise univ x]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2], Finset.prod_const]
  rfl

theorem signs_X {n : ℕ} (x : Fin n → ι) :
    signs μ ν (∏ j, MvPolynomial.X (x j)) = SignType.sign (moment μ ν (count x)) := by
  rw [prod_X]
  change ∑ m ∈ _, _ = _
  rw [Finset.sum_subset MvPolynomial.support_monomial_subset fun m _ hm => by
    rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul], Finset.sum_singleton,
    MvPolynomial.coeff_monomial, ite_eq_left rfl, one_mul]
  rfl

theorem linear_pow (p : ι → ℝ) (n : ℕ) : linear p ^ n =
    ∑ x : Fin n → ι, MvPolynomial.C (∏ j, p (x j)) * ∏ j, MvPolynomial.X (x j) := by
  have := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset ι))
    (fun _ i => MvPolynomial.C (p i) * (MvPolynomial.X i : MvPolynomial ι ℝ))
  rw [Finset.prod_const, card_univ, Fintype.card_fin, Fintype.piFinset_univ] at this
  unfold linear
  rw [this]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.prod_mul_distrib, map_prod]

theorem signs_pow (c : MvPolynomial ι ℝ) (n : ℕ) (p : ι → ℝ) :
    signs μ ν (c * linear p ^ n) =
      ∑ x : Fin n → ι, signs μ ν (c * ∏ j, MvPolynomial.X (x j)) * ∏ j, p (x j) := by
  rw [linear_pow, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_left_comm, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]

theorem signs_pow_continuous (c : MvPolynomial ι ℝ) (n : ℕ) :
    Continuous fun p : ι → ℝ => signs μ ν (c * linear p ^ n) := by
  simp only [signs_pow]
  fun_prop

theorem nrm_X {n : ℕ} (x : Fin n → ι) :
    nrm (∏ j, (MvPolynomial.X (x j) : MvPolynomial ι ℝ)) = 1 := by
  rw [prod_X, nrm_monomial, abs_one]

theorem signs_pow_gap (hμ : isLaw μ) (hν : isLaw ν) (c : MvPolynomial ι ℝ) (n : ℕ) :
    gap μ ν (fun p => signs μ ν (c * linear p ^ n)) =
      ∑ x : Fin n → ι, signs μ ν (c * ∏ j, MvPolynomial.X (x j)) * moment μ ν (count x) := by
  simp only [signs_pow]
  refine (gap_sum hμ hν univ (f := fun (x : Fin n → ι) p =>
    signs μ ν (c * ∏ j, MvPolynomial.X (x j)) * ∏ j, p (x j)) (by fun_prop)).trans ?_
  exact Finset.sum_congr rfl fun x _ => by rw [gap_mul, seq_moment]

theorem signs_pow_le (hμ : isLaw μ) (hν : isLaw ν) (c : MvPolynomial ι ℝ) (n : ℕ) :
    |gap μ ν fun p => signs μ ν (c * linear p ^ n)| ≤ nrm c * total μ ν n := by
  rw [signs_pow_gap hμ hν]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold total
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ((signs_le _).trans ((nrm_mul _ _).trans ?_)) (abs_nonneg _)
  rw [nrm_X, mul_one]

theorem signs_total (hμ : isLaw μ) (hν : isLaw ν) (n : ℕ) :
    gap μ ν (fun p => signs μ ν (linear p ^ n)) = total μ ν n := by
  have := signs_pow_gap hμ hν 1 n
  simp only [one_mul] at this
  rw [this]
  unfold total
  exact Finset.sum_congr rfl fun x _ => by rw [signs_X, sign_mul_self]

/-- One term of the division. -/
theorem term_expand (c : MvPolynomial ι ℝ) (a : ℕ → MvPolynomial ι ℝ) (j : ℕ) (p : ι → ℝ) :
    signs μ ν (c * ∏ t ∈ range j, (linear p - a t)) =
      ∑ s ∈ (range j).powerset, signs μ ν ((c * ∏ t ∈ range j \ s, -a t) * linear p ^ s.card) := by
  simp only [sub_eq_add_neg]
  rw [Finset.prod_add, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_const]
  congr 1; ring

theorem term_continuous (c : MvPolynomial ι ℝ) (a : ℕ → MvPolynomial ι ℝ) (j : ℕ) :
    Continuous fun p : ι → ℝ => signs μ ν (c * ∏ t ∈ range j, (linear p - a t)) := by
  simp only [term_expand]
  exact continuous_finsetSum _ fun s _ => signs_pow_continuous _ _

theorem term_le (hμ : isLaw μ) (hν : isLaw ν) (c : MvPolynomial ι ℝ) {a : ℕ → MvPolynomial ι ℝ}
    (ha : ∀ t, nrm (a t) ≤ 1) {j r : ℕ} (hj : j ≤ r) :
    |gap μ ν fun p => signs μ ν (c * ∏ t ∈ range j, (linear p - a t))| ≤
      2 ^ j * nrm c * total μ ν r := by
  simp only [term_expand]
  rw [gap_sum hμ hν (range j).powerset (f := fun s p =>
    signs μ ν ((c * ∏ t ∈ range j \ s, -a t) * linear p ^ s.card))
    fun s => signs_pow_continuous _ _]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _s ∈ (range j).powerset, nrm c * total μ ν r := by
        refine Finset.sum_le_sum fun s hs => (signs_pow_le hμ hν _ _).trans ?_
        refine mul_le_mul ((nrm_mul _ _).trans (mul_le_of_le_one_right (nrm_nonneg _) ?_))
          (total_mono hμ hν ?_) (total_nonneg _) (nrm_nonneg _)
        · exact (nrm_prod _ _).trans (Finset.prod_le_one₀ (fun _ _ => nrm_nonneg _)
            fun t _ => by rw [nrm_neg]; exact ha t)
        · have := Finset.card_le_card (Finset.mem_powerset.mp hs)
          rw [card_range] at this
          omega
    _ = _ := by rw [Finset.sum_const, Finset.card_powerset, card_range, nsmul_eq_mul]; push_cast; ring

/-- The remainder after division by the first k factors. -/
def remainder (μ ν : Measure (ι → ℝ)) (a : ℕ → MvPolynomial ι ℝ) (k n : ℕ) (p : ι → ℝ) : ℝ :=
  signs μ ν (full (linear p :: pts a k) (n-k) * ∏ t ∈ range k, (linear p - a t))

theorem total_divide (hμ : isLaw μ) (hν : isLaw ν) {a : ℕ → MvPolynomial ι ℝ}
    (ha : ∀ t, nrm (a t) ≤ 1) {k r n : ℕ} (hk : k ≤ r+1) (kn : k ≤ n) :
    Continuous (remainder μ ν a k n) ∧
    total μ ν n ≤ (∑ j ∈ range k, 2 ^ j * (n.choose j : ℝ)) * total μ ν r +
      |gap μ ν (remainder μ ν a k n)| := by
  have e : ∀ p, signs μ ν (linear p ^ n) = ∑ i ∈ range k,
      signs μ ν (full (pts a (i+1)) (n-i) * ∏ t ∈ range i, (linear p - a t)) +
        remainder μ ν a k n p := by
    intro p
    rw [divide (linear p) a n k kn, map_add, map_sum]; rfl
  have c0 : Continuous fun p : ι → ℝ => signs μ ν (linear p ^ n) := by
    have := signs_pow_continuous (μ := μ) (ν := ν) (1 : MvPolynomial ι ℝ) n
    simpa only [one_mul] using this
  have c1 : Continuous fun p : ι → ℝ => ∑ i ∈ range k,
      signs μ ν (full (pts a (i+1)) (n-i) * ∏ t ∈ range i, (linear p - a t)) :=
    continuous_finsetSum _ fun i _ => term_continuous _ _ _
  have cr : Continuous (remainder μ ν a k n) := by
    have : remainder μ ν a k n = fun p => signs μ ν (linear p ^ n) - ∑ i ∈ range k,
        signs μ ν (full (pts a (i+1)) (n-i) * ∏ t ∈ range i, (linear p - a t)) :=
      funext fun p => by rw [e p]; ring
    rw [this]; exact c0.sub c1
  refine ⟨cr, ?_⟩
  rw [← signs_total hμ hν n]
  simp only [e]
  rw [gap_add hμ hν c1 cr, gap_sum hμ hν (range k) (f := fun i p =>
    signs μ ν (full (pts a (i+1)) (n-i) * ∏ t ∈ range i, (linear p - a t)))
    fun i => term_continuous _ _ _]
  refine add_le_add ?_ (le_abs_self _)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => (le_abs_self _).trans ?_
  have hj := Finset.mem_range.mp hj
  refine (term_le hμ hν _ ha (show j ≤ r by omega)).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (total_nonneg _)
  have := nrm_full (l := pts a (j+1)) (fun y hy => by obtain ⟨t, rfl⟩ := mem_pts hy; exact ha t) (n-j)
  rwa [pts_length, multichoose_choose (by omega)] at this

theorem nrm_simplex {p : ι → ℝ} (hp : p ∈ simplex ι) : nrm (linear p) ≤ 1 :=
  (nrm_linear p).trans (by rw [Finset.sum_congr rfl fun i _ => abs_of_nonneg (hp.1 i), hp.2])

/-- Both laws are carried by the r+1 points U. -/
theorem long_finite (hμ : isLaw μ) (hν : isLaw ν) {r n : ℕ} (hn : r < n)
    {U : Fin (r+1) → ι → ℝ} (hU : ∀ j, U j ∈ simplex ι)
    (hUμ : ∀ᵐ p ∂μ, ∃ j, p = U j) (hUν : ∀ᵐ p ∂ν, ∃ j, p = U j) :
    total μ ν n ≤ (∑ j ∈ range r, 2 ^ j * (n.choose j : ℝ) + 2 ^ r * n.choose r) *
      total μ ν r := by
  let a : ℕ → MvPolynomial ι ℝ := fun t => linear (U (Fin.ofNat (r+1) t))
  have h := (total_divide hμ hν (a := a) (fun t => nrm_simplex (hU _)) (le_refl (r+1)) hn).2
  have zero : ∀ j, remainder μ ν a (r+1) n (U j) = 0 := by
    intro j
    unfold remainder
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr j.2)
      (show linear (U j) - a j.1 = 0 by simp only [a]; rw [Fin.ofNat_val_eq_self, sub_self]),
      mul_zero, map_zero]
  unfold gap at h
  rw [integral_zero hUμ zero, integral_zero hUν zero, sub_zero, abs_zero, add_zero,
    Finset.sum_range_succ] at h
  exact h

/-! ## Arbitrary second laws -/

/-- Squared distances written as quadratic forms in the slot probabilities. -/
def inner (u : ι → ℝ) (y : ι × ι) : ℝ :=
  ∑ k, ((if y.1 = k then 1 else 0) - u k) * ((if y.2 = k then 1 else 0) - u k)

theorem inner_le {u : ι → ℝ} (hu : u ∈ simplex ι) (y : ι × ι) : |inner u y| ≤ 2 := by
  have e : inner u y = (if y.1 = y.2 then 1 else 0) - u y.1 - u y.2 + ∑ k, u k ^ 2 := by
    have : ∀ k, ((if y.1 = k then (1:ℝ) else 0) - u k) * ((if y.2 = k then 1 else 0) - u k) =
        (if y.1 = k then (if y.2 = k then 1 else 0) else 0) - (if y.1 = k then u k else 0) -
          (if y.2 = k then u k else 0) + u k ^ 2 := by
      intro k; split_ifs <;> ring
    unfold inner
    simp only [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp [eq_comm]
  have h1 : 0 ≤ ∑ k, u k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ k, u k ^ 2 ≤ 1 := by
    rw [← hu.2]
    exact Finset.sum_le_sum fun k _ => by
      have := hu.1 k; have := simplex_le_one hu k; nlinarith
  have a1 := hu.1 y.1
  have a2 := hu.1 y.2
  have b1 := simplex_le_one hu y.1
  have b2 := simplex_le_one hu y.2
  rw [e, abs_le]
  split_ifs <;> constructor <;> linarith

theorem sq_dist {p : ι → ℝ} (hp : p ∈ simplex ι) (u : ι → ℝ) :
    ∑ k, (p k - u k) ^ 2 = ∑ y : ι × ι, p y.1 * p y.2 * inner u y := by
  have e : ∀ k, p k - u k = ∑ a, p a * ((if a = k then 1 else 0) - u k) := by
    intro k
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2]
    simp
  have : ∀ k, (p k - u k) ^ 2 = ∑ y : ι × ι, p y.1 * p y.2 *
      (((if y.1 = k then 1 else 0) - u k) * ((if y.2 = k then 1 else 0) - u k)) := by
    intro k
    rw [sq, e k, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
  simp only [this, inner, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The product of the squared distances from the types of the first law. -/
def apart {h : ℕ} (U : Fin h → ι → ℝ) (p : ι → ℝ) : ℝ := ∏ j, ∑ k, (p k - U j k) ^ 2

theorem apart_continuous {h : ℕ} (U : Fin h → ι → ℝ) : Continuous (apart U) := by
  unfold apart; fun_prop

theorem apart_gap (hμ : isLaw μ) (hν : isLaw ν) {h : ℕ} {U : Fin h → ι → ℝ}
    (hU : ∀ j, U j ∈ simplex ι) : |gap μ ν (apart U)| ≤ 2 ^ h * total μ ν (h+h) := by
  have e : gap μ ν (apart U) = ∑ y : Fin h → ι × ι, (∏ j, inner (U j) (y j)) *
      moment μ ν (count (Fin.append (fun j => (y j).1) fun j => (y j).2)) := by
    rw [gap_congr hμ hν (g := fun p => ∑ y : Fin h → ι × ι, (∏ j, inner (U j) (y j)) *
      ∏ j, p (Fin.append (fun j => (y j).1) (fun j => (y j).2) j)) fun p hp => by
      unfold apart
      simp only [sq_dist hp]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      ring]
    refine (gap_sum hμ hν univ (f := fun (y : Fin h → ι × ι) p => (∏ j, inner (U j) (y j)) *
      ∏ j, p (Fin.append (fun j => (y j).1) (fun j => (y j).2) j)) (by fun_prop)).trans ?_
    exact Finset.sum_congr rfl fun y _ => by rw [gap_mul, seq_moment]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold total
  rw [Finset.mul_sum, ← (Fin.appendEquiv h h).sum_comp,
    ← (Equiv.arrowProdEquivProdArrow (Fin h) (fun _ => ι) fun _ => ι).sum_comp]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [Finset.abs_prod]
  calc _ ≤ ∏ _j : Fin h, (2:ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        fun j _ => inner_le (hU j) _
    _ = _ := by simp

/-- The first law is carried by the h points U. -/
theorem long_law (hμ : isLaw μ) (hν : isLaw ν) {h n : ℕ} (hn : h + h < n)
    {U : Fin h → ι → ℝ} (hU : ∀ j, U j ∈ simplex ι) (hUμ : ∀ᵐ p ∂μ, ∃ j, p = U j) :
    total μ ν n ≤ (∑ j ∈ range (h+h), 2 ^ j * (n.choose j : ℝ) +
      (2 * (Fintype.card ι : ℝ)) ^ h * n.choose (h+h)) * total μ ν (h+h) := by
  have h0 : 0 < h := by
    obtain ⟨p, j, _⟩ := (have := hμ.1; hUμ.exists)
    exact j.pos
  let a : ℕ → MvPolynomial ι ℝ := fun t => linear (U ⟨t % h, Nat.mod_lt _ h0⟩)
  have an : ∀ t, nrm (a t) ≤ 1 := fun t => nrm_simplex (hU _)
  obtain ⟨cr, hd⟩ := total_divide hμ hν (a := a) an (Nat.le_succ (h+h)) hn.le
  have factor : ∀ p, ∏ t ∈ range (h+h), (linear p - a t) =
      (∏ j : Fin h, (linear p - linear (U j))) * ∏ j : Fin h, (linear p - linear (U j)) := by
    intro p
    have : ∏ t ∈ range h, (linear p - a t) = ∏ j : Fin h, (linear p - linear (U j)) := by
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [a, Nat.mod_eq_of_lt j.2]
    rw [Finset.prod_range_add, this, ← this]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    simp only [a, Nat.add_mod_left]
  have zero : ∀ j, remainder μ ν a (h+h) n (U j) = 0 := by
    intro j
    unfold remainder
    rw [factor, Finset.prod_eq_zero (mem_univ j) (sub_self _), mul_zero, mul_zero, map_zero]
  have zero' : ∀ j, apart U (U j) = 0 := fun j =>
    Finset.prod_eq_zero (mem_univ j) (Finset.sum_eq_zero fun k _ => by rw [sub_self]; norm_num)
  have pointwise : ∀ p ∈ simplex ι, |remainder μ ν a (h+h) n p| ≤
      (n.choose (h+h) : ℝ) * ((Fintype.card ι : ℝ) ^ h * apart U p) := by
    intro p hp
    refine (signs_le _).trans ((nrm_mul _ _).trans (mul_le_mul ?_ ?_ (nrm_nonneg _) (by positivity)))
    · have := nrm_full (l := linear p :: pts a (h+h)) (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact nrm_simplex hp
        · obtain ⟨t, rfl⟩ := mem_pts hy; exact an t) (n-(h+h))
      rwa [List.length_cons, pts_length, multichoose_choose hn.le] at this
    · rw [factor]
      have h1 : nrm (∏ j : Fin h, (linear p - linear (U j))) ≤ ∏ j : Fin h, ∑ k, |p k - U j k| :=
        (nrm_prod _ _).trans (Finset.prod_le_prod₀ (fun _ _ => nrm_nonneg _) fun j _ => by
          rw [linear_sub]; exact nrm_linear _)
      have h2 : 0 ≤ ∏ j : Fin h, ∑ k, |p k - U j k| :=
        Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      refine (nrm_mul _ _).trans ((mul_le_mul h1 h1 (nrm_nonneg _) h2).trans ?_)
      unfold apart
      rw [← Finset.prod_mul_distrib,
        show (Fintype.card ι : ℝ) ^ h = ∏ _j : Fin h, (Fintype.card ι : ℝ) by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => mul_self_nonneg _) fun j _ => ?_
      have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun k => |p k - U j k|)
      simpa only [sq_abs, card_univ, sq (∑ k, |p k - U j k|)] using this
  have last : |gap μ ν (remainder μ ν a (h+h) n)| ≤
      (n.choose (h+h) : ℝ) * ((Fintype.card ι : ℝ) ^ h * (2 ^ h * total μ ν (h+h))) := by
    have g1 : gap μ ν (remainder μ ν a (h+h) n) = -∫ p, remainder μ ν a (h+h) n p ∂ν := by
      unfold gap; rw [integral_zero hUμ zero, zero_sub]
    have g2 : ∫ p, apart U p ∂ν = -gap μ ν (apart U) := by
      unfold gap; rw [integral_zero hUμ zero', zero_sub, neg_neg]
    rw [g1, abs_neg]
    calc _ ≤ ∫ p, |remainder μ ν a (h+h) n p| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ p, (n.choose (h+h) : ℝ) * ((Fintype.card ι : ℝ) ^ h * apart U p) ∂ν := by
          refine integral_mono_ae (hν.integrable cr.abs) (hν.integrable ?_)
            (hν.2.mono fun p hp => pointwise p hp)
          have := apart_continuous U
          fun_prop
      _ = (n.choose (h+h) : ℝ) * ((Fintype.card ι : ℝ) ^ h * -gap μ ν (apart U)) := by
          rw [integral_const_mul, integral_const_mul, g2]
      _ ≤ _ := by
          gcongr
          exact (neg_le_abs _).trans (apart_gap hμ hν hU)
  refine hd.trans ((add_le_add_right last _).trans_eq ?_)
  rw [mul_pow]; ring

end ChangingBlocks
