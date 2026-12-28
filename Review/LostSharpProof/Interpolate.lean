module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Polynomials close to a Lipschitz function near given points
-/

noncomputable section
open Finset
open scoped Classical
namespace LostSharp

variable {J : Type*} [Fintype J]
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- Points far from a group of points have large distance products. -/
theorem far_product {δ D : ℝ} (δ0 : 0 < δ) (hD : δ ≤ D) (a y : J → ℝ) :
    ∀ (L : List (J → ℝ)), L ≠ [] → (∀ z ∈ L, dist a z ≤ D) →
      dist y a ≤ 2*D + 2 * ((1/δ)^(L.length-1) * (L.map fun z => dist y z).prod) := by
  intro L ne h
  have pr0 : 0 ≤ (L.map fun z => dist y z).prod := List.prod_nonneg fun x hx => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact dist_nonneg
  rcases le_or_gt (dist y a) (2*D) with le | lt
  · have : 0 ≤ (1/δ)^(L.length-1) * (L.map fun z => dist y z).prod := by positivity
    linarith
  set r := dist y a / 2 with hr
  have rδ : δ ≤ r := by linarith
  have r0 : 0 < r := δ0.trans_le rδ
  have low : r^L.length ≤ (L.map fun z => dist y z).prod := by
    clear pr0 ne
    induction L with
    | nil => simp
    | cons z L ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      refine mul_le_mul ?_ (ih fun w hw => h w (List.mem_cons_of_mem _ hw)) (by positivity) dist_nonneg
      have h1 := h z List.mem_cons_self
      have h2 := dist_triangle_right y a z
      linarith
  obtain ⟨l, hl⟩ : ∃ l, L.length = l+1 := ⟨L.length-1, by
    have := List.length_pos_iff.mpr ne
    omega⟩
  rw [hl] at low ⊢
  rw [Nat.add_sub_cancel]
  have key : r ≤ (1/δ)^l * r^(l+1) := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    have : 1 ≤ 1/δ * r := by rw [one_div, inv_mul_eq_div, le_div_iff₀ δ0]; linarith
    exact le_mul_of_one_le_left r0.le (one_le_pow₀ this)
  have := key.trans (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ (1/δ)^l))
  have D0 : 0 < D := δ0.trans_le hD
  linarith

/-- The exponents of degree at most j. -/
def exponents (J : Type*) [Fintype J] (j : ℕ) : Finset (J →₀ ℕ) :=
  Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => j)

theorem mem_exponents {j : ℕ} {P : MvPolynomial J ℝ} (h : P.totalDegree ≤ j) :
    P.support ⊆ exponents J j := by
  intro s hs
  refine Finset.mem_Iic.mpr fun i => ?_
  have h1 := MvPolynomial.le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  exact (Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (h1.trans h)

def cube (J : Type*) : Set (J → ℝ) := {y | ∀ i, y i ∈ Set.Icc (0:ℝ) 1}

/-- The constant coefficient from one value and the other coefficients. -/
theorem constant_bound {j : ℕ} {P : MvPolynomial J ℝ} (h : P.totalDegree ≤ j) {A : ℝ} (A0 : 0 ≤ A)
    (hA : ∀ s ≠ 0, |P.coeff s| ≤ A) {y : J → ℝ} (hy : y ∈ cube J) :
    |P.coeff 0| ≤ |MvPolynomial.eval y P| + (exponents J j).card * A := by
  have m0 : (0 : J →₀ ℕ) ∈ exponents J j := Finset.mem_Iic.mpr fun i => Nat.zero_le _
  have e : MvPolynomial.eval y P = P.coeff 0 +
      ∑ s ∈ (exponents J j).erase 0, P.coeff s * ∏ i, y i ^ s i := by
    rw [MvPolynomial.eval_eq', Finset.sum_subset (mem_exponents h) fun s _ hs => by
      rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul], ← Finset.add_sum_erase _ _ m0]
    simp
  have b : |∑ s ∈ (exponents J j).erase 0, P.coeff s * ∏ i, y i ^ s i| ≤
      (exponents J j).card * A := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ A
      fun s hs => ?_).trans ?_)
    · rw [abs_mul]
      have p0 : 0 ≤ ∏ i, y i ^ s i := Finset.prod_nonneg fun i _ => pow_nonneg (hy i).1 _
      have p1 : ∏ i, y i ^ s i ≤ 1 := Finset.prod_le_one₀ (fun i _ => pow_nonneg (hy i).1 _)
        fun i _ => pow_le_one₀ (hy i).1 (hy i).2
      rw [abs_of_nonneg p0]
      exact (mul_le_of_le_one_right (abs_nonneg _) p1).trans (hA s (Finset.mem_erase.mp hs).1)
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ A0
      exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
  rw [e]
  have := abs_add_le (P.coeff 0 + ∑ s ∈ (exponents J j).erase 0, P.coeff s * ∏ i, y i ^ s i)
    (-∑ s ∈ (exponents J j).erase 0, P.coeff s * ∏ i, y i ^ s i)
  rw [add_neg_cancel_right, abs_neg] at this
  linarith

/-- An affine function of one coordinate times a polynomial. -/
theorem affine_coeff {Q : MvPolynomial J ℝ} {B : ℝ} (hB : ∀ s, |Q.coeff s| ≤ B) (i : J)
    {r t : ℝ} (ht : |t| ≤ 1) (s : J →₀ ℕ) :
    |((MvPolynomial.C r * (MvPolynomial.X i - MvPolynomial.C t)) * Q).coeff s| ≤ |r| * (2*B) := by
  have e : (MvPolynomial.C r * (MvPolynomial.X i - MvPolynomial.C t)) * Q =
      MvPolynomial.C r * (Q * MvPolynomial.X i - MvPolynomial.C t * Q) := by ring
  rw [e, MvPolynomial.coeff_C_mul, abs_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_mul_X']
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  rw [abs_mul, two_mul]
  refine add_le_add ?_ ?_
  · split_ifs
    · exact hB _
    · simpa using B0
  · exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (hB s)

/-- Interpolation at j+1 points. -/
theorem interpolate (J : Type*) [Fintype J] {K : ℝ} (K0 : 0 ≤ K) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : (J → ℝ) → ℝ), (∀ x y, |φ x - φ y| ≤ K * dist x y) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ L : List (J → ℝ), L.length = j+1 → (∀ z ∈ L, z ∈ cube J) →
      ∃ P : MvPolynomial J ℝ, P.totalDegree ≤ j ∧ (∀ s ≠ 0, |P.coeff s| ≤ C * (δ * (1/δ)^j)) ∧
        ∀ y ∈ cube J, |φ y - MvPolynomial.eval y P| ≤
          C * (δ + (1/δ)^j * (L.map fun z => dist y z).prod) := by
  -- all points close to one point
  have near (j : ℕ) (φ : (J → ℝ) → ℝ) (hφ : ∀ x y, |φ x - φ y| ≤ K * dist x y) {δ : ℝ}
      (δ0 : 0 < δ) (L : List (J → ℝ)) (hL : L.length = j+1) (a : J → ℝ)
      (h : ∀ z ∈ L, dist a z ≤ δ) {C : ℝ} (hC : 2*K ≤ C) :
      ∃ P : MvPolynomial J ℝ, P.totalDegree ≤ j ∧ (∀ s ≠ 0, |P.coeff s| ≤ C * (δ * (1/δ)^j)) ∧
        ∀ y ∈ cube J, |φ y - MvPolynomial.eval y P| ≤
          C * (δ + (1/δ)^j * (L.map fun z => dist y z).prod) := by
    have C0 : 0 ≤ C := by linarith
    refine ⟨MvPolynomial.C (φ a), by simp, fun s hs => ?_, fun y _ => ?_⟩
    · rw [MvPolynomial.coeff_C, ite_eq_right hs, abs_zero]
      positivity
    · rw [MvPolynomial.eval_C]
      have f := far_product δ0 le_rfl a y L (by rintro rfl; simp at hL) h
      rw [hL, Nat.add_sub_cancel] at f
      set Z := (1/δ)^j * (L.map fun z => dist y z).prod
      have Z0 : 0 ≤ δ + Z := by
        have := dist_nonneg (x := y) (y := a)
        linarith
      calc _ ≤ K * dist y a := hφ y a
        _ ≤ K * (2*δ + 2*Z) := mul_le_mul_of_nonneg_left f K0
        _ = 2*K*(δ+Z) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hC Z0
  induction j with
  | zero =>
    refine ⟨2*K, by positivity, fun φ hφ δ δ0 _ L hL _ => ?_⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hL
    exact near 0 φ hφ δ0 [a] rfl a (by simpa using δ0.le) le_rfl
  | succ j ih =>
    obtain ⟨C, C0, ih⟩ := ih
    let M : ℝ := (exponents J j).card
    have M0 : 0 ≤ M := Nat.cast_nonneg _
    refine ⟨2*K + 6*C + (K + 2*C + 2*C + M*(2*C)) * 2 + C, by positivity,
      fun φ hφ δ δ0 δ1 L hL box => ?_⟩
    have q1 : 1 ≤ 1/δ := by rwa [le_div_iff₀ δ0, one_mul]
    have big : 0 ≤ (K + 2*C + 2*C + M*(2*C)) * 2 := by positivity
    by_cases close : ∀ a ∈ L, ∀ b ∈ L, dist a b ≤ δ
    · obtain ⟨a, ha⟩ : ∃ a, a ∈ L := List.exists_mem_of_length_pos (by omega)
      exact near (j+1) φ hφ δ0 L hL a (close a ha) (by linarith)
    push Not at close
    obtain ⟨a₀, ha₀, b₀, hb₀, lt₀⟩ := close
    -- the farthest pair
    obtain ⟨⟨a, b⟩, hab, mx⟩ := Finset.exists_max_image (L.toFinset ×ˢ L.toFinset)
      (fun z => dist z.1 z.2) ⟨(a₀, b₀), by simp [ha₀, hb₀]⟩
    obtain ⟨ha, hb⟩ : a ∈ L ∧ b ∈ L := by simpa using hab
    have far (x) (hx : x ∈ L) (y) (hy : y ∈ L) : dist x y ≤ dist a b :=
      mx (x, y) (by simp [hx, hy])
    set D := dist a b with hD
    have Dδ : δ ≤ D := lt₀.le.trans (far a₀ ha₀ b₀ hb₀)
    have D0 : 0 < D := δ0.trans_le Dδ
    have ne : b ≠ a := by rintro rfl; rw [hD, dist_self] at D0; exact lt_irrefl _ D0
    let R := (L.erase a).erase b
    have hb' : b ∈ L.erase a := (List.mem_erase_of_ne ne).mpr hb
    have perm : L.Perm (a :: b :: R) :=
      (List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons a)
    have lR : R.length = j := by
      have := perm.length_eq
      simp only [List.length_cons] at this
      omega
    have inR {z} (hz : z ∈ R) : z ∈ L := perm.mem_iff.mpr (by simp [hz])
    obtain ⟨P₁, d₁, c₁, v₁⟩ := ih φ hφ δ δ0 δ1 (b :: R) (by simp [lR]) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact box _ hb
      · exact box _ (inR hz))
    obtain ⟨P₂, d₂, c₂, v₂⟩ := ih φ hφ δ δ0 δ1 (a :: R) (by simp [lR]) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact box _ ha
      · exact box _ (inR hz))
    -- the coordinate in which they are farthest
    obtain ⟨i, hi⟩ : ∃ i, D ≤ |b i - a i| := by
      by_contra! H
      have : dist b a < D := (dist_pi_lt_iff D0).mpr fun i => by rw [Real.dist_eq]; exact H i
      rw [dist_comm] at this
      exact lt_irrefl _ this
    set q := b i - a i with hq
    have q0 : 0 < |q| := D0.trans_le hi
    have q0' : q ≠ 0 := abs_pos.mp q0
    have qi : |q⁻¹| ≤ 1/D := by
      rw [abs_inv, ← one_div]
      exact one_div_le_one_div_of_le D0 hi
    let U : MvPolynomial J ℝ := MvPolynomial.C q⁻¹ * (MvPolynomial.X i - MvPolynomial.C (a i))
    have vU (y) : MvPolynomial.eval y U = q⁻¹ * (y i - a i) := by simp [U]
    let Q := P₁ - P₂
    have dQ : Q.totalDegree ≤ j := (MvPolynomial.totalDegree_sub _ _).trans (max_le d₁ d₂)
    have cQ (s) (hs : s ≠ 0) : |Q.coeff s| ≤ 2*C*(δ*(1/δ)^j) := by
      rw [MvPolynomial.coeff_sub]
      refine (abs_sub _ _).trans ?_
      linarith [c₁ s hs, c₂ s hs]
    have pj : 1 ≤ (1/δ)^j := one_le_pow₀ q1
    set w := (1/δ)^j with hw
    have w0 : 0 ≤ w := by positivity
    have zQ : |Q.coeff 0| ≤ (K + 2*C + 2*C + M*(2*C)) * (D*w) := by
      have dw : δ*w ≤ D*w := mul_le_mul_of_nonneg_right Dδ w0
      have Dw : D ≤ D*w := le_mul_of_one_le_right D0.le pj
      have DW : 0 ≤ D*w := by positivity
      -- a point where both are close to the function, or two such points if there are only two
      have val : ∃ y ∈ cube J, |MvPolynomial.eval y Q| ≤ 2*C*D + 2*C*D + K*D := by
        rcases R.eq_nil_or_concat with h | ⟨R', r, h⟩
        · have j0 : j = 0 := by rw [← lR, h]; rfl
          subst j0
          have k1 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp d₁)
          have k2 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp d₂)
          have e1 := v₁ b (box b hb)
          have e2 := v₂ a (box a ha)
          rw [List.map_cons, dist_self, List.prod_cons, zero_mul, mul_zero, add_zero] at e1 e2
          have e3 := hφ a b
          rw [k1, MvPolynomial.eval_C] at e1
          rw [k2, MvPolynomial.eval_C] at e2
          refine ⟨a, box a ha, ?_⟩
          simp only [Q]
          rw [map_sub, k1, k2, MvPolynomial.eval_C, MvPolynomial.eval_C]
          have cδ : C*δ ≤ C*D := mul_le_mul_of_nonneg_left Dδ C0
          have CD : 0 ≤ C*D := by positivity
          rw [abs_le] at e1 e2 e3 ⊢
          constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
        · have hr : r ∈ R := by rw [h]; simp
          have zero (x : J → ℝ) : ((x :: R).map fun z => dist r z).prod = 0 :=
            List.prod_eq_zero (List.mem_map.mpr ⟨r, List.mem_cons_of_mem _ hr, dist_self r⟩)
          have e1 := v₁ r (box r (inR hr))
          have e2 := v₂ r (box r (inR hr))
          rw [zero, mul_zero, add_zero] at e1 e2
          refine ⟨r, box r (inR hr), ?_⟩
          simp only [Q]
          rw [map_sub]
          have cδ : C*δ ≤ C*D := mul_le_mul_of_nonneg_left Dδ C0
          have CD : 0 ≤ C*D := by positivity
          have KD : 0 ≤ K*D := by positivity
          rw [abs_le] at e1 e2 ⊢
          constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
      obtain ⟨y, hy, vy⟩ := val
      have h1 := constant_bound dQ (by positivity) cQ hy
      have h2 : (2*C + 2*C + K)*D ≤ (2*C + 2*C + K)*(D*w) :=
        mul_le_mul_of_nonneg_left Dw (by positivity)
      have h3 : M*(2*C)*(δ*w) ≤ M*(2*C)*(D*w) := mul_le_mul_of_nonneg_left dw (by positivity)
      calc _ ≤ _ := h1
        _ ≤ (2*C + 2*C + K)*D + M*(2*C)*(δ*w) := by
          have e : ((exponents J j).card : ℝ) * (2*C*(δ*w)) = M*(2*C)*(δ*w) := by ring
          rw [e]
          linarith
        _ ≤ (2*C + 2*C + K)*(D*w) + M*(2*C)*(D*w) := add_le_add h2 h3
        _ = _ := by ring
    have aQ (s) : |Q.coeff s| ≤ (K + 2*C + 2*C + M*(2*C)) * (D*w) := by
      by_cases hs : s = 0
      · rw [hs]; exact zQ
      · refine (cQ s hs).trans ?_
        have dw : δ*w ≤ D*w := mul_le_mul_of_nonneg_right Dδ w0
        have : 0 ≤ (K + 2*C + M*(2*C)) * (D*w) := by positivity
        have := mul_le_mul_of_nonneg_left dw (by positivity : 0 ≤ 2*C)
        linarith
    have ww : δ*(1/δ)^(j+1) = w := by rw [pow_succ, ← hw]; field_simp
    refine ⟨P₂ + U * Q, ?_, fun s hs => ?_, fun y hy => ?_⟩
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have : U.totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine (MvPolynomial.totalDegree_sub _ _).trans ?_
        simp
      omega
    · rw [MvPolynomial.coeff_add, ww]
      have ai : |a i| ≤ 1 := by
        rw [abs_of_nonneg (box a ha i).1]; exact (box a ha i).2
      have h1 := affine_coeff aQ i (r := q⁻¹) ai s
      have h2 : |q⁻¹| * (2*((K + 2*C + 2*C + M*(2*C)) * (D*w))) ≤
          (K + 2*C + 2*C + M*(2*C)) * 2 * w := by
        refine (mul_le_mul_of_nonneg_right qi (by positivity)).trans (le_of_eq ?_)
        field_simp
      have h3 : C*(δ*w) ≤ C*w :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left w0 δ1) C0
      refine (abs_add_le _ _).trans ((add_le_add ((c₂ s hs).trans h3) (h1.trans h2)).trans ?_)
      have : 0 ≤ (2*K + 6*C) * w := by positivity
      linarith
    · -- the error
      have e : φ y - MvPolynomial.eval y (P₂ + U*Q) =
          MvPolynomial.eval y U * (φ y - MvPolynomial.eval y P₁) +
          (1 - MvPolynomial.eval y U) * (φ y - MvPolynomial.eval y P₂) := by
        simp only [Q, map_add, map_mul, map_sub]
        ring
      have u1 : |MvPolynomial.eval y U| ≤ dist y a / D := by
        rw [vU, abs_mul, div_eq_mul_one_div, mul_comm]
        have := dist_le_pi_dist y a i
        rw [Real.dist_eq] at this
        exact mul_le_mul this qi (abs_nonneg _) dist_nonneg
      have u2 : |1 - MvPolynomial.eval y U| ≤ dist y b / D := by
        have e : 1 - MvPolynomial.eval y U = q⁻¹ * (b i - y i) := by
          rw [vU]
          rw [hq] at q0' ⊢
          field_simp
          ring
        rw [e, abs_mul, div_eq_mul_one_div, mul_comm, abs_sub_comm]
        have := dist_le_pi_dist y b i
        rw [Real.dist_eq] at this
        exact mul_le_mul this qi (abs_nonneg _) dist_nonneg
      set T := (L.map fun z => dist y z).prod with hT
      have T0 : 0 ≤ T := List.prod_nonneg fun x hx => by
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
        exact dist_nonneg
      have eT : T = dist y a * (dist y b * (R.map fun z => dist y z).prod) := by
        rw [hT, (perm.map _).prod_eq]
        simp
      have q00 : 0 ≤ 1/δ := by positivity
      -- one of the two terms
      have part (x x' : J → ℝ) (hx : x ∈ L)
          (eT : T = dist y x * (dist y x' * (R.map fun z => dist y z).prod)) :
          dist y x / D * (C * (δ + w * ((x' :: R).map fun z => dist y z).prod)) ≤
            C * (2*δ + 3*((1/δ)^(j+1) * T)) := by
        have f := far_product δ0 Dδ x y L (List.ne_nil_of_mem hx) (far x hx)
        rw [hL, Nat.add_sub_cancel, ← hT] at f
        have t0 : 0 ≤ (1/δ)^(j+1) * T := by positivity
        have h1 : dist y x / D * δ ≤ 2*δ + 2*((1/δ)^(j+1) * T) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ D0]
          calc dist y x * δ ≤ (2*D + 2*((1/δ)^(j+1) * T)) * δ :=
                mul_le_mul_of_nonneg_right f δ0.le
            _ = 2*δ*D + 2*((1/δ)^(j+1) * T) * δ := by ring
            _ ≤ 2*δ*D + 2*((1/δ)^(j+1) * T) * D := by
                have := mul_le_mul_of_nonneg_left Dδ (by positivity : 0 ≤ 2*((1/δ)^(j+1) * T))
                linarith
            _ = _ := by ring
        have h2 : dist y x / D * (w * ((x' :: R).map fun z => dist y z).prod) ≤
            (1/δ)^(j+1) * T := by
          rw [List.map_cons, List.prod_cons]
          have : dist y x / D * (w * (dist y x' * (R.map fun z => dist y z).prod)) =
              1/D * (w * T) := by rw [eT]; ring
          rw [this, pow_succ', ← hw, mul_assoc]
          exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le δ0 Dδ) (by positivity)
        calc _ = C * (dist y x / D * δ +
              dist y x / D * (w * ((x' :: R).map fun z => dist y z).prod)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) C0
      have p1 := part a b ha eT
      have p2 := part b a hb (by rw [eT]; ring)
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have g1 := mul_le_mul u1 (v₁ y hy) (abs_nonneg _) (by positivity)
      have g2 := mul_le_mul u2 (v₂ y hy) (abs_nonneg _) (by positivity)
      have t0 : 0 ≤ δ + (1/δ)^(j+1) * T := by positivity
      have : 0 ≤ (2*K + (K + 2*C + 2*C + M*(2*C)) * 2 + C) * (δ + (1/δ)^(j+1) * T) := by positivity
      have : 0 ≤ C*δ := by positivity
      linarith

end LostSharp
