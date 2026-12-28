module

public import Review.BlocksNearProof.Graded
public import Review.BlocksNearProof.Frame
public import Review.BlocksErrorProof.First
public import Review.BlocksErrorProof.Norm
public import Review.BlocksErrorProof.Subsample
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Funext

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Sequences of laws that violate the linear comparison -/

noncomputable section
open Finset MeasureTheory Filter Topology
open scoped Classical
namespace ChangingBlocks
namespace Near

variable {ι : Type*} [Fintype ι]

theorem eval_cont (f : MvPolynomial ι ℝ) : Continuous fun p : ι → ℝ => MvPolynomial.eval p f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; fun_prop
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (by fun_prop)

theorem eval_monomial_mon (m : ι →₀ ℕ) (p : ι → ℝ) :
    MvPolynomial.eval p (MvPolynomial.monomial m 1) = mon m p := by
  rw [monomial_prod]; simp [mon]

/-- On the simplex a polynomial is at most the sum of its absolute coefficients. -/
theorem eval_le_nrm {p : ι → ℝ} (hp : p ∈ simplex ι) (f : MvPolynomial ι ℝ) :
    |MvPolynomial.eval p f| ≤ nrm f := by
  conv_lhs => rw [expand f]
  rw [map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [MvPolynomial.smul_eval, eval_monomial_mon, abs_mul, abs_of_nonneg (mon_nonneg hp m)]
  exact mul_le_of_le_one_right (abs_nonneg _) (mon_le_one hp m)

/-- Laws whose labelled distance is more than j times the largest pooled distance. -/
structure Viol (ι : Type*) [Fintype ι] (b h n : ℕ) where
  μ : ℕ → Measure (ι → ℝ)
  ν : ℕ → Measure (ι → ℝ)
  hμ : ∀ j, isLaw (μ j)
  hν : ∀ j, isLaw (ν j)
  U : ℕ → Fin h → ι → ℝ
  simp : ∀ j k, U j k ∈ simplex ι
  car : ∀ j, ∀ᵐ p ∂μ j, ∃ k, p = U j k
  big : ∀ j : ℕ, (j:ℝ) * worst pooled b n (μ j) (ν j) < distance kept ∅ n (μ j) (ν j)

namespace Viol

variable {b h n : ℕ} (V : Viol ι b h n)

/-- The labelled distance. -/
def T (j : ℕ) : ℝ := distance kept ∅ n (V.μ j) (V.ν j)

theorem T_pos (j : ℕ) : 0 < V.T j :=
  lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg j) (worst_nonneg _ _ _)) (V.big j)

/-- The difference of the integrals, divided by the labelled distance. -/
def l (j : ℕ) : MvPolynomial ι ℝ →ₗ[ℝ] ℝ where
  toFun f := gap (V.μ j) (V.ν j) (fun p => MvPolynomial.eval p f) / V.T j
  map_add' f g := by
    simp only [map_add]
    rw [gap_add (V.hμ j) (V.hν j) (eval_cont f) (eval_cont g), add_div]
  map_smul' c f := by
    simp only [MvPolynomial.smul_eval]
    rw [gap_mul, mul_div_assoc, RingHom.id_apply, smul_eq_mul]

theorem l_mono (j : ℕ) (m : ι →₀ ℕ) :
    V.l j (MvPolynomial.monomial m 1) = moment (V.μ j) (V.ν j) m / V.T j := by
  change gap _ _ _ / _ = _
  simp only [eval_monomial_mon]
  rfl

/-- Moments through degree n are at most one. -/
theorem l_unit (j : ℕ) (m : ι →₀ ℕ) (hm : ∑ i, m i ≤ n) :
    |V.l j (MvPolynomial.monomial m 1)| ≤ 1 := by
  rw [l_mono, abs_div, abs_of_pos (V.T_pos j), div_le_one (V.T_pos j)]
  obtain ⟨x, hx⟩ := exists_count (∑ i, m i) m rfl
  have h1 := moment_le_total (μ := V.μ j) (ν := V.ν j) x (V.hμ j) (V.hν j)
  have h2 := total_mono (V.hμ j) (V.hν j) hm
  have h3 := distance_kept (V.hμ j) (V.hν j) ∅ n
  rw [hx] at h1
  unfold T
  linarith

theorem l_le (j : ℕ) {f : MvPolynomial ι ℝ} {S : ℝ}
    (hS : ∀ m ∈ f.support, |V.l j (MvPolynomial.monomial m 1)| ≤ S) : |V.l j f| ≤ nrm f * S := by
  conv_lhs => rw [expand f]
  rw [map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold nrm
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [map_smul, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hS m hm) (abs_nonneg _)

theorem l_low (j : ℕ) {f : MvPolynomial ι ℝ} (hf : f ∈ Low (n+1)) : |V.l j f| ≤ nrm f := by
  have := V.l_le j (S := 1) fun m hm => V.l_unit j m (Nat.lt_succ_iff.mp (Sp_support hf m hm))
  rwa [mul_one] at this

/-- The value of a product of two polynomials that vanish at the types of the first law. -/
theorem l_amgm (j : ℕ) {F G q : MvPolynomial ι ℝ} (hF : ∀ k, MvPolynomial.eval (V.U j k) F = 0)
    (hG : ∀ k, MvPolynomial.eval (V.U j k) G = 0) {s : ℝ} (hs : 0 < s) :
    |V.l j (F*G*q)| ≤ nrm q * (s * |V.l j (F*F)| + s⁻¹ * |V.l j (G*G)|) := by
  have T0 := V.T_pos j
  have first : ∀ H : MvPolynomial ι ℝ, (∀ k, MvPolynomial.eval (V.U j k) H = 0) →
      V.l j H = -(∫ p, MvPolynomial.eval p H ∂V.ν j) / V.T j := by
    intro H hH
    change (∫ p, MvPolynomial.eval p H ∂V.μ j - _) / _ = _
    rw [integral_zero (V.car j) hH, zero_sub]
  have int := fun H : MvPolynomial ι ℝ => (V.hν j).integrable (eval_cont H)
  have sq : ∀ H : MvPolynomial ι ℝ, (∀ k, MvPolynomial.eval (V.U j k) H = 0) →
      ∫ p, MvPolynomial.eval p (H*H) ∂V.ν j = V.T j * |V.l j (H*H)| := by
    intro H hH
    have nn : 0 ≤ ∫ p, MvPolynomial.eval p (H*H) ∂V.ν j :=
      integral_nonneg fun p => by simp only [map_mul]; exact mul_self_nonneg _
    rw [first _ fun k => by rw [map_mul, hH k, zero_mul], abs_div, abs_neg, abs_of_nonneg nn,
      abs_of_pos T0, mul_div_cancel₀ _ T0.ne']
  rw [first _ fun k => by rw [map_mul, map_mul, hF k, zero_mul, zero_mul], abs_div, abs_neg,
    abs_of_pos T0, div_le_iff₀ T0]
  have le : ∫ p, |MvPolynomial.eval p (F*G*q)| ∂V.ν j ≤ ∫ p, (nrm q * s) * MvPolynomial.eval p (F*F) +
      (nrm q * s⁻¹) * MvPolynomial.eval p (G*G) ∂V.ν j := by
    refine integral_mono_ae (int _).abs (((int _).const_mul _).add ((int _).const_mul _)) ?_
    refine (V.hν j).2.mono fun p hp => ?_
    have hq := eval_le_nrm hp q
    simp only [map_mul]
    set x := MvPolynomial.eval p F
    set y := MvPolynomial.eval p G
    rw [abs_mul, mul_comm]
    have h1 : |x * y| ≤ s * (x*x) + s⁻¹ * (y*y) := by
      have h2 : 0 ≤ s⁻¹ * (s * |x| - |y|)^2 := by positivity
      have h3 : s⁻¹ * (s * |x| - |y|)^2 = s * (|x| * |x|) + s⁻¹ * (|y| * |y|) - 2 * (|x| * |y|) := by
        field_simp
        ring
      rw [h3, abs_mul_abs_self, abs_mul_abs_self, ← abs_mul] at h2
      have := abs_nonneg (x*y)
      linarith
    calc _ ≤ nrm q * (s * (x*x) + s⁻¹ * (y*y)) :=
          mul_le_mul hq h1 (abs_nonneg _) (nrm_nonneg q)
      _ = _ := by ring
  refine (abs_integral_le_integral_abs).trans (le.trans (le_of_eq ?_))
  rw [integral_add ((int _).const_mul _) ((int _).const_mul _), integral_const_mul,
    integral_const_mul, sq F hF, sq G hG]
  ring

end Viol

/-! ## Convergence of polynomials -/

/-- The coefficients converge. -/
def conv (F : ℕ → MvPolynomial ι ℝ) (f : MvPolynomial ι ℝ) : Prop :=
  Tendsto (fun j => nrm (F j - f)) (hyperfilter ℕ) (𝓝 0)

theorem conv_const (f : MvPolynomial ι ℝ) : conv (fun _ => f) f := by
  unfold conv
  simp only [sub_self, nrm_zero]
  exact tendsto_const_nhds

theorem conv_of_le {F : ℕ → MvPolynomial ι ℝ} {f : MvPolynomial ι ℝ} {e : ℕ → ℝ}
    (h : ∀ j, nrm (F j - f) ≤ e j) (he : Tendsto e (hyperfilter ℕ) (𝓝 0)) : conv F f :=
  squeeze_zero (fun _ => nrm_nonneg _) h he

theorem conv_add {F G : ℕ → MvPolynomial ι ℝ} {f g : MvPolynomial ι ℝ} (hF : conv F f)
    (hG : conv G g) : conv (fun j => F j + G j) (f + g) := by
  refine conv_of_le (e := fun j => nrm (F j - f) + nrm (G j - g)) (fun j => ?_) (by
    have := hF.add hG; rwa [add_zero] at this)
  rw [add_sub_add_comm]; exact nrm_add _ _

theorem nrm_smul (c : ℝ) (f : MvPolynomial ι ℝ) : nrm (c • f) ≤ |c| * nrm f := by
  rw [MvPolynomial.smul_eq_C_mul]
  refine (nrm_mul _ _).trans ?_
  have : nrm (MvPolynomial.C c : MvPolynomial ι ℝ) = |c| := nrm_monomial 0 c
  rw [this]

theorem conv_smul (c : ℝ) {F : ℕ → MvPolynomial ι ℝ} {f : MvPolynomial ι ℝ} (hF : conv F f) :
    conv (fun j => c • F j) (c • f) := by
  refine conv_of_le (e := fun j => |c| * nrm (F j - f)) (fun j => ?_) (by
    have := hF.const_mul |c|; rwa [mul_zero] at this)
  rw [← smul_sub]; exact nrm_smul _ _

theorem conv_mul {F G : ℕ → MvPolynomial ι ℝ} {f g : MvPolynomial ι ℝ} (hF : conv F f)
    (hG : conv G g) : conv (fun j => F j * G j) (f * g) := by
  refine conv_of_le (e := fun j => nrm (F j - f) * (nrm (G j - g) + nrm g) + nrm f * nrm (G j - g))
    (fun j => ?_) (by
      have := (Tendsto.mul hF (Tendsto.add_const (nrm g) hG)).add (Tendsto.const_mul (nrm f) hG)
      rwa [zero_mul, mul_zero, add_zero] at this)
  have e : F j * G j - f * g = (F j - f) * ((G j - g) + g) + f * (G j - g) := by ring
  rw [e]
  refine (nrm_add _ _).trans (add_le_add ?_ (nrm_mul _ _))
  exact (nrm_mul _ _).trans (mul_le_mul_of_nonneg_left (nrm_add _ _) (nrm_nonneg _))

namespace Viol

variable {b h n : ℕ} (V : Viol ι b h n)

theorem exists_moment (m : ι →₀ ℕ) : ∃ x : ℝ, ∑ i, m i ≤ n →
    Tendsto (fun j => V.l j (MvPolynomial.monomial m 1)) (hyperfilter ℕ) (𝓝 x) := by
  by_cases hm : ∑ i, m i ≤ n
  · obtain ⟨x, hx⟩ := exists_limit (hyperfilter ℕ) fun j => V.l_unit j m hm
    exact ⟨x, fun _ => hx⟩
  · exact ⟨0, fun k => absurd k hm⟩

/-- The limit of the moments through degree n. -/
def L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ :=
  (MvPolynomial.basisMonomials ι ℝ).constr ℝ fun m => (V.exists_moment m).choose

theorem L_mono {m : ι →₀ ℕ} (hm : ∑ i, m i ≤ n) :
    Tendsto (fun j => V.l j (MvPolynomial.monomial m 1)) (hyperfilter ℕ)
      (𝓝 (V.L (MvPolynomial.monomial m 1))) := by
  have : V.L (MvPolynomial.monomial m 1) = (V.exists_moment m).choose := by
    have := (MvPolynomial.basisMonomials ι ℝ).constr_basis ℝ
      (fun m => (V.exists_moment m).choose) m
    rwa [MvPolynomial.coe_basisMonomials] at this
  rw [this]
  exact (V.exists_moment m).choose_spec hm

theorem L_const {f : MvPolynomial ι ℝ} (hf : f ∈ Low (n+1)) :
    Tendsto (fun j => V.l j f) (hyperfilter ℕ) (𝓝 (V.L f)) := by
  rw [expand f]
  simp only [map_sum, map_smul]
  exact tendsto_finsetSum _ fun m hm =>
    (V.L_mono (Nat.lt_succ_iff.mp (Sp_support hf m hm))).const_smul _

theorem L_lim {F : ℕ → MvPolynomial ι ℝ} {f : MvPolynomial ι ℝ} (hF : ∀ j, F j ∈ Low (n+1))
    (hf : f ∈ Low (n+1)) (c : conv F f) : Tendsto (fun j => V.l j (F j)) (hyperfilter ℕ) (𝓝 (V.L f)) := by
  have h1 : Tendsto (fun j => V.l j (F j - f)) (hyperfilter ℕ) (𝓝 0) :=
    squeeze_zero_norm (fun j => V.l_low j (Submodule.sub_mem _ (hF j) hf)) c
  have := h1.add (V.L_const hf)
  rw [zero_add] at this
  refine this.congr fun j => ?_
  rw [map_sub, sub_add_cancel]

/-- Limits of polynomials of degree below h that vanish at the types of the first laws. -/
def E : Submodule ℝ (MvPolynomial ι ℝ) where
  carrier := {f | f ∈ Low h ∧ ∃ F : ℕ → MvPolynomial ι ℝ, (∀ j, F j ∈ Low h) ∧
    (∀ j k, MvPolynomial.eval (V.U j k) (F j) = 0) ∧ conv F f}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ => 0, fun _ => Submodule.zero_mem _,
    fun _ _ => map_zero _, conv_const 0⟩
  add_mem' := by
    rintro f g ⟨hf, F, F1, F2, F3⟩ ⟨hg, G, G1, G2, G3⟩
    exact ⟨Submodule.add_mem _ hf hg, fun j => F j + G j, fun j => Submodule.add_mem _ (F1 j) (G1 j),
      fun j k => by rw [map_add, F2, G2, add_zero], conv_add F3 G3⟩
  smul_mem' := by
    rintro c f ⟨hf, F, F1, F2, F3⟩
    exact ⟨Submodule.smul_mem _ c hf, fun j => c • F j, fun j => Submodule.smul_mem _ c (F1 j),
      fun j k => by rw [MvPolynomial.smul_eval, F2, mul_zero], conv_smul c F3⟩

theorem E_sum (hh : 2 ≤ h) : ∑ i, MvPolynomial.X i - 1 ∈ V.E := by
  have low : (∑ i, MvPolynomial.X i - 1 : MvPolynomial ι ℝ) ∈ Low h := by
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => ?_) ?_
    · exact Low_mono hh (Hom_low 1 (X_hom i))
    · exact Low_mono (by omega) (Hom_low 0 one_hom)
  refine ⟨low, fun _ => _, fun _ => low, fun j k => ?_, conv_const _⟩
  rw [map_sub, map_sum, map_one]
  simp only [MvPolynomial.eval_X]
  rw [(V.simp j k).2, sub_self]

theorem E_dim : ∃ w : Fin h → MvPolynomial ι ℝ →ₗ[ℝ] ℝ,
    ∀ f ∈ Low h, (∀ k, w k f = 0) → f ∈ V.E := by
  let I : Finset (ι →₀ ℕ) := ((upTo ι h).image Finsupp.equivFunOnFinite.symm).filter
    fun m => ∑ i, m i < h
  have memI : ∀ m : ι →₀ ℕ, ∑ i, m i < h → m ∈ I := fun m hm =>
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨m, mem_upTo.mpr hm.le, by ext i; rfl⟩, hm⟩
  obtain ⟨w, hw⟩ := frames (α := I) (hyperfilter ℕ) fun j k a =>
    MvPolynomial.eval (V.U j k) (MvPolynomial.monomial a.1 1)
  let co : (ι →₀ ℕ) → MvPolynomial ι ℝ →ₗ[ℝ] ℝ := fun m => MvPolynomial.lcoeff ℝ m
  refine ⟨fun k => ∑ a : I, w k a • co a.1, fun f hf z => ?_⟩
  obtain ⟨v, v1, v2⟩ := hw (fun a => f.coeff a.1) fun k => by
    have := z k
    simpa [LinearMap.sum_apply, co, smul_eq_mul] using this
  have ex : f = ∑ a : I, f.coeff a.1 • MvPolynomial.monomial a.1 (1:ℝ) := by
    conv_lhs => rw [expand f]
    have mp : ∀ m ∈ f.support, ∑ i, m i < h := fun m hm => Sp_support hf m hm
    rw [← Finset.sum_attach]
    refine Finset.sum_bij_ne_zero (fun m _ _ => ⟨m.1, memI m.1 (mp m.1 m.2)⟩) (fun _ _ _ => mem_univ _)
      (fun m _ _ m' _ _ e => Subtype.ext (Subtype.mk.inj e)) (fun a _ ne => ?_)
      fun _ _ _ => rfl
    have : a.1 ∈ f.support := MvPolynomial.mem_support_iff.mpr fun k => ne (by rw [k, zero_smul])
    exact ⟨⟨a.1, this⟩, Finset.mem_attach _ _, ne, rfl⟩
  have sp : ∀ u : I → ℝ, ∑ a : I, u a • MvPolynomial.monomial a.1 (1:ℝ) ∈ Low h := fun u =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a.1, (Finset.mem_filter.mp a.2).2, rfl⟩)
  refine ⟨hf, fun j => ∑ a : I, v j a • MvPolynomial.monomial a.1 (1:ℝ), fun j => sp _, fun j k => ?_, ?_⟩
  · rw [map_sum, ← v2 j k]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [MvPolynomial.smul_eval, mul_comm]
  · refine conv_of_le (e := fun j => ∑ a : I, |v j a - f.coeff a.1|) (fun j => ?_) ?_
    · conv_lhs => rw [ex]
      rw [← Finset.sum_sub_distrib]
      refine (nrm_sum _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [← sub_smul]
      refine (nrm_smul _ _).trans ?_
      rw [nrm_monomial, abs_one, mul_one]
    · have : Tendsto (fun j => ∑ a : I, |v j a - f.coeff a.1|) (hyperfilter ℕ) (𝓝 (∑ _a : I, (0:ℝ))) := by
        refine tendsto_finsetSum _ fun a _ => ?_
        have := ((v1 a).sub_const (f.coeff a.1)).abs
        rwa [sub_self, abs_zero] at this
      rwa [Finset.sum_const_zero] at this

/-- Coordinates may be multiplied in below the top degree. -/
theorem E_mul (hh : 1 ≤ h) (i : ι) {f : MvPolynomial ι ℝ} (hf : f ∈ V.E) (low : f ∈ Low (h-1)) :
    MvPolynomial.X i * f ∈ V.E := by
  obtain ⟨-, F, F1, F2, F3⟩ := hf
  have lowX : MvPolynomial.X i * f ∈ Low h := by
    have := Low_mul' (Hom_low 1 (X_hom i)) low
    exact Low_mono (by omega) this
  -- the products that vanish at the types
  choose x hx using fun m : {m : ι → ℕ // ∑ i, m i = h} => exists_count h m.1 m.2
  let x' : (ι →₀ ℕ) → Fin h → ι := fun m => if k : ∑ i, m i = h then x ⟨m, k⟩ else fun _ => i
  let π : ℕ → (ι →₀ ℕ) → MvPolynomial ι ℝ := fun j m =>
    ∏ k, (MvPolynomial.X (x' m k) - MvPolynomial.C (V.U j k (x' m k)))
  have π0 : ∀ j m k, MvPolynomial.eval (V.U j k) (π j m) = 0 := fun j m k => by
    simp only [π]
    rw [map_prod]
    exact Finset.prod_eq_zero (mem_univ k) (by simp)
  have nX : ∀ i, nrm (MvPolynomial.X i : MvPolynomial ι ℝ) = 1 := fun i => by
    have := nrm_monomial (Finsupp.single i 1) (1:ℝ); rwa [abs_one] at this
  have πn : ∀ j m, nrm (π j m) ≤ 2 ^ h := fun j m => by
    refine (nrm_prod _ _).trans ?_
    have : ∏ k, nrm (MvPolynomial.X (x' m k) - MvPolynomial.C (V.U j k (x' m k)) :
        MvPolynomial ι ℝ) ≤ ∏ _k : Fin h, (2:ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ => nrm_nonneg _) fun k _ => ?_
      rw [sub_eq_add_neg]
      refine (nrm_add _ _).trans ?_
      have h2 : nrm (MvPolynomial.C (V.U j k (x' m k)) : MvPolynomial ι ℝ) = |V.U j k (x' m k)| :=
        nrm_monomial 0 _
      rw [nrm_neg, nX, h2]
      have := simplex_abs (V.simp j k) (x' m k)
      linarith
    rwa [Finset.prod_const, card_univ, Fintype.card_fin] at this
  have πl : ∀ j (m : ι →₀ ℕ), ∑ i, m i = h → π j m - MvPolynomial.monomial m 1 ∈ Low h := by
    intro j m hm
    have key : ∀ s : Finset (Fin h), ∏ k ∈ s, (MvPolynomial.X (x' m k) -
        MvPolynomial.C (V.U j k (x' m k))) - ∏ k ∈ s, MvPolynomial.X (x' m k) ∈
        (Low s.card : Submodule ℝ (MvPolynomial ι ℝ)) ∧
        ∏ k ∈ s, MvPolynomial.X (x' m k) ∈ (Hom s.card : Submodule ℝ (MvPolynomial ι ℝ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, sub_self, Finset.card_empty]
        exact ⟨Submodule.zero_mem _, one_hom⟩
      | insert k s hk ih =>
        rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.card_insert_of_notMem hk]
        set A := ∏ k ∈ s, (MvPolynomial.X (x' m k) - MvPolynomial.C (V.U j k (x' m k)))
        set B : MvPolynomial ι ℝ := ∏ k ∈ s, MvPolynomial.X (x' m k)
        have c : (MvPolynomial.C (V.U j k (x' m k)) : MvPolynomial ι ℝ) ∈ Low 1 := by
          rw [← mul_one (MvPolynomial.C _), ← MvPolynomial.smul_eq_C_mul]
          exact Submodule.smul_mem _ _ (Hom_low 0 one_hom)
        refine ⟨?_, by rw [add_comm]; exact Hom_mul (X_hom _) ih.2⟩
        have e : (MvPolynomial.X (x' m k) - MvPolynomial.C (V.U j k (x' m k))) * A -
            MvPolynomial.X (x' m k) * B = MvPolynomial.X (x' m k) * (A - B) -
            MvPolynomial.C (V.U j k (x' m k)) * ((A - B) + B) := by ring
        rw [e]
        refine Submodule.sub_mem _ ?_ ?_
        · have := Low_mul' (Hom_low 1 (X_hom (x' m k))) ih.1
          rwa [add_comm] at this
        · have := Low_mul c (Submodule.add_mem _ (Low_mono (Nat.le_succ _) ih.1) (Hom_low _ ih.2))
          rwa [add_comm] at this
    have e : MvPolynomial.monomial m (1:ℝ) = ∏ k, MvPolynomial.X (x' m k) := by
      refine MvPolynomial.funext fun p => ?_
      rw [eval_monomial_mon, map_prod]
      simp only [MvPolynomial.eval_X]
      have c : count (x' m) = m := by
        simp only [x', dite_eq_left hm]; exact hx ⟨m, hm⟩
      rw [prod_count, c]
    have := (key univ).1
    rw [card_univ, Fintype.card_fin, ← e] at this
    exact this
  let top : MvPolynomial ι ℝ → Finset (ι →₀ ℕ) := fun g => g.support.filter fun m => ∑ i, m i = h
  let G : ℕ → MvPolynomial ι ℝ := fun j => MvPolynomial.X i * F j -
    ∑ m ∈ top (MvPolynomial.X i * F j), (MvPolynomial.X i * F j).coeff m • π j m
  have fl : ∀ j, MvPolynomial.X i * F j ∈ Low (h+1) := fun j => by
    have := Low_mul' (Hom_low 1 (X_hom i)) (F1 j)
    rwa [add_comm] at this
  refine ⟨lowX, G, fun j => ?_, fun j k => ?_, ?_⟩
  · set g := MvPolynomial.X i * F j with hg
    have e : G j = ∑ m ∈ g.support.filter (fun m => ¬ ∑ i, m i = h),
        g.coeff m • MvPolynomial.monomial m (1:ℝ) -
        ∑ m ∈ top g, g.coeff m • (π j m - MvPolynomial.monomial m 1) := by
      change g - _ = _
      conv_lhs => arg 1; rw [expand g]
      rw [← Finset.sum_filter_add_sum_filter_not g.support fun m => ∑ i, m i = h]
      simp only [smul_sub, Finset.sum_sub_distrib, top]
      abel
    rw [e]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨m, ?_, rfl⟩)) (Submodule.sum_mem _ fun m hm =>
        Submodule.smul_mem _ _ (πl j m (Finset.mem_filter.mp hm).2))
    obtain ⟨hm, ne⟩ := Finset.mem_filter.mp hm
    have := Sp_support (fl j) m hm
    have : ∑ i, m i < h + 1 := this
    omega
  · simp only [G]
    rw [map_sub, map_mul, F2, mul_zero, map_sum, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [MvPolynomial.smul_eval, π0, mul_zero]
  · refine conv_of_le (e := fun j => nrm (F j - f) + nrm (F j - f) * 2 ^ h) (fun j => ?_) (by
      have := (Tendsto.add F3 (Tendsto.mul_const ((2:ℝ)^h) F3)); rwa [zero_mul, add_zero] at this)
    have d : nrm (MvPolynomial.X i * F j - MvPolynomial.X i * f) ≤ nrm (F j - f) := by
      rw [← mul_sub]
      refine (nrm_mul _ _).trans ?_
      rw [nX, one_mul]
    have e : G j - MvPolynomial.X i * f = (MvPolynomial.X i * F j - MvPolynomial.X i * f) +
        -∑ m ∈ top (MvPolynomial.X i * F j), (MvPolynomial.X i * F j).coeff m • π j m := by
      simp only [G]; abel
    rw [e]
    refine (nrm_add _ _).trans (add_le_add d ?_)
    rw [nrm_neg]
    refine (nrm_sum _ _).trans ?_
    set g := MvPolynomial.X i * F j - MvPolynomial.X i * f with hg
    have same : ∀ m ∈ top (MvPolynomial.X i * F j), (MvPolynomial.X i * F j).coeff m = g.coeff m ∧
        m ∈ g.support := by
      intro m hm
      obtain ⟨hm, eh⟩ := Finset.mem_filter.mp hm
      have z : (MvPolynomial.X i * f).coeff m = 0 := by
        by_contra ne
        have := Sp_support lowX m (MvPolynomial.mem_support_iff.mpr ne)
        have : ∑ i, m i < h := this
        omega
      have c : g.coeff m = (MvPolynomial.X i * F j).coeff m := by
        rw [hg, AddMonoidAlgebra.coeff_sub, sub_apply, z, sub_zero]
      exact ⟨c.symm, MvPolynomial.mem_support_iff.mpr (c ▸ MvPolynomial.mem_support_iff.mp hm)⟩
    calc _ ≤ ∑ m ∈ top (MvPolynomial.X i * F j), |g.coeff m| * 2 ^ h := by
          refine Finset.sum_le_sum fun m hm => (nrm_smul _ _).trans ?_
          rw [(same m hm).1]
          exact mul_le_mul_of_nonneg_left (πn j m) (abs_nonneg _)
      _ ≤ nrm g * 2 ^ h := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (same m hm).2)
            fun _ _ _ => abs_nonneg _
      _ ≤ _ := mul_le_mul_of_nonneg_right d (by positivity)

end Viol
end Near
end ChangingBlocks
