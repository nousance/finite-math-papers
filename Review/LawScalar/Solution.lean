module

public import Review.LawScalarProof.Bound
public import Review.LawConstantsProof.Setup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

/-! Proofs of the statements of `Challenge.lean`. -/

noncomputable section
namespace FiniteMath.Verification.LawScalar
open Finset Filter

/-- An alphabet of residues modulo the prime `q` with its law `w`, and the exponent `α`. -/
structure Data (ι : Type) [Fintype ι] where
  q : ℕ
  letter : ι → ZMod q
  w : ι → ℝ
  α : ℝ

section Statements
variable {ι : Type} [Fintype ι] (D : Data ι)

/-- The largest atom. -/
def Data.p : ℝ := ⨆ x, D.w x

structure Data.Valid : Prop where
  prime : D.q.Prime
  distinct : Function.Injective D.letter
  pos : ∀ x, 0 < D.w x
  sum : ∑ x, D.w x = 1
  α_pos : 0 < D.α
  α_lt : D.α < Real.log D.q / Real.log (1 / D.p)

/-- The weights `ω_x`. -/
def Data.ω (x : ι) : ℝ := D.w x / D.p
/-- The number of letters. -/
def Data.N (_ : Data ι) : ℕ := Fintype.card ι
/-- The number `g` with `p^(-α) = q^(1-g)`. -/
def Data.g : ℝ := 1 - D.α * Real.log (1 / D.p) / Real.log D.q
def Data.β : ℝ := (1 - Real.cos (2 * Real.pi / D.q)) / (2 * D.N)
def c : ℝ := 1 / 10^6
def Data.r : ℝ := (1 + ((D.q:ℝ) - 1) * Real.exp (-(D.β * c))) / D.q
def Data.s₀ : ℝ := (D.r^(-(1 / (2 * D.α))) - 1)^2 / D.N
/-- The exponent `h`. -/
def Data.h (l : ℕ) : ℝ := 1 - D.α / (2 * l)

/-- The conditions on `l` in the proof. -/
structure Data.LargeEnough (l : ℕ) : Prop where
  one : 2 * D.α ≤ l
  two : D.p^(-(D.α / l)) ≤ 2 ∧ (D.N:ℝ)^(D.α / (2 * l)) ≤ 2 ∧ (l:ℝ)^(D.α / l) ≤ 2
  three : ((D.q:ℝ) - 1) * Real.exp (-(D.β * D.s₀ * l)) ≤ (D.q:ℝ)^D.g - 1

theorem one_lt_q (hD : D.Valid) : (1:ℝ) < D.q := by exact_mod_cast hD.prime.one_lt

theorem letters (hD : D.Valid) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hD.sum
  simp at this

theorem N_pos (hD : D.Valid) : (0:ℝ) < D.N := by
  have := letters D hD
  unfold Data.N
  exact_mod_cast Fintype.card_pos

theorem p_range (hD : D.Valid) : 0 < D.p ∧ (∀ x, D.w x ≤ D.p) ∧ 0 < Real.log (1/D.p) ∧
    D.α*Real.log (1/D.p) < Real.log D.q := by
  have hne := letters D hD
  have hx (x) : D.w x ≤ D.p := JSS.Constants.le_top _ _
  have hp0 : 0 < D.p := (hD.pos hne.some).trans_le (hx _)
  have hp1 : D.p ≤ 1 := ciSup_le fun x => by
    rw [← hD.sum]
    exact single_le_sum (fun y _ => (hD.pos y).le) (mem_univ x)
  have h0 : 0 ≤ Real.log (1/D.p) := Real.log_nonneg (by rwa [le_div_iff₀ hp0,one_mul])
  have h1 : 0 < Real.log (1/D.p) := by
    refine lt_of_le_of_ne h0 fun h => ?_
    have h2 := hD.α_pos.trans hD.α_lt
    rw [← h,div_zero] at h2
    exact lt_irrefl _ h2
  exact ⟨hp0,hx,h1,(lt_div_iff₀ h1).mp hD.α_lt⟩

theorem sum_ω (hD : D.Valid) : ∑ x, D.ω x = D.p⁻¹ := by
  unfold Data.ω
  rw [← sum_div,hD.sum,one_div]

/-- The remarks on the constants. -/
theorem constants (hD : D.Valid) : D.p^(-D.α) = (D.q:ℝ)^(1 - D.g) ∧ 0 < D.g ∧ D.g < 1 ∧ 0 < D.β ∧ 0 < D.r ∧ D.r < 1 ∧
    0 < D.s₀ := by
  have hq1 := one_lt_q D hD
  have hq0 : (0:ℝ) < D.q := by linarith
  have hl := Real.log_pos hq1
  obtain ⟨hp0,_,hL,hαL⟩ := p_range D hD
  have hN := N_pos D hD
  have hα := hD.α_pos
  have hg : 1 - D.g = D.α*Real.log (1/D.p)/Real.log D.q := by unfold Data.g; ring
  have hg0 : 0 < 1 - D.g := by rw [hg]; positivity
  have hg1 : 1 - D.g < 1 := by rw [hg,div_lt_one hl]; exact hαL
  have hπ : 2*Real.pi/D.q ≤ Real.pi := by
    have h2 : (2:ℝ) ≤ D.q := by exact_mod_cast hD.prime.two_le
    rw [div_le_iff₀ hq0]
    nlinarith [Real.pi_pos]
  have hcos : Real.cos (2*Real.pi/D.q) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ (by positivity)
    rwa [Real.cos_zero] at this
  have hβ : 0 < D.β := div_pos (by linarith) (by positivity)
  have hexp : Real.exp (-(D.β*c)) < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < D.β*c := mul_pos hβ (by unfold c; norm_num)
    linarith)
  have hr0 : 0 < D.r := div_pos (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (by linarith) (Real.exp_pos _).le)) hq0
  have hr1 : D.r < 1 := by
    unfold Data.r
    rw [div_lt_one hq0]
    nlinarith
  refine ⟨?_,by linarith,by linarith,hβ,hr0,hr1,?_⟩
  · rw [hg,Real.rpow_def_of_pos hp0,Real.rpow_def_of_pos hq0,one_div,Real.log_inv]
    congr 1
    field_simp
  · have : 1 < D.r^(-(1/(2*D.α))) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr0 hr1 (by
      have : 0 < 1/(2*D.α) := by positivity
      linarith)
    exact div_pos (pow_pos (by linarith) 2) hN

/-- All large `l` meet the conditions. -/
theorem large_enough (hD : D.Valid) : ∀ᶠ l : ℕ in atTop, D.LargeEnough l := by
  obtain ⟨_,hg,_,hβ,_,_,hs⟩ := constants D hD
  obtain ⟨hp0,_,_,_⟩ := p_range D hD
  have hN := N_pos D hD
  have hq1 := one_lt_q D hD
  have hlim : Tendsto (fun l : ℕ => D.α/(l:ℝ)) atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat D.α
  have e0 : ∀ᶠ l : ℕ in atTop, 2*D.α ≤ l := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have e1 : ∀ᶠ l : ℕ in atTop, D.p^(-(D.α/(l:ℝ))) ≤ 2 := by
    have h1 := (Real.continuousAt_const_rpow (b := 0) hp0.ne').tendsto.comp (by simpa using hlim.neg)
    rw [Real.rpow_zero] at h1
    exact h1.eventually_le_const (by norm_num)
  have e2 : ∀ᶠ l : ℕ in atTop, (D.N:ℝ)^(D.α/(2*(l:ℝ))) ≤ 2 := by
    have h0 : Tendsto (fun l : ℕ => D.α/(2*(l:ℝ))) atTop (nhds 0) := by
      have := hlim.div_const 2
      rw [zero_div] at this
      refine this.congr fun l => ?_
      rw [div_div,mul_comm]
    have h1 := (Real.continuousAt_const_rpow (b := 0) hN.ne').tendsto.comp h0
    rw [Real.rpow_zero] at h1
    exact h1.eventually_le_const (by norm_num)
  have e3 : ∀ᶠ l : ℕ in atTop, ((D.q:ℝ)-1)*Real.exp (-(D.β*D.s₀*l)) ≤ (D.q:ℝ)^D.g-1 := by
    have h0 : Tendsto (fun l : ℕ => -(D.β*D.s₀*(l:ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hβ hs))
    have h1 := (Real.tendsto_exp_atBot.comp h0).const_mul ((D.q:ℝ)-1)
    rw [mul_zero] at h1
    exact h1.eventually_le_const (by linarith [Real.one_lt_rpow hq1 hg])
  filter_upwards [e0,e1,e2,Scalar.eventually_exponent D.α,e3] with l h0 h1 h2 h3 h4
  exact ⟨h0,⟨h1,h2,h3⟩,h4⟩

/-- Lemma 17.1, the inequality (41), for every `l` that meets the conditions. -/
theorem scalar (hD : D.Valid) (l : ℕ) (hl : D.LargeEnough l) :
    3 / 4 ≤ D.h l ∧ ∀ u : ι → ℝ, (∀ x, 0 ≤ u x) → ∑ x, u x = 1 →
      1 / (D.q:ℝ) * ∑ ζ ∈ Polynomial.nthRootsFinset D.q (1:ℂ),
        ‖∑ x, ((D.ω x^(1 - D.h l) * u x^D.h l : ℝ) : ℂ) * ζ^(D.letter x).val‖^(2 * l) ≤ 1 := by
  obtain ⟨hpq,hg,_,hβ,hr0,hr1,hs⟩ := constants D hD
  obtain ⟨hp0,hx,_,_⟩ := p_range D hD
  have hN := N_pos D hD
  have hq1 := one_lt_q D hD
  have hq0 : (0:ℝ) < D.q := by linarith
  have hα := hD.α_pos
  have hl0 : (0:ℝ) < l := by linarith [hl.one]
  have hne := letters D hD
  have : Fact D.q.Prime := ⟨hD.prime⟩
  have hαl : D.α/l ≤ 1/2 := by rw [div_le_iff₀ hl0]; linarith [hl.one]
  have e1 : D.α/(2*l) = D.α/l/2 := by rw [div_div,mul_comm]
  have hh : D.h l = 1-D.α/l/2 := by unfold Data.h; rw [e1]
  have hh' : 1-D.h l = D.α/l/2 := by rw [hh]; ring
  refine ⟨by rw [hh]; linarith,fun u hu0 hu1 => ?_⟩
  rw [JSS.ScalarText.sum_roots,one_div,inv_mul_le_iff₀ hq0,mul_one]
  rw [hh']
  rw [hh]
  have hinv (t : ℝ) : (D.p⁻¹)^t = D.p^(-t) := by rw [Real.inv_rpow hp0.le,Real.rpow_neg hp0.le]
  refine JSS.ScalarText.scalar_one D.letter hD.distinct D.ω (fun x => div_pos (hD.pos x) hp0)
    (fun x => (div_le_one hp0).mpr (hx x)) hα hβ rfl (R := D.r) (s₀ := D.s₀) ?_ ?_ (by exact_mod_cast hl0) hαl ?_ ?_
    hl.two.2.2 ?_ hs u hu0 hu1
  · unfold Data.r
    rw [mul_div_cancel₀ _ hq0.ne']
    rfl
  · have h1 : 1 < D.r^(-(1/(2*D.α))) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr0 hr1 (by
      have : 0 < 1/(2*D.α) := by positivity
      linarith)
    have h2 : (Fintype.card ι:ℝ)*D.s₀ = (D.r^(-(1/(2*D.α)))-1)^2 := mul_div_cancel₀ _ hN.ne'
    rw [h2,Real.sqrt_sq (by linarith),add_sub_cancel,← Real.rpow_mul hr0.le]
    have h3 : -(1/(2*D.α))*(2*D.α) = -1 := by field_simp
    rw [h3,Real.rpow_neg_one,inv_mul_cancel₀ hr0.ne']
  · rw [← e1]; exact hl.two.2.1
  · rw [sum_ω D hD,hinv]; exact hl.two.1
  · rw [sum_ω D hD,hinv,hpq]
    calc _ ≤ (D.q:ℝ)^(1-D.g)*(D.q:ℝ)^D.g :=
          mul_le_mul_of_nonneg_left (by linarith [hl.three]) (Real.rpow_nonneg hq0.le _)
      _ = D.q := by rw [← Real.rpow_add hq0,sub_add_cancel,Real.rpow_one]

/-- Lemma 17.1 as stated: the inequality (41) for all large `l`. -/
theorem scalar_large (hD : D.Valid) : ∀ᶠ l : ℕ in atTop, ∀ u : ι → ℝ, (∀ x, 0 ≤ u x) → ∑ x, u x = 1 →
      1 / (D.q:ℝ) * ∑ ζ ∈ Polynomial.nthRootsFinset D.q (1:ℂ),
        ‖∑ x, ((D.ω x^(1 - D.h l) * u x^D.h l : ℝ) : ℂ) * ζ^(D.letter x).val‖^(2 * l) ≤ 1 := by
  filter_upwards [large_enough D hD] with l hl
  exact (scalar D hD l hl).2

end Statements
end FiniteMath.Verification.LawScalar
