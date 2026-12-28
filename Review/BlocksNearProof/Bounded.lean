module

public import Review.BlocksNearProof.Build

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Full leading space: the moments stay bounded -/

noncomputable section
open Finset MeasureTheory Filter Topology
open scoped Classical
namespace ChangingBlocks
namespace Near

variable {ι : Type*} [Fintype ι] {b h n : ℕ}

/-- A largest weighted moment is visible when the moments up to degree 2n are bounded by
a multiple of those up to degree n. -/
theorem final_bound (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) (hh : 2 * h < bound (Fintype.card ι) b)
    {K : ℝ} (K0 : 0 ≤ K) : ∃ C : ℝ, ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν →
      ∀ U : Fin h → ι → ℝ, (∀ᵐ p ∂μ, ∃ j, p = U j) → ∀ T : ℝ, 0 < T → 2 * T = total μ ν n →
      (∀ a : ι → ℕ, ∑ i, a i ≤ 2 * n → |moment μ ν a| ≤ K * T) →
      T ≤ C * worst pooled b n μ ν := by
  set R : ℝ := 8*n+1 with hR
  have R1 : 1 ≤ R := by rw [hR]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have R0 : 0 < R := by linarith
  set c : ℝ := ((Fintype.card ι : ℝ) ^ n + 1)⁻¹ with hc
  have c0 : 0 < c := by positivity
  have c1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith [show (0:ℝ) ≤ (Fintype.card ι : ℝ)^n by positivity])
  set θ : ℝ := c / (2 * (K+1) * R ^ (4*n^2)) with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    have : 1 ≤ R ^ (4*n^2) := one_le_pow₀ R1
    nlinarith
  refine ⟨R ^ (4*n^2) * (3/2) / (θ ^ n * c), fun μ ν hμ hν U hU T T0 tot bd => ?_⟩
  obtain ⟨z, hz, zT⟩ : ∃ a : ι → ℕ, ∑ i, a i = n ∧ c * T ≤ |moment μ ν a| := by
    by_contra no
    push Not at no
    have h1 := total_le (μ := μ) (ν := ν) (n := n) (K := c * T) fun a ha => (no a ha).le
    have h3 : (Fintype.card ι : ℝ) ^ n * c ≤ 1 := by
      rw [hc, ← div_eq_mul_inv, div_le_one (by positivity)]; linarith
    nlinarith
  obtain ⟨g, hg, top⟩ := Finset.exists_max_image (upTo ι (2*n))
    (fun a => R ^ squares a * θ ^ (∑ i, a i) * |moment μ ν a|) ⟨0, mem_upTo.mpr (by simp)⟩
  rw [mem_upTo] at hg
  have top : ∀ a : ι → ℕ, ∑ i, a i ≤ 2 * n → R ^ squares a * θ ^ (∑ i, a i) * |moment μ ν a| ≤
      R ^ squares g * θ ^ (∑ i, g i) * |moment μ ν g| := fun a ha => top a (mem_upTo.mpr ha)
  have low : θ ^ n * (c * T) ≤ R ^ squares g * θ ^ (∑ i, g i) * |moment μ ν g| := by
    refine le_trans ?_ (top z (by omega))
    rw [hz]
    have : 1 ≤ R ^ squares z := one_le_pow₀ R1
    have h2 : θ ^ n ≤ R ^ squares z * θ ^ n := le_mul_of_one_le_left (by positivity) this
    exact mul_le_mul h2 zT (by positivity) (by positivity)
  have lpos : 0 < θ ^ n * (c * T) := by positivity
  have ne : moment μ ν g ≠ 0 := by
    intro e
    rw [e, abs_zero, mul_zero] at low
    exact absurd low (not_le.mpr lpos)
  have Rg : R ^ squares g ≤ R ^ (4*n^2) := pow_le_pow_right₀ R1
    ((squares_le_sq g).trans ((Nat.mul_le_mul hg hg).trans (le_of_eq (by ring))))
  have deg : ∑ i, g i ≤ n := by
    by_contra big
    have a1 : θ ^ (∑ i, g i) ≤ θ ^ (n+1) := pow_le_pow_of_le_one θ0.le θ1 (by omega)
    have a2 : R ^ squares g * θ ^ (∑ i, g i) * |moment μ ν g| ≤
        R ^ (4*n^2) * θ ^ (n+1) * ((K+1) * T) := by
      refine mul_le_mul (mul_le_mul Rg a1 (by positivity) (by positivity)) ?_ (abs_nonneg _)
        (by positivity)
      exact (bd g hg).trans (by nlinarith)
    have a3 : R ^ (4*n^2) * θ ^ (n+1) * ((K+1) * T) = θ ^ n * (c * T) / 2 := by
      have : R ^ (4*n^2) * θ * (K+1) = c / 2 := by rw [hθ]; field_simp
      calc _ = θ ^ n * (R ^ (4*n^2) * θ * (K+1)) * T := by rw [pow_succ θ n]; ring
        _ = _ := by rw [this]; ring
    linarith
  have vis := visible hμ hν hb hm hh hU ne θ0 (R := R) (by
      rw [hR]
      have : ((∑ i, g i : ℕ) : ℝ) ≤ n := by exact_mod_cast deg
      linarith) fun a ha => top a (by omega)
  have mono := worst_mono pooled_drops hμ hν b deg
  have up : θ ^ n * (c * T) ≤ R ^ (4*n^2) * |moment μ ν g| := by
    refine low.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ θ0.le θ1)).trans Rg
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h1 : |moment μ ν g| ≤ 3/2 * worst pooled b n μ ν := by
    have : worst pooled b (∑ i, g i) μ ν ≤ worst pooled b n μ ν := mono
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ R ^ (4*n^2) by positivity)
  calc T * (θ ^ n * c) = θ ^ n * (c * T) := by ring
    _ ≤ R ^ (4*n^2) * (3/2 * worst pooled b n μ ν) := up.trans h2
    _ = _ := by ring

theorem split_exp {m : ι →₀ ℕ} {s : ℕ} (hs : s ≤ ∑ i, m i) :
    ∃ u w : ι →₀ ℕ, m = u + w ∧ ∑ i, u i = s := by
  obtain ⟨v, hv, sv⟩ := exists_part (g := m) hs
  refine ⟨Finsupp.equivFunOnFinite.symm v, Finsupp.equivFunOnFinite.symm fun i => m i - v i, ?_, sv⟩
  ext i
  have := hv i
  change m i = v i + (m i - v i)
  omega

namespace Viol

variable (V : Viol ι b h n)

theorem bounded (hh : 2 ≤ h) (hn : n = 2*h-2 ∨ n = 2*h-1)
    (full : ∀ q ∈ Hom (h-1), ∃ f ∈ V.E, f - q ∈ Low (h-1)) (e : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∀ m : ι →₀ ℕ, ∑ i, m i ≤ n + e →
      |V.l j (MvPolynomial.monomial m 1)| ≤ K := by
  induction e with
  | zero => exact ⟨1, zero_le_one, Filter.Eventually.of_forall fun j m hm => V.l_unit j m hm⟩
  | succ e ih =>
  obtain ⟨K, K0, hK⟩ := ih
  have ex : ∀ u : ι →₀ ℕ, ∃ (f : MvPolynomial ι ℝ) (F : ℕ → MvPolynomial ι ℝ), ∑ i, u i = h-1 →
      f ∈ Low h ∧ f - MvPolynomial.monomial u 1 ∈ Low (h-1) ∧ (∀ j, F j ∈ Low h) ∧
      (∀ j k, MvPolynomial.eval (V.U j k) (F j) = 0) ∧ conv F f := by
    intro u
    by_cases hu : ∑ i, u i = h-1
    · obtain ⟨f, ⟨f1, F, F1, F2, F3⟩, lf⟩ := full (MvPolynomial.monomial u 1)
        (Submodule.subset_span ⟨u, hu, rfl⟩)
      exact ⟨f, F, fun _ => ⟨f1, lf, F1, F2, F3⟩⟩
    · exact ⟨0, fun _ => 0, fun k => absurd k hu⟩
  choose f F hF using ex
  let S : Finset (ι →₀ ℕ) := (upTo ι (h-1)).image Finsupp.equivFunOnFinite.symm
  have memS : ∀ u : ι →₀ ℕ, ∑ i, u i = h-1 → u ∈ S := fun u hu =>
    Finset.mem_image.mpr ⟨u, mem_upTo.mpr hu.le, by ext i; rfl⟩
  set A : ℝ := ∑ u ∈ S, nrm (f u) with hA
  have A0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => nrm_nonneg _
  have nA : ∀ u ∈ S, nrm (f u) ≤ A := fun u hu =>
    Finset.single_le_sum (f := fun u => nrm (f u)) (fun _ _ => nrm_nonneg _) hu
  set ε : ℝ := (4 * (A+1))⁻¹ with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have εA : ε * (A+1) = 1/4 := by rw [hε]; field_simp
  have near : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∀ u ∈ S, ∑ i, u i = h-1 →
      nrm (F u j - f u) < ε := by
    refine (Filter.eventually_all_finset _).mpr fun u _ => ?_
    by_cases hu : ∑ i, u i = h-1
    · exact ((hF u hu).2.2.2.2.eventually (gt_mem_nhds ε0)).mono fun j hj _ => hj
    · exact Filter.Eventually.of_forall fun j k => absurd k hu
  set B : ℝ := 2 * (A+1)^2 + (A^2+1) * K with hB
  refine ⟨2*B + K, by positivity, ?_⟩
  filter_upwards [hK, near] with j hK near
  -- the largest moment through the next degree
  obtain ⟨a, ha, top⟩ := Finset.exists_max_image (upTo ι (n+(e+1)))
    (fun a => |V.l j (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) 1)|)
    ⟨0, mem_upTo.mpr (by simp)⟩
  set M := |V.l j (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) 1)| with hM
  have M0 : 0 ≤ M := abs_nonneg _
  have all : ∀ m : ι →₀ ℕ, ∑ i, m i ≤ n+(e+1) → |V.l j (MvPolynomial.monomial m 1)| ≤ M := by
    intro m hm
    have := top m (mem_upTo.mpr hm)
    have eq : Finsupp.equivFunOnFinite.symm (m : ι → ℕ) = m := by ext i; rfl
    rwa [eq] at this
  have key : ∀ m : ι →₀ ℕ, ∑ i, m i = n+e+1 → |V.l j (MvPolynomial.monomial m 1)| ≤ B + M/2 := by
    intro m hm
    obtain ⟨u, r, rfl, su⟩ := split_exp (m := m) (s := h-1) (by omega)
    simp only [add_apply, Finset.sum_add_distrib] at hm
    obtain ⟨u', w, rfl, su'⟩ := split_exp (m := r) (s := h-1) (by omega)
    simp only [add_apply, Finset.sum_add_distrib] at hm
    obtain ⟨f1, f2, F1, F2, -⟩ := hF u su
    obtain ⟨g1, g2, G1, G2, -⟩ := hF u' su'
    have nf := nA u (memS u su)
    have ng := nA u' (memS u' su')
    have df := near u (memS u su) su
    have dg := near u' (memS u' su') su'
    set q : MvPolynomial ι ℝ := MvPolynomial.monomial w 1 with hq
    have qn : nrm q = 1 := by rw [hq, nrm_monomial, abs_one]
    have ql : q ∈ Low (∑ i, w i + 1) := Submodule.subset_span ⟨w, Nat.lt_succ_self _, rfl⟩
    set x : MvPolynomial ι ℝ := MvPolynomial.monomial u 1
    set y : MvPolynomial ι ℝ := MvPolynomial.monomial u' 1
    have xn : nrm x = 1 := by rw [nrm_monomial, abs_one]
    have yn : nrm y = 1 := by rw [nrm_monomial, abs_one]
    have h1 : h - 1 + 1 = h := by omega
    have xl : x ∈ Low (h-1+1) := Submodule.subset_span ⟨u, by omega, rfl⟩
    have split : MvPolynomial.monomial (u + (u' + w)) (1:ℝ) = F u j * F u' j * q -
        (f u * f u' - x * y) * q - (F u j * F u' j - f u * f u') * q := by
      have : MvPolynomial.monomial (u + (u' + w)) (1:ℝ) = x * y * q := by
        rw [← add_assoc, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
          one_mul, one_mul]
      rw [this]; ring
    have p1 : |V.l j (F u j * F u' j * q)| ≤ 2 * (A+1)^2 := by
      have sq : ∀ v ∈ S, ∑ i, v i = h-1 → |V.l j (F v j * F v j)| ≤ (A+1)^2 := by
        intro v hv sv
        have l1 : F v j ∈ Low (h-1+1) := h1.symm ▸ (hF v sv).2.2.1 j
        have := V.l_low j (Low_mono (by omega : h + (h-1) ≤ n+1) (Low_mul ((hF v sv).2.2.1 j) l1))
        have nF : nrm (F v j) ≤ A + 1 := by
          have e : F v j = (F v j - f v) + f v := by abel
          rw [e]
          have := near v hv sv
          exact (nrm_add _ _).trans (by linarith [nA v hv])
        refine this.trans ((nrm_mul _ _).trans ?_)
        rw [sq]
        exact mul_le_mul nF nF (nrm_nonneg _) (by linarith)
      have := V.l_amgm j (q := q) (F2 j) (G2 j) (s := 1) one_pos
      rw [qn, one_mul, one_mul, inv_one, one_mul] at this
      linarith [sq u (memS u su) su, sq u' (memS u' su') su']
    have p2 : |V.l j ((f u * f u' - x * y) * q)| ≤ (A^2+1) * K := by
      have low : (f u * f u' - x * y) * q ∈ Low (n+e+1) := by
        have : f u * f u' - x * y = (f u - x) * f u' + x * (f u' - y) := by ring
        rw [this]
        refine Low_mono (by omega) (Low_mul (s := (h-1)+(h-1)) (Submodule.add_mem _ ?_ ?_) ql)
        · exact Low_mul f2 (h1.symm ▸ g1)
        · exact Low_mul' xl g2
      refine (V.l_le j (S := K) fun m hm => hK m (Nat.lt_succ_iff.mp (Sp_support low m hm))).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ K0
      refine (nrm_mul _ _).trans ?_
      rw [qn, mul_one, sub_eq_add_neg]
      refine (nrm_add _ _).trans ?_
      rw [nrm_neg]
      have a1 : nrm (f u * f u') ≤ A^2 := (nrm_mul _ _).trans (by
        rw [sq]; exact mul_le_mul nf ng (nrm_nonneg _) A0)
      have a2 : nrm (x * y) ≤ 1 := (nrm_mul _ _).trans (by rw [xn, yn, one_mul])
      linarith
    have p3 : |V.l j ((F u j * F u' j - f u * f u') * q)| ≤ M/2 := by
      have low : (F u j * F u' j - f u * f u') * q ∈ Low (n+(e+1)+1) := by
        refine Low_mono (by omega) (Low_mul (s := h+(h-1)) (Submodule.sub_mem _ ?_ ?_) ql)
        · exact Low_mul (F1 j) (h1.symm ▸ G1 j)
        · exact Low_mul f1 (h1.symm ▸ g1)
      refine (V.l_le j (S := M) fun m hm => all m (Nat.lt_succ_iff.mp (Sp_support low m hm))).trans ?_
      rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ M0
      refine (nrm_mul _ _).trans ?_
      rw [qn, mul_one]
      have : F u j * F u' j - f u * f u' = (F u j - f u) * ((F u' j - f u') + f u') +
          f u * (F u' j - f u') := by ring
      rw [this]
      refine (nrm_add _ _).trans ?_
      have b1 : nrm ((F u j - f u) * ((F u' j - f u') + f u')) ≤ ε * (A+1) := by
        refine (nrm_mul _ _).trans (mul_le_mul df.le ((nrm_add _ _).trans (by linarith))
          (nrm_nonneg _) ε0.le)
      have b2 : nrm (f u * (F u' j - f u')) ≤ (A+1) * ε :=
        (nrm_mul _ _).trans (mul_le_mul (by linarith) dg.le (nrm_nonneg _) (by linarith))
      rw [mul_comm (A+1) ε] at b2
      rw [εA] at b1 b2
      norm_num at b1 b2 ⊢
      linarith
    rw [split, map_sub, map_sub]
    have t1 := abs_sub (V.l j (F u j * F u' j * q) - V.l j ((f u * f u' - x * y) * q))
      (V.l j ((F u j * F u' j - f u * f u') * q))
    have t2 := abs_sub (V.l j (F u j * F u' j * q)) (V.l j ((f u * f u' - x * y) * q))
    rw [hB]
    linarith
  have Mle : M ≤ 2*B + K := by
    have B0 : 0 ≤ B := by positivity
    rcases Nat.lt_or_ge (n+e) (∑ i, a i) with lt | le
    · have h1 : ∑ i, a i = n+e+1 := by have := mem_upTo.mp ha; omega
      have := key (Finsupp.equivFunOnFinite.symm a) h1
      rw [← hM] at this
      linarith
    · have := hK (Finsupp.equivFunOnFinite.symm a) le
      rw [← hM] at this
      linarith
  exact fun m hm => (all m hm).trans Mle

include V in
/-- There is no violating sequence. -/
theorem false_of (hh : 2 ≤ h) (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι)
    (hF : 2 * h < bound (Fintype.card ι) b) (hn : n = 2*h-2 ∨ n = 2*h-1)
    (small : b + 2 ≤ Fintype.card ι ∨ (Fintype.card ι = 3 ∧ b = 2 ∧ h = 2)) : False := by
  by_cases pr : ∃ q ∈ Hom (h-1), ¬ ∃ f ∈ V.E, f - q ∈ Low (h-1)
  · exact V.proper_false hh hb hn small pr
  · push Not at pr
    obtain ⟨K, K0, hK⟩ := V.bounded hh hn pr n
    obtain ⟨C, hC⟩ := final_bound (ι := ι) (n := n) hb hm hF K0
    obtain ⟨N, hN⟩ := exists_nat_ge C
    have late : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), N ≤ j :=
      Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop N)
    obtain ⟨j, hj, Nj⟩ := (hK.and late).exists
    have T0 := V.T_pos j
    have := hC (V.μ j) (V.ν j) (V.hμ j) (V.hν j) (V.U j) (V.car j) (V.T j) T0
      (distance_kept (V.hμ j) (V.hν j) ∅ n) fun a ha => by
        have := hj (Finsupp.equivFunOnFinite.symm a) (by
          change ∑ i, a i ≤ n + n; omega)
        rw [l_mono, abs_div, abs_of_pos T0, div_le_iff₀ T0] at this
        exact this
    have w := worst_nonneg (μ := V.μ j) (ν := V.ν j) pooled b n
    have Cj : C ≤ (j:ℝ) := hN.trans (by exact_mod_cast Nj)
    have := this.trans (mul_le_mul_of_nonneg_right Cj w)
    exact absurd (V.big j) (not_lt.mpr this)

end Viol
end Near
end ChangingBlocks
