module

public import FiniteMath.FiniteLaw.Moving.Dense
public import FiniteMath.FiniteLaw.JSSShannonResidualRate

/-! Uniform dense estimates after boundedly many row or column deletions. -/

@[expose] public section
noncomputable section
namespace JSS.Moving

open Filter Finset Shannon JSS.Sparse
open scoped Classical Topology

variable {ι : Type} {w : ι → ℝ}
    {q r k : ℕ} [Fact q.Prime] {A a : ι → ℤ_[q]}

abbrev Pos (w : ι → ℝ) := {i // 0 < w i}
def restrict (w : ι → ℝ) (i : Pos w) := w i
def Unequal (w : ι → ℝ) := ∃ x y, 0 < w x ∧ 0 < w y ∧ w x ≠ w y

theorem Unequal.two (u : Unequal w) : Two w := by
  obtain ⟨i,j,hi,hj,h⟩ := u
  exact ⟨i,j,fun e => h (congrArg w e),hi,hj⟩

theorem Two.nontrivial (two : Two w) : Nontrivial (Pos w) := by
  obtain ⟨i,j,h,hi,hj⟩ := two
  exact ⟨⟨⟨i,hi⟩,⟨j,hj⟩,fun e => h (congrArg Subtype.val e)⟩⟩

theorem restrict_pos (w : ι → ℝ) (i : Pos w) : 0 < restrict w i := i.property

variable [Fintype ι]

theorem sum_support (law : Law w) (f : ι → ℝ) (h : ∀ i, w i = 0 → f i = 0) :
    ∑ i : Pos w, f i.val = ∑ i, f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < w i) f]
  exact (add_eq_left.mpr (sum_eq_zero (fun i _ =>
    h i.val (le_antisymm (not_lt.mp i.property) (law.1 _))))).symm

theorem restrict_sum (law : Law w) : ∑ i, restrict w i = 1 :=
  (sum_support law w fun _ e => e).trans law.2

theorem restrict_entropy (law : Law w) : RateGap.entropy (restrict w) = entropy w := by
  exact congrArg Neg.neg (sum_support law (fun i => w i * Real.log (w i))
    (fun i hi => by simp [hi]))

theorem restrict_collision (law : Law w) (k : ℕ) :
    RateGap.collision (restrict w) k = RateGap.collision w k := by
  exact sum_support law (fun i => w i ^ (k+1)) (fun i hi => by simp [hi])

theorem dense_entropy (law : Law w) (two : Two w)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    {ε : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ᶠ p in moving w,
    ∀ m : ℕ, p.2 ≤ m → m ≤ 2*p.2 → ∀ U : Matrix (Fin m) (Fin p.2) ℤ_[q],
      (∑ X : Matrix (Fin m) (Fin p.2) ι, if DenseResidual W r (X.map A + U) then
        ∏ i, ∏ j, p.1 (X i j) else 0) ≤
      Real.exp (-(entropy w - ε) * r * p.2) := by
  let := two.nontrivial
  have hq : 1 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 := zero_lt_one.trans hq
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq
  have hH : 0 < entropy w := by
    rw [← restrict_entropy law]
    exact RateGap.entropy_pos (restrict_pos w) (restrict_sum law)
  have hcard : Fintype.card (Pos w) ≤ q := by
    refine (Fintype.card_subtype_le _).trans ?_
    simpa only [ZMod.card] using Fintype.card_le_of_injective _ ha
  have hHq : entropy w ≤ Real.log (q : ℝ) := by
    rw [← restrict_entropy law]
    exact (RateGap.entropy_le_log_card (restrict_pos w) (restrict_sum law)).trans
        (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hcard))
  obtain ⟨t, ht, htH⟩ := exists_between (max_lt hH
    (by linarith : entropy w - ε / 2 < entropy w))
  obtain ⟨ht0, htl⟩ := max_lt_iff.mp ht
  let h := t / Real.log q
  have hh : 0 < h := div_pos ht0 hlogq
  have hh' : h ≤ 1 := (div_le_one hlogq).mpr (htH.le.trans hHq)
  have hlog : h * Real.log q = t := div_mul_cancel₀ _ hlogq.ne'
  have hH' : h * Real.log q < entropy w := by rwa [hlog]
  obtain ⟨δ, hδ, hd⟩ := exists_between (lt_min (by norm_num : (0 : ℝ) < 1/8)
    (show 0 < ε / (6*t) by positivity))
  obtain ⟨hδ', hδt⟩ := lt_min_iff.mp hd
  have hsmall : 3*δ*t < ε/2 := by
    have he := (lt_div_iff₀ (by positivity : 0 < 6*t)).mp hδt
    nlinarith
  have hrate : entropy w - ε ≤ (1-3*δ)*h*Real.log q := by
    rw [mul_assoc, hlog]
    nlinarith
  obtain ⟨W₀, hW⟩ := dense_rate law two ha hδ hδ' hh hh' hH' hr
  refine ⟨W₀, fun W hW₀ => ?_⟩
  filter_upwards [hW W hW₀] with pair hn
  rcases pair with ⟨v,n⟩
  intro m hnm hm U
  refine (hn m hnm hm U).trans ?_
  rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_mul_natCast hq0.le,
    Real.rpow_def_of_pos hq0]
  apply Real.exp_le_exp.mpr
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) r))
    (Nat.cast_nonneg (α := ℝ) n)
  nlinarith only [he]

/-- Convert a joint eventual claim to a single neighbourhood and cutoff. -/
theorem box {P : (ι → ℝ) → ℕ → Prop}
    (h : ∀ᶠ p in moving w, P p.1 p.2) :
    ∃ N : ℕ, ∀ᶠ v in near w, ∀ n ≥ N, P v n := by
  obtain ⟨s,hs,t,ht,contained⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (show ∀ᶠ n : ℕ in atTop, n ∈ t from ht)
  exact ⟨N, Filter.mem_of_superset hs (fun v hv n hn => contained (a := (v,n)) ⟨hv,hN n hn⟩)⟩

theorem residual (law : Law w) (two : Two w)
    (ha : Function.Injective (fun i => PadicInt.toZMod (a i)))
    {α : ℝ} (hα : Real.exp (-entropy w) < α) :
    ∃ W : ℕ, ∀ᶠ p in moving w,
      DenseBound p.1 a W k p.2 (fun r n => (α ^ r) ^ n) := by
  obtain ⟨δ₀, hδ₀, hδα⟩ := exists_between hα
  have hδpos : 0 < δ₀ := (Real.exp_pos _).trans hδ₀
  let ε := entropy w + Real.log δ₀
  have hε : 0 < ε := by
    have hl := Real.strictMonoOn_log (Real.exp_pos _) hδpos hδ₀
    rw [Real.log_exp] at hl
    dsimp [ε]
    linarith
  have hδexp : Real.exp (-(entropy w - ε)) = δ₀ := by
    have he : -(entropy w - ε) = Real.log δ₀ := by dsimp [ε]; ring
    rw [he, Real.exp_log hδpos]
  let P (r W : ℕ) (v : ι → ℝ) (h : ℕ) : Prop :=
    ∀ m : ℕ, h ≤ m → m ≤ 2*h →
      ∀ U : Matrix (Fin m) (Fin h) ℤ_[q],
        (∑ X : Matrix (Fin m) (Fin h) ι,
          if DenseResidual W r (X.map a + U) then ∏ i, ∏ j, v (X i j) else 0) ≤ (δ₀^r)^h
  have hd (r : ℕ) (hr : 0 < r) : ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
      ∀ᶠ p in moving w, P r W p.1 p.2 := by
    obtain ⟨W₀, hW⟩ := dense_entropy law two ha hε hr
    refine ⟨W₀, fun W hW₀ => ?_⟩
    filter_upwards [hW W hW₀] with p hh
    rcases p with ⟨v,h⟩
    intro m hhm hm U
    rw [← hδexp, ← Real.exp_mul_natCast, ← Real.exp_mul_natCast]
    exact hh m hhm hm U
  have hw : ∀ᶠ W : ℕ in atTop, ∀ r ∈ Icc 1 k, ∀ᶠ p in moving w, P r W p.1 p.2 := by
    apply (eventually_all_finset _).mpr
    intro r hr
    exact eventually_atTop.mpr (hd r (mem_Icc.mp hr).1)
  obtain ⟨W, hW⟩ := hw.exists
  have hh : ∀ᶠ p in moving w, ∀ r ∈ Icc 1 k, P r W p.1 p.2 :=
    (eventually_all_finset _).mpr hW
  obtain ⟨H, hH⟩ := box (P := fun v h => ∀ r ∈ Icc 1 k, P r W v h) hh
  refine ⟨W, ?_⟩
  filter_upwards [tendsto_fst.eventually hH,
    tendsto_snd.eventually (eventually_ge_atTop (H + pivotBound W k)),
    tendsto_snd.eventually (eventually_ge_atTop (2 * pivotBound W k)),
    tendsto_snd.eventually (sparse_width_loss hδpos.le hδα (pivotBound W k))] with p hH hn hbig hwidth
  rcases p with ⟨w,n⟩
  dsimp only at hH hn hbig hwidth ⊢
  have htall : ∀ r : ℕ, 0 < r → r ≤ k →
      ∀ m h : ℕ, h ≤ m → m ≤ 2*h → m ≤ n → n ≤ h + pivotBound W k →
        ∀ U : Matrix (Fin m) (Fin h) ℤ_[q],
          (∑ X : Matrix (Fin m) (Fin h) ι,
            if DenseResidual W r (X.map a + U) then ∏ i, ∏ j, w (X i j) else 0) ≤
              (α^r)^n := by
    intro r hr hrk m h hle hm hmn hsmall U
    refine (hH h (by omega) r (mem_Icc.mpr ⟨hr, hrk⟩) m hle hm U).trans ?_
    rw [← pow_mul, ← pow_mul, Nat.mul_comm r h, Nat.mul_comm r n, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hδpos.le h) (hwidth h (hle.trans hmn) hsmall) r
  intro r hr hrk m h hm hh hm' hh' U
  rw [mass_eq]
  exact denseInput_of_tall hbig (fun r n => (α^r)^n) htall r hr hrk m h hm hh hm' hh' U

end JSS.Moving
