module

public import FiniteMath.FiniteLaw.JSSLikelihoodMoment
public import FiniteMath.FiniteLaw.JSSMultiplicityPatternStability

@[expose] public section

/-!
# The reference-pattern formula in a square-root neighbourhood

The three nonnegative error events of the fixed-law theorem are transferred
to a nearby law one at a time by Hölder's inequality. Their bases are raised
to a power `1 - 1/p` close to one, which keeps them below the main base, and
the likelihood moment costs `exp (K n^2 d^2)`. A log-weight radius `c / √n`
therefore preserves a fixed part of the exponential gap.
-/

noncomputable section
namespace JSS.Multiplicity
open Finset Filter Matrix
open scoped Classical

/-- A power close to one keeps a base strictly below a larger base. -/
theorem exists_holder_exponent {ρ M : ℝ} (hρ : 0 < ρ) (hρM : ρ < M) :
    ∃ p : ℕ, 2 ≤ p ∧ ρ ^ (1 - (p : ℝ)⁻¹) < M := by
  have hM : 0 < M := hρ.trans hρM
  have hr0 : 0 < ρ / M := div_pos hρ hM
  have hr1 : ρ / M < 1 := (div_lt_one hM).mpr hρM
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hρ hr1
  refine ⟨max m 2, le_max_right _ _, ?_⟩
  set p := max m 2 with hpdef
  have hp0 : p ≠ 0 := by omega
  have hpm : (ρ / M) ^ p < ρ :=
    (pow_le_pow_of_le_one hr0.le hr1.le (le_max_left m 2)).trans_lt hm
  have hroot : ρ / M < ρ ^ ((p : ℝ)⁻¹) := by
    have h := Real.rpow_lt_rpow (pow_nonneg hr0.le p) hpm
      (inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hp0 : (0 : ℝ) < p))
    rwa [Real.pow_rpow_inv_natCast hr0.le hp0] at h
  have hpos : 0 < ρ ^ ((p : ℝ)⁻¹) := Real.rpow_pos_of_pos hρ _
  rw [Real.rpow_sub hρ, Real.rpow_one, div_lt_iff₀ hpos]
  have := (div_lt_iff₀ hM).mp hroot
  linarith [mul_comm M (ρ ^ ((p : ℝ)⁻¹))]

/-- Real powers commute with natural powers on nonnegative bases. -/
theorem pow_rpow_comm' {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (α : ℝ) :
    (x ^ n) ^ α = (x ^ α) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_mul hx,
    mul_comm]

variable {ι : Type} [Fintype ι] [Nontrivial ι]
variable {F : Type*} [Field F] [Algebra ℚ F]

/-- The Hölder factor of a nearby law for `n × n` matrices. -/
def holderFactor (v w : ι → ℝ) (p n : ℕ) : ℝ :=
  (likelihoodMoment (JSS.Sparse.weight v)
    (JSS.Sparse.weight w (I := Fin n) (J := Fin n)) p) ^ ((p : ℝ)⁻¹)

/-- A change-of-law endpoint with a likelihood moment in place of a pointwise
likelihood bound. Every probabilistic error input is supplied by the existing
fixed-reference-law theorems. -/
theorem multiplicative_holder_change_of_law (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j) (k : ℕ) (hk : 0 < k) :
    ∃ (p : ℕ) (B : ℝ), 2 ≤ p ∧ 0 < B ∧ B < Exact.base a w k ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (v : ι → ℝ), (∀ i, 0 < v i) →
        |Exact.tail a v k n - reference_first_moment a ha w v k n| ≤
          holderFactor v w p n * B ^ n ∧
        |Exact.mass a v k n - reference_first_moment a ha w v k n| ≤
          holderFactor v w p n * B ^ n := by
  let hnz := injective_alphabet_has_nonzero a ha
  let G := Shannon.Counting.lawScalars w a hnz
  have hG : ∀ t ∈ G, Multipliers.IsLawMultiplier w a t :=
    fun t ht => (Shannon.Counting.mem_lawScalars hnz t).mp ht
  obtain ⟨C, θ, hC, hθ, hθM, hpairs⟩ :=
    label_pair_original_uniform_base (G := G) hpos hsum ha hnu hG hk
  obtain ⟨T, hT, hTM, hoff⟩ := Shannon.off_dominant_exponential a ha w hpos hsum hnu k hk
  obtain ⟨U, hU, hUM, hnext⟩ := Exact.smaller_tail a ha w hpos hsum k
  have hρ : 0 < max θ (max T U) := hθ.trans_le (le_max_left _ _)
  have hρM : max θ (max T U) < Exact.base a w k := max_lt hθM (max_lt hTM hUM)
  obtain ⟨p, hp, hpρ⟩ := exists_holder_exponent hρ hρM
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hpinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  have hpinv2 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    simpa using this
  set α : ℝ := 1 - (p : ℝ)⁻¹ with hα
  have hα0 : 0 < α := by linarith
  have hsmall {x : ℝ} (hx : 0 < x) (hxρ : x ≤ max θ (max T U)) :
      0 < x ^ α ∧ x ^ α < Exact.base a w k :=
    ⟨Real.rpow_pos_of_pos hx _, (Real.rpow_le_rpow hx.le hxρ hα0.le).trans_lt hpρ⟩
  obtain ⟨hθ0, hθ'⟩ := hsmall hθ (le_max_left _ _)
  obtain ⟨hT0, hT'⟩ := hsmall hT ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨hU0, hU'⟩ := hsmall hU ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨B, hB, hBM, hbudget⟩ := absorb_label_error_budget
    (L := fun n => Label G n k) hθ0.le hθ' hT0 hT' hU0 hU'
    (Real.rpow_nonneg hC α) (k+1) (fun n => label_card_polynomial G n k)
  let E (n : ℕ) (l : Label G n k) (X : Matrix (Fin n) (Fin n) ι) := labelEvent l (X.map a)
  let tail (n : ℕ) (X : Matrix (Fin n) (Fin n) ι) := (X.map a).rank + k ≤ n
  have hc (n : ℕ) (l : Label G n k) (X : Matrix (Fin n) (Fin n) ι) (h : E n l X) : tail n X :=
    dominant_rank ((Shannon.Counting.dominant_iff_labels hnz (X.map a)).mpr ⟨l, h⟩)
  have hr : ∀ᶠ n : ℕ in atTop,
      eventMass (JSS.Sparse.weight w) (fun X : Matrix (Fin n) (Fin n) ι =>
        tail n X ∧ ¬∃ l : Label G n k, E n l X) ≤ T^n := by
    filter_upwards [hoff] with n hn
    have he (X : Matrix (Fin n) (Fin n) ι) :
        (∃ l : Label G n k, E n l X) ↔
          dominant {t | Multipliers.IsLawMultiplier w a t} k (X.map a) :=
      (Shannon.Counting.dominant_iff_labels hnz (X.map a)).symm
    simpa only [eventMass, he, tail, JSS.Sparse.weight] using hn
  refine ⟨p, B, hp, hB, hBM, ?_⟩
  filter_upwards [hpairs, hr, hnext, hbudget] with n hp' hr' hn hb
  intro v hv
  set Λ : ℝ := holderFactor v w p n with hΛdef
  have hwv (X : Matrix (Fin n) (Fin n) ι) : 0 ≤ JSS.Sparse.weight v X :=
    prod_nonneg fun _ _ => prod_nonneg fun _ _ => (hv _).le
  have hww (X : Matrix (Fin n) (Fin n) ι) : 0 < JSS.Sparse.weight w X :=
    JSS.Sparse.weight_pos hpos X
  have hΛ : 0 ≤ Λ := Real.rpow_nonneg (likelihoodMoment_nonneg _ _ hwv hww p) _
  -- transfer of one event whose reference weight is at most `x`
  have htransfer (Ev : Matrix (Fin n) (Fin n) ι → Prop) {x : ℝ}
      (hx : eventMass (JSS.Sparse.weight w) Ev ≤ x) :
      eventMass (JSS.Sparse.weight v) Ev ≤ Λ * x ^ α := by
    have h0 : 0 ≤ eventMass (JSS.Sparse.weight w) Ev :=
      sum_nonneg fun X _ => by split <;> simp [(hww X).le]
    have h := eventMass_holder (JSS.Sparse.weight v) (JSS.Sparse.weight w) hwv hww
      (by omega : 1 ≤ p) Ev
    calc
      eventMass (JSS.Sparse.weight v) Ev ≤
          (eventMass (JSS.Sparse.weight w) Ev) ^ α * Λ := h
      _ ≤ x ^ α * Λ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0 hx hα0.le) hΛ
      _ = Λ * x ^ α := mul_comm _ _
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ n) ^ α = (x ^ α) ^ n := pow_rpow_comm' hx n α
  have hpairv (l m : Label G n k) (hlm : l ≠ m) :
      eventMass (JSS.Sparse.weight v) (fun X => E n l X ∧ E n m X) ≤
        Λ * (C ^ α * (θ ^ α) ^ n) := by
    have h := htransfer (fun X => E n l X ∧ E n m X) (hp' l m hlm)
    rwa [Real.mul_rpow hC (pow_nonneg hθ.le n), hpow θ hθ.le] at h
  have hoffv : eventMass (JSS.Sparse.weight v) (fun X : Matrix (Fin n) (Fin n) ι =>
      tail n X ∧ ¬∃ l : Label G n k, E n l X) ≤ Λ * (T ^ α) ^ n := by
    have h := htransfer _ hr'
    rwa [hpow T hT.le] at h
  have hnv : Exact.tail a v (k+1) n ≤ Λ * (U ^ α) ^ n := by
    have hn' : eventMass (JSS.Sparse.weight w)
        (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank + (k+1) ≤ n) ≤ U ^ n := by
      rw [eventMass_rank_tail]
      exact hn
    have h := htransfer _ hn'
    rwa [hpow U hU.le, eventMass_rank_tail] at h
  have ht := finite_tail_error (JSS.Sparse.weight v) hwv (E n) (tail n)
    (mul_nonneg hΛ (mul_nonneg (Real.rpow_nonneg hC α) (pow_nonneg hθ0.le n)))
    hpairv (hc n)
  have ht' : |Exact.tail a v k n - reference_first_moment a ha w v k n| ≤
      Λ * ((Fintype.card (Label G n k) : ℝ)^2 * (C ^ α * (θ ^ α) ^ n) + (T ^ α) ^ n) := by
    have h := ht.trans (add_le_add le_rfl hoffv)
    have heq : eventMass (JSS.Sparse.weight v) (tail n) = Exact.tail a v k n :=
      eventMass_rank_tail a v k n
    rw [heq] at h
    refine h.trans (le_of_eq ?_)
    ring
  have hcommon : Λ * ((Fintype.card (Label G n k) : ℝ)^2 * (C ^ α * (θ ^ α) ^ n) +
      (T ^ α) ^ n + (U ^ α) ^ n) ≤ Λ * B ^ n :=
    mul_le_mul_of_nonneg_left hb hΛ
  constructor
  · exact ht'.trans ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (pow_nonneg hU0.le n)) hΛ).trans hcommon)
  · have hsplit := Exact.split_tail a v k n
    have hnonneg := Exact.tail_nonneg a hv (k+1) n
    have hid : Exact.mass a v k n - reference_first_moment a ha w v k n =
        (Exact.tail a v k n - reference_first_moment a ha w v k n) -
          Exact.tail a v (k+1) n := by linarith
    calc
      |Exact.mass a v k n - reference_first_moment a ha w v k n| =
          |(Exact.tail a v k n - reference_first_moment a ha w v k n) -
            Exact.tail a v (k+1) n| := congrArg abs hid
      _ ≤ |Exact.tail a v k n - reference_first_moment a ha w v k n| +
          |Exact.tail a v (k+1) n| := abs_sub _ _
      _ ≤ Λ * ((Fintype.card (Label G n k) : ℝ)^2 * (C ^ α * (θ ^ α) ^ n) + (T ^ α) ^ n) +
          Λ * (U ^ α) ^ n := by
        rw [abs_of_nonneg hnonneg]
        exact add_le_add ht' hnv
      _ = Λ * ((Fintype.card (Label G n k) : ℝ)^2 * (C ^ α * (θ ^ α) ^ n) + (T ^ α) ^ n +
          (U ^ α) ^ n) := by ring
      _ ≤ Λ * B ^ n := hcommon

omit [Nontrivial ι] in
/-- The Hölder factor of two normalized laws within `d ≤ 1/2` in log-weights. -/
theorem holderFactor_le_exp (v w : ι → ℝ) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hvs : ∑ i, v i = 1) (hws : ∑ i, w i = 1) {d : ℝ} (hd : 0 ≤ d) (hd2 : d ≤ 1 / 2)
    (hvw : ∀ i, v i ≤ Real.exp d * w i) (hwv : ∀ i, w i ≤ Real.exp d * v i)
    {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    holderFactor v w p n ≤ Real.exp ((4 : ℝ) ^ (p + 1) * d ^ 2 * ((n * n : ℕ) : ℝ)) := by
  have hL := likelihoodMoment_le_exp v w hv hw hvs hws hd hd2 hvw hwv p
  have hL0 : 0 ≤ likelihoodMoment v w p :=
    likelihoodMoment_nonneg v w (fun i => (hv i).le) hw p
  have hpow : likelihoodMoment v w p ^ (n * n) ≤
      Real.exp ((4 : ℝ) ^ (p + 1) * d ^ 2 * ((n * n : ℕ) : ℝ)) := by
    calc
      likelihoodMoment v w p ^ (n * n) ≤ Real.exp ((4 : ℝ) ^ (p + 1) * d ^ 2) ^ (n * n) :=
        pow_le_pow_left₀ hL0 hL _
      _ = Real.exp ((4 : ℝ) ^ (p + 1) * d ^ 2 * ((n * n : ℕ) : ℝ)) := by
        rw [← Real.exp_natCast_mul, mul_comm]
  have hone : 1 ≤ Real.exp ((4 : ℝ) ^ (p + 1) * d ^ 2 * ((n * n : ℕ) : ℝ)) :=
    Real.one_le_exp (by positivity)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  unfold holderFactor
  rw [likelihoodMoment_matrix]
  calc
    (likelihoodMoment v w p ^ (n * n)) ^ ((p : ℝ)⁻¹) ≤
        Real.exp ((4 : ℝ) ^ (p + 1) * d ^ 2 * ((n * n : ℕ) : ℝ)) ^ ((p : ℝ)⁻¹) :=
      Real.rpow_le_rpow (pow_nonneg hL0 _) hpow (inv_nonneg.mpr (by positivity))
    _ ≤ Real.exp ((4 : ℝ) ^ (p + 1) * d ^ 2 * ((n * n : ℕ) : ℝ)) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hone (inv_le_one_of_one_le₀ hp1)
    _ = _ := Real.rpow_one _

/-- Uniform nearby-law asymptotics on a square-root logarithmic window. The
reference symmetry patterns are retained individually in the target. The
radius constant, the exponent and the threshold depend only on the reference
law and k. -/
theorem multiplicative_sqrt_law_stability (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j) (k : ℕ) (hk : 0 < k) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (v : ι → ℝ), (∀ i, 0 < v i) → (∑ i, v i = 1) →
        ∀ (d : ℝ), 0 ≤ d → d ≤ c / Real.sqrt n →
        (∀ i, v i ≤ Real.exp d * w i) →
        (∀ i, w i ≤ Real.exp d * v i) →
        |Exact.tail a v k n - reference_first_moment a ha w v k n| ≤
          (Exact.base a v k)^n * Real.exp (-γ*n) ∧
        |Exact.mass a v k n - reference_first_moment a ha w v k n| ≤
          (Exact.base a v k)^n * Real.exp (-γ*n) := by
  obtain ⟨p, B, hp, hB, hBM, hbound⟩ :=
    multiplicative_holder_change_of_law a ha w hpos hsum hnu k hk
  obtain ⟨γ', hγ', he⟩ := geometric_error_eq hB hBM
  set K : ℝ := (4 : ℝ) ^ (p + 1) with hKdef
  have hK : 0 < K := by positivity
  set c : ℝ := min (1 / 2) (γ' / (4 * K)) with hcdef
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  have hc2 : c ≤ 1 / 2 := min_le_left _ _
  have hcK : c ≤ γ' / (4 * K) := min_le_right _ _
  have hKc : K * c ^ 2 ≤ γ' / 4 := by
    have h1 : K * c ≤ γ' / 4 := by
      have := mul_le_mul_of_nonneg_left hcK hK.le
      have e : K * (γ' / (4 * K)) = γ' / 4 := by field_simp
      linarith
    have h2 : c ^ 2 ≤ c := by nlinarith
    nlinarith
  refine ⟨c, γ' / 2, hc0, by positivity, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (k+1), eventually_ge_atTop 1,
    eventually_ge_atTop ⌈(4 * ((k : ℝ) + 1) * c / γ') ^ 2⌉₊] with n hn hkn hn1 hN0
  intro v hv hvs d hd hsmall hvw hwv
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  set s : ℝ := Real.sqrt n with hsdef
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hn1'
  have hspos : 0 < s := by linarith
  have hss : s * s = n := Real.mul_self_sqrt hnpos.le
  have hds : d * s ≤ c := (le_div_iff₀ hspos).mp hsmall
  have hdc : d ≤ c := by nlinarith
  have hd2 : d ≤ 1 / 2 := hdc.trans hc2
  have hsq : 4 * ((k : ℝ) + 1) * c / γ' ≤ s := by
    rw [hsdef, Real.le_sqrt (by positivity) hnpos.le]
    have h1 : (4 * ((k : ℝ) + 1) * c / γ') ^ 2 ≤ (⌈(4 * ((k : ℝ) + 1) * c / γ') ^ 2⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : ((⌈(4 * ((k : ℝ) + 1) * c / γ') ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hN0
    linarith
  have hkc : ((k : ℝ) + 1) * c ≤ γ' / 4 * s := by
    have := (div_le_iff₀ hγ').mp hsq
    linarith
  -- the Hölder factor
  have hΛ0 : 0 ≤ holderFactor v w p n := by
    unfold holderFactor
    exact Real.rpow_nonneg (likelihoodMoment_nonneg _ _
      (fun X => prod_nonneg fun _ _ => prod_nonneg fun _ _ => (hv _).le)
      (fun X => JSS.Sparse.weight_pos hpos X) p) _
  have hΛ : holderFactor v w p n ≤ Real.exp (γ' / 4 * n) := by
    refine (holderFactor_le_exp v w hv hpos hvs hsum hd hd2 hvw hwv (by omega) n).trans ?_
    apply Real.exp_le_exp.mpr
    push_cast
    have h1 : d ^ 2 * ((n : ℝ) * n) = (d * s) ^ 2 * n := by
      rw [mul_pow, ← hss]
      ring
    have h2 : (d * s) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) hds 2
    calc
      K * d ^ 2 * ((n : ℝ) * n) = K * ((d * s) ^ 2 * n) := by rw [← h1]; ring
      _ ≤ K * (c ^ 2 * n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hnpos.le) hK.le
      _ = K * c ^ 2 * n := by ring
      _ ≤ γ' / 4 * n := mul_le_mul_of_nonneg_right hKc hnpos.le
  -- the change of base
  have hbase := base_change_of_measure a w v (fun i => (hpos i).le)
    (fun i => (hv i).le) (Real.one_le_exp hd) hwv k
  have hbasepow := pow_le_pow_left₀ (Exact.base_pos a hpos k).le hbase n
  rw [mul_pow, ← pow_mul] at hbasepow
  have hexpbase : (Real.exp d) ^ ((k+1)*n) ≤ Real.exp (γ' / 4 * n) := by
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    calc
      ((k : ℝ) + 1) * n * d = ((k : ℝ) + 1) * (d * s) * s := by rw [← hss]; ring
      _ ≤ ((k : ℝ) + 1) * c * s := by
        have : ((k : ℝ) + 1) * (d * s) ≤ ((k : ℝ) + 1) * c :=
          mul_le_mul_of_nonneg_left hds (by positivity)
        exact mul_le_mul_of_nonneg_right this hspos.le
      _ ≤ γ' / 4 * s * s := mul_le_mul_of_nonneg_right hkc hspos.le
      _ = γ' / 4 * n := by rw [mul_assoc, hss]
  have hMv0 : 0 ≤ (Exact.base a v k) ^ n := pow_nonneg (Exact.base_pos a hv k).le n
  have hMw : (Exact.base a w k) ^ n ≤ Real.exp (γ' / 4 * n) * (Exact.base a v k) ^ n :=
    hbasepow.trans (mul_le_mul_of_nonneg_right hexpbase hMv0)
  have hscalar : holderFactor v w p n * B ^ n ≤
      (Exact.base a v k) ^ n * Real.exp (-(γ' / 2) * n) := by
    have e : Real.exp (-(γ' / 2) * n) =
        Real.exp (γ' / 4 * n) * Real.exp (γ' / 4 * n) * Real.exp (-γ' * n) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [he n, e]
    calc
      holderFactor v w p n * ((Exact.base a w k) ^ n * Real.exp (-γ' * n)) ≤
          Real.exp (γ' / 4 * n) *
            ((Real.exp (γ' / 4 * n) * (Exact.base a v k) ^ n) * Real.exp (-γ' * n)) :=
        mul_le_mul hΛ (mul_le_mul_of_nonneg_right hMw (Real.exp_pos _).le)
          (mul_nonneg (pow_nonneg (Exact.base_pos a hpos k).le n) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      _ = _ := by ring
  have hpair := hn v hv
  exact ⟨hpair.1.trans hscalar, hpair.2.trans hscalar⟩

/-- The same statement with the first moment written as the explicit sum over
reference symmetry patterns. -/
theorem multiplicative_sqrt_pattern_stability
    (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j) (k : ℕ) (hk : 0 < k) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (v : ι → ℝ), (∀ i, 0 < v i) → (∑ i, v i = 1) →
        ∀ (d : ℝ), 0 ≤ d → d ≤ c / Real.sqrt n →
        (∀ i, v i ≤ Real.exp d * w i) →
        (∀ i, w i ≤ Real.exp d * v i) →
        |Exact.tail a v k n - reference_pattern_term a ha w v k n| ≤
          (Exact.base a v k)^n * Real.exp (-γ*n) ∧
        |Exact.mass a v k n - reference_pattern_term a ha w v k n| ≤
          (Exact.base a v k)^n * Real.exp (-γ*n) := by
  obtain ⟨c, γ, hc, hγ, hbound⟩ := multiplicative_sqrt_law_stability a ha w hpos hsum hnu k hk
  refine ⟨c, γ, hc, hγ, ?_⟩
  filter_upwards [hbound] with n hn
  intro v hv hvs d hd hsmall hvw hwv
  have h := hn v hv hvs d hd hsmall hvw hwv
  rwa [reference_first_moment_eq_pattern_term a ha w v hv hvs k n] at h

/-- A version with the reference group and its alphabet permutations
provided explicitly. The target contains only the displayed finite sums. -/
theorem multiplicative_sqrt_explicit_patterns
    (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j)
    (G : Finset F) (hG : ∀ t, t ∈ G ↔ Multipliers.IsLawMultiplier w a t)
    (σ : G → Equiv.Perm ι) (hσ : ∀ t x, a (σ t x) = (t:F) * a x)
    (k : ℕ) (hk : 0 < k) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (v : ι → ℝ), (∀ i, 0 < v i) → (∑ i, v i = 1) →
        ∀ (d : ℝ), 0 ≤ d → d ≤ c / Real.sqrt n →
        (∀ i, v i ≤ Real.exp d * w i) →
        (∀ i, w i ≤ Real.exp d * v i) →
        |Exact.tail a v k n -
          (2 * (n.choose k : ℝ) * (∑ i, if a i = 0 then v i else 0)^(k*n) +
            2 * (n.choose (k+1) : ℝ) *
              ∑ g : Fin k → G, (∑ x, v x * ∏ i, v (σ (g i) x))^n)| ≤
          (Exact.base a v k)^n * Real.exp (-γ*n) ∧
        |Exact.mass a v k n -
          (2 * (n.choose k : ℝ) * (∑ i, if a i = 0 then v i else 0)^(k*n) +
            2 * (n.choose (k+1) : ℝ) *
              ∑ g : Fin k → G, (∑ x, v x * ∏ i, v (σ (g i) x))^n)| ≤
          (Exact.base a v k)^n * Real.exp (-γ*n) := by
  have hGeq : G = Shannon.Counting.lawScalars w a (injective_alphabet_has_nonzero a ha) := by
    ext t
    exact (hG t).trans (Shannon.Counting.mem_lawScalars
      (injective_alphabet_has_nonzero a ha) t).symm
  subst G
  have hσeq (t : Shannon.Counting.lawScalars w a (injective_alphabet_has_nonzero a ha))
      (x : ι) : σ t x = reference_permutation a ha w t x :=
    ha ((hσ t x).trans (reference_permutation_spec a ha w t x).symm)
  obtain ⟨c, γ, hc, hγ, hbound⟩ :=
    multiplicative_sqrt_pattern_stability a ha w hpos hsum hnu k hk
  refine ⟨c, γ, hc, hγ, ?_⟩
  filter_upwards [hbound] with n hn
  intro v hv hvs d hd hsmall hvw hwv
  have h := hn v hv hvs d hd hsmall hvw hwv
  simpa only [reference_pattern_term, hσeq] using h

/-- The original two-term approximation is uniform over the square-root
neighbourhood restricted to the reference symmetry class. -/
theorem multiplicative_sqrt_same_symmetry
    (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j) (k : ℕ) (hk : 0 < k) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (v : ι → ℝ), (∀ i, 0 < v i) → (∑ i, v i = 1) →
        (∀ t, Multipliers.IsLawMultiplier w a t ↔ Multipliers.IsLawMultiplier v a t) →
        ∀ (d : ℝ), 0 ≤ d → d ≤ c / Real.sqrt n →
        (∀ i, v i ≤ Real.exp d * w i) →
        (∀ i, w i ≤ Real.exp d * v i) →
        |Exact.tail a v k n - mainTerm n k (symmetryCount v a)
          (∑ i, if a i = 0 then v i else 0) (∑ i, v i^(k+1))| ≤
          (Exact.base a v k)^n * Real.exp (-γ*n) ∧
        |Exact.mass a v k n - mainTerm n k (symmetryCount v a)
          (∑ i, if a i = 0 then v i else 0) (∑ i, v i^(k+1))| ≤
          (Exact.base a v k)^n * Real.exp (-γ*n) := by
  obtain ⟨c, γ, hc, hγ, hbound⟩ := multiplicative_sqrt_law_stability a ha w hpos hsum hnu k hk
  refine ⟨c, γ, hc, hγ, ?_⟩
  filter_upwards [hbound] with n hn
  intro v hv hvs hsym d hd hsmall hvw hwv
  have h := hn v hv hvs d hd hsmall hvw hwv
  rwa [reference_first_moment_eq_mainTerm a ha w v hv hvs hsym k n] at h

end JSS.Multiplicity
