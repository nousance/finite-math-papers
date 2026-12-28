module

public import Review.LawProperProof.Cover
public import FiniteMath.FiniteLaw.Moving.Residual

/-! The estimate for a rectangle with a bounded number of extra rows, near a
fixed law. Near a law that is uniform on its support every string is typical.
No exceptional row is needed there, and the condition on the left kernel drops
out. -/

@[expose] public section
noncomputable section
namespace JSS.Proper

open Filter Finset Shannon JSS.Moving
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {q r k R K m n J : ℕ} [Fact q.Prime]
  {A : ι → ℤ_[q]} {δ h θ ν : ℝ}

theorem extra_light {e : ℕ} {c : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hr : 1 ≤ r)
    (hm : m ≤ 2 * n) (hn : (r : ℝ) ≤ δ * h * n / 2)
    (hc : 0 ≤ c) (hcap : c ≤ (q : ℝ) ^ (δ * h / 4)) :
    c ^ m / (Fintype.card (G q (maxLevel δ h r n) r) : ℝ) ^ (r+e) ≤
      (q : ℝ) ^ (-(1 - 2 * δ) * h * (r+e : ℕ) * n) := by
  have hq : 1 ≤ (q : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fact.out (p := q.Prime)).pos
  have hq' : 0 < (q : ℝ) := zero_lt_one.trans_le hq
  refine le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hc hcap m)
    (pow_nonneg (Nat.cast_nonneg _) _)) ?_
  rw [card_G, Nat.cast_pow, ← Real.rpow_mul_natCast hq'.le, ← pow_mul,
    ← Real.rpow_natCast, ← Real.rpow_sub hq']
  apply Real.rpow_le_rpow_of_exponent_le hq
  have hs : 1 ≤ ((r+e : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r+e)
  have hm' : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm
  have hlevel : (1 - δ) * h * n - δ * h * n / 2 ≤ (maxLevel δ h r n : ℝ) * r := by
    linarith only [lt_maxLevel_add_one_mul δ h hr n, hn]
  have hrows := mul_le_mul_of_nonneg_left hm' (show 0 ≤ δ * h / 4 by positivity)
  have hslack := mul_le_mul_of_nonneg_left hs (show 0 ≤ δ * h * n / 2 by positivity)
  have hden := mul_le_mul_of_nonneg_right hlevel (Nat.cast_nonneg (α := ℝ) (r+e))
  rw [Nat.cast_mul (maxLevel δ h r n * r), Nat.cast_mul (maxLevel δ h r n)]
  linarith only [hrows, hslack, hden]

private theorem poly_count {P Q T : ℝ} (hT : 0 ≤ T) (hP : P ≤ T) (hQ : Q ≤ T)
    (hm : m ≤ 2*n) (hJ : J ≤ n) (R D : ℕ) :
    ((n:ℝ)+1)^D * ((m:ℝ)^R * P + ((J:ℝ)+1) * Q + R*((m:ℝ)+1)^R*T) ≤
      ((R:ℝ)+2) * 2^R * ((n:ℝ)+1)^(D+1+R) * T := by
  let x := (n:ℝ)+1
  let y := (2*x)^R
  have hx : 1 ≤ x := by unfold x; simp
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hy : 1 ≤ y := one_le_pow₀ (by linarith)
  have hy' : 0 ≤ y := zero_le_one.trans hy
  have hm' : (m:ℝ) ≤ 2*n := by exact_mod_cast hm
  have hJ' : (J:ℝ)+1 ≤ x := add_le_add_left (Nat.cast_le.mpr hJ) _
  have ht : (m:ℝ)^R ≤ y :=
    pow_le_pow_left₀ (by positivity) (by unfold x; linarith) R
  have ht' : ((m:ℝ)+1)^R ≤ y :=
    pow_le_pow_left₀ (by positivity) (by unfold x; linarith) R
  have h₁ : (m:ℝ)^R * P ≤ x*y*T :=
    (mul_le_mul_of_nonneg_left hP (by positivity)).trans
      (mul_le_mul_of_nonneg_right (ht.trans (le_mul_of_one_le_left hy' hx)) hT)
  have h₂ : ((J:ℝ)+1) * Q ≤ x*y*T :=
    (mul_le_mul_of_nonneg_left hQ (by positivity)).trans
      (mul_le_mul_of_nonneg_right (hJ'.trans (le_mul_of_one_le_right hx' hy)) hT)
  have h₃ : R*((m:ℝ)+1)^R*T ≤ R*(x*y*T) := by
    rw [← mul_assoc (R:ℝ) (x*y) T]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ht'.trans (le_mul_of_one_le_left hy' hx)) (Nat.cast_nonneg _)) hT
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃)
    (show 0 ≤ ((n:ℝ)+1)^D by positivity)).trans_eq ?_
  unfold y x
  rw [mul_pow, pow_add, pow_succ]
  ring

theorem extra_absorb (hr : 1 ≤ r) (hδ : 0 < δ) (hδ' : δ < 1/8) (hh : 0 < h) (hh' : h ≤ 1)
    (R D k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ 2*n, ∀ s : ℕ, 1 ≤ s → s ≤ k → ∀ P : ℝ,
      P ≤ 1 / (q:ℝ)^((k+2)*n) →
      ((n:ℝ)+1)^D * ((m:ℝ)^R * P + ((maxLevel δ h r n : ℝ)+1) * (1 / (q:ℝ)^((k+2)*n)) +
        R*((m:ℝ)+1)^R * (q:ℝ)^(-(1-2*δ)*h*s*n)) ≤ ((q:ℝ)^(-(1-3*δ)*h*s))^n := by
  have hq : 1 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 := zero_lt_one.trans hq
  have hg : 1 < (q:ℝ)^(δ*h) := Real.one_lt_rpow hq (by positivity)
  filter_upwards [eventually_poly_le_pow hg (show 0 ≤ ((R:ℝ)+2)*2^R by positivity) (D+1+R)]
    with n hpoly
  intro m hm s hs hsk P hP
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hsk' : (s:ℝ) ≤ k := by exact_mod_cast hsk
  have hJ : maxLevel δ h r n ≤ n :=
    (Nat.le_mul_of_pos_right _ hr).trans (level_mul_le_width hδ hδ' hh hh' hr le_rfl)
  have hQ : 1 / (q:ℝ)^((k+2)*n) ≤ (q:ℝ)^(-(1-2*δ)*h*s*n) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hq0.le]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    push_cast
    have hrate : (1-2*δ)*h ≤ 1 := (mul_le_of_le_one_left hh.le (by linarith)).trans hh'
    have hrate' : (1-2*δ)*h*s ≤ (k:ℝ)+2 :=
      ((mul_le_of_le_one_left (Nat.cast_nonneg _) hrate).trans hsk').trans
        (le_add_of_nonneg_right (by norm_num))
    linarith only [mul_le_mul_of_nonneg_right hrate' (Nat.cast_nonneg (α := ℝ) n)]
  refine (poly_count (by positivity) (hP.trans hQ) hQ hm hJ R D).trans ?_
  have hstep : ((q:ℝ)^(δ*h))^n ≤ ((q:ℝ)^(δ*h*s))^n :=
    pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hq.le
      (le_mul_of_one_le_right (by positivity) hs')) n
  refine ((mul_le_mul_of_nonneg_right (hpoly.trans hstep) (by positivity)).trans_eq ?_)
  rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0, ← Real.rpow_mul_natCast hq0.le]
  congr 1
  ring

/-- Total weight of the strings in the first block that are not typical. -/
def badMass (v : ι → ℝ) (q : ℕ) (δ h : ℝ) (a : ℕ) : ℝ :=
  ∑ x : Fin a → ι, if ¬firstTypical v q δ h x then maskWeight v x else 0

/-- The common form of both estimates. The number `R` exceeds the number of
exceptional rows, and `P` bounds the probability of an exceptional row. -/
theorem rate_core (law : Law w) (two : Two w)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (hδ : 0 < δ) (hδ' : δ < 1/8) (hh : 0 < h) (hh' : h ≤ 1)
    (hH : h * Real.log q < entropy w) (hr : 0 < r) (K R : ℕ) (P : ℕ → ℝ)
    (hP₀ : ∀ a, 0 ≤ P a) (hP : ∀ᶠ v in near w, ∀ a, badMass v q δ h a ≤ P a)
    (hPR : ∀ᶠ n : ℕ in atTop, P (firstLen δ r n)^R ≤ 1 / (q:ℝ)^((r+K+2)*n)) :
    ∃ W₀ : ℕ, ∀ V W : ℕ, R ≤ V+1 → W₀ ≤ W → ∀ᶠ p in moving w,
    ∀ m : ℕ, p.2 ≤ m → m ≤ p.2+K → ∀ U : Matrix (Fin m) (Fin p.2) ℤ_[q],
      (∑ X : Matrix (Fin m) (Fin p.2) ι, if Sided V W r (X.map A + U) then
        ∏ i, ∏ j, p.1 (X i j) else 0) ≤
      ((q:ℝ)^(-(1-3*δ)*h*(r+(m-p.2) : ℕ)))^p.2 := by
  have hq : 1 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 := zero_lt_one.trans hq
  have hcap : 1 < (q:ℝ)^(δ*h/4) := Real.one_lt_rpow hq (by positivity)
  obtain ⟨c, hc, hc'⟩ := exists_between (lt_min (show (1:ℝ) < 2 by norm_num) hcap)
  obtain ⟨hc₂, hcq⟩ := lt_min_iff.mp hc'
  let θ := c - 1
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ' : θ < 1 := by dsimp [θ]; linarith
  have hθq : 1+θ ≤ (q:ℝ)^(δ*h/4) := by dsimp [θ]; linarith
  have hcut : (1 - δ/4) * h * Real.log q < entropy w := by
    have hlq : 0 < Real.log (q : ℝ) := Real.log_pos hq
    nlinarith [mul_pos (mul_pos hδ hh) hlq]
  obtain ⟨ν, hν, hbad⟩ := bad_rate law hcut
  obtain ⟨ρ, _, _, L, H₀, H₁, hL, htune⟩ :=
    tuning (B := 20*(r+K+R+1)) law two ha hr
      (by omega) hδ hδ' hh hh' hθ hθ' hbad
  have hlim := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (mul_pos hδ hh)
  refine ⟨r+H₀, fun V W hV hW => ?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_positive w),htune,
    tendsto_fst.eventually hP, tendsto_snd.eventually hPR,
    tendsto_snd.eventually (hlim.eventually (eventually_ge_atTop (2 * (r : ℝ)))),
    tendsto_snd.eventually (eventually_ge_atTop (K+1)),
    tendsto_snd.eventually (extra_absorb (q := q) hr hδ hδ' hh hh' R (r+H₀*q^(L*r)) (r+K))]
      with pair hv ht hb hbR hl hn ha'
  rcases pair with ⟨w,n⟩
  obtain ⟨hpos,hsum⟩ := hv
  dsimp only at ht hb hbR hl hn ha' ⊢
  intro m hnm hm' U
  have hlight := extra_light (q := q) (e := m-n) hδ hh hr (show m ≤ 2*n by omega)
    (by linarith only [hl]) (show 0 ≤ 1+θ by positivity) hθq
  refine (layout_cover (k := r+K) (e := m-n) (V := V) (W := W) (p := P (firstLen δ r n))
    hpos hsum U ht ?_ (hP₀ _)
    (by omega) hL hV hW (by omega) (by omega) (by omega) hθ hθ'.le hlight).trans
    (ha' m (by omega) (r+(m-n)) (by omega) (by omega) _ hbR)
  intro E
  rw [rowTypical_bad_mass w hsum E (firstTypical w q δ h)]
  exact hb _

theorem entropy_pos (law : Law w) (two : Two w) : 0 < entropy w := by
  let := two.nontrivial
  rw [← restrict_entropy law]
  exact RateGap.entropy_pos (restrict_pos w) (restrict_sum law)

theorem entropy_le_log (law : Law w) (two : Two w)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i))) : entropy w ≤ Real.log q := by
  let := two.nontrivial
  have hcard : Fintype.card (Pos w) ≤ q := by
    refine (Fintype.card_subtype_le _).trans ?_
    simpa only [ZMod.card] using Fintype.card_le_of_injective _ ha
  rw [← restrict_entropy law]
  exact (RateGap.entropy_le_log_card (restrict_pos w) (restrict_sum law)).trans
    (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hcard))

/-- Choice of the two rate parameters. -/
theorem rate_parameters (law : Law w) (two : Two w)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ h : ℝ, 0 < δ ∧ δ < 1/8 ∧ 0 < h ∧ h ≤ 1 ∧ h * Real.log q < entropy w ∧
      ∀ s n : ℕ, ((q:ℝ)^(-(1-3*δ)*h*s))^n ≤ Real.exp (-((s:ℝ) * n * (entropy w - ε))) := by
  have hq : 1 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 := zero_lt_one.trans hq
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq
  have hH := entropy_pos law two
  have hHq := entropy_le_log law two ha
  obtain ⟨t, ht, htH⟩ := exists_between (max_lt hH
    (by linarith : entropy w - ε / 2 < entropy w))
  obtain ⟨ht0, htl⟩ := max_lt_iff.mp ht
  let h := t / Real.log q
  have hh : 0 < h := div_pos ht0 hlogq
  have hh' : h ≤ 1 := (div_le_one hlogq).mpr (htH.le.trans hHq)
  have hlog : h * Real.log q = t := div_mul_cancel₀ _ hlogq.ne'
  obtain ⟨δ, hδ, hd⟩ := exists_between (lt_min (by norm_num : (0 : ℝ) < 1/8)
    (show 0 < ε / (6*t) by positivity))
  obtain ⟨hδ', hδt⟩ := lt_min_iff.mp hd
  have hsmall : 3*δ*t < ε/2 := by
    have he := (lt_div_iff₀ (by positivity : 0 < 6*t)).mp hδt
    nlinarith
  have hrate : entropy w - ε ≤ (1-3*δ)*h*Real.log q := by
    rw [mul_assoc, hlog]
    nlinarith
  refine ⟨δ,h,hδ,hδ',hh,hh',by rwa [hlog],fun s n => ?_⟩
  rw [← Real.rpow_mul_natCast hq0.le, Real.rpow_def_of_pos hq0]
  apply Real.exp_le_exp.mpr
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) s))
    (Nat.cast_nonneg (α := ℝ) n)
  nlinarith only [he]

/-- A rectangle with at most `K` extra rows, near a law with two letters. -/
theorem extra_rows (law : Law w) (two : Two w)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    {ε : ℝ} (hε : 0 < ε) (hr : 0 < r) (K : ℕ) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ᶠ p in moving w,
    ∀ m : ℕ, p.2 ≤ m → m ≤ p.2+K → ∀ U : Matrix (Fin m) (Fin p.2) ℤ_[q],
      (∑ X : Matrix (Fin m) (Fin p.2) ι, if Sided W W r (X.map A + U) then
        ∏ i, ∏ j, p.1 (X i j) else 0) ≤
      Real.exp (-(((r+(m-p.2) : ℕ):ℝ) * p.2 * (entropy w - ε))) := by
  obtain ⟨δ,h,hδ,hδ',hh,hh',hH,hexp⟩ := rate_parameters law two ha hε
  have hq : 1 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hcut : (1 - δ/4) * h * Real.log q < entropy w := by
    have hlq : 0 < Real.log (q : ℝ) := Real.log_pos hq
    nlinarith [mul_pos (mul_pos hδ hh) hlq]
  obtain ⟨ν, hν, hbad⟩ := bad_rate law hcut
  obtain ⟨R, _, hR⟩ := Shannon.exists_exception_count (r+K) hν
  obtain ⟨W₀,hW₀⟩ := rate_core (A := A) law two ha hδ hδ' hh hh' hH hr K R
    (fun a => (q:ℝ)^(-(ν*a))) (fun a => by positivity) hbad (by
      filter_upwards [eventually_firstLen_half hδ hδ' r] with n hn
      exact Shannon.bad_pow_le hν hR hn)
  refine ⟨max W₀ R, fun W hW => ?_⟩
  filter_upwards [hW₀ W W (by omega) (by omega)] with p hp
  intro m hm hm' U
  exact (hp m hm hm' U).trans (hexp _ _)

/-- All positive weights agree. -/
def Flat (w : ι → ℝ) : Prop := ∀ i j, 0 < w i → 0 < w j → w i = w j

theorem flat_atom (law : Law w) (flat : Flat w) (i : ι) : w i ≤ Real.exp (-entropy w) := by
  rcases (law.1 i).eq_or_lt with hi | hi
  · rw [← hi]; positivity
  have e : entropy w = -Real.log (w i) := by
    have : (∑ j, w j * Real.log (w j)) = ∑ j, w j * Real.log (w i) := by
      apply sum_congr rfl
      intro j _
      rcases (law.1 j).eq_or_lt with hj | hj
      · simp [← hj]
      · rw [flat j i hj hi]
    change -(∑ j, w j * Real.log (w j)) = _
    rw [this, ← sum_mul, law.2, one_mul]
  rw [e, neg_neg, Real.exp_log hi]

/-- Near a law that is uniform on its support only the right kernel matters. -/
theorem extra_rows_flat (law : Law w) (two : Two w) (flat : Flat w)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    {ε : ℝ} (hε : 0 < ε) (hr : 0 < r) (K : ℕ) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ᶠ p in moving w,
    ∀ m : ℕ, p.2 ≤ m → m ≤ p.2+K → ∀ U : Matrix (Fin m) (Fin p.2) ℤ_[q],
      (∑ X : Matrix (Fin m) (Fin p.2) ι, if Sided 0 W r (X.map A + U) then
        ∏ i, ∏ j, p.1 (X i j) else 0) ≤
      Real.exp (-(((r+(m-p.2) : ℕ):ℝ) * p.2 * (entropy w - ε))) := by
  obtain ⟨δ,h,hδ,hδ',hh,hh',hH,hexp⟩ := rate_parameters law two ha hε
  have hq : 1 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 := zero_lt_one.trans hq
  have hlq : 0 < Real.log (q : ℝ) := Real.log_pos hq
  have hatom : ∀ᶠ v in near w, ∀ i, v i ≤ (q:ℝ)^(-((1-δ/4)*h)) := by
    refine eventually_all.mpr fun i => ?_
    refine ((coordinate w i).eventually_lt_const ((flat_atom law flat i).trans_lt ?_)).mono
      fun _ => le_of_lt
    rw [Real.rpow_def_of_pos hq0]
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_pos (mul_pos hδ hh) hlq]
  obtain ⟨W₀,hW₀⟩ := rate_core (A := A) law two ha hδ hδ' hh hh' hH hr K 1
    (fun _ => 0) (fun a => le_rfl) (by
      filter_upwards [hatom, eventually_positive w] with v hv pos
      intro a
      apply le_of_eq
      apply sum_eq_zero
      intro x _
      rw [ite_eq_right]
      rw [not_not]
      refine (maskWeight_le_pow (fun i => (pos.1 i).le) hv x).trans_eq ?_
      rw [firstCap, ← Real.rpow_mul_natCast hq0.le]
      congr 1
      ring) (Eventually.of_forall fun n => by simp)
  refine ⟨W₀, fun W hW => ?_⟩
  filter_upwards [hW₀ 0 W le_rfl hW] with p hp
  intro m hm hm' U
  exact (hp m hm hm' U).trans (hexp _ _)

end JSS.Proper
