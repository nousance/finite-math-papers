module

public import Review.Tikhomirov.Averaging.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Lemma 4.6 (TeX 757-841): decay and descendant sequences

Definitions (TeX 759-767), for a point `x : Fin n → ℤ` of the box, with the
paper's time `m ∈ {1, …, ℓ}` written `m = i + 1`, `i ∈ {0, …, ℓ - 1}`:

* `descendant x v t i` is the element `t_i = t - ∑_{j ≤ i} v_j X_j` of the
  descendant sequence for `t` with respect to `v`;
* `Decays p f x τ i u` says that `u` decays at time `i + 1` with threshold `τ`:
  `f_{𝒜,p,i}(u + X_{i+1}) ≤ τ` and `f_{𝒜,p,i}(u - X_{i+1}) ≤ τ`. The paper's
  threshold is `τ = R / (N √n)` with `R = ε L / (2p)`.

`exists_descendant_of_large` is Lemma 4.6: if
`‖f_{𝒜,p,ℓ}‖_∞ > max(L/(N√n), (1-p+ε)^ℓ ‖f‖_∞)` then there are `t` and `v` whose
descendant sequence has at least
`-n log((1-p+ε)/(1-p+ε/2)) / (2 log(1-p+ε/2))` times `i + 1 ≤ ℓ` at which
`t_i` does not decay. The theorem also records that
`f_{𝒜,p,ℓ}(t_ℓ) > max(…)`, which the proof of Proposition 4.5 uses to confine
`t` to a finite set (TeX 853-873).

The combinatorial core, `exists_descSeq_of_large`, is stated for an arbitrary
sequence `g_m` of functions with `g_{m+1}(t) = (1-p) g_m(t) + p g_m(t + x_m)`.
-/

namespace Tikhomirov.Averaging

open Finset

noncomputable section

/-! ## Sequences indexed by `ℕ` -/

/-- `t_i = t - ∑_{j < i} v_j x_j` for sequences indexed by `ℕ`. -/
def descSeq (x : ℕ → ℤ) (v : ℕ → Bool) (t : ℤ) : ℕ → ℤ
  | 0 => t
  | i + 1 => descSeq x v t i - if v i then x i else 0

theorem descSeq_zero (x : ℕ → ℤ) (v : ℕ → Bool) (t : ℤ) : descSeq x v t 0 = t := rfl

theorem descSeq_succ (x : ℕ → ℤ) (v : ℕ → Bool) (t : ℤ) (i : ℕ) :
    descSeq x v t (i + 1) = descSeq x v t i - if v i then x i else 0 := rfl

/-- `t_i` depends only on `x_j`, `v_j` for `j < i`. -/
theorem descSeq_congr {x x' : ℕ → ℤ} {v v' : ℕ → Bool} (t : ℤ) (i : ℕ)
    (hx : ∀ j, j < i → x j = x' j) (hv : ∀ j, j < i → v j = v' j) :
    descSeq x v t i = descSeq x' v' t i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [descSeq_succ, descSeq_succ,
      ih (fun j hj => hx j (Nat.lt_succ_of_lt hj)) (fun j hj => hv j (Nat.lt_succ_of_lt hj)),
      hx i (Nat.lt_succ_self i), hv i (Nat.lt_succ_self i)]

/-- `|t_i - t| ≤ i B` when `|x_j| ≤ B`. -/
theorem abs_descSeq_sub_le {x : ℕ → ℤ} (v : ℕ → Bool) (t : ℤ) {B : ℤ} (i : ℕ)
    (hx : ∀ j, j < i → |x j| ≤ B) : |descSeq x v t i - t| ≤ (i : ℤ) * B := by
  induction i with
  | zero => simp [descSeq_zero]
  | succ i ih =>
    have h1 := ih fun j hj => hx j (Nat.lt_succ_of_lt hj)
    have h2 := hx i (Nat.lt_succ_self i)
    have hB : 0 ≤ B := (abs_nonneg _).trans h2
    have h3 : |(if v i then x i else 0 : ℤ)| ≤ B := by
      cases v i
      · simpa using hB
      · simpa using h2
    rw [descSeq_succ]
    have h4 : descSeq x v t i - (if v i then x i else 0) - t
        = (descSeq x v t i - t) - (if v i then x i else 0) := by ring
    rw [h4]
    calc |descSeq x v t i - t - (if v i then x i else 0)|
        ≤ |descSeq x v t i - t| + |(if v i then x i else 0 : ℤ)| := abs_sub _ _
      _ ≤ (i : ℤ) * B + B := add_le_add h1 h3
      _ = ((i + 1 : ℕ) : ℤ) * B := by push_cast; ring

/-- "`u` decays at time `i + 1`" for a sequence of functions `g` and steps `x`:
`g_i(u + x_i) ≤ τ` and `g_i(u - x_i) ≤ τ` (TeX 761-763). -/
def DecaysAt (g : ℕ → ℤ → ℝ) (x : ℕ → ℤ) (τ : ℝ) (i : ℕ) (u : ℤ) : Prop :=
  g i (u + x i) ≤ τ ∧ g i (u - x i) ≤ τ

/-- Backward construction of a descendant sequence along which `g` does not
decrease (TeX 793-813): for every `s` there are `t` and `v` with `t_m = s` and
`g_{i+1}(t_{i+1}) ≤ g_i(t_i)` for `i < m`. -/
theorem exists_descSeq_chain {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {ℓ : ℕ} (g : ℕ → ℤ → ℝ)
    (x : ℕ → ℤ)
    (hrec : ∀ m, m < ℓ → ∀ t, g (m + 1) t = (1 - p) * g m t + p * g m (t + x m)) :
    ∀ m, m ≤ ℓ → ∀ s : ℤ, ∃ (t : ℤ) (v : ℕ → Bool), descSeq x v t m = s ∧
      ∀ i, i < m → g (i + 1) (descSeq x v t (i + 1)) ≤ g i (descSeq x v t i) := by
  intro m
  induction m with
  | zero =>
    intro _ s
    exact ⟨s, fun _ => false, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ m ih =>
    intro hm s
    have hr := hrec m hm s
    obtain ⟨s', b, hle, hs'⟩ : ∃ (s' : ℤ) (b : Bool),
        g (m + 1) s ≤ g m s' ∧ s' - (if b then x m else 0) = s := by
      by_cases h1 : g (m + 1) s ≤ g m s
      · exact ⟨s, false, h1, by simp⟩
      · refine ⟨s + x m, true, ?_, by simp⟩
        by_contra h2
        have h1' : g m s < g (m + 1) s := not_le.mp h1
        have h2' : g m (s + x m) < g (m + 1) s := not_le.mp h2
        have h3 : (1 - p) * g m s ≤ (1 - p) * g (m + 1) s :=
          mul_le_mul_of_nonneg_left h1'.le (by linarith)
        have h4 : p * g m (s + x m) < p * g (m + 1) s := mul_lt_mul_of_pos_left h2' hp0
        have h5 : (1 - p) * g (m + 1) s + p * g (m + 1) s = g (m + 1) s := by ring
        linarith
    obtain ⟨t, v, hdesc, hchain⟩ := ih (Nat.le_of_succ_le hm) s'
    have hcongr : ∀ i, i ≤ m → descSeq x (Function.update v m b) t i = descSeq x v t i :=
      fun i hi => descSeq_congr t i (fun _ _ => rfl) fun j hj =>
        Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hj hi)) b v
    have hm_eq : descSeq x (Function.update v m b) t m = s' := by rw [hcongr m le_rfl, hdesc]
    have hlast : descSeq x (Function.update v m b) t (m + 1) = s := by
      rw [descSeq_succ, hm_eq, Function.update_self]
      exact hs'
    refine ⟨t, Function.update v m b, hlast, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · rw [hcongr (i + 1) hlt, hcongr i hlt.le]
      exact hchain i hlt
    · rw [heq, hlast, hm_eq]
      exact hle

/-- One step with decay contracts by `1 - p + ε/2` (TeX 818-833). This is where
`p ≤ 1/2` is used. -/
theorem decay_step {p ε Λ : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) (hε : 0 < ε) (hεp : ε < p)
    {g0 g1 : ℤ → ℝ} {y u : ℤ} (b : Bool)
    (hrec : ∀ t, g1 t = (1 - p) * g0 t + p * g0 (t + y))
    (hG : Λ ≤ g0 u) (hΛ : 0 ≤ Λ)
    (hdec : g0 (u + y) ≤ ε / (2 * p) * Λ ∧ g0 (u - y) ≤ ε / (2 * p) * Λ) :
    g1 (u - if b then y else 0) ≤ (1 - p + ε / 2) * g0 u := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = ε / (2 * p) := ⟨_, rfl⟩
  rw [← hcdef] at hdec
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  have hp' : p ≠ 0 := hp.ne'
  have hcp : c * p = ε / 2 := by rw [hcdef]; field_simp
  have hc1 : c ≤ 1 := by
    have h : c * p ≤ 1 * p := by rw [hcp]; linarith
    exact le_of_mul_le_mul_right h hp
  have hG0 : 0 ≤ g0 u := hΛ.trans hG
  have hcG : c * Λ ≤ c * g0 u := mul_le_mul_of_nonneg_left hG hc0
  cases b
  · -- `v = 0`: `t_{i+1} = t_i`
    have h1 : g1 (u - if false = true then y else 0) = (1 - p) * g0 u + p * g0 (u + y) := by
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
      exact hrec u
    rw [h1]
    have h2 : p * g0 (u + y) ≤ p * (c * g0 u) :=
      mul_le_mul_of_nonneg_left (hdec.1.trans hcG) hp.le
    have h3 : p * (c * g0 u) = ε / 2 * g0 u := by rw [← hcp]; ring
    linarith
  · -- `v = 1`: `t_{i+1} = t_i - X`
    have h1 : g1 (u - if true = true then y else 0) = (1 - p) * g0 (u - y) + p * g0 u := by
      simp only [↓reduceIte]
      rw [hrec (u - y), sub_add_cancel]
    rw [h1]
    have h2 : (1 - p) * g0 (u - y) ≤ (1 - p) * (c * g0 u) :=
      mul_le_mul_of_nonneg_left (hdec.2.trans hcG) (by linarith)
    have h3 : (1 - p) * c + p ≤ 1 - p + c * p := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (show (0 : ℝ) ≤ 1 - 2 * p by linarith)]
    have h4 : ((1 - p) * c + p) * g0 u ≤ (1 - p + c * p) * g0 u :=
      mul_le_mul_of_nonneg_right h3 hG0
    rw [hcp] at h4
    linarith

open Classical in
/-- **Lemma 4.6, combinatorial core** (TeX 788-840). Let
`g_{m+1}(t) = (1-p) g_m(t) + p g_m(t + x_m)` for `m < ℓ`, `g_0 ≤ F`, and
`g_ℓ(s) > max(Λ, (1-p+ε)^ℓ F)`. Then there are `t` and `v` with `t_ℓ = s` such
that the number `w` of `i < ℓ` at which `t_i` does not decay (threshold
`(ε/(2p)) Λ`) satisfies `ℓ log((1-p+ε)/(1-p+ε/2)) ≤ w (-log(1-p+ε/2))`. -/
theorem exists_descSeq_of_large {p ε Λ F : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) (hε : 0 < ε)
    (hεp : ε < p) (hΛ : 0 ≤ Λ) {ℓ : ℕ} (g : ℕ → ℤ → ℝ) (x : ℕ → ℤ)
    (hrec : ∀ m, m < ℓ → ∀ t, g (m + 1) t = (1 - p) * g m t + p * g m (t + x m))
    (hg0 : ∀ t, g 0 t ≤ F) {s : ℤ} (hs : max Λ ((1 - p + ε) ^ ℓ * F) < g ℓ s) :
    ∃ (t : ℤ) (v : ℕ → Bool), descSeq x v t ℓ = s ∧
      (ℓ : ℝ) * Real.log ((1 - p + ε) / (1 - p + ε / 2)) ≤
        (((range ℓ).filter fun i =>
            ¬DecaysAt g x (ε / (2 * p) * Λ) i (descSeq x v t i)).card : ℝ)
          * (-Real.log (1 - p + ε / 2)) := by
  have hp1 : p ≤ 1 := by linarith
  obtain ⟨t, v, hdesc, hchain⟩ := exists_descSeq_chain hp hp1 g x hrec ℓ le_rfl s
  refine ⟨t, v, hdesc, ?_⟩
  have hsΛ : Λ < g ℓ s := lt_of_le_of_lt (le_max_left _ _) hs
  have hsF : (1 - p + ε) ^ ℓ * F < g ℓ s := lt_of_le_of_lt (le_max_right _ _) hs
  -- monotonicity of the chain
  have hmono : ∀ k i, i + k = ℓ → g ℓ (descSeq x v t ℓ) ≤ g i (descSeq x v t i) := by
    intro k
    induction k with
    | zero => intro i hi; rw [add_zero] at hi; rw [hi]
    | succ k ih =>
      intro i hi
      have h1 := ih (i + 1) (by omega)
      exact h1.trans (hchain i (by omega))
  have hbig : ∀ i, i ≤ ℓ → Λ ≤ g i (descSeq x v t i) := fun i hi => by
    have h1 := hmono (ℓ - i) i (by omega)
    rw [hdesc] at h1
    linarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = 1 - p + ε / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρdef]; linarith
  have hρ1 : ρ < 1 := by rw [hρdef]; linarith
  -- the product bound
  have hprod : ∀ m, m ≤ ℓ → g m (descSeq x v t m) ≤
      (∏ i ∈ range m, if DecaysAt g x (ε / (2 * p) * Λ) i (descSeq x v t i) then ρ else 1)
        * F := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [range_zero, prod_empty, one_mul]
      exact hg0 _
    | succ m ih =>
      intro hm
      have hm' : m < ℓ := hm
      have ih' := ih hm'.le
      rw [prod_range_succ]
      by_cases hD : DecaysAt g x (ε / (2 * p) * Λ) m (descSeq x v t m)
      · simp only [hD, ↓reduceIte]
        have hstep := decay_step hp hp2 hε hεp (v m) (hrec m hm') (hbig m hm'.le) hΛ hD
        rw [← descSeq_succ, ← hρdef] at hstep
        calc g (m + 1) (descSeq x v t (m + 1)) ≤ ρ * g m (descSeq x v t m) := hstep
          _ ≤ ρ * ((∏ i ∈ range m,
                if DecaysAt g x (ε / (2 * p) * Λ) i (descSeq x v t i) then ρ else 1) * F) :=
              mul_le_mul_of_nonneg_left ih' hρ0.le
          _ = _ := by ring
      · simp only [hD, ↓reduceIte, mul_one]
        exact (hchain m hm').trans ih'
  have hfin := hprod ℓ le_rfl
  rw [prod_ite, prod_const, prod_const_one, mul_one, hdesc] at hfin
  -- counts
  obtain ⟨u, hudef⟩ : ∃ u : ℕ,
      u = ((range ℓ).filter fun i =>
        DecaysAt g x (ε / (2 * p) * Λ) i (descSeq x v t i)).card := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : ℕ,
      w = ((range ℓ).filter fun i =>
        ¬DecaysAt g x (ε / (2 * p) * Λ) i (descSeq x v t i)).card := ⟨_, rfl⟩
  have huw : u + w = ℓ := by
    rw [hudef, hwdef, card_filter_add_card_filter_not, card_range]
  rw [← hudef] at hfin
  rw [← hwdef, ← hρdef]
  have hF : 0 < F := by
    by_contra hF
    have h1 : ρ ^ u * F ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hρ0.le u) (not_lt.mp hF)
    linarith
  have hρ' : 0 < 1 - p + ε := by linarith
  have hpow : (1 - p + ε) ^ ℓ < ρ ^ u :=
    lt_of_mul_lt_mul_right (hsF.trans_le hfin) hF.le
  have hlog : (ℓ : ℝ) * Real.log (1 - p + ε) < (u : ℝ) * Real.log ρ := by
    have h1 := Real.log_lt_log (pow_pos hρ' ℓ) hpow
    rwa [Real.log_pow, Real.log_pow] at h1
  rw [Real.log_div hρ'.ne' hρ0.ne']
  have hℓ : (ℓ : ℝ) = (u : ℝ) + w := by exact_mod_cast huw.symm
  rw [hℓ] at hlog ⊢
  nlinarith [hlog]

/-! ## The descendant sequence of a point of the box -/

/-- Extension of an integer vector by zero. -/
def extZ {n : ℕ} (x : Fin n → ℤ) (i : ℕ) : ℤ := if h : i < n then x ⟨i, h⟩ else 0

/-- Extension of a `0/1` vector by zero. -/
def extB {n : ℕ} (v : Fin n → Bool) (i : ℕ) : Bool := if h : i < n then v ⟨i, h⟩ else false

theorem extZ_of_lt {n : ℕ} (x : Fin n → ℤ) {i : ℕ} (h : i < n) : extZ x i = x ⟨i, h⟩ :=
  dite_eq_left h

theorem extZ_coe {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : extZ x i = x i :=
  dite_eq_left i.2

theorem extB_of_lt {n : ℕ} (v : Fin n → Bool) {i : ℕ} (h : i < n) : extB v i = v ⟨i, h⟩ :=
  dite_eq_left h

theorem extZ_congr {n : ℕ} {x x' : Fin n → ℤ} {i : ℕ}
    (h : ∀ j : Fin n, (j : ℕ) = i → x j = x' j) : extZ x i = extZ x' i := by
  unfold extZ
  by_cases hi : i < n
  · rw [dite_eq_left hi, dite_eq_left hi]
    exact h ⟨i, hi⟩ rfl
  · rw [dite_eq_right hi, dite_eq_right hi]

theorem abs_extZ_le {n : ℕ} {x : Fin n → ℤ} {B : ℤ} (hB : 0 ≤ B) (hx : ∀ j, |x j| ≤ B)
    (i : ℕ) : |extZ x i| ≤ B := by
  unfold extZ
  by_cases hi : i < n
  · rw [dite_eq_left hi]
    exact hx _
  · rw [dite_eq_right hi, abs_zero]
    exact hB

/-- `f_{𝒜,p,m}` with a total index `m : ℕ` (the zero function for `m > n`). -/
def fAvgN (p : ℝ) (f : ℤ → ℝ) {n : ℕ} (x : Fin n → ℤ) (m : ℕ) : ℤ → ℝ :=
  if h : m ≤ n then fAvg p f x m h else fun _ => 0

theorem fAvgN_of_le (p : ℝ) (f : ℤ → ℝ) {n : ℕ} (x : Fin n → ℤ) {m : ℕ} (h : m ≤ n) :
    fAvgN p f x m = fAvg p f x m h :=
  dite_eq_left h

theorem fAvgN_congr (p : ℝ) (f : ℤ → ℝ) {n : ℕ} {x x' : Fin n → ℤ} {m : ℕ}
    (hx : ∀ j : Fin n, (j : ℕ) < m → x j = x' j) : fAvgN p f x m = fAvgN p f x' m := by
  unfold fAvgN
  by_cases hm : m ≤ n
  · rw [dite_eq_left hm, dite_eq_left hm]
    exact fAvg_congr p f hm hx
  · rw [dite_eq_right hm, dite_eq_right hm]

/-- The descendant sequence for `t` with respect to `v` (TeX 764-767):
`descendant x v t i = t - ∑_{j < i} v_j x_j`, the paper's `t_i` (the paper's
`X_j`, `j = 1, …, n`, is the coordinate `j - 1` of `x`). -/
def descendant {n : ℕ} (x : Fin n → ℤ) (v : Fin n → Bool) (t : ℤ) (i : ℕ) : ℤ :=
  descSeq (extZ x) (extB v) t i

/-- "`u` decays at time `i + 1`" with threshold `τ` (TeX 761-763):
`f_{𝒜,p,i}(u + X_{i+1}) ≤ τ` and `f_{𝒜,p,i}(u - X_{i+1}) ≤ τ`. -/
def Decays (p : ℝ) (f : ℤ → ℝ) {n : ℕ} (x : Fin n → ℤ) (τ : ℝ) (i : ℕ) (u : ℤ) : Prop :=
  DecaysAt (fAvgN p f x) (extZ x) τ i u

/-- `Decays` at an index `i < n`, in terms of `fAvg`. -/
theorem decays_iff (p : ℝ) (f : ℤ → ℝ) {n : ℕ} (x : Fin n → ℤ) (τ : ℝ) (i : Fin n) (u : ℤ) :
    Decays p f x τ i u ↔
      fAvg p f x i i.2.le (u + x i) ≤ τ ∧ fAvg p f x i i.2.le (u - x i) ≤ τ := by
  unfold Decays DecaysAt
  rw [fAvgN_of_le p f x i.2.le, extZ_coe]

theorem descendant_zero {n : ℕ} (x : Fin n → ℤ) (v : Fin n → Bool) (t : ℤ) :
    descendant x v t 0 = t := rfl

theorem descendant_succ {n : ℕ} (x : Fin n → ℤ) (v : Fin n → Bool) (t : ℤ) (i : Fin n) :
    descendant x v t (i + 1) = descendant x v t i - if v i then x i else 0 := by
  unfold descendant
  rw [descSeq_succ, extZ_coe, extB_of_lt v i.2]

/-- `t_i` depends only on the coordinates `< i` of `x`. -/
theorem descendant_congr {n : ℕ} {x x' : Fin n → ℤ} (v : Fin n → Bool) (t : ℤ) (i : ℕ)
    (hx : ∀ j : Fin n, (j : ℕ) < i → x j = x' j) :
    descendant x v t i = descendant x' v t i :=
  descSeq_congr t i (fun j hj => extZ_congr fun k hk => hx k (by rw [hk]; exact hj))
    fun _ _ => rfl

/-- Decay at time `i + 1` depends only on the coordinates `≤ i` of `x`. -/
theorem decays_congr (p : ℝ) (f : ℤ → ℝ) {n : ℕ} {x x' : Fin n → ℤ} (τ : ℝ) (i : ℕ) (u : ℤ)
    (hx : ∀ j : Fin n, (j : ℕ) ≤ i → x j = x' j) :
    Decays p f x τ i u ↔ Decays p f x' τ i u := by
  unfold Decays DecaysAt
  rw [fAvgN_congr p f (x := x) (x' := x') (m := i) fun j hj => hx j hj.le,
    extZ_congr (x := x) (x' := x') (i := i) fun j hj => hx j hj.le]

/-- `|t_i - t| ≤ i B` when all `|x_j| ≤ B`. -/
theorem abs_descendant_sub_le {n : ℕ} {x : Fin n → ℤ} (v : Fin n → Bool) (t : ℤ) {B : ℤ}
    (hB : 0 ≤ B) (hx : ∀ j, |x j| ≤ B) (i : ℕ) : |descendant x v t i - t| ≤ (i : ℤ) * B :=
  abs_descSeq_sub_le _ t i fun j _ => abs_extZ_le hB hx j

open Classical in
/-- **Lemma 4.6** (TeX 773-787). Let `p ∈ (0, 1/2]`, `ε ∈ (0, p)`, `L ≥ 0`,
`n/2 ≤ ℓ ≤ n`, `f ≥ 0` bounded, and let `x` be any point of `ℤⁿ`. If
`‖f_{𝒜,p,ℓ}‖_∞ > max(L/(N√n), (1-p+ε)^ℓ ‖f‖_∞)` then there are `t ∈ ℤ` and
`v ∈ {0,1}ⁿ` (only `v_1, …, v_ℓ` matter) such that, with `R = ε L / (2p)`,
at least `-n log((1-p+ε)/(1-p+ε/2)) / (2 log(1-p+ε/2))` of the times
`i + 1 ∈ {1, …, ℓ}` are times at which `t_i` does not decay; moreover
`f_{𝒜,p,ℓ}(t_ℓ) > max(L/(N√n), (1-p+ε)^ℓ ‖f‖_∞)`. -/
theorem exists_descendant_of_large {p ε L : ℝ} {N n ℓ : ℕ} (hp : 0 < p) (hp2 : p ≤ 1 / 2)
    (hε : 0 < ε) (hεp : ε < p) (hL : 0 ≤ L) (hℓ : ℓ ≤ n) (hnℓ : (n : ℝ) / 2 ≤ ℓ)
    {f : ℤ → ℝ} (hf0 : ∀ t, 0 ≤ f t) (hfb : BddAbove (Set.range fun t => |f t|))
    (x : Fin n → ℤ)
    (h : max (L / (N * Real.sqrt n)) ((1 - p + ε) ^ ℓ * linfNorm f)
      < linfNorm (fAvg p f x ℓ hℓ)) :
    ∃ (t : ℤ) (v : Fin n → Bool),
      max (L / (N * Real.sqrt n)) ((1 - p + ε) ^ ℓ * linfNorm f)
        < fAvg p f x ℓ hℓ (descendant x v t ℓ) ∧
      -(n * Real.log ((1 - p + ε) / (1 - p + ε / 2))) / (2 * Real.log (1 - p + ε / 2)) ≤
        (((range ℓ).filter fun i =>
          ¬Decays p f x (ε * L / (2 * p) / (N * Real.sqrt n)) i (descendant x v t i)).card : ℝ) := by
  have hp1 : p ≤ 1 := by linarith
  obtain ⟨s, hs0⟩ := exists_lt_of_lt_ciSup h
  have hs : max (L / (N * Real.sqrt n)) ((1 - p + ε) ^ ℓ * linfNorm f)
      < fAvg p f x ℓ hℓ s := by
    have habs : |fAvg p f x ℓ hℓ s| = fAvg p f x ℓ hℓ s :=
      abs_of_nonneg (fAvg_nonneg hp.le hp1 hf0 x ℓ hℓ s)
    rw [← habs]
    exact hs0
  have hΛ : 0 ≤ L / (N * Real.sqrt n) :=
    div_nonneg hL (mul_nonneg (Nat.cast_nonneg N) (Real.sqrt_nonneg _))
  have hrec : ∀ m, m < ℓ → ∀ t, fAvgN p f x (m + 1) t
      = (1 - p) * fAvgN p f x m t + p * fAvgN p f x m (t + extZ x m) := by
    intro m hm t
    have h1 : m + 1 ≤ n := lt_of_lt_of_le hm hℓ
    rw [fAvgN_of_le p f x h1, fAvgN_of_le p f x (Nat.le_of_succ_le h1), extZ_of_lt x h1]
    exact fAvg_succ p f x m h1 t
  have hg0 : ∀ t, fAvgN p f x 0 t ≤ linfNorm f := by
    intro t
    rw [fAvgN_of_le p f x (Nat.zero_le n), fAvg_zero]
    exact le_linfNorm hfb t
  have hs' : max (L / (N * Real.sqrt n)) ((1 - p + ε) ^ ℓ * linfNorm f) < fAvgN p f x ℓ s := by
    rw [fAvgN_of_le p f x hℓ]
    exact hs
  obtain ⟨t, v₀, hdesc, hcount⟩ :=
    exists_descSeq_of_large hp hp2 hε hεp hΛ (fAvgN p f x) (extZ x) hrec hg0 hs'
  have hv : ∀ i, i ≤ ℓ → descendant x (fun j : Fin n => v₀ j) t i = descSeq (extZ x) v₀ t i :=
    fun i hi => descSeq_congr t i (fun _ _ => rfl) fun j hj =>
      extB_of_lt _ (lt_of_lt_of_le hj (hi.trans hℓ))
  refine ⟨t, fun j : Fin n => v₀ j, ?_, ?_⟩
  · rw [hv ℓ le_rfl, hdesc]
    exact hs
  · have hτ : ε * L / (2 * p) / (N * Real.sqrt n) = ε / (2 * p) * (L / (N * Real.sqrt n)) := by
      ring
    have hfilter : ((range ℓ).filter fun i =>
          ¬Decays p f x (ε * L / (2 * p) / (N * Real.sqrt n)) i
            (descendant x (fun j : Fin n => v₀ j) t i))
        = (range ℓ).filter fun i =>
          ¬DecaysAt (fAvgN p f x) (extZ x) (ε / (2 * p) * (L / (N * Real.sqrt n))) i
            (descSeq (extZ x) v₀ t i) := by
      refine filter_congr fun i hi => ?_
      rw [hv i (mem_range.mp hi).le, hτ]
      rfl
    rw [hfilter]
    have hρ2 : 0 < 1 - p + ε / 2 := by linarith
    have hlog2 : Real.log (1 - p + ε / 2) < 0 := Real.log_neg hρ2 (by linarith)
    have hlog1 : 0 ≤ Real.log ((1 - p + ε) / (1 - p + ε / 2)) :=
      Real.log_nonneg ((one_le_div hρ2).mpr (by linarith))
    have h1 : (n : ℝ) / 2 * Real.log ((1 - p + ε) / (1 - p + ε / 2))
        ≤ (ℓ : ℝ) * Real.log ((1 - p + ε) / (1 - p + ε / 2)) :=
      mul_le_mul_of_nonneg_right hnℓ hlog1
    rw [div_le_iff_of_neg (by linarith)]
    nlinarith [hcount, h1]

end

end Tikhomirov.Averaging
