module

public import Review.Tikhomirov.Refinement.Spikes

@[expose] public section

/-!
# Proposition 4.10, second half: the descending chain

TeX 1405-1457 of Tikhomirov, "Singularity of random Bernoulli matrices". With
`x : ℕ → ℤ` the sequence of shifts (`x k` is the paper's `X_{k+1}`),
`g_k = iter p g x k`, `θ = √2 H` and `c = (√2 p + 2 (1 - p)) H`:

* `pos m x v s j`: the paper's `s_j = s_m - ∑_{m < i ≤ j} v_i X_i`
  (TeX 1432), for `v : ℕ → Bool`;
* `StepAt p θ g m x v s j`: `g_j(s_{j+1} + x_j) ≥ θ` and `g_j(s_{j+1}) ≥ θ`
  (TeX 1425, with the paper's `i = j + 1`);
* `exists_chain_of_linf`: if `‖g_K‖_∞ > c` with `K ≥ 2m`, there are `v` and
  `s` with `g_m(s) > c` and `StepAt` for all `m ≤ j < 2m` (TeX 1409-1426);
* `cnt_chainBad_le`: given the other shifts, the values of the `j`-th shift in
  a union of intervals for which some `ℰ_l`, `l < m`, holds and `StepAt` holds
  at `j` are a proportion at most `6 μ` (TeX 1433-1449; the paper's bound is
  `2 · 2 · 3 μ`, obtained by a union over the two signs that is not needed for
  a fixed `v`);
* `prob_chain_le`: hence, for fixed `v` and `s`, the chain has probability at
  most `(6 μ)^m P{g_m(s) ≥ θ}` (TeX 1451-1454);
* `prob_second_half`: the union bound over `v ∈ {0,1}^m` and the starting
  point `s` (TeX 1455-1457):
  `P(ℰ ∩ {‖g_K‖_∞ > c}) ≤ 2^m (√2 H)^{-1} (6 μ)^m`.
-/

namespace Tikhomirov.Refinement

open Finset

noncomputable section

/-! ## Positions along the chain -/

/-- The paper's `s_j` (TeX 1432): `s - ∑_{m ≤ l < j} v_l x_l`. -/
def pos (m : ℕ) (x : ℕ → ℤ) (v : ℕ → Bool) (s : ℤ) (j : ℕ) : ℤ :=
  s - ∑ l ∈ Finset.Ico m j, if v l then x l else 0

theorem pos_self (m : ℕ) (x : ℕ → ℤ) (v : ℕ → Bool) (s : ℤ) : pos m x v s m = s := by
  unfold pos
  rw [Finset.Ico_self, Finset.sum_empty, sub_zero]

theorem pos_succ {m j : ℕ} (hj : m ≤ j) (x : ℕ → ℤ) (v : ℕ → Bool) (s : ℤ) :
    pos m x v s (j + 1) = pos m x v s j - (if v j then x j else 0) := by
  unfold pos
  rw [Finset.sum_Ico_succ_top hj]
  ring

theorem pos_congr {m j : ℕ} {x x' : ℕ → ℤ} {v v' : ℕ → Bool}
    (hx : ∀ l, m ≤ l → l < j → x l = x' l) (hv : ∀ l, m ≤ l → l < j → v l = v' l) (s : ℤ) :
    pos m x v s j = pos m x' v' s j := by
  unfold pos
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_Ico] at hl
  rw [hx l hl.1 hl.2, hv l hl.1 hl.2]

/-- The step condition of TeX 1425 at the index `j` (the paper's `i = j + 1`):
`g_j(s_{j+1} + x_j) ≥ θ` and `g_j(s_{j+1}) ≥ θ`. -/
def StepAt (p θ : ℝ) (g : ℤ → ℝ) (m : ℕ) (x : ℕ → ℤ) (v : ℕ → Bool) (s : ℤ) (j : ℕ) : Prop :=
  θ ≤ iter p g x j (pos m x v s (j + 1) + x j) ∧ θ ≤ iter p g x j (pos m x v s (j + 1))

section Step

variable {p θ : ℝ} {g : ℤ → ℝ}

theorem stepAt_congr_v {m j : ℕ} {x : ℕ → ℤ} {v v' : ℕ → Bool}
    (hv : ∀ l, m ≤ l → l < j + 1 → v l = v' l) (s : ℤ) :
    StepAt p θ g m x v s j ↔ StepAt p θ g m x v' s j := by
  have e : pos m x v s (j + 1) = pos m x v' s (j + 1) := pos_congr (fun _ _ _ => rfl) hv s
  unfold StepAt
  rw [e]

/-- `StepAt … x v s j` depends only on `x 0, …, x j`. -/
theorem stepAt_congr_x {m j : ℕ} {x x' : ℕ → ℤ} (v : ℕ → Bool) (s : ℤ)
    (h : ∀ l, l ≤ j → x l = x' l) :
    StepAt p θ g m x v s j ↔ StepAt p θ g m x' v s j := by
  have e1 : iter p g x j = iter p g x' j := iter_congr p g j fun l hl => h l hl.le
  have e2 : pos m x v s (j + 1) = pos m x' v s (j + 1) :=
    pos_congr (fun l _ hl => h l (Nat.lt_succ_iff.mp hl)) (fun _ _ _ => rfl) s
  have e3 : x j = x' j := h j le_rfl
  unfold StepAt
  rw [e1, e2, e3]

/-- `StepAt` at the index `j` after replacing the `j`-th shift by `y`. -/
theorem stepAt_update {m j : ℕ} (hj : m ≤ j) (x : ℕ → ℤ) (v : ℕ → Bool) (s y : ℤ) :
    StepAt p θ g m (Function.update x j y) v s j ↔
      (θ ≤ iter p g x j (pos m x v s j - (if v j then y else 0) + y) ∧
        θ ≤ iter p g x j (pos m x v s j - (if v j then y else 0))) := by
  have e1 : iter p g (Function.update x j y) j = iter p g x j :=
    iter_update_of_le p g x le_rfl y
  have e2 : pos m (Function.update x j y) v s j = pos m x v s j :=
    pos_congr (fun l _ hl => Function.update_of_ne (Nat.ne_of_lt hl) y x) (fun _ _ _ => rfl) s
  have e3 : pos m (Function.update x j y) v s (j + 1) =
      pos m x v s j - (if v j then y else 0) := by
    rw [pos_succ hj, Function.update_self, e2]
  have e4 : Function.update x j y j = y := Function.update_self j y x
  unfold StepAt
  rw [e1, e3, e4]

end Step

/-! ## Existence of the chain (TeX 1409-1426) -/

/-- TeX 1419-1422: if `g_i(t) > (√2 p + 2 (1 - p)) H` and `g_{i-1} ≤ 2H`, then
`g_{i-1}(t + X_i) ≥ √2 H` and `g_{i-1}(t) ≥ √2 H`. The second inequality uses
`p ≤ 1/2`. -/
theorem step_large {p H : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hH : 0 < H) {f : ℤ → ℝ}
    (hle : ∀ t, f t ≤ 2 * H) {y t : ℤ}
    (h : (Real.sqrt 2 * p + 2 * (1 - p)) * H < step p f y t) :
    Real.sqrt 2 * H ≤ f (t + y) ∧ Real.sqrt 2 * H ≤ f t := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt 2 := ⟨_, rfl⟩
  rw [← hr] at h ⊢
  have hr2 : r ≤ 2 := by
    rw [hr]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have e : step p f y t = (1 - p) * f t + p * f (t + y) := rfl
  rw [e] at h
  have h1p : 0 ≤ 1 - p := by linarith
  constructor
  · by_contra hb
    rw [not_le] at hb
    have h1 := mul_le_mul_of_nonneg_left hb.le hp0.le
    have h2 := mul_le_mul_of_nonneg_left (hle t) h1p
    linarith
  · by_contra ha
    rw [not_le] at ha
    have h1 := mul_le_mul_of_nonneg_left ha.le h1p
    have h2 := mul_le_mul_of_nonneg_left (hle (t + y)) hp0.le
    have h3 : 0 ≤ (2 - r) * H * (1 - 2 * p) :=
      mul_nonneg (mul_nonneg (by linarith) hH.le) (by linarith)
    linarith

theorem sqrt_two_mul_le {p H : ℝ} (hp1 : p ≤ 1) (hH : 0 ≤ H) :
    Real.sqrt 2 * H ≤ (Real.sqrt 2 * p + 2 * (1 - p)) * H := by
  have hr2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h3 : 0 ≤ (2 - Real.sqrt 2) * (1 - p) * H :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hH
  linarith

section Chain

variable {p μ H ρ : ℝ} {N : ℕ} {g : ℤ → ℝ}

/-- One more step of the chain. -/
theorem chain_extend {θ : ℝ} {m d : ℕ} {x : ℕ → ℤ} {v : ℕ → Bool} {s t' t : ℤ} (b : Bool)
    (hpos : pos m x v s (m + d) = t')
    (hstep : ∀ j, m ≤ j → j < m + d → StepAt p θ g m x v s j)
    (ht : t' - (if b then x (m + d) else 0) = t)
    (hnew : θ ≤ iter p g x (m + d) (t + x (m + d)) ∧ θ ≤ iter p g x (m + d) t) :
    pos m x (Function.update v (m + d) b) s (m + d + 1) = t ∧
      ∀ j, m ≤ j → j < m + d + 1 → StepAt p θ g m x (Function.update v (m + d) b) s j := by
  have hv : ∀ l, m ≤ l → l < m + d → Function.update v (m + d) b l = v l :=
    fun l _ hl => Function.update_of_ne (Nat.ne_of_lt hl) b v
  have e1 : pos m x (Function.update v (m + d) b) s (m + d) = pos m x v s (m + d) :=
    pos_congr (fun _ _ _ => rfl) hv s
  have e2 : Function.update v (m + d) b (m + d) = b := Function.update_self (m + d) b v
  have hp : pos m x (Function.update v (m + d) b) s (m + d + 1) = t := by
    rw [pos_succ (Nat.le_add_right m d), e1, e2, hpos]
    exact ht
  refine ⟨hp, fun j hj hj' => ?_⟩
  by_cases hjd : j = m + d
  · subst hjd
    unfold StepAt
    rw [hp]
    exact hnew
  · have hj'' : j < m + d := by omega
    exact (stepAt_congr_v (fun l hl1 hl2 => hv l hl1 (by omega)) s).mpr (hstep j hj hj'')

/-- TeX 1409-1426, by induction on the number `d` of steps: from a point `t`
with `g_{m+d}(t) > c` there is a chain back to a point `s` with `g_m(s) > c`. -/
theorem exists_chain (hg : Hyp p μ H ρ N g) (x : ℕ → ℤ) (m : ℕ) :
    ∀ (d : ℕ) (t : ℤ), (Real.sqrt 2 * p + 2 * (1 - p)) * H < iter p g x (m + d) t →
      ∃ (v : ℕ → Bool) (s : ℤ), (Real.sqrt 2 * p + 2 * (1 - p)) * H < iter p g x m s ∧
        pos m x v s (m + d) = t ∧
        ∀ j, m ≤ j → j < m + d → StepAt p (Real.sqrt 2 * H) g m x v s j
  | 0, t, h => ⟨fun _ => false, t, h, pos_self m x _ t, fun j hj hj' => absurd hj' (by omega)⟩
  | d + 1, t, h => by
    have hk := hg.iter x (m + d)
    have h' : (Real.sqrt 2 * p + 2 * (1 - p)) * H <
        step p (iter p g x (m + d)) (x (m + d)) t := h
    obtain ⟨hb, ha⟩ := step_large hk.p0 hk.p1 hk.H_pos hk.le h'
    rcases lt_of_lt_step hk.p0.le hk.p_le_one h' with hlt | hlt
    · obtain ⟨v, s, hs, hpos, hstep⟩ := exists_chain hg x m d t hlt
      obtain ⟨hp, hst⟩ := chain_extend false hpos hstep (by simp) ⟨hb, ha⟩
      exact ⟨Function.update v (m + d) false, s, hs, hp, hst⟩
    · obtain ⟨v, s, hs, hpos, hstep⟩ := exists_chain hg x m d (t + x (m + d)) hlt
      obtain ⟨hp, hst⟩ := chain_extend true hpos hstep (by simp) ⟨hb, ha⟩
      exact ⟨Function.update v (m + d) true, s, hs, hp, hst⟩

/-- If some later iterate exceeds `c` somewhere, so does every earlier one. -/
theorem exists_gt_of_iter {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {g : ℤ → ℝ} (x : ℕ → ℤ) {c : ℝ} :
    ∀ (d k : ℕ), (∃ t, c < iter p g x (k + d) t) → ∃ t, c < iter p g x k t
  | 0, _, h => h
  | d + 1, k, ⟨t, ht⟩ => by
    have ht' : c < step p (iter p g x (k + d)) (x (k + d)) t := ht
    rcases lt_of_lt_step h0 h1 ht' with h | h
    · exact exists_gt_of_iter h0 h1 x d k ⟨t, h⟩
    · exact exists_gt_of_iter h0 h1 x d k ⟨_, h⟩

/-- TeX 1409-1426: on `{‖g_K‖_∞ > (√2 p + 2 (1 - p)) H}` with `K ≥ 2m` there are
`v` and a starting point `s` with `g_m(s) > (√2 p + 2 (1 - p)) H` such that the
step condition holds for all `m ≤ j < 2m`. -/
theorem exists_chain_of_linf (hg : Hyp p μ H ρ N g) (x : ℕ → ℤ) (m : ℕ) {K : ℕ}
    (hm : 2 * m ≤ K)
    (hc : (Real.sqrt 2 * p + 2 * (1 - p)) * H < linfNorm (iter p g x K)) :
    ∃ (v : ℕ → Bool) (s : ℤ), (Real.sqrt 2 * p + 2 * (1 - p)) * H < iter p g x m s ∧
      ∀ j, m ≤ j → j < 2 * m → StepAt p (Real.sqrt 2 * H) g m x v s j := by
  have hK := hg.iter x K
  have hc' : (Real.sqrt 2 * p + 2 * (1 - p)) * H < ⨆ t : ℤ, |iter p g x K t| := hc
  obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup hc'
  rw [abs_of_nonneg (hK.dens.1 t)] at ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨t', ht'⟩ := exists_gt_of_iter hg.p0.le hg.p_le_one x d (2 * m) ⟨t, ht⟩
  have e2 : 2 * m = m + m := two_mul m
  rw [e2] at ht'
  obtain ⟨v, s, hs, -, hst⟩ := exists_chain hg x m m t' ht'
  exact ⟨v, s, hs, fun j hj hj' => hst j hj (by omega)⟩

/-! ## Restriction of `v` to the `m` steps -/

/-- A choice `w ∈ {0,1}^m` for the steps `m ≤ l < 2m`, as a function on `ℕ`. -/
def liftV (m : ℕ) (w : Fin m → Bool) (l : ℕ) : Bool :=
  if h : l - m < m then w ⟨l - m, h⟩ else false

theorem exists_liftV (m : ℕ) (v : ℕ → Bool) :
    ∃ w : Fin m → Bool, ∀ l, m ≤ l → l < 2 * m → liftV m w l = v l := by
  refine ⟨fun i => v (m + i), fun l h1 h2 => ?_⟩
  have h : l - m < m := by omega
  have e : m + (l - m) = l := by omega
  unfold liftV
  rw [dite_eq_left h]
  show v (m + (l - m)) = v l
  rw [e]

/-! ## The conditional bound (TeX 1433-1449) -/

/-- Given the other shifts, the values `y` of the `j`-th shift in a union `S` of
intervals for which the step condition holds at `j` are at most `2 ν |S|`, when
`g_j` has at most `ν N` points `≥ θ` in every window of length `N`. For
`v j = false` the condition gives `g_j(s_j + y) ≥ θ`, for `v j = true` it gives
`g_j(s_j - y) ≥ θ`. -/
theorem cnt_stepAt_update_le {N : ℕ} (hN : 1 ≤ N) {ν θ : ℝ} (hν : 0 ≤ ν) {p : ℝ}
    {g : ℤ → ℝ} {m j : ℕ} (hj : m ≤ j) (x : ℕ → ℤ) (v : ℕ → Bool) (s : ℤ)
    (hB : ∀ c : ℤ, cnt (Finset.Ico c (c + N)) (fun t => θ ≤ iter p g x j t) ≤ ν * N)
    {S : Finset ℤ} (hS : Statements.IsIntervalUnion N S) :
    cnt S (fun y => StepAt p θ g m (Function.update x j y) v s j) ≤ 2 * ν * S.card := by
  cases hv : v j
  · refine (cnt_mono fun y _ hy => ?_).trans (cnt_spike_add hN hν hB hS (pos m x v s j))
    have h1 := ((stepAt_update hj x v s y).mp hy).1
    rw [hv] at h1
    simpa using h1
  · refine (cnt_mono fun y _ hy => ?_).trans (cnt_spike_sub hN hν hB hS (pos m x v s j))
    have h2 := ((stepAt_update hj x v s y).mp hy).2
    rw [hv] at h2
    simpa using h2

/-- TeX 1399-1403: on `ℰ_l`, every later iterate has at most `3 μ N` points
`≥ √2 H` in every interval of cardinality `N`. -/
theorem spike_after (hg : Hyp p μ H ρ N g) {x : ℕ → ℤ} {l j : ℕ}
    (hfew : FewAt p H μ N g x l) (hlj : l ≤ j) (b : ℤ) :
    cnt (Finset.Ico b (b + N)) (fun t => Real.sqrt 2 * H ≤ iter p g x j t) ≤ 3 * μ * N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlj
  rw [iter_add]
  exact spike_iter (hg.iter x l) hfew _ k b

/-- The event bounded step by step in TeX 1433-1449, for the sequence `x`, at
the index `j`: some `ℰ_l` with `l < m` holds (the paper's `ℰ`) and the step
condition holds at `j`. -/
def ChainBad (p H μ : ℝ) (N : ℕ) (g : ℤ → ℝ) (m : ℕ) (v : ℕ → Bool) (s : ℤ) (x : ℕ → ℤ)
    (j : ℕ) : Prop :=
  (∃ l, l < m ∧ FewAt p H μ N g x l) ∧ StepAt p (Real.sqrt 2 * H) g m x v s j

theorem chainBad_congr {m j : ℕ} (hj : m ≤ j) (v : ℕ → Bool) (s : ℤ) {x x' : ℕ → ℤ}
    (h : ∀ l, l ≤ j → x l = x' l) :
    ChainBad p H μ N g m v s x j ↔ ChainBad p H μ N g m v s x' j := by
  have h1 : ∀ l, l < m → (FewAt p H μ N g x l ↔ FewAt p H μ N g x' l) :=
    fun l hl => fewAt_congr fun l' hl' => h l' (by omega)
  have h2 := stepAt_congr_x (p := p) (θ := Real.sqrt 2 * H) (g := g) (m := m) v s h
  unfold ChainBad
  constructor
  · rintro ⟨⟨l, hl, hf⟩, hs⟩
    exact ⟨⟨l, hl, (h1 l hl).mp hf⟩, h2.mp hs⟩
  · rintro ⟨⟨l, hl, hf⟩, hs⟩
    exact ⟨⟨l, hl, (h1 l hl).mpr hf⟩, h2.mpr hs⟩

/-- TeX 1433-1449: the conditional probability of one step of the chain is at
most `6 μ`. -/
theorem cnt_chainBad_le (hg : Hyp p μ H ρ N g) {S : Finset ℤ}
    (hS : Statements.IsIntervalUnion N S) {m j : ℕ} (hj : m ≤ j) (x : ℕ → ℤ) (v : ℕ → Bool)
    (s : ℤ) :
    cnt S (fun y => ChainBad p H μ N g m v s (Function.update x j y) j) ≤ 6 * μ * S.card := by
  by_cases hE : ∃ l, l < m ∧ FewAt p H μ N g x l
  · obtain ⟨l, hl, hfew⟩ := hE
    have hB : ∀ c : ℤ, cnt (Finset.Ico c (c + N))
        (fun t => Real.sqrt 2 * H ≤ iter p g x j t) ≤ 3 * μ * N :=
      fun c => spike_after hg hfew (by omega) c
    have h3 : (0 : ℝ) ≤ 3 * μ := mul_nonneg (by norm_num) hg.μ0.le
    have h6 := cnt_stepAt_update_le hg.N1 h3 hj x v s hB hS
    have h7 : cnt S (fun y => ChainBad p H μ N g m v s (Function.update x j y) j) ≤
        cnt S (fun y => StepAt p (Real.sqrt 2 * H) g m (Function.update x j y) v s j) :=
      cnt_mono fun y _ hy => hy.2
    linarith
  · have h0 : cnt S (fun y => ChainBad p H μ N g m v s (Function.update x j y) j) = 0 :=
      cnt_eq_zero fun y _ hy => hE (by
        obtain ⟨l, hl, hf⟩ := hy.1
        exact ⟨l, hl, (fewAt_update (by omega) y).mp hf⟩)
    rw [h0]
    exact mul_nonneg (mul_nonneg (by norm_num) hg.μ0.le) (Nat.cast_nonneg _)

/-! ## The probability of one chain (TeX 1451-1454) -/

/-- The chain event for fixed `v` and starting point `s`: `g_m(s) ≥ √2 H` and
`ChainBad` at all indices `m ≤ i < 2m`. -/
def ChainEv (p H μ : ℝ) (N : ℕ) (g : ℤ → ℝ) (K m : ℕ) (v : ℕ → Bool) (s : ℤ)
    (x : ℕ → ℤ) : Prop :=
  Real.sqrt 2 * H ≤ iter p g x m s ∧ ∀ i ∈ finIco K m (2 * m), ChainBad p H μ N g m v s x i

/-- TeX 1451-1454: for fixed `v` and `s`, the chain has probability at most
`(6 μ)^m P{g_m(s) ≥ √2 H}`. The factor `P{g_m(s) ≥ √2 H}` is the conditioning
on `X_1, …, X_m`. -/
theorem prob_chain_le (hg : Hyp p μ H ρ N g) {K : ℕ} (B : Fin K → Finset ℤ)
    (hB : ∀ i, Statements.IsIntervalUnion N (B i)) (m : ℕ) (hm : 2 * m ≤ K) (v : ℕ → Bool)
    (s : ℤ) :
    prob (unifBox B) (fun ω => ChainEv p H μ N g K m v s (seqOf ω))
      ≤ (6 * μ) ^ m *
        prob (unifBox B) (fun ω => Real.sqrt 2 * H ≤ iter p g (seqOf ω) m s) := by
  have hne : ∀ i, (B i).Nonempty := fun i => intervalUnion_nonempty (hB i) hg.N1
  have hlaw : ∀ i, IsLaw (unif ↥(B i)) := fun i => isLaw_unif_of_nonempty (hne i)
  have hq : (0 : ℝ) ≤ 6 * μ := mul_nonneg (by norm_num) hg.μ0.le
  have key := sum_weight_forall_le_pow hlaw
    (fun ω : ∀ i, ↥(B i) => ind (Real.sqrt 2 * H ≤ iter p g (seqOf ω) m s))
    (fun ω => ind_nonneg _)
    (fun (i : Fin K) (ω : ∀ i, ↥(B i)) => ChainBad p H μ N g m v s (seqOf ω) i) hq
    (finIco K m (2 * m))
    (fun i hi ω a => by
      have e : iter p g (seqOf (Function.update ω i a)) m = iter p g (seqOf ω) m := by
        rw [seqOf_update]
        exact iter_update_of_le p g (seqOf ω) (mem_finIco.mp hi).1 _
      exact congrArg (fun f : ℤ → ℝ => ind (Real.sqrt 2 * H ≤ f s)) e)
    (fun i hi ω ω' h => chainBad_congr (mem_finIco.mp hi).1 v s (seqOf_congr_le h))
    (fun i hi ω => cond_unif_le i (hne i) (fun x => ChainBad p H μ N g m v s x i) ω
      (cnt_chainBad_le hg (hB i) (mem_finIco.mp hi).1 (seqOf ω) v s))
  have e : 2 * m - m = m := by omega
  rw [card_finIco hm, e] at key
  refine le_trans (le_of_eq ?_) key
  exact Finset.sum_congr rfl fun ω _ =>
    congrArg (fun z => unifBox B ω * z) (Averaging.ind_and _ _)

/-- TeX 1455: the expected number of points `s` of a finite set with
`g_m(s) ≥ θ` is at most `1 / θ`. -/
theorem sum_prob_ge_le (hg : Hyp p μ H ρ N g) {K : ℕ} (B : Fin K → Finset ℤ)
    (hB : ∀ i, Statements.IsIntervalUnion N (B i)) (m : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (A : Finset ℤ) :
    ∑ s ∈ A, prob (unifBox B) (fun ω => θ ≤ iter p g (seqOf ω) m s) ≤ 1 / θ := by
  have hne : ∀ i, (B i).Nonempty := fun i => intervalUnion_nonempty (hB i) hg.N1
  have hlaw : ∀ i, IsLaw (unif ↥(B i)) := fun i => isLaw_unif_of_nonempty (hne i)
  have hL : IsLaw (unifBox B) := IsLaw.pi hlaw
  have e : ∑ s ∈ A, prob (unifBox B) (fun ω => θ ≤ iter p g (seqOf ω) m s) =
      ∑ ω, unifBox B ω * ∑ s ∈ A, ind (θ ≤ iter p g (seqOf ω) m s) := by
    unfold prob
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
  rw [e]
  calc ∑ ω, unifBox B ω * ∑ s ∈ A, ind (θ ≤ iter p g (seqOf ω) m s)
      ≤ ∑ ω, unifBox B ω * (1 / θ) := Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (sum_ind_ge_le (hg.iter (seqOf ω) m).dens hθ A) (hL.nonneg ω)
    _ = 1 / θ := by rw [← Finset.sum_mul, hL.sum_one, one_mul]

/-! ## The union bound (TeX 1455-1457) -/

/-- **Second half of the proof of Proposition 4.10** (TeX 1405-1457): the
probability that some `ℰ_l`, `l < m`, holds and
`‖g_K‖_∞ > (√2 p + 2 (1 - p)) H` is at most `2^m (√2 H)^{-1} (6 μ)^m`. -/
theorem prob_second_half (hg : Hyp p μ H ρ N g) {K : ℕ} (B : Fin K → Finset ℤ)
    (hB : ∀ i, Statements.IsIntervalUnion N (B i)) (m : ℕ) (hm : 2 * m ≤ K) :
    prob (unifBox B) (fun ω => (∃ l, l < m ∧ FewAt p H μ N g (seqOf ω) l) ∧
        (Real.sqrt 2 * p + 2 * (1 - p)) * H < linfNorm (iter p g (seqOf ω) K))
      ≤ 2 ^ m * (1 / (Real.sqrt 2 * H)) * (6 * μ) ^ m := by
  classical
  have hθ : 0 < Real.sqrt 2 * H := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hg.H_pos
  have hne : ∀ i, (B i).Nonempty := fun i => intervalUnion_nonempty (hB i) hg.N1
  have hlaw : ∀ i, IsLaw (unif ↥(B i)) := fun i => isLaw_unif_of_nonempty (hne i)
  have hL : IsLaw (unifBox B) := IsLaw.pi hlaw
  have hq : (0 : ℝ) ≤ 6 * μ := mul_nonneg (by norm_num) hg.μ0.le
  -- a finite set containing all possible starting points
  have hfin : ∀ ω : ∀ i, ↥(B i), ∃ A : Finset ℤ,
      ∀ s, Real.sqrt 2 * H ≤ iter p g (seqOf ω) m s → s ∈ A :=
    fun ω => exists_finset_ge (hg.iter (seqOf ω) m).dens.2.1 hθ
  choose A hA using hfin
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Finset ℤ, ∀ (ω : ∀ i, ↥(B i)) (s : ℤ),
      Real.sqrt 2 * H ≤ iter p g (seqOf ω) m s → s ∈ 𝒜 :=
    ⟨Finset.univ.biUnion A, fun ω s h =>
      Finset.mem_biUnion.mpr ⟨ω, Finset.mem_univ ω, hA ω s h⟩⟩
  -- the event is contained in the union of the chain events
  have hincl : ∀ ω : ∀ i, ↥(B i), ((∃ l, l < m ∧ FewAt p H μ N g (seqOf ω) l) ∧
      (Real.sqrt 2 * p + 2 * (1 - p)) * H < linfNorm (iter p g (seqOf ω) K)) →
      ∃ w ∈ (Finset.univ : Finset (Fin m → Bool)), ∃ s ∈ 𝒜,
        ChainEv p H μ N g K m (liftV m w) s (seqOf ω) := by
    rintro ω ⟨hE, hc⟩
    obtain ⟨v, s, hs, hst⟩ := exists_chain_of_linf hg (seqOf ω) m hm hc
    obtain ⟨w, hw⟩ := exists_liftV m v
    have hs' : Real.sqrt 2 * H ≤ iter p g (seqOf ω) m s :=
      (sqrt_two_mul_le hg.p_le_one hg.H_pos.le).trans hs.le
    have hCE : ChainEv p H μ N g K m (liftV m w) s (seqOf ω) := by
      unfold ChainEv ChainBad
      refine ⟨hs', fun i hi => ⟨hE, ?_⟩⟩
      obtain ⟨hi1, hi2⟩ := mem_finIco.mp hi
      exact (stepAt_congr_v (fun l hl1 hl2 => hw l hl1 (by omega)) s).mpr (hst i hi1 hi2)
    exact ⟨w, Finset.mem_univ w, s, h𝒜 ω s hs', hCE⟩
  have hmass := sum_prob_ge_le hg B hB m hθ 𝒜
  have hcard : ((Finset.univ : Finset (Fin m → Bool)).card : ℝ) = 2 ^ m := by
    simp
  calc prob (unifBox B) (fun ω => (∃ l, l < m ∧ FewAt p H μ N g (seqOf ω) l) ∧
          (Real.sqrt 2 * p + 2 * (1 - p)) * H < linfNorm (iter p g (seqOf ω) K))
      ≤ prob (unifBox B) (fun ω => ∃ w ∈ (Finset.univ : Finset (Fin m → Bool)), ∃ s ∈ 𝒜,
          ChainEv p H μ N g K m (liftV m w) s (seqOf ω)) := prob_mono hL.nonneg hincl
    _ ≤ ∑ w ∈ (Finset.univ : Finset (Fin m → Bool)), prob (unifBox B) (fun ω => ∃ s ∈ 𝒜,
          ChainEv p H μ N g K m (liftV m w) s (seqOf ω)) :=
        prob_exists_le hL.nonneg _ fun w ω => ∃ s ∈ 𝒜,
          ChainEv p H μ N g K m (liftV m w) s (seqOf ω)
    _ ≤ ∑ w ∈ (Finset.univ : Finset (Fin m → Bool)), ∑ s ∈ 𝒜,
          prob (unifBox B) (fun ω => ChainEv p H μ N g K m (liftV m w) s (seqOf ω)) :=
        Finset.sum_le_sum fun w _ => prob_exists_le hL.nonneg 𝒜 fun s ω =>
          ChainEv p H μ N g K m (liftV m w) s (seqOf ω)
    _ ≤ ∑ w ∈ (Finset.univ : Finset (Fin m → Bool)), ∑ s ∈ 𝒜, (6 * μ) ^ m *
          prob (unifBox B) (fun ω => Real.sqrt 2 * H ≤ iter p g (seqOf ω) m s) :=
        Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun s _ =>
          prob_chain_le hg B hB m hm (liftV m w) s
    _ = ∑ w ∈ (Finset.univ : Finset (Fin m → Bool)), (6 * μ) ^ m * ∑ s ∈ 𝒜,
          prob (unifBox B) (fun ω => Real.sqrt 2 * H ≤ iter p g (seqOf ω) m s) :=
        Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ w ∈ (Finset.univ : Finset (Fin m → Bool)), (6 * μ) ^ m * (1 / (Real.sqrt 2 * H)) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left hmass (pow_nonneg hq m)
    _ = 2 ^ m * (1 / (Real.sqrt 2 * H)) * (6 * μ) ^ m := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        ring

end Chain

end

end Tikhomirov.Refinement
