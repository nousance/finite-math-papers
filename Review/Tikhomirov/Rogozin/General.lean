module

public import Review.Tikhomirov.Rogozin.Bernoulli
public import Review.Tikhomirov.Rogozin.Moments
public import Review.Tikhomirov.Rogozin.Blocks
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

/-!
# The Kolmogorov–Rogozin inequality for weighted Bernoulli sums

For independent Bernoulli(`p`) variables `b_i`, `0 < p < 1`, arbitrary real
coefficients `a_i`, `R > 0` and every real `λ`,

`P(|∑ a_i b_i - λ| ≤ R) · √(min(p, 1-p) · ∑ min(|a_i|, R)²) ≤ 12 R`

(`bernoulli_kolmogorov_rogozin`). The coefficients with `|a_i| ≥ R` are covered
by `bernoulli_abs_le_floor`. For the others (`bernoulli_small_le`):

* a Bernoulli(`p`) bit is the bit of a lazy state with parameter
  `q = 2 min(p, 1 - p)` (`exists_lazy_rep`);
* the small coefficients are grouped greedily into blocks with
  `q ∑_{block} a_i² ≥ 4 R²` (`exists_blocks`);
* flipping the active bits of a whole block changes the sum by the signed block
  sum (`bsum_obit_flip`) and preserves the law, so the probability is an
  average over independent fair choices of which blocks to flip
  (`sum_lp_flip_avg`), to which the Sperner bound `pmass_abs_le` applies
  with the blocks whose signed sum is at least `R` in absolute value
  (`lazy_flip_le`);
* each block has this property with probability at least `1/6`
  (`lazy_block_ge`, from `sum_lp_ind_ge`), independently, so the number of such
  blocks dominates a binomial variable (`sum_pw_count_le`).
-/

namespace Tikhomirov.Rogozin

open Finset

/-! ## The number of independent events that occur -/

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]

/-- One step of the comparison with a binomial variable: adding an independent
indicator `f` with mean at least `c` to a count `G`. -/
theorem sum_pw_step_le {w : ι → α → ℝ} (hw0 : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (S : Finset ι) (f : (ι → α) → ℝ) (G : (ι → α) → ℕ)
    (hf : ∀ ω ω' : ι → α, (∀ i ∈ S, ω i = ω' i) → f ω = f ω')
    (hG : ∀ ω ω' : ι → α, (∀ i, i ∉ S → ω i = ω' i) → G ω = G ω')
    {c : ℝ} (hc : c ≤ ∑ ω : ι → α, pw w ω * f ω) (φ : ℕ → ℝ) (hφ : ∀ j, φ (j + 1) ≤ φ j) :
    ∑ ω : ι → α, pw w ω * (φ (G ω) - f ω * (φ (G ω) - φ (G ω + 1)))
      ≤ (1 - c) * ∑ ω : ι → α, pw w ω * φ (G ω)
        + c * ∑ ω : ι → α, pw w ω * φ (G ω + 1) := by
  have hind : ∑ ω : ι → α, pw w ω * (f ω * (φ (G ω) - φ (G ω + 1)))
      = (∑ ω : ι → α, pw w ω * f ω) * ∑ ω : ι → α, pw w ω * (φ (G ω) - φ (G ω + 1)) :=
    sum_pw_mul_of_indep hw1 S f (fun ω => φ (G ω) - φ (G ω + 1)) hf
      (fun ω ω' h => by
        show φ (G ω) - φ (G ω + 1) = φ (G ω') - φ (G ω' + 1)
        rw [hG ω ω' h])
  have hdiff : ∑ ω : ι → α, pw w ω * (φ (G ω) - φ (G ω + 1))
      = ∑ ω : ι → α, pw w ω * φ (G ω) - ∑ ω : ι → α, pw w ω * φ (G ω + 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have hsplit : ∑ ω : ι → α, pw w ω * (φ (G ω) - f ω * (φ (G ω) - φ (G ω + 1)))
      = ∑ ω : ι → α, pw w ω * φ (G ω)
        - ∑ ω : ι → α, pw w ω * (f ω * (φ (G ω) - φ (G ω + 1))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have hnn : 0 ≤ ∑ ω : ι → α, pw w ω * (φ (G ω) - φ (G ω + 1)) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (pw_nonneg hw0 ω) (sub_nonneg.mpr (hφ (G ω)))
  have h := mul_le_mul_of_nonneg_right hc hnn
  rw [hdiff] at hind h
  rw [hsplit, hind]
  nlinarith [h]

/-- **Comparison with a binomial variable.** Let the events `X k`, `k ∈ K`,
depend on disjoint sets of coordinates (the event `X k` on the coordinates `i`
with `blk i = k`) and have probability at least `c` each. Then for
nonincreasing `φ`, the expectation of `φ` of the number of events that occur is
at most its expectation for a Binomial(`#K`, `c`) variable. -/
theorem sum_pw_count_le {w : ι → α → ℝ} (hw0 : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    {κ : Type*} [DecidableEq κ] (blk : ι → κ) (X : κ → (ι → α) → Prop)
    [∀ k ω, Decidable (X k ω)]
    (hX : ∀ k (ω ω' : ι → α), (∀ i, blk i = k → ω i = ω' i) → (X k ω ↔ X k ω'))
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (K : Finset κ) :
    (∀ k ∈ K, c ≤ ∑ ω : ι → α, pw w ω * (if X k ω then 1 else 0)) →
    ∀ φ : ℕ → ℝ, (∀ j, φ (j + 1) ≤ φ j) →
      ∑ ω : ι → α, pw w ω * φ (#(K.filter fun k => X k ω))
        ≤ ∑ A ∈ K.powerset, lazyW c K A * φ #A := by
  induction K using Finset.induction_on with
  | empty =>
    intro _ φ _
    have h0 : ∀ ω : ι → α,
        pw w ω * φ (#((∅ : Finset κ).filter fun k => X k ω)) = pw w ω * φ 0 :=
      fun ω => by rw [Finset.filter_empty, Finset.card_empty]
    rw [Finset.sum_congr rfl (fun ω _ => h0 ω), ← Finset.sum_mul, sum_pw hw1, one_mul,
      Finset.powerset_empty, Finset.sum_singleton]
    show φ 0 ≤ c ^ #(∅ : Finset κ) * (1 - c) ^ (#(∅ : Finset κ) - #(∅ : Finset κ))
      * φ #(∅ : Finset κ)
    rw [Finset.card_empty]
    simp
  | insert k₀ K hk ih =>
    intro hρ φ hφ
    have hρ' : ∀ k ∈ K, c ≤ ∑ ω : ι → α, pw w ω * (if X k ω then 1 else 0) :=
      fun k hk' => hρ k (Finset.mem_insert_of_mem hk')
    have hρ0 := hρ k₀ (Finset.mem_insert_self k₀ K)
    have ih0 := ih hρ' φ hφ
    have ih1 := ih hρ' (fun j => φ (j + 1)) (fun j => hφ (j + 1))
    have hpt : ∀ ω : ι → α, φ (#((insert k₀ K).filter fun k => X k ω))
        = φ (#(K.filter fun k => X k ω)) - (if X k₀ ω then 1 else 0)
            * (φ (#(K.filter fun k => X k ω)) - φ (#(K.filter fun k => X k ω) + 1)) := by
      intro ω
      rw [Finset.filter_insert]
      by_cases hx : X k₀ ω
      · rw [ite_eq_left hx, ite_eq_left hx,
          Finset.card_insert_of_notMem (fun h => hk (Finset.mem_filter.mp h).1)]
        ring
      · rw [ite_eq_right hx, ite_eq_right hx]
        ring
    have hstep : ∑ ω : ι → α, pw w ω * (φ (#(K.filter fun k => X k ω))
          - (if X k₀ ω then 1 else 0)
            * (φ (#(K.filter fun k => X k ω)) - φ (#(K.filter fun k => X k ω) + 1)))
        ≤ (1 - c) * ∑ ω : ι → α, pw w ω * φ (#(K.filter fun k => X k ω))
          + c * ∑ ω : ι → α, pw w ω * φ (#(K.filter fun k => X k ω) + 1) :=
      sum_pw_step_le hw0 hw1 (univ.filter fun i => blk i = k₀)
        (fun ω => if X k₀ ω then (1 : ℝ) else 0) (fun ω => #(K.filter fun k => X k ω))
        (fun ω ω' h => if_congr (hX k₀ ω ω' fun i hi =>
          h i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)) rfl rfl)
        (fun ω ω' h => congrArg Finset.card (Finset.filter_congr fun k hk' =>
          hX k ω ω' fun i hi => h i fun hmem =>
            hk ((hi.symm.trans (Finset.mem_filter.mp hmem).2) ▸ hk')))
        hρ0 φ hφ
    have hR : ∑ A ∈ (insert k₀ K).powerset, lazyW c (insert k₀ K) A * φ #A
        = (1 - c) * ∑ A ∈ K.powerset, lazyW c K A * φ #A
          + c * ∑ A ∈ K.powerset, lazyW c K A * φ (#A + 1) := by
      rw [Finset.sum_powerset_insert hk, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun A hA => ?_
        have hle := Finset.card_le_card (Finset.mem_powerset.mp hA)
        show c ^ #A * (1 - c) ^ (#(insert k₀ K) - #A) * φ #A
          = (1 - c) * (c ^ #A * (1 - c) ^ (#K - #A) * φ #A)
        rw [Finset.card_insert_of_notMem hk, show #K + 1 - #A = (#K - #A) + 1 from by omega,
          pow_succ]
        ring
      · refine Finset.sum_congr rfl fun A hA => ?_
        have hkA : k₀ ∉ A := fun h => hk (Finset.mem_powerset.mp hA h)
        show c ^ #(insert k₀ A) * (1 - c) ^ (#(insert k₀ K) - #(insert k₀ A))
            * φ #(insert k₀ A)
          = c * (c ^ #A * (1 - c) ^ (#K - #A) * φ (#A + 1))
        rw [Finset.card_insert_of_notMem hk, Finset.card_insert_of_notMem hkA,
          show #K + 1 - (#A + 1) = #K - #A from by omega, pow_succ]
        ring
    calc ∑ ω : ι → α, pw w ω * φ (#((insert k₀ K).filter fun k => X k ω))
        = ∑ ω : ι → α, pw w ω * (φ (#(K.filter fun k => X k ω))
            - (if X k₀ ω then 1 else 0)
              * (φ (#(K.filter fun k => X k ω)) - φ (#(K.filter fun k => X k ω) + 1))) :=
          Finset.sum_congr rfl fun ω _ => by rw [hpt ω]
      _ ≤ (1 - c) * ∑ ω : ι → α, pw w ω * φ (#(K.filter fun k => X k ω))
          + c * ∑ ω : ι → α, pw w ω * φ (#(K.filter fun k => X k ω) + 1) := hstep
      _ ≤ (1 - c) * ∑ A ∈ K.powerset, lazyW c K A * φ #A
          + c * ∑ A ∈ K.powerset, lazyW c K A * φ (#A + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left ih0 (sub_nonneg.mpr hc1))
            (mul_le_mul_of_nonneg_left ih1 hc0)
      _ = ∑ A ∈ (insert k₀ K).powerset, lazyW c (insert k₀ K) A * φ #A := hR.symm

end Count

/-! ## The bit of a lazy state -/

/-- The bit carried by a lazy state: the fair bit of an active state, the idle
bit `b₀` of the idle state. -/
def obit (b₀ : Bool) : Option Bool → Bool
  | none => b₀
  | some b => b

/-- Flipping an active bit changes `x · bit` by `x · eps`. -/
theorem ite_obit_oneg (b₀ : Bool) (o : Option Bool) (x : ℝ) :
    (if obit b₀ (oneg o) then x else 0) = (if obit b₀ o then x else 0) + x * eps o := by
  cases o with
  | none =>
    show (if obit b₀ none then x else 0) = (if obit b₀ none then x else 0) + x * 0
    rw [mul_zero, add_zero]
  | some b => cases b <;> simp [oneg, eps, obit]

/-- For `p ≤ 1/2`: the bit of a lazy state with parameter `2p` and idle bit
`false` is a Bernoulli(`p`) bit. -/
theorem sum_lw_obit_false (p : ℝ) (b : Bool) :
    ∑ x : Option Bool, (if obit false x = b then lw (2 * p) x else 0) = bw p b := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  cases b
  · show 1 - 2 * p + (0 + 2 * p / 2) = 1 - p
    ring
  · show 0 + (2 * p / 2 + 0) = p
    ring

/-- For `p ≥ 1/2`: the bit of a lazy state with parameter `2(1 - p)` and idle
bit `true` is a Bernoulli(`p`) bit. -/
theorem sum_lw_obit_true (p : ℝ) (b : Bool) :
    ∑ x : Option Bool, (if obit true x = b then lw (2 * (1 - p)) x else 0) = bw p b := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  cases b
  · show 0 + (0 + 2 * (1 - p) / 2) = 1 - p
    ring
  · show 1 - 2 * (1 - p) + (2 * (1 - p) / 2 + 0) = p
    ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A Bernoulli(`p`) vector is the vector of bits of independent lazy states**
with parameter `2 min(p, 1 - p)`. -/
theorem exists_lazy_rep (p : ℝ) :
    ∃ b₀ : Bool, ∀ F : (ι → Bool) → ℝ,
      ∑ ω : ι → Option Bool, lp (2 * min p (1 - p)) ω * F (fun i => obit b₀ (ω i))
        = ∑ v, wt p v * F v := by
  rcases le_total p (1 - p) with h | h
  · refine ⟨false, fun F => ?_⟩
    rw [min_eq_left h]
    refine (sum_pw_map (fun _ => lw (2 * p)) (obit false) F).trans
      (Finset.sum_congr rfl fun v _ => ?_)
    have e : pw (fun (_ : ι) b => ∑ x : Option Bool, if obit false x = b then lw (2 * p) x else 0) v
        = wt p v := Finset.prod_congr rfl fun i _ => sum_lw_obit_false p (v i)
    rw [e]
  · refine ⟨true, fun F => ?_⟩
    rw [min_eq_right h]
    refine (sum_pw_map (fun _ => lw (2 * (1 - p))) (obit true) F).trans
      (Finset.sum_congr rfl fun v _ => ?_)
    have e : pw (fun (_ : ι) b =>
          ∑ x : Option Bool, if obit true x = b then lw (2 * (1 - p)) x else 0) v
        = wt p v := Finset.prod_congr rfl fun i _ => sum_lw_obit_true p (v i)
    rw [e]

/-! ## Blocks -/

section Blocks

variable {κ : Type*} [DecidableEq κ]

/-- The signed sum of the block `k`: `∑_{blk i = k} a_i eps(ω_i)`. -/
def blockSum (a : ι → ℝ) (blk : ι → κ) (k : κ) (ω : ι → Option Bool) : ℝ :=
  dsum (fun i => if blk i = k then a i else 0) univ ω

omit [DecidableEq ι] in
theorem blockSum_congr (a : ι → ℝ) (blk : ι → κ) (k : κ) {ω ω' : ι → Option Bool}
    (h : ∀ i, blk i = k → ω i = ω' i) : blockSum a blk k ω = blockSum a blk k ω' :=
  Finset.sum_congr rfl fun i _ => by
    show (if blk i = k then a i else 0) * eps (ω i) = (if blk i = k then a i else 0) * eps (ω' i)
    by_cases hi : blk i = k
    · rw [h i hi]
    · rw [ite_eq_right hi, zero_mul, zero_mul]

omit [DecidableEq ι] in
theorem sum_blocks_eq [Fintype κ] (blk : ι → κ) (T : κ → Bool) (g e : ι → ℝ) :
    ∑ k, (if T k then ∑ i, (if blk i = k then g i else 0) * e i else 0)
      = ∑ i, if T (blk i) then g i * e i else 0 := by
  have h1 : ∀ k, (if T k then ∑ i, (if blk i = k then g i else 0) * e i else 0)
      = ∑ i, if T k then (if blk i = k then g i else 0) * e i else 0 := by
    intro k
    by_cases hT : T k = true
    · rw [ite_eq_left hT]
      exact Finset.sum_congr rfl fun i _ => (ite_eq_left hT).symm
    · rw [ite_eq_right hT]
      exact (Finset.sum_eq_zero fun i _ => ite_eq_right hT).symm
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (blk i)]
  · rw [ite_eq_left (rfl : blk i = blk i)]
  · intro k _ hk
    rw [ite_eq_right (Ne.symm hk), zero_mul]
    exact ite_self 0
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [DecidableEq ι] in
/-- Flipping the active bits of the blocks chosen by `T` adds the signed sums
of those blocks. -/
theorem bsum_obit_flip [Fintype κ] (b₀ : Bool) (a : ι → ℝ) (blk : ι → κ) (T : κ → Bool)
    (ω : ι → Option Bool) :
    bsum a (fun i => obit b₀ (if T (blk i) = true then oneg (ω i) else ω i))
      = bsum a (fun i => obit b₀ (ω i)) + bsum (fun k => blockSum a blk k ω) T := by
  have h1 : ∀ i, (if obit b₀ (if T (blk i) = true then oneg (ω i) else ω i) then a i else 0)
      = (if obit b₀ (ω i) then a i else 0) + (if T (blk i) then a i * eps (ω i) else 0) := by
    intro i
    by_cases hT : T (blk i) = true
    · rw [ite_eq_left hT, ite_eq_left hT]
      exact ite_obit_oneg b₀ (ω i) (a i)
    · rw [ite_eq_right hT, ite_eq_right hT, add_zero]
  show ∑ i, (if obit b₀ (if T (blk i) = true then oneg (ω i) else ω i) then a i else 0)
      = ∑ i, (if obit b₀ (ω i) then a i else 0)
        + ∑ k, (if T k then ∑ i, (if blk i = k then a i else 0) * eps (ω i) else 0)
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib]
  congr 1
  exact (sum_blocks_eq blk T a (fun i => eps (ω i))).symm

/-- The probability is the average over independent fair choices of the blocks
whose active bits are flipped. -/
theorem sum_lp_flip_avg [Fintype κ] (q : ℝ) (blk : ι → κ) (F : (ι → Option Bool) → ℝ) :
    ∑ ω : ι → Option Bool, lp q ω * F ω
      = ∑ ω : ι → Option Bool, lp q ω * ∑ T : κ → Bool, pmass (fun _ _ => (1 / 2 : ℝ)) T
          * F (fun i => if T (blk i) = true then oneg (ω i) else ω i) := by
  have hpm : ∑ T : κ → Bool, pmass (fun _ _ => (1 / 2 : ℝ)) T = 1 :=
    sum_pmass fun _ => by norm_num
  calc ∑ ω : ι → Option Bool, lp q ω * F ω
      = ∑ T : κ → Bool, pmass (fun _ _ => (1 / 2 : ℝ)) T
          * ∑ ω : ι → Option Bool, lp q ω * F ω := by
        rw [← Finset.sum_mul, hpm, one_mul]
    _ = ∑ T : κ → Bool, ∑ ω : ι → Option Bool, lp q ω * (pmass (fun _ _ => (1 / 2 : ℝ)) T
          * F (fun i => if T (blk i) = true then oneg (ω i) else ω i)) :=
        Finset.sum_congr rfl fun T _ => by
          rw [← sum_lp_flip q (fun i => T (blk i) = true) F, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => by ring
    _ = ∑ ω : ι → Option Bool, ∑ T : κ → Bool, lp q ω * (pmass (fun _ _ => (1 / 2 : ℝ)) T
          * F (fun i => if T (blk i) = true then oneg (ω i) else ω i)) := Finset.sum_comm
    _ = ∑ ω : ι → Option Bool, lp q ω * ∑ T : κ → Bool, pmass (fun _ _ => (1 / 2 : ℝ)) T
          * F (fun i => if T (blk i) = true then oneg (ω i) else ω i) :=
        Finset.sum_congr rfl fun ω _ => by rw [Finset.mul_sum]

/-- **Sperner on blocks.** The probability that the sum is within `t` of `λ` is
at most three times the expectation of `halfChoose` of the number of blocks of
`K` whose signed sum is at least `t` in absolute value. -/
theorem lazy_flip_le [Fintype κ] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b₀ : Bool) (a : ι → ℝ)
    (blk : ι → κ) (K : Finset κ) {t : ℝ} (ht : 0 < t) (lam : ℝ) :
    ∑ ω : ι → Option Bool,
        lp q ω * (if |bsum a (fun i => obit b₀ (ω i)) - lam| ≤ t then 1 else 0)
      ≤ ∑ ω : ι → Option Bool,
          lp q ω * (3 * halfChoose #(K.filter fun k => t ≤ |blockSum a blk k ω|)) := by
  refine (sum_lp_flip_avg q blk
    (fun ω => if |bsum a (fun i => obit b₀ (ω i)) - lam| ≤ t then (1 : ℝ) else 0)).trans_le
    (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (lp_nonneg hq0 hq1 ω))
  have h := pmass_abs_le (μ := fun (_ : κ) (_ : Bool) => (1 / 2 : ℝ)) (fun _ _ => by norm_num)
    (fun _ => by norm_num) (a := fun k => blockSum a blk k ω) (r := t)
    (K.filter fun k => t ≤ |blockSum a blk k ω|) (fun _ _ _ => rfl)
    (fun k hk => (Finset.mem_filter.mp hk).2) ht t (lam - bsum a (fun i => obit b₀ (ω i)))
  have hfl : ((⌊2 * t / t⌋₊ + 1 : ℕ) : ℝ) = 3 := by
    rw [mul_div_cancel_right₀ 2 ht.ne', Nat.floor_ofNat]
    norm_num
  rw [hfl] at h
  refine (Finset.sum_congr rfl fun T _ => ?_).trans_le h
  have e : bsum a (fun i => obit b₀ (if T (blk i) = true then oneg (ω i) else ω i)) - lam
      = bsum (fun k => blockSum a blk k ω) T - (lam - bsum a (fun i => obit b₀ (ω i))) := by
    rw [bsum_obit_flip b₀ a blk T ω]
    ring
  show pmass (fun _ _ => (1 / 2 : ℝ)) T
      * (if |bsum a (fun i => obit b₀ (if T (blk i) = true then oneg (ω i) else ω i)) - lam| ≤ t
          then 1 else 0) = _
  rw [e]

/-- A block with `a_i² ≤ t²` and `q ∑ a_i² ≥ 4 t²` has a signed sum of absolute
value at least `t` with probability at least `1/6`. -/
theorem lazy_block_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (a : ι → ℝ) (blk : ι → κ) (k : κ)
    {t : ℝ} (ht : 0 < t) (hsmall : ∀ i, blk i = k → a i ^ 2 ≤ t ^ 2)
    (hbig : 4 * t ^ 2 ≤ q * ∑ i, if blk i = k then a i ^ 2 else 0) :
    1 / 6 ≤ ∑ ω : ι → Option Bool,
      lp q ω * (if t ≤ |blockSum a blk k ω| then 1 else 0) := by
  have hsq : ∀ i, (if blk i = k then a i else 0) ^ 2 = if blk i = k then a i ^ 2 else 0 := by
    intro i
    by_cases h : blk i = k
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      ring
  refine sum_lp_ind_ge hq0 hq1 (fun i => if blk i = k then a i else 0) ht (fun i => ?_)
    (hbig.trans (le_of_eq (congrArg (fun s => q * s)
      (Finset.sum_congr rfl fun i _ => (hsq i).symm))))
  show (if blk i = k then a i else 0) ^ 2 ≤ t ^ 2
  rw [hsq i]
  by_cases h : blk i = k
  · rw [ite_eq_left h]
    exact hsmall i h
  · rw [ite_eq_right h]
    exact sq_nonneg t

/-- The expectation of `1 / (G + 1)`, `G` the number of blocks of `K` whose
signed sum is at least `t` in absolute value. -/
theorem lazy_count_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (a : ι → ℝ) (blk : ι → κ)
    (K : Finset κ) {t : ℝ} (ht : 0 < t) (hsmall : ∀ i, blk i ∈ K → a i ^ 2 ≤ t ^ 2)
    (hbig : ∀ k ∈ K, 4 * t ^ 2 ≤ q * ∑ i, if blk i = k then a i ^ 2 else 0) :
    ∑ ω : ι → Option Bool,
        lp q ω * (1 / ((#(K.filter fun k => t ≤ |blockSum a blk k ω|) : ℝ) + 1))
      ≤ 1 / (((#K : ℝ) + 1) * (1 / 6)) := by
  have hρ : ∀ k ∈ K, (1 / 6 : ℝ) ≤ ∑ ω : ι → Option Bool,
      pw (fun _ => lw q) ω * (if t ≤ |blockSum a blk k ω| then 1 else 0) :=
    fun k hk => lazy_block_ge hq0 hq1 a blk k ht
      (fun i hi => hsmall i (by rw [hi]; exact hk)) (hbig k hk)
  have hφ : ∀ j : ℕ, 1 / (((j + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := fun j =>
    one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have h : ∑ ω : ι → Option Bool, pw (fun _ => lw q) ω
        * (1 / ((#(K.filter fun k => t ≤ |blockSum a blk k ω|) : ℝ) + 1))
      ≤ ∑ A ∈ K.powerset, lazyW (1 / 6) K A * (1 / ((#A : ℝ) + 1)) :=
    sum_pw_count_le (w := fun _ : ι => lw q) (fun _ o => lw_nonneg hq0.le hq1 o)
      (fun _ => sum_lw q) blk (fun k ω => t ≤ |blockSum a blk k ω|)
      (fun k ω ω' h => by rw [blockSum_congr a blk k h])
      (by norm_num) (by norm_num) K hρ (fun j => 1 / ((j : ℝ) + 1)) hφ
  exact h.trans (sum_lazyW_inv_succ_le K (by norm_num) (by norm_num))

/-- **Anticoncentration from blocks.** If the blocks `k ∈ K` have `a_i² ≤ t²`
and `q ∑_{blk i = k} a_i² ≥ 4 t²`, then the sum of the bits of independent lazy
states with parameter `q` lies within `t` of any `λ` with probability at most
`3 / √((#K + 1) / 6)`. -/
theorem lazy_blocks_le [Fintype κ] {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (b₀ : Bool)
    (a : ι → ℝ) (blk : ι → κ) (K : Finset κ) {t : ℝ} (ht : 0 < t)
    (hsmall : ∀ i, blk i ∈ K → a i ^ 2 ≤ t ^ 2)
    (hbig : ∀ k ∈ K, 4 * t ^ 2 ≤ q * ∑ i, if blk i = k then a i ^ 2 else 0) (lam : ℝ) :
    ∑ ω : ι → Option Bool,
        lp q ω * (if |bsum a (fun i => obit b₀ (ω i)) - lam| ≤ t then 1 else 0)
      ≤ 3 / Real.sqrt (((#K : ℝ) + 1) * (1 / 6)) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (((#K : ℝ) + 1) * (1 / 6)) := ⟨_, rfl⟩
  rw [← hs]
  have hx : 0 < ((#K : ℝ) + 1) * (1 / 6) := by positivity
  have hs0 : 0 < s := by
    rw [hs]
    exact Real.sqrt_pos.mpr hx
  have hs2 : s ^ 2 = ((#K : ℝ) + 1) * (1 / 6) := by
    rw [hs]
    exact Real.sq_sqrt hx.le
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / s := ⟨_, rfl⟩
  have hsu : s * u = 1 := by
    rw [hu]
    exact mul_one_div_cancel hs0.ne'
  have hcount := lazy_count_le hq0 hq1 a blk K ht hsmall hbig
  rw [← hs2, ← one_div_pow, ← hu] at hcount
  have hflip := lazy_flip_le hq0.le hq1 b₀ a blk K ht lam
  have hD : ∀ ω : ι → Option Bool,
      3 * halfChoose #(K.filter fun k => t ≤ |blockSum a blk k ω|)
        ≤ 3 / 2 * u + 3 / 2 * s
          * (1 / ((#(K.filter fun k => t ≤ |blockSum a blk k ω|) : ℝ) + 1)) := by
    intro ω
    have h := halfChoose_le #(K.filter fun k => t ≤ |blockSum a blk k ω|) hs0
    rw [← hu] at h
    linarith
  have hsum : ∑ ω : ι → Option Bool, lp q ω * (3 / 2 * u + 3 / 2 * s
        * (1 / ((#(K.filter fun k => t ≤ |blockSum a blk k ω|) : ℝ) + 1)))
      = 3 / 2 * u * ∑ ω : ι → Option Bool, lp q ω
        + 3 / 2 * s * ∑ ω : ι → Option Bool,
            lp q ω * (1 / ((#(K.filter fun k => t ≤ |blockSum a blk k ω|) : ℝ) + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have h3 : (3 : ℝ) / s = 3 * u := by
    rw [hu]
    ring
  calc ∑ ω : ι → Option Bool,
        lp q ω * (if |bsum a (fun i => obit b₀ (ω i)) - lam| ≤ t then 1 else 0)
      ≤ ∑ ω : ι → Option Bool,
          lp q ω * (3 * halfChoose #(K.filter fun k => t ≤ |blockSum a blk k ω|)) := hflip
    _ ≤ ∑ ω : ι → Option Bool, lp q ω * (3 / 2 * u + 3 / 2 * s
          * (1 / ((#(K.filter fun k => t ≤ |blockSum a blk k ω|) : ℝ) + 1))) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hD ω) (lp_nonneg hq0.le hq1 ω)
    _ = 3 / 2 * u + 3 / 2 * s * ∑ ω : ι → Option Bool,
          lp q ω * (1 / ((#(K.filter fun k => t ≤ |blockSum a blk k ω|) : ℝ) + 1)) := by
        rw [hsum, sum_lp, mul_one]
    _ ≤ 3 / 2 * u + 3 / 2 * s * u ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hcount (by positivity : (0 : ℝ) ≤ 3 / 2 * s)]
    _ = 3 / s := by
        rw [h3]
        linear_combination (3 / 2 * u) * hsu

end Blocks

/-! ## The inequality -/

theorem sq_mul_le_of_le_div_sqrt {Q x c : ℝ} (hQ : 0 ≤ Q) (hx : 0 < x)
    (h : Q ≤ c / Real.sqrt x) : Q ^ 2 * x ≤ c ^ 2 := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Q * Real.sqrt x ≤ c := (le_div_iff₀ hs).mp h
  have h2 := pow_le_pow_left₀ (mul_nonneg hQ hs.le) h1 2
  rw [mul_pow, Real.sq_sqrt hx.le] at h2
  exact h2

theorem sum_wt_ind_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : ι → ℝ) (t lam : ℝ) :
    0 ≤ ∑ v, wt p v * (if |bsum a v - lam| ≤ t then 1 else 0) :=
  Finset.sum_nonneg fun v _ => mul_nonneg (wt_nonneg hp0 hp1 v) (by
    by_cases h : |bsum a v - lam| ≤ t
    · rw [ite_eq_left h]
      exact zero_le_one
    · rw [ite_eq_right h])

/-- **Small coefficients.** If `a_i² ≤ R²` on `S`, then
`P(|∑ a_i b_i - λ| ≤ R)² · min(p, 1-p) · ∑_{i ∈ S} a_i² ≤ 135 R²`. -/
theorem bernoulli_small_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a : ι → ℝ) {R : ℝ}
    (hR : 0 < R) (S : Finset ι) (hS : ∀ i ∈ S, a i ^ 2 ≤ R ^ 2) (lam : ℝ) :
    (∑ v, wt p v * (if |bsum a v - lam| ≤ R then 1 else 0)) ^ 2
        * (min p (1 - p) * ∑ i ∈ S, a i ^ 2) ≤ 135 * R ^ 2 := by
  obtain ⟨b₀, hrep⟩ := exists_lazy_rep (ι := ι) p
  have hQ0 := sum_wt_ind_nonneg hp0.le hp1.le a R lam
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = min p (1 - p) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by
    rw [hμ]
    exact lt_min hp0 (by linarith)
  have hμ1 : μ ≤ 1 / 2 := by
    rw [hμ]
    rcases le_total p (1 - p) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith
  rw [← hμ] at hrep ⊢
  have hq0 : 0 < 2 * μ := by linarith
  have hq1 : 2 * μ ≤ 1 := by linarith
  have hR2 : 0 < R ^ 2 := by positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 4 * R ^ 2 / (2 * μ) := ⟨_, rfl⟩
  have hXpos : 0 < X := by
    rw [hX]
    positivity
  have hqX : 2 * μ * X = 4 * R ^ 2 := by
    rw [hX]
    exact mul_div_cancel₀ _ hq0.ne'
  obtain ⟨m, blk, hin, hfull, htot⟩ := exists_blocks (fun i => a i ^ 2) hXpos hR2.le S hS
  have htot' : ∑ i ∈ S, a i ^ 2 ≤ ((m : ℝ) + 1) * (X + R ^ 2) := htot
  obtain ⟨K, hKdef⟩ : ∃ K : Finset (Fin (m + 1)),
      K = (univ : Finset (Fin m)).image Fin.castSucc := ⟨_, rfl⟩
  have hKlt : ∀ k ∈ K, (k : ℕ) < m := by
    intro k hk
    rw [hKdef] at hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
    rw [Fin.val_castSucc]
    exact j.isLt
  have hKcard : (#K : ℝ) = m := by
    rw [hKdef, Finset.card_image_of_injective _ (Fin.castSucc_injective m), Finset.card_fin]
  have hmain := lazy_blocks_le hq0 hq1 b₀ a blk K hR
    (fun i hi => hS i (hin i (hKlt _ hi)))
    (fun k hk => by
      rw [← hqX]
      exact mul_le_mul_of_nonneg_left (hfull k (hKlt k hk)) hq0.le) lam
  rw [hKcard] at hmain
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = ∑ v, wt p v * (if |bsum a v - lam| ≤ R then 1 else 0) :=
    ⟨_, rfl⟩
  have hQle : Q ≤ 3 / Real.sqrt (((m : ℝ) + 1) * (1 / 6)) := by
    rw [hQdef]
    exact (hrep (fun v => if |bsum a v - lam| ≤ R then (1 : ℝ) else 0)).symm.trans_le hmain
  rw [← hQdef] at hQ0 ⊢
  have h1 : Q ^ 2 * (((m : ℝ) + 1) * (1 / 6)) ≤ 3 ^ 2 :=
    sq_mul_le_of_le_div_sqrt hQ0 (by positivity) hQle
  have hμX : μ * X = 2 * R ^ 2 := by linarith
  have h3 : μ * (((m : ℝ) + 1) * (X + R ^ 2)) = ((m : ℝ) + 1) * (2 * R ^ 2 + μ * R ^ 2) := by
    rw [← hμX]
    ring
  have h4 : ((m : ℝ) + 1) * (2 * R ^ 2 + μ * R ^ 2) ≤ ((m : ℝ) + 1) * (5 / 2 * R ^ 2) :=
    mul_le_mul_of_nonneg_left
      (by nlinarith [mul_le_mul_of_nonneg_right hμ1 hR2.le]) (by positivity)
  have h2 : μ * ∑ i ∈ S, a i ^ 2 ≤ ((m : ℝ) + 1) * (5 / 2 * R ^ 2) := by
    have h5 := mul_le_mul_of_nonneg_left htot' hμ0.le
    linarith
  calc Q ^ 2 * (μ * ∑ i ∈ S, a i ^ 2)
      ≤ Q ^ 2 * (((m : ℝ) + 1) * (5 / 2 * R ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg Q)
    _ = Q ^ 2 * (((m : ℝ) + 1) * (1 / 6)) * (15 * R ^ 2) := by ring
    _ ≤ 3 ^ 2 * (15 * R ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 135 * R ^ 2 := by ring

/-- **Large coefficients.** If `|a_i| ≥ R` on `I`, then
`P(|∑ a_i b_i - λ| ≤ R)² · min(p, 1-p) · #I · R² ≤ (9/2) R²`. -/
theorem bernoulli_large_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a : ι → ℝ) {R : ℝ}
    (hR : 0 < R) (I : Finset ι) (hI : ∀ i ∈ I, R ≤ |a i|) (lam : ℝ) :
    (∑ v, wt p v * (if |bsum a v - lam| ≤ R then 1 else 0)) ^ 2
        * (min p (1 - p) * ((#I : ℝ) * R ^ 2)) ≤ 9 / 2 * R ^ 2 := by
  have h := bernoulli_abs_le_floor hp0 hp1 a hR I hI R lam
  have hfl : ((⌊2 * R / R⌋₊ + 1 : ℕ) : ℝ) = 3 := by
    rw [mul_div_cancel_right₀ 2 hR.ne', Nat.floor_ofNat]
    norm_num
  rw [hfl] at h
  have hQ0 := sum_wt_ind_nonneg hp0.le hp1.le a R lam
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = min p (1 - p) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by
    rw [hμ]
    exact lt_min hp0 (by linarith)
  rw [← hμ] at h ⊢
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = ∑ v, wt p v * (if |bsum a v - lam| ≤ R then 1 else 0) :=
    ⟨_, rfl⟩
  rw [← hQdef] at h hQ0 ⊢
  have h1 : Q ^ 2 * (((#I : ℝ) + 1) * (2 * μ)) ≤ 3 ^ 2 :=
    sq_mul_le_of_le_div_sqrt hQ0 (by positivity) h
  have h2 : Q ^ 2 * (μ * (#I : ℝ)) ≤ 9 / 2 := by
    nlinarith [mul_nonneg (sq_nonneg Q) hμ0.le, h1]
  calc Q ^ 2 * (μ * ((#I : ℝ) * R ^ 2)) = Q ^ 2 * (μ * (#I : ℝ)) * R ^ 2 := by ring
    _ ≤ 9 / 2 * R ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg R)

omit [DecidableEq ι] in
theorem sum_min_sq_split (a : ι → ℝ) (R : ℝ) :
    ∑ i, min |a i| R ^ 2
      = ∑ i ∈ univ.filter (fun i => ¬ R ≤ |a i|), a i ^ 2
        + (#(univ.filter fun i => R ≤ |a i|) : ℝ) * R ^ 2 := by
  refine (Finset.sum_filter_add_sum_filter_not univ (fun i => R ≤ |a i|)
    (fun i => min |a i| R ^ 2)).symm.trans ((add_comm _ _).trans ?_)
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h := (Finset.mem_filter.mp hi).2
    rw [min_eq_left (not_le.mp h).le, sq_abs]
  · have e : ∀ i ∈ univ.filter (fun i => R ≤ |a i|), min |a i| R ^ 2 = R ^ 2 := fun i hi => by
      rw [min_eq_right (Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]

/-- **The Kolmogorov–Rogozin inequality for weighted Bernoulli sums.** For
independent Bernoulli(`p`) variables `b_i`, `0 < p < 1`, arbitrary real `a_i`,
`R > 0` and every real `λ`:
`P(|∑ a_i b_i - λ| ≤ R) · √(min(p, 1-p) · ∑ min(|a_i|, R)²) ≤ 12 R`. -/
theorem bernoulli_kolmogorov_rogozin {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a : ι → ℝ) {R : ℝ}
    (hR : 0 < R) (lam : ℝ) :
    (∑ v, wt p v * (if |bsum a v - lam| ≤ R then 1 else 0))
        * Real.sqrt (min p (1 - p) * ∑ i, min |a i| R ^ 2) ≤ 12 * R := by
  have hS : ∀ i ∈ univ.filter (fun i => ¬ R ≤ |a i|), a i ^ 2 ≤ R ^ 2 := by
    intro i hi
    have h := (not_le.mp (Finset.mem_filter.mp hi).2).le
    have h2 := pow_le_pow_left₀ (abs_nonneg (a i)) h 2
    rwa [sq_abs] at h2
  have hs := bernoulli_small_le hp0 hp1 a hR (univ.filter fun i => ¬ R ≤ |a i|) hS lam
  have hl := bernoulli_large_le hp0 hp1 a hR (univ.filter fun i => R ≤ |a i|)
    (fun i hi => (Finset.mem_filter.mp hi).2) lam
  have hQ0 := sum_wt_ind_nonneg hp0.le hp1.le a R lam
  have hμ0 : 0 ≤ min p (1 - p) := le_min hp0.le (by linarith)
  have hx0 : 0 ≤ min p (1 - p) * ∑ i, min |a i| R ^ 2 :=
    mul_nonneg hμ0 (Finset.sum_nonneg fun i _ => sq_nonneg _)
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = ∑ v, wt p v * (if |bsum a v - lam| ≤ R then 1 else 0) :=
    ⟨_, rfl⟩
  rw [← hQdef] at hs hl hQ0 ⊢
  have hQ2 : Q ^ 2 * (min p (1 - p) * ∑ i, min |a i| R ^ 2) ≤ 144 * R ^ 2 := by
    rw [sum_min_sq_split a R, mul_add, mul_add]
    nlinarith [hs, hl, sq_nonneg R]
  refine (sq_le_sq₀ (mul_nonneg hQ0 (Real.sqrt_nonneg _)) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hx0]
  nlinarith [hQ2]

end Tikhomirov.Rogozin
