module

public import Review.ExpansionExplicitProof.Modular
public import Review.ExpansionProof.Smith

@[expose] public section

/-! # Theorem 3 with the exponent min(κ/4, 2^(-43)) -/

noncomputable section
namespace FiniteMath.Boundary.Explicit

open Finset Filter
open scoped Classical Matrix

namespace Primes

variable {j m l : ℕ} {r p b c d e z t : ℝ}

private lemma step_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (h : r + p + b = 1) (hz : 0 < z)
    (hs : prob r p b (fun x : Sample j j => ¬ full (mat x)) ≤ Real.exp (-(d * j)))
    (hm : prob r p b (fun x : Sample j j => modularBad r p b c x) ≤ Real.exp (-(e * j)))
    (hj : j ≤ m) (hjl : j < l) :
    prob r p b (fun x : Sample m l =>
      Large.missed z (mat (subSample (Fin.castLE hj) (Fin.castLE hjl.le) x))
        (vector (x ⟨j, hjl⟩ ∘ Fin.castLE hj))) ≤ Large.cost z c d e j := by
  have hnew (i : Fin j) : Fin.castLE hjl.le i ≠ ⟨j, hjl⟩ :=
    fun h' => i.isLt.ne (congrArg Fin.val h')
  refine le_trans (prob_subSample_col h (Fin.castLE_injective hj)
    (Fin.castLE_injective hjl.le) ⟨j, hjl⟩ hnew
    (fun x y => Large.missed z (mat x) (vector y))).le ?_
  exact Large.step_sum_le hr hp hb h hz hs hm

private lemma cost_le (hm : 2 ≤ m) (hj : m / 2 ≤ j) (hjm : j ≤ m)
    (ht : 0 < t) (hc : 3 * t ≤ c) (hd : 3 * t ≤ d) (he : 3 * t ≤ e) :
    Large.cost (Real.exp (t * m)) c d e j ≤ 18 * (m : ℝ) ^ 2 * Real.exp (-(t * m)) := by
  have h3 : (m : ℝ) ≤ 3 * j := by exact_mod_cast (show m ≤ 3 * j by omega)
  have hjm' : (j : ℝ) ≤ m := by exact_mod_cast hjm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hsq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm'
  have hu {s : ℝ} (hs : 3 * t ≤ s) : Real.exp (-(s * j)) ≤ Real.exp (-(t * m)) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left h3 ht.le,
      mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) j)]
  have hmax : max (16 / Real.exp (t * m)) (Real.exp (-(c * j))) ≤
      16 * Real.exp (-(t * m)) := by
    refine max_le ?_ ((hu hc).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)))
    rw [div_eq_mul_inv, ← Real.exp_neg]
  unfold Large.cost
  calc
    _ ≤ Real.exp (-(t * m)) + Real.exp (-(t * m)) +
        (m : ℝ) ^ 2 * (16 * Real.exp (-(t * m))) :=
      add_le_add (add_le_add (hu hd) (hu he))
        (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hjm' _)
          hmax (le_max_of_le_right (Real.exp_pos _).le) (by positivity))
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-(t * m))).le]

private lemma sum_eventually {a : ℝ} (ha : a < t) :
    ∀ᶠ m : ℕ in atTop, ((m : ℝ) + 1) *
      (18 * (m : ℝ) ^ 2 * Real.exp (-(t * m)) + 18 * (m : ℝ) ^ 2 * Real.exp (-(t * m))) ≤
      Real.exp (-(a * m)) := by
  have h := ((isLittleO_pow_exp_pos_mul_atTop 3 (sub_pos.mpr ha)).const_mul_left 72).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.bound (by norm_num : (0 : ℝ) < 1), eventually_ge_atTop 1] with m hm h1
  change ‖72 * (m : ℝ) ^ 3‖ ≤ 1 * ‖Real.exp ((t - a) * m)‖ at hm
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast h1
  calc
    _ ≤ (2 * (m : ℝ)) *
        (18 * (m : ℝ) ^ 2 * Real.exp (-(t * m)) + 18 * (m : ℝ) ^ 2 * Real.exp (-(t * m))) :=
      mul_le_mul_of_nonneg_right (by linarith only [hm']) (by positivity)
    _ = 72 * (m : ℝ) ^ 3 * Real.exp (-(t * m)) := by ring
    _ ≤ Real.exp ((t - a) * m) * Real.exp (-(t * m)) :=
      mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Primes above exp(t m) divide the exponent with probability at most exp(-am),
for any a below t. -/
theorem bound {t c d e a : ℝ} (ht : 0 < t) (ha : a < t)
    (hc : 3 * t ≤ c) (hd : 3 * t ≤ d) (he : 3 * t ≤ e) :
    ∀ᶠ m : ℕ in atTop, ∀ r p b : ℝ,
      0 ≤ r → 0 ≤ p → 0 ≤ b → r + p + b = 1 →
      (∀ j : ℕ, m / 2 ≤ j → j ≤ m →
        prob r p b (fun x : Sample j j => ¬ full (mat x)) ≤ Real.exp (-(d * j))) →
      (∀ j : ℕ, m / 2 ≤ j → j ≤ m →
        prob r p b (fun x : Sample j j => modularBad r p b c x) ≤ Real.exp (-(e * j))) →
      prob r p b (fun x : Sample m (m+1) =>
        ∃ q : ℕ, q.Prime ∧ Real.exp (t * m) < (q : ℝ) ∧ deficient q (mat x)) ≤
        Real.exp (-(a * m)) := by
  filter_upwards [sum_eventually ha, eventually_ge_atTop 2] with m hsum hm
  intro r p b hr hp hb h hs hmod
  refine le_trans (Large.union_le hr hp hb (by positivity) ?_ ?_) hsum
  · intro j hj hjm
    exact (step_le hr hp hb h (Real.exp_pos (t * m))
      (hs j hj hjm) (hmod j hj hjm) hjm (Nat.lt_succ_of_le hjm)).trans
        (cost_le hm hj hjm ht hc hd he)
  · intro j hj hjm
    let P := fun x : Sample (m+1) m =>
      Large.missed (Real.exp (t * m))
        (mat (subSample (Fin.castLE (Nat.le_succ_of_le hjm.le)) (Fin.castLE hjm.le) x))
        (vector (x ⟨j, hjm⟩ ∘ Fin.castLE (Nat.le_succ_of_le hjm.le)))
    refine le_trans (prob_transpose (r := r) (p := p) (b := b) P).le ?_
    exact (step_le hr hp hb h (Real.exp_pos (t * m))
      (hs j hj hjm.le) (hmod j hj hjm.le) (Nat.le_succ_of_le hjm.le) hjm).trans
        (cost_le hm hj hjm.le ht hc hd he)

end Primes

/-- The threshold t₀ of the manuscript. -/
def t₀ (κ : ℝ) : ℝ := min (κ / 2) (1 / 2 ^ 42)

theorem exponent_eq (κ : ℝ) : min (κ / 4) (1 / 2 ^ 43) = t₀ κ / 2 := by
  unfold t₀
  rw [← min_div_div_right (by norm_num : (0:ℝ) ≤ 2)]
  congr 1 <;> ring

/-- Coarse rank failure at the exponent 1/4. -/
private theorem coarse (T : ℝ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → j * δ ^ 2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample j j => ¬ full (mat x)) ≤
        Real.exp (-(1/4 * j)) := by
  obtain ⟨w, hw, h⟩ := rank_failure_base T (3/4) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨w, hw, N, ?_⟩
  intro j hj ρ δ hρ hρ' hd
  refine (hN j hj ρ δ hρ hρ' hd).trans ?_
  rw [mul_comm, ← mul_neg, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num)
    (by linarith only [Real.add_one_le_exp (-(1/4 : ℝ))]) _

/-- The largest invariant factor exceeds exp(κm) at full rank with probability at most
exp(-min(κ/4, 2^(-43)) m). -/
theorem smith_tail (T κ : ℝ) (hκ : 0 < κ) : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ᶠ m : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (m : ℝ) * δ^2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m (m+1) => largeExponent κ (mat x)) ≤
        Real.exp (-(min (κ / 4) (1 / 2 ^ 43) * m)) := by
  rw [exponent_eq]
  let t := t₀ κ
  have ht : 0 < t := lt_min (half_pos hκ) (by positivity)
  have ht₁ : t ≤ κ := (min_le_left _ _).trans (half_le_self hκ.le)
  have ht₂ : t ≤ 1 / 2 ^ 42 := min_le_right _ _
  have h₂ : 0 < c₂ := by unfold c₂; positivity
  have hmean := mean_bound c₂ c₃ (t/8) (t/8) h₂ (by unfold c₂ c₃; norm_num) (by positivity)
    (by unfold c₃; linarith only [ht₂]) (by positivity)
  obtain ⟨r₁, hr₁, hmask⟩ := eventually_prob_bad_mask_le (t/8) (by positivity)
  obtain ⟨r₂, hr₂, N, hcoarse⟩ := coarse T
  have hlarge := Primes.bound (c := c₀) (d := 1/4) (e := 1/16) (a := 3/4*t) ht (by linarith)
    (by unfold c₀; linarith only [ht₂]) (by linarith only [ht₂]) (by linarith only [ht₂])
  obtain ⟨M, hM⟩ := eventually_atTop.mp modular_bound
  refine ⟨min (1/4 : ℝ) (min r₁ r₂), lt_min (by norm_num) (lt_min hr₁ hr₂), ?_⟩
  filter_upwards [hmean, hmask, metric_bound, hlarge,
    eventually_ge_atTop (2 * (M + N)), Smith.eventually_five (by positivity : 0 < t / 4),
    Smith.eventually_five ht,
    Smith.eventually_small T (by norm_num : (0 : ℝ) < 1 / 10),
    Smith.eventually_small T (by positivity : 0 < (t / 8) / 16)] with
      m hm hma hme hla hmN hc5 ht5 hbias hdsmall
  intro ρ δ hρ hρr hδ
  obtain ⟨hρ₄, hρmin⟩ := le_min_iff.mp hρr
  obtain ⟨hρ₁, hρ₂⟩ := le_min_iff.mp hρmin
  have hρ' : ρ ≤ 1 := hρ₄.trans (by norm_num)
  have hδ₁ := hbias δ hδ
  have hδ₄ : |δ| ≤ 1/4 := hδ₁.trans (by norm_num)
  obtain ⟨hp,hb,hp',hb'⟩ := Smith.entry_bounds hρ hρ₄ hδ₁
  have hgood := mean_markov hρ hρ' hδ₄ (hm ρ δ hρ hρ' hδ₄ (hdsmall δ hδ))
    (by linarith only [ht5] : 1 ≤ Real.exp (t*m))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht₁ (Nat.cast_nonneg m)))
    (Smith.cutoff (by unfold c₂; linarith only [ht₂]) ht ht5)
  have hm₀ : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hprob : prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m (m + 1) =>
      (full (mat x) ∧ metricGood c₂ c₃ (mat x) ∧ MaskGood (t/8) (mask x)) ∧
        largeExponent κ (mat x) ∧
        ¬ ∃ p : ℕ, p.Prime ∧ Real.exp (t*m) < (p : ℝ) ∧ deficient p (mat x)) ≤
      2 * Real.exp (-(3/4*t*m)) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.exp (t*m) / 2)
    refine hgood.trans ?_
    have hlog : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ Real.exp ((t/4)*m) := Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ t/8)]) hm₀
      _ = Real.exp (-(3/4*t*m)) * Real.exp (t*m) := by rw [← Real.exp_add]; congr 1; ring
      _ = _ := by ring
  have hme' := hme ρ (pos ρ δ) (neg ρ δ) hρ hp hb (hρ₄.trans (by norm_num))
    hp' hb' (pos_neg_sum _ _)
  have hlarge' := hla ρ (pos ρ δ) (neg ρ δ) hρ ((by norm_num : (0:ℝ) ≤ 1/4).trans hp)
    ((by norm_num : (0:ℝ) ≤ 1/4).trans hb) (pos_neg_sum _ _)
    (fun j hj hj' => hcoarse j (by omega) ρ δ hρ hρ₂
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj' : (j:ℝ) ≤ m) (sq_nonneg δ)).trans hδ))
    (fun j hj _ => hM j (by omega) j le_rfl (by omega) ρ (pos ρ δ) (neg ρ δ) hρ hp hb
      (hρ₄.trans (by norm_num)) hp' hb' (pos_neg_sum _ _))
  refine (Smith.collect (c₂ := c₂) (c₃ := c₃) (lam := t/8) (z := Real.exp (t*m))
    hρ hρ' hδ₄).trans ?_
  refine (add_le_add (add_le_add (add_le_add hprob hme') (hma ρ δ hρ hρ₁)) hlarge').trans ?_
  have h (b : ℝ) (hb : 3/4*t ≤ b) : Real.exp (-(b*m)) ≤ Real.exp (-(3/4*t*m)) :=
    Real.exp_le_exp.mpr <| neg_le_neg <| mul_le_mul_of_nonneg_right hb hm₀
  have ho := h 1 (by linarith only [ht₂])
  rw [one_mul] at ho
  calc
    _ ≤ 5 * Real.exp (-(3/4*t*m)) := by linarith only [h (1/32) (by linarith only [ht₂]), ho]
    _ ≤ Real.exp (t/4*m) * Real.exp (-(3/4*t*m)) :=
      mul_le_mul_of_nonneg_right hc5 (Real.exp_pos _).le
    _ = Real.exp (-(t/2*m)) := by rw [← Real.exp_add]; congr 1; ring

end FiniteMath.Boundary.Explicit
end
