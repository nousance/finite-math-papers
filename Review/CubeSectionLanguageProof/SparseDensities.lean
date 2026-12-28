module

public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-! # A set without increasing sequences contains few dyadic numbers

Let `S ⊆ [0,1]` contain no infinite strictly increasing sequence. Then `o(2^k)` of the numbers `a/2^k`
lie in `S` (the proof of Theorem 1.4, first item). Say that `S` is thin from `x` on if, for every
`δ > 0`, at most `δ 2^k + m` of the numbers `a/2^k` lie in `S ∩ [x,∞)`, with `m` independent of `k`. `S`
is thin from `2` on. Let `x₀ ≥ 0` be the infimum of the `x ≥ 0` from which on `S` is thin. Then `S` is
thin from `x₀` on, since a short interval has few dyadic numbers. If `x₀ > 0`, then `S` has no element
in some interval `(x₀ - η, x₀)`, as otherwise it would contain an increasing sequence, so `S` is thin
from a smaller number on. Hence `x₀ = 0`. The paper covers the closure of `S`, which is countable and
compact, by finitely many short intervals. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLanguages.Lang

open Finset Filter
open scoped Classical Topology

/-- The numerators `a` of the numbers `a/2^k` in `S` that are at least `x`. -/
def nums (S : Set ℝ) (x : ℝ) (k : ℕ) : Set ℕ := {a | (a:ℝ) / 2^k ∈ S ∧ x ≤ (a:ℝ) / 2^k}

/-- `S` is thin from `x` on. -/
def Thin (S : Set ℝ) (x : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∀ k : ℕ, ((nums S x k).ncard : ℝ) ≤ δ * 2^k + m

theorem nums_finite {S : Set ℝ} (h1 : ∀ y ∈ S, y ≤ 1) (x : ℝ) (k : ℕ) : (nums S x k).Finite := by
  refine (Set.finite_Iic (2^k)).subset fun a ha => ?_
  have h := h1 _ ha.1
  rw [div_le_one (by positivity)] at h
  exact_mod_cast h

/-- At most `(v - u) 2^k + 1` of the numbers `a/2^k` lie in `[u,v]`. -/
theorem interval_count {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (k : ℕ) :
    ({a : ℕ | u ≤ (a:ℝ) / 2^k ∧ (a:ℝ) / 2^k ≤ v}.ncard : ℝ) ≤ (v - u) * 2^k + 1 := by
  have hp : (0:ℝ) < 2^k := by positivity
  have hsub : {a : ℕ | u ≤ (a:ℝ) / 2^k ∧ (a:ℝ) / 2^k ≤ v} ⊆
      (Finset.Icc ⌈u * 2^k⌉₊ ⌊v * 2^k⌋₊ : Finset ℕ) := by
    intro a ⟨h1, h2⟩
    rw [le_div_iff₀ hp] at h1
    rw [div_le_iff₀ hp] at h2
    exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨Nat.ceil_le.2 h1, Nat.le_floor h2⟩)
  have h := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Nat.card_Icc] at h
  have h3 : (⌊v * 2^k⌋₊ : ℝ) ≤ v * 2^k := Nat.floor_le (by nlinarith)
  have h4 : u * 2^k ≤ ⌈u * 2^k⌉₊ := Nat.le_ceil _
  have h5 : u * 2^k ≤ v * 2^k := by gcongr
  have h6 : ((⌊v * 2^k⌋₊ + 1 - ⌈u * 2^k⌉₊ : ℕ) : ℝ) ≤ v * 2^k - u * 2^k + 1 := by
    rcases le_total ⌈u * 2^k⌉₊ (⌊v * 2^k⌋₊ + 1) with hc | hc
    · rw [Nat.cast_sub hc]
      push_cast
      linarith
    · rw [Nat.sub_eq_zero_of_le hc]
      push_cast
      linarith
  calc _ ≤ ((⌊v * 2^k⌋₊ + 1 - ⌈u * 2^k⌉₊ : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ _ := by linarith

/-- If `S` has no strictly increasing sequence, no part of `S` below `x` increases to `x`. -/
theorem gap_below {S : Set ℝ} (hS : ¬ ∃ f : ℕ → ℝ, StrictMono f ∧ ∀ n, f n ∈ S) (x : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ y ∈ S, x - η < y → x ≤ y := by
  by_contra hc
  push Not at hc
  apply hS
  let T : Set ℝ := S ∩ Set.Iio x
  have : Nonempty T := by
    obtain ⟨y, hy, -, hyx⟩ := hc 1 one_pos
    exact ⟨⟨y, hy, hyx⟩⟩
  have : NoMaxOrder T := ⟨fun a => by
    obtain ⟨y, hy, h1, hyx⟩ := hc (x - a) (sub_pos.2 a.2.2)
    exact ⟨⟨y, hy, hyx⟩, show (a:ℝ) < y by linarith⟩⟩
  obtain ⟨f, hf⟩ := Nat.exists_strictMono T
  exact ⟨fun n => f n, fun m n h => hf h, fun n => (f n).2.1⟩

/-- `S` is thin from zero on. -/
theorem thin_zero {S : Set ℝ} (hS : ¬ ∃ f : ℕ → ℝ, StrictMono f ∧ ∀ n, f n ∈ S)
    (h1 : ∀ y ∈ S, y ≤ 1) : Thin S 0 := by
  let X : Set ℝ := {x | 0 ≤ x ∧ Thin S x}
  have hX2 : (2:ℝ) ∈ X := by
    refine ⟨by norm_num, fun δ hδ => ⟨0, fun k => ?_⟩⟩
    have : nums S 2 k = ∅ := by
      ext a
      simp only [nums, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro h
      linarith [h1 _ h]
    rw [this, Set.ncard_empty]
    push_cast
    positivity
  have hbdd : BddBelow X := ⟨0, fun x hx => hx.1⟩
  have hx0 : 0 ≤ sInf X := le_csInf ⟨2, hX2⟩ fun x hx => hx.1
  have hthin : Thin S (sInf X) := by
    intro δ hδ
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt ⟨2, hX2⟩
      (show sInf X < sInf X + δ/2 by linarith)
    have hxy : sInf X ≤ y := csInf_le hbdd hy
    obtain ⟨m, hm⟩ := hy.2 (δ/2) (by linarith)
    refine ⟨m + 1, fun k => ?_⟩
    have hsub : nums S (sInf X) k ⊆
        {a : ℕ | sInf X ≤ (a:ℝ) / 2^k ∧ (a:ℝ) / 2^k ≤ y} ∪ nums S y k := by
      intro a ha
      rcases le_total ((a:ℝ) / 2^k) y with h | h
      · exact Or.inl ⟨ha.2, h⟩
      · exact Or.inr ⟨ha.1, h⟩
    have hfin : ({a : ℕ | sInf X ≤ (a:ℝ) / 2^k ∧ (a:ℝ) / 2^k ≤ y} ∪ nums S y k).Finite := by
      refine Set.Finite.union ?_ (nums_finite h1 y k)
      refine (Set.finite_Iic ⌊y * 2^k⌋₊).subset fun a ha => Nat.le_floor ?_
      exact (div_le_iff₀ (by positivity)).1 ha.2
    have h2 := (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)
    have h2' : ((nums S (sInf X) k).ncard : ℝ) ≤
        ({a : ℕ | sInf X ≤ (a:ℝ) / 2^k ∧ (a:ℝ) / 2^k ≤ y}.ncard : ℝ) + (nums S y k).ncard := by
      exact_mod_cast h2
    have h3 := interval_count hx0 hxy k
    have h4 := hm k
    have h5 : (y - sInf X) * 2^k ≤ δ/2 * 2^k := by
      gcongr
      linarith
    push_cast
    linarith
  rcases hx0.eq_or_lt with h0 | h0
  · rw [← h0] at hthin
    exact hthin
  exfalso
  obtain ⟨η, hη, hgap⟩ := gap_below hS (sInf X)
  have hlt : max (sInf X - η/2) 0 < sInf X := max_lt (by linarith) h0
  refine absurd (csInf_le hbdd (show max (sInf X - η/2) 0 ∈ X from ⟨le_max_right _ _, ?_⟩))
    (not_le.2 hlt)
  intro δ hδ
  obtain ⟨m, hm⟩ := hthin δ hδ
  refine ⟨m, fun k => le_trans ?_ (hm k)⟩
  have hsub : nums S (max (sInf X - η/2) 0) k ⊆ nums S (sInf X) k := fun a ha =>
    ⟨ha.1, hgap _ ha.1 (by have := (le_max_left _ _).trans ha.2; linarith)⟩
  exact_mod_cast Set.ncard_le_ncard hsub (nums_finite h1 _ k)

/-- Sets `N k` of natural numbers whose densities `a/2^k` lie in a set without increasing sequences,
bounded by one, have `o(2^k)` elements. -/
theorem sparse {S : Set ℝ} (hS : ¬ ∃ f : ℕ → ℝ, StrictMono f ∧ ∀ n, f n ∈ S)
    (h1 : ∀ y ∈ S, y ≤ 1) (N : ℕ → Set ℕ) (hN : ∀ k, ∀ a ∈ N k, (a:ℝ) / 2^k ∈ S) :
    Tendsto (fun k : ℕ => ((N k).ncard : ℝ) / 2^k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := thin_zero hS h1 (ε/2) (by linarith)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (m / (ε/2)) (one_lt_two : (1:ℝ) < 2)
  refine ⟨K, fun k hk => ?_⟩
  have hp : (0:ℝ) < 2^k := by positivity
  have h2 : (m:ℝ) < ε/2 * 2^k := by
    rw [div_lt_iff₀ (by linarith)] at hK
    have : (2:ℝ)^K ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
    nlinarith
  have h3 : ((N k).ncard : ℝ) ≤ (nums S 0 k).ncard := by
    have hsub : N k ⊆ nums S 0 k := fun a ha => ⟨hN k a ha, by positivity⟩
    exact_mod_cast Set.ncard_le_ncard hsub (nums_finite h1 0 k)
  have h4 := hm k
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hp]
  linarith

end FiniteMath.Verification.CubeSectionLanguages.Lang
