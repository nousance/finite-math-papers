module

public import Review.Tikhomirov.Averaging.Descendant
public import Review.Tikhomirov.Averaging.SimpleAC
public import Review.Tikhomirov.Averaging.Sequential
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Mathlib.Topology.Order.Basic
public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Events in the proof of Proposition 4.5 (TeX 843-934)

Deterministic ingredients of the union bound:

* `exists_finset_large`, `exists_large_near`: a point `t` whose descendant
  sequence ends at a point where `f_{𝒜,p,ℓ}` exceeds `θ` lies within `2 n B` of
  the finite set `{f > θ}`, which has at most `1/θ` elements (TeX 853-883; `B`
  bounds the coordinates). The paper's set `D` is a sumset; the set used here
  is a union of intervals around `{f > θ}`.
* `card_tail_ge`: discarding the times `i ≤ c` from a set of at least `H` times
  leaves at least `H - c - 1` of them (TeX 927-934).
* `NoDecay`: the event "`t_i` does not decay at time `i + 1`" as an event of
  the box; it depends on the coordinates `≤ i` only (`noDecay_congr`).
* `cond_not_decay_le`, `cond_noDecay_le`: conditional Markov inequality
  (TeX 903-926) for a symmetric set.
* `sum_shift_two_intervals_le`: the bound of TeX 907-913 for a union of two
  integer intervals, from the two assertions of Lemma 4.4.
-/

namespace Tikhomirov.Averaging

open Finset

noncomputable section

/-! ## The finite set of candidates for `t` -/

/-- For a density `f` and `θ > 0`, the set `{f > θ}` is finite with at most
`1/θ` elements. -/
theorem exists_finset_large {f : ℤ → ℝ} (hf : IsL1Density f) {θ : ℝ} (hθ : 0 < θ) :
    ∃ F : Finset ℤ, (∀ s, θ < f s → s ∈ F) ∧ (F.card : ℝ) * θ ≤ 1 := by
  have hev : ∀ᶠ s in Filter.cofinite, f s < θ :=
    hf.2.1.tendsto_cofinite_zero.eventually (gt_mem_nhds hθ)
  have hfin : {s : ℤ | θ < f s}.Finite :=
    (Filter.eventually_cofinite.mp hev).subset fun s hs => not_lt.mpr (le_of_lt hs)
  refine ⟨hfin.toFinset, fun s hs => hfin.mem_toFinset.mpr hs, ?_⟩
  calc (hfin.toFinset.card : ℝ) * θ = ∑ _s ∈ hfin.toFinset, θ := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ hfin.toFinset, f s :=
        sum_le_sum fun s hs => le_of_lt (hfin.mem_toFinset.mp hs)
    _ ≤ ∑' s, f s := hf.2.1.sum_le_tsum _ fun i _ => hf.1 i
    _ = 1 := hf.2.2

/-- If `f_{𝒜,p,ℓ}(t_ℓ) > θ` for the descendant sequence of `t`, then `t` is
within `2 n B` of a point where `f > θ` (`B` bounds the coordinates of `x`). -/
theorem exists_large_near {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : ℤ → ℝ} {n ℓ : ℕ}
    (hℓ : ℓ ≤ n) {x : Fin n → ℤ} {B : ℤ} (hB : 0 ≤ B) (hx : ∀ j, |x j| ≤ B)
    (v : Fin n → Bool) (t : ℤ) {θ : ℝ} (h : θ < fAvg p f x ℓ hℓ (descendant x v t ℓ)) :
    ∃ s : ℤ, θ < f s ∧ |t - s| ≤ 2 * (n : ℤ) * B := by
  rw [fAvg_eq_mix] at h
  obtain ⟨w, hw⟩ := exists_lt_of_lt_mix (isLaw_bernVec hp0 hp1 (Fin ℓ)) h
  refine ⟨_, hw, ?_⟩
  have h1 := abs_descendant_sub_le v t hB hx ℓ
  have h2 : |isum (fun j : Fin ℓ => x (Fin.castLE hℓ j)) w| ≤ (ℓ : ℤ) * B := by
    unfold isum
    calc |∑ j : Fin ℓ, if w j then x (Fin.castLE hℓ j) else 0|
        ≤ ∑ j : Fin ℓ, |(if w j then x (Fin.castLE hℓ j) else 0 : ℤ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin ℓ, B := sum_le_sum fun j _ => by
          cases w j
          · simpa using hB
          · simpa using hx _
      _ = (ℓ : ℤ) * B := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : (ℓ : ℤ) ≤ n := by exact_mod_cast hℓ
  have h4 : (ℓ : ℤ) * B ≤ n * B := mul_le_mul_of_nonneg_right h3 hB
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Discarding the indices `i ≤ c` (TeX 927-934): if at least `H` indices
`i < ℓ` satisfy `P`, then at least `⌈H - c - 1⌉` indices `c < i < ℓ` do
(`Q` is `P` read on `Fin n`). -/
theorem card_tail_ge {n ℓ : ℕ} (hℓ : ℓ ≤ n) (P : ℕ → Prop) [DecidablePred P]
    (Q : Fin n → Prop) [DecidablePred Q] (hPQ : ∀ i : Fin n, P i → Q i) {H c : ℝ} (hc : 0 ≤ c)
    (h : H ≤ (((range ℓ).filter P).card : ℝ)) :
    ⌈H - c - 1⌉₊ ≤
      ((univ.filter fun i : Fin n => (i : ℕ) < ℓ ∧ c < ((i : ℕ) : ℝ)).filter Q).card := by
  have hsub : (range ℓ).filter P ⊆
      (((univ.filter fun i : Fin n => (i : ℕ) < ℓ ∧ c < ((i : ℕ) : ℝ)).filter Q).map
        Fin.valEmbedding) ∪ range (⌊c⌋₊ + 1) := by
    intro a ha
    obtain ⟨h1, h2⟩ := mem_filter.mp ha
    have h1' := mem_range.mp h1
    by_cases hca : c < (a : ℝ)
    · refine mem_union_left _ (mem_map.mpr ⟨⟨a, lt_of_lt_of_le h1' hℓ⟩, ?_, rfl⟩)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1', hca⟩,
        hPQ ⟨a, lt_of_lt_of_le h1' hℓ⟩ h2⟩
    · refine mem_union_right _ (mem_range.mpr ?_)
      have h3 : a ≤ ⌊c⌋₊ := Nat.le_floor (not_lt.mp hca)
      omega
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range, card_map] at hcard
  have hfl : ((⌊c⌋₊ : ℕ) : ℝ) ≤ c := Nat.floor_le hc
  have hcard' : (((range ℓ).filter P).card : ℝ) ≤
      (((univ.filter fun i : Fin n => (i : ℕ) < ℓ ∧ c < ((i : ℕ) : ℝ)).filter Q).card : ℝ)
        + ((⌊c⌋₊ : ℕ) + 1) := by
    exact_mod_cast hcard
  rw [Nat.ceil_le]
  linarith

/-! ## Sums over shifted intervals -/

theorem sum_union_le_of_nonneg {g : ℤ → ℝ} (hg : ∀ t, 0 ≤ g t) (S T : Finset ℤ) :
    ∑ t ∈ S ∪ T, g t ≤ ∑ t ∈ S, g t + ∑ t ∈ T, g t := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun t _ => hg t)

theorem sum_Icc_shift (g : ℤ → ℝ) (u a b : ℤ) :
    ∑ s ∈ Icc a b, g (u + s) = ∑ t ∈ Icc (u + a) (u + b), g t := by
  rw [← image_add_left_Icc, sum_image fun x _ y _ h => add_left_cancel h]

/-- TeX 907-913: if `g ≥ 0` satisfies the two bounds of Lemma 4.4 (constant
`B`), then its sum over a translate of a union `S` of two integer intervals with
`|S| ≥ N` is at most `(4 |S| / N) B`. -/
theorem sum_shift_two_intervals_le {g : ℤ → ℝ} (hg : ∀ t, 0 ≤ g t) {N : ℕ} (hN : 1 ≤ N)
    {B : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ a b : ℤ, (Icc a b).card ≤ N → ∑ t ∈ Icc a b, g t ≤ B)
    (h2 : ∀ a b : ℤ, N ≤ (Icc a b).card →
      ∑ t ∈ Icc a b, g t ≤ 2 * ((Icc a b).card : ℝ) / N * B)
    {S : Finset ℤ} (hS : IsTwoIntervals S) (hcard : N ≤ S.card) (u : ℤ) :
    ∑ s ∈ S, g (u + s) ≤ 4 * (S.card : ℝ) / N * B := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hWN : (N : ℝ) ≤ S.card := by exact_mod_cast hcard
  have hone : ∀ a b : ℤ, Icc a b ⊆ S →
      ∑ s ∈ Icc a b, g (u + s) ≤ 2 * (S.card : ℝ) / N * B := by
    intro a b hsub
    rw [sum_Icc_shift]
    have hc : (Icc (u + a) (u + b)).card = (Icc a b).card := by
      rw [Int.card_Icc, Int.card_Icc]
      congr 1
      ring
    have hle : ((Icc (u + a) (u + b)).card : ℝ) ≤ S.card := by
      rw [hc]
      exact_mod_cast card_le_card hsub
    by_cases hsmall : (Icc (u + a) (u + b)).card ≤ N
    · refine (h1 _ _ hsmall).trans ?_
      have h3 : (1 : ℝ) ≤ 2 * (S.card : ℝ) / N := by
        rw [le_div_iff₀ hNr]
        linarith
      calc B = 1 * B := (one_mul B).symm
        _ ≤ 2 * (S.card : ℝ) / N * B := mul_le_mul_of_nonneg_right h3 hB
    · refine (h2 _ _ (not_le.mp hsmall).le).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hB
      exact div_le_div_of_nonneg_right (by linarith) hNr.le
  obtain ⟨a, b, c, d, rfl⟩ := hS
  calc ∑ s ∈ Icc a b ∪ Icc c d, g (u + s)
      ≤ ∑ s ∈ Icc a b, g (u + s) + ∑ s ∈ Icc c d, g (u + s) :=
        sum_union_le_of_nonneg (g := fun s => g (u + s)) (fun s => hg _) _ _
    _ ≤ 2 * ((Icc a b ∪ Icc c d).card : ℝ) / N * B
          + 2 * ((Icc a b ∪ Icc c d).card : ℝ) / N * B :=
        add_le_add (hone a b subset_union_left) (hone c d subset_union_right)
    _ = 4 * ((Icc a b ∪ Icc c d).card : ℝ) / N * B := by ring

/-! ## Conditional Markov inequality -/

/-- TeX 903-926: for `g ≥ 0`, a symmetric finite set `S` and `Y` uniform on `S`,
`P{g(u + Y) > τ or g(u - Y) > τ} ≤ 2 β / (|S| τ)` when `∑_{a ∈ S} g(u + a) ≤ β`. -/
theorem cond_not_decay_le {g : ℤ → ℝ} (hg : ∀ t, 0 ≤ g t) {τ : ℝ} (hτ : 0 < τ) (S : Finset ℤ)
    (hsymm : ∀ a ∈ S, -a ∈ S) (u : ℤ) {β : ℝ} (hβ : ∑ a ∈ S, g (u + a) ≤ β) :
    ∑ a : ↥S, unif ↥S a * ind (¬(g (u + a) ≤ τ ∧ g (u - a) ≤ τ))
      ≤ 2 * β / (S.card * τ) := by
  have hneg : ∑ a ∈ S, g (u - a) = ∑ a ∈ S, g (u + a) := by
    refine sum_equiv (Equiv.neg ℤ)
      (fun i => ⟨fun h => hsymm i h, fun h => by simpa using hsymm _ h⟩) fun i _ => ?_
    simp [sub_eq_add_neg]
  have hpt : ∀ a : ↥S, ind (¬(g (u + a) ≤ τ ∧ g (u - a) ≤ τ))
      ≤ (g (u + a) + g (u - a)) / τ := by
    intro a
    refine ind_le_of_imp (div_nonneg (add_nonneg (hg _) (hg _)) hτ.le) fun hnot => ?_
    rw [le_div_iff₀ hτ, one_mul]
    by_contra hcon
    have hlt := not_le.mp hcon
    exact hnot ⟨by linarith [hg (u - a)], by linarith [hg (u + a)]⟩
  have hW : (0 : ℝ) ≤ 1 / (S.card : ℝ) := by positivity
  have e1 : ∑ a : ↥S, (g (u + a) + g (u - a)) = ∑ a ∈ S, g (u + a) + ∑ a ∈ S, g (u - a) := by
    rw [← sum_add_distrib]
    exact sum_coe_sort S fun a => g (u + a) + g (u - a)
  calc ∑ a : ↥S, unif ↥S a * ind (¬(g (u + a) ≤ τ ∧ g (u - a) ≤ τ))
      ≤ ∑ a : ↥S, 1 / (S.card : ℝ) * ((g (u + a) + g (u - a)) / τ) :=
        sum_le_sum fun a _ => by
          have hu : unif ↥S a = 1 / (S.card : ℝ) := by
            unfold unif
            rw [Fintype.card_coe]
          rw [hu]
          exact mul_le_mul_of_nonneg_left (hpt a) hW
    _ = 1 / (S.card : ℝ) * ((∑ a ∈ S, g (u + a) + ∑ a ∈ S, g (u - a)) / τ) := by
        rw [← e1, sum_div, mul_sum]
    _ ≤ 1 / (S.card : ℝ) * ((β + β) / τ) := by
        rw [hneg]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (add_le_add hβ hβ) hτ.le) hW
    _ = 2 * β / (S.card * τ) := by ring

/-! ## The event "no decay at time `i + 1`" on the box -/

/-- For a point `X` of the box `∏ A_i`: the element `t_i` of the descendant
sequence of `t` with respect to `v` does not decay at time `i + 1`
(threshold `τ`). -/
def NoDecay (p : ℝ) (f : ℤ → ℝ) {n : ℕ} (A : Fin n → Finset ℤ) (τ : ℝ) (v : Fin n → Bool)
    (t : ℤ) (i : Fin n) (X : ∀ i, ↥(A i)) : Prop :=
  ¬Decays p f (fun j => (X j : ℤ)) τ i (descendant (fun j => (X j : ℤ)) v t i)

/-- `NoDecay … i` depends only on the coordinates `≤ i`. -/
theorem noDecay_congr (p : ℝ) (f : ℤ → ℝ) {n : ℕ} (A : Fin n → Finset ℤ) (τ : ℝ)
    (v : Fin n → Bool) (t : ℤ) (i : Fin n) {X X' : ∀ i, ↥(A i)}
    (h : ∀ j, j ≤ i → X j = X' j) :
    NoDecay p f A τ v t i X ↔ NoDecay p f A τ v t i X' := by
  have hx : ∀ j : Fin n, (j : ℕ) ≤ i → (X j : ℤ) = X' j := fun j hj => by rw [h j hj]
  have hd : descendant (fun j => (X j : ℤ)) v t i = descendant (fun j => (X' j : ℤ)) v t i :=
    descendant_congr (x := fun j => (X j : ℤ)) (x' := fun j => (X' j : ℤ)) v t i
      fun j hj => hx j hj.le
  unfold NoDecay
  rw [hd, decays_congr p f (x := fun j => (X j : ℤ)) (x' := fun j => (X' j : ℤ)) τ i _ hx]

/-- Resampling the coordinate `i`: the event becomes a statement about
`f_{𝒜,p,i}` and `t_i` computed from the other coordinates. -/
theorem noDecay_update (p : ℝ) (f : ℤ → ℝ) {n : ℕ} (A : Fin n → Finset ℤ) (τ : ℝ)
    (v : Fin n → Bool) (t : ℤ) (i : Fin n) (X : ∀ i, ↥(A i)) (a : ↥(A i)) :
    NoDecay p f A τ v t i (Function.update X i a) ↔
      ¬(fAvg p f (fun j => (X j : ℤ)) i i.2.le
            (descendant (fun j => (X j : ℤ)) v t i + a) ≤ τ ∧
        fAvg p f (fun j => (X j : ℤ)) i i.2.le
            (descendant (fun j => (X j : ℤ)) v t i - a) ≤ τ) := by
  have hne : ∀ j : Fin n, (j : ℕ) < i →
      ((Function.update X i a j : ↥(A j)) : ℤ) = X j := by
    intro j hj
    have hji : j ≠ i := fun h => by rw [h] at hj; exact lt_irrefl _ hj
    rw [Function.update_of_ne hji]
  have hself : ((Function.update X i a i : ↥(A i)) : ℤ) = a := by rw [Function.update_self]
  have hd : descendant (fun j => ((Function.update X i a j : ↥(A j)) : ℤ)) v t i
      = descendant (fun j => (X j : ℤ)) v t i :=
    descendant_congr (x := fun j => ((Function.update X i a j : ↥(A j)) : ℤ))
      (x' := fun j => (X j : ℤ)) v t i hne
  have hfa : fAvg p f (fun j => ((Function.update X i a j : ↥(A j)) : ℤ)) i i.2.le
      = fAvg p f (fun j => (X j : ℤ)) i i.2.le :=
    fAvg_congr p f i.2.le hne
  have h1 := decays_iff p f (fun j => ((Function.update X i a j : ↥(A j)) : ℤ)) τ i
    (descendant (fun j => (X j : ℤ)) v t i)
  rw [hfa, hself] at h1
  unfold NoDecay
  rw [hd]
  exact not_congr h1

/-- Conditional probability of "no decay at time `i + 1`" given the other
coordinates, for `X_i` uniform on a symmetric set `A_i` (TeX 903-926). -/
theorem cond_noDecay_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : ℤ → ℝ} (hf0 : ∀ t, 0 ≤ f t)
    {n : ℕ} (A : Fin n → Finset ℤ) {τ : ℝ} (hτ : 0 < τ) (v : Fin n → Bool) (t : ℤ) (i : Fin n)
    (hsymm : ∀ a ∈ A i, -a ∈ A i) (X : ∀ i, ↥(A i)) {β : ℝ}
    (hβ : ∑ a ∈ A i, fAvg p f (fun j => (X j : ℤ)) i i.2.le
      (descendant (fun j => (X j : ℤ)) v t i + a) ≤ β) :
    ∑ a : ↥(A i), unif ↥(A i) a * ind (NoDecay p f A τ v t i (Function.update X i a))
      ≤ 2 * β / ((A i).card * τ) := by
  have h := cond_not_decay_le (g := fAvg p f (fun j => (X j : ℤ)) i i.2.le)
    (fun s => fAvg_nonneg hp0 hp1 hf0 _ _ _ s) hτ (A i) hsymm
    (descendant (fun j => (X j : ℤ)) v t i) hβ
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun a _ => by rw [ind_congr (noDecay_update p f A τ v t i X a)]

/-! ## Consequences of admissibility -/

theorem _root_.Tikhomirov.Admissible.abs_mem_le {N n : ℕ} {K δ : ℝ} {A : Fin n → Finset ℤ}
    (hA : Admissible N n K δ A)
    (i : Fin n) {a : ℤ} (ha : a ∈ A i) : |a| ≤ (n : ℤ) * N := by
  have h1 := hA.max_lt i a ha
  have h2 := hA.max_lt i (-a) (hA.symm i a ha)
  rw [abs_le]
  constructor <;> linarith

/-- Every factor of an admissible set is a union of two integer intervals with
at least `2N` elements. -/
theorem _root_.Tikhomirov.Admissible.isTwoIntervals_all {N n : ℕ} {K δ : ℝ} {A : Fin n → Finset ℤ}
    (hA : Admissible N n K δ A) (i : Fin n) : IsTwoIntervals (A i) ∧ 2 * N ≤ (A i).card := by
  by_cases h : ((i : ℕ) : ℝ) + 1 ≤ δ * n
  · exact ⟨(hA.twoIntervals i h).1, (hA.twoIntervals i h).2.1⟩
  · obtain ⟨⟨a, b, hab⟩, hc⟩ := hA.interval i (not_le.mp h)
    exact ⟨⟨a, b, a, b, by rw [hab, union_self]⟩, by omega⟩

/-- `|x_i| > N` for the (1-based) indices `i ≤ δ n` of a point of an admissible
set. -/
theorem _root_.Tikhomirov.Admissible.lt_abs_mem {N n : ℕ} {K δ : ℝ} {A : Fin n → Finset ℤ}
    (hA : Admissible N n K δ A)
    (i : Fin n) (hi : ((i : ℕ) : ℝ) + 1 ≤ δ * n) {a : ℤ} (ha : a ∈ A i) : (N : ℤ) < |a| := by
  have hnot := (hA.twoIntervals i hi).2.2 a ha
  rw [mem_Icc] at hnot
  by_contra hcon
  exact hnot (abs_le.mp (not_lt.mp hcon))

end

end Tikhomirov.Averaging
