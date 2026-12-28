module

public import Review.Tikhomirov.Averaging.Sequential
public import Review.Tikhomirov.Refinement.Count

@[expose] public section

/-!
# Proposition 4.10: the product law of `(X_1, …, X_K)`

Tools for the conditioning steps of the proof of Proposition 4.10
(TeX 1351-1367 and 1430-1454) in the model of `Defs.lean`: the outcome space is
`∀ i : Fin K, ↥(B i)` with the product weight `unifBox B`.

* `seqOf ω : ℕ → ℤ`: the outcome as a sequence of shifts (zero beyond `K`), so
  that events are predicates on sequences; resampling coordinate `i` is
  `Function.update (seqOf ω) i` (`seqOf_update`).
* `cond_unif_le`: the conditional probability of an event given the
  coordinates other than `i` is a proportion in `B i`.
* `prob_cnt_ge_le`: `Averaging.prob_card_ge_le` with the number of bad indices
  written as `cnt`.
* `sum_weight_forall_le_pow`: a weighted form of
  `Averaging.prob_forall_le_pow`: if `W ≥ 0` does not depend on the coordinates
  in `S`, then `E[W 1_{∀ i ∈ S, Bad i}] ≤ q^|S| E[W]`. This is the conditioning
  on `X_1, …, X_m` of TeX 1430-1454.
-/

namespace Tikhomirov.Refinement

open Finset

noncomputable section

section SeqOf

variable {K : ℕ} {B : Fin K → Finset ℤ}

/-- The outcome `ω` as a sequence of integers: `seqOf ω k = ω k` for `k < K`
and `0` otherwise. The paper's `X_{k+1}` is `seqOf ω k`. -/
def seqOf (ω : ∀ i, ↥(B i)) (k : ℕ) : ℤ :=
  if h : k < K then ((ω ⟨k, h⟩ : ↥(B ⟨k, h⟩)) : ℤ) else 0

theorem seqOf_val (ω : ∀ i, ↥(B i)) (i : Fin K) : seqOf ω (i : ℕ) = (ω i : ℤ) := by
  unfold seqOf
  exact dite_eq_left i.2

theorem seqOf_update (ω : ∀ i, ↥(B i)) (i : Fin K) (a : ↥(B i)) :
    seqOf (Function.update ω i a) = Function.update (seqOf ω) (i : ℕ) (a : ℤ) := by
  funext k
  by_cases hk : k = (i : ℕ)
  · subst hk
    rw [Function.update_self, seqOf_val, Function.update_self]
  · rw [Function.update_of_ne hk]
    unfold seqOf
    by_cases h : k < K
    · rw [dite_eq_left h, dite_eq_left h,
        Function.update_of_ne (fun e : (⟨k, h⟩ : Fin K) = i => hk (congrArg Fin.val e))]
    · rw [dite_eq_right h, dite_eq_right h]

/-- Outcomes that agree on the coordinates `≤ i` give sequences that agree on
the indices `≤ i`. -/
theorem seqOf_congr_le {ω ω' : ∀ i, ↥(B i)} {i : Fin K} (h : ∀ j, j ≤ i → ω j = ω' j)
    (l : ℕ) (hl : l ≤ (i : ℕ)) : seqOf ω l = seqOf ω' l := by
  have hlK : l < K := lt_of_le_of_lt hl i.2
  unfold seqOf
  rw [dite_eq_left hlK, dite_eq_left hlK, h ⟨l, hlK⟩ (Fin.le_def.mpr hl)]

/-- The conditional probability of the event `E` (a predicate on sequences)
given the coordinates other than `i` is the proportion of the points `y` of
`B i` for which `E` holds after replacing the `i`-th shift by `y`. -/
theorem cond_unif_le (i : Fin K) (hne : (B i).Nonempty) (E : (ℕ → ℤ) → Prop)
    (ω : ∀ i, ↥(B i)) {q : ℝ}
    (h : cnt (B i) (fun y => E (Function.update (seqOf ω) i y)) ≤ q * (B i).card) :
    ∑ a : ↥(B i), unif ↥(B i) a * ind (E (seqOf (Function.update ω i a))) ≤ q := by
  have e : ∑ a : ↥(B i), unif ↥(B i) a * ind (E (seqOf (Function.update ω i a))) =
      ∑ a : ↥(B i), unif ↥(B i) a * ind (E (Function.update (seqOf ω) i (a : ℤ))) :=
    Finset.sum_congr rfl fun a _ => by rw [seqOf_update]
  have h2 : ∑ a : ↥(B i), unif ↥(B i) a * ind (E (Function.update (seqOf ω) i (a : ℤ))) =
      cnt (B i) (fun y => E (Function.update (seqOf ω) i y)) / (B i).card :=
    sum_unif_ind (B i) fun y => E (Function.update (seqOf ω) i y)
  have hc : (0 : ℝ) < (B i).card := by exact_mod_cast hne.card_pos
  rw [e, h2, div_le_iff₀ hc]
  exact h

theorem isLaw_unif_of_nonempty {S : Finset ℤ} (h : S.Nonempty) : IsLaw (unif ↥S) := by
  have : Nonempty ↥S := h.to_subtype
  exact isLaw_unif _

end SeqOf

section Sequential

variable {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]

/-- `Averaging.prob_card_ge_le` with the number of bad indices written as
`cnt`. -/
theorem prob_cnt_ge_le {μ : ∀ i, α i → ℝ} (hμ : ∀ i, IsLaw (μ i))
    (Bad : Fin n → (∀ i, α i) → Prop) {q : ℝ} (hq : 0 ≤ q) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∀ ω ω' : ∀ i, α i, (∀ j, j ≤ i → ω j = ω' j) → (Bad i ω ↔ Bad i ω'))
    (hcond : ∀ i ∈ T, ∀ ω : ∀ i, α i, ∑ a, μ i a * ind (Bad i (Function.update ω i a)) ≤ q)
    (r : ℕ) :
    prob (piW μ) (fun ω => (r : ℝ) ≤ cnt T (fun i => Bad i ω))
      ≤ (T.card.choose r : ℝ) * q ^ r := by
  classical
  refine le_trans (prob_mono (piW_nonneg fun i => (hμ i).nonneg) fun ω h => ?_)
    (Averaging.prob_card_ge_le hμ Bad hq T hdep hcond r)
  rw [cnt_eq_card] at h
  have h' : r ≤ (T.filter fun i => Bad i ω).card := by exact_mod_cast h
  convert h'

/-- **Weighted sequential conditioning.** If `W ≥ 0` does not depend on the
coordinates in `S`, each `Bad i` (`i ∈ S`) depends only on the coordinates `≤ i`
and has conditional probability at most `q` given the other coordinates, then
`E[W 1_{∀ i ∈ S, Bad i}] ≤ q^|S| E[W]`. -/
theorem sum_weight_forall_le_pow {μ : ∀ i, α i → ℝ} (hμ : ∀ i, IsLaw (μ i))
    (W : (∀ i, α i) → ℝ) (hW : ∀ ω, 0 ≤ W ω)
    (Bad : Fin n → (∀ i, α i) → Prop) {q : ℝ} (hq : 0 ≤ q) (S : Finset (Fin n))
    (hWdep : ∀ i ∈ S, ∀ (ω : ∀ i, α i) (a : α i), W (Function.update ω i a) = W ω)
    (hdep : ∀ i ∈ S, ∀ ω ω' : ∀ i, α i, (∀ j, j ≤ i → ω j = ω' j) → (Bad i ω ↔ Bad i ω'))
    (hcond : ∀ i ∈ S, ∀ ω : ∀ i, α i, ∑ a, μ i a * ind (Bad i (Function.update ω i a)) ≤ q) :
    ∑ ω, piW μ ω * (W ω * ind (∀ i ∈ S, Bad i ω)) ≤ q ^ S.card * ∑ ω, piW μ ω * W ω := by
  induction S using Finset.induction_on_max with
  | empty =>
    rw [card_empty, pow_zero, one_mul]
    refine le_of_eq (sum_congr rfl fun ω _ => ?_)
    have hP : ∀ i ∈ (∅ : Finset (Fin n)), Bad i ω :=
      fun i hi => absurd hi (Finset.notMem_empty i)
    rw [ind_of hP, mul_one]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have ih' := ih (fun i hi => hWdep i (mem_insert_of_mem hi))
      (fun i hi => hdep i (mem_insert_of_mem hi))
      (fun i hi => hcond i (mem_insert_of_mem hi))
    rw [card_insert_of_notMem ha, pow_succ]
    have hF : ∀ ω : ∀ i, α i,
        ind (∀ i ∈ insert a s, Bad i ω) = ind (Bad a ω) * ind (∀ i ∈ s, Bad i ω) := by
      intro ω
      rw [ind_congr (forall_mem_insert a s fun i => Bad i ω)]
      exact Averaging.ind_and _ _
    have hupd : ∀ (ω : ∀ i, α i) (b : α a),
        (∀ i ∈ s, Bad i (Function.update ω a b)) ↔ ∀ i ∈ s, Bad i ω := by
      intro ω b
      refine forall₂_congr fun i hi => ?_
      refine hdep i (mem_insert_of_mem hi) _ _ fun j hj => ?_
      exact Function.update_of_ne (ne_of_lt (lt_of_le_of_lt hj (hlt i hi))) b ω
    calc ∑ ω, piW μ ω * (W ω * ind (∀ i ∈ insert a s, Bad i ω))
        = ∑ ω, piW μ ω * (W ω * (ind (Bad a ω) * ind (∀ i ∈ s, Bad i ω))) :=
          sum_congr rfl fun ω _ => by rw [hF]
      _ = ∑ ω, piW μ ω * ∑ b, μ a b * (W (Function.update ω a b) *
            (ind (Bad a (Function.update ω a b)) *
              ind (∀ i ∈ s, Bad i (Function.update ω a b)))) :=
          sum_piW_update a (hμ a).sum_one
            fun ω => W ω * (ind (Bad a ω) * ind (∀ i ∈ s, Bad i ω))
      _ = ∑ ω, piW μ ω * ((∑ b, μ a b * ind (Bad a (Function.update ω a b))) *
            (W ω * ind (∀ i ∈ s, Bad i ω))) := by
          refine sum_congr rfl fun ω _ => ?_
          congr 1
          rw [sum_mul]
          refine sum_congr rfl fun b _ => ?_
          rw [ind_congr (hupd ω b), hWdep a (mem_insert_self a s) ω b]
          ring
      _ ≤ ∑ ω, piW μ ω * (q * (W ω * ind (∀ i ∈ s, Bad i ω))) := by
          refine sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left ?_ (piW_nonneg (fun i => (hμ i).nonneg) ω)
          exact mul_le_mul_of_nonneg_right (hcond a (mem_insert_self a s) ω)
            (mul_nonneg (hW ω) (ind_nonneg _))
      _ = q * ∑ ω, piW μ ω * (W ω * ind (∀ i ∈ s, Bad i ω)) := by
          rw [mul_sum]
          exact sum_congr rfl fun ω _ => by ring
      _ ≤ q * (q ^ s.card * ∑ ω, piW μ ω * W ω) := mul_le_mul_of_nonneg_left ih' hq
      _ = q ^ s.card * q * ∑ ω, piW μ ω * W ω := by ring

end Sequential

end

end Tikhomirov.Refinement
