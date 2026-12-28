module

public import Review.Tikhomirov.Prob
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-!
# Sequential conditioning for product laws

A tool used twice in Section 4 of the paper (proof of Proposition 4.5,
TeX 899-934, and proof of Proposition 4.10, TeX 1351-1367). On a product
`∀ i : Fin n, α i` with the product weight `piW μ` of laws `μ i`, let `Bad i`
be an event that depends only on the coordinates `≤ i`, and suppose that for
every fixed outcome of the other coordinates the `μ i`-weight of the values of
the `i`-th coordinate for which `Bad i` holds is at most `q`. Then

* `prob_forall_le_pow`: `P{Bad i for all i ∈ S} ≤ q ^ |S|`;
* `prob_card_ge_le`: `P{Bad i for at least r indices i ∈ T} ≤ (|T| choose r) q^r`.

The conditional bound is stated as
`∑ a, μ i a * ind (Bad i (Function.update ω i a)) ≤ q` for all `ω`: the sum is
the conditional probability of `Bad i` given the coordinates other than `i`,
and by the dependence hypothesis it is a function of the coordinates `< i`.
-/

namespace Tikhomirov.Averaging

open Finset

noncomputable section

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases hP : P
  · by_cases hQ : Q
    · rw [ind_of hP, ind_of hQ, ind_of ⟨hP, hQ⟩, mul_one]
    · rw [ind_of_not hQ, ind_of_not fun h => hQ h.2, mul_zero]
  · rw [ind_of_not hP, ind_of_not fun h => hP h.1, zero_mul]

section Sequential

variable {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]

/-- **Sequential conditioning.** If each `Bad i` (`i ∈ S`) depends only on the
coordinates `≤ i` and has conditional probability at most `q` given the other
coordinates, then all of them hold with probability at most `q ^ |S|`. -/
theorem prob_forall_le_pow {μ : ∀ i, α i → ℝ} (hμ : ∀ i, IsLaw (μ i))
    (Bad : Fin n → (∀ i, α i) → Prop) {q : ℝ} (hq : 0 ≤ q) (S : Finset (Fin n))
    (hdep : ∀ i ∈ S, ∀ ω ω' : ∀ i, α i, (∀ j, j ≤ i → ω j = ω' j) → (Bad i ω ↔ Bad i ω'))
    (hcond : ∀ i ∈ S, ∀ ω : ∀ i, α i, ∑ a, μ i a * ind (Bad i (Function.update ω i a)) ≤ q) :
    prob (piW μ) (fun ω => ∀ i ∈ S, Bad i ω) ≤ q ^ S.card := by
  induction S using Finset.induction_on_max with
  | empty =>
    rw [card_empty, pow_zero]
    exact (IsLaw.pi hμ).prob_le_one _
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have ih' := ih (fun i hi => hdep i (mem_insert_of_mem hi))
      (fun i hi => hcond i (mem_insert_of_mem hi))
    rw [card_insert_of_notMem ha, pow_succ]
    have hF : ∀ ω : ∀ i, α i,
        ind (∀ i ∈ insert a s, Bad i ω) = ind (Bad a ω) * ind (∀ i ∈ s, Bad i ω) := by
      intro ω
      rw [ind_congr (forall_mem_insert a s fun i => Bad i ω)]
      exact ind_and _ _
    have hupd : ∀ (ω : ∀ i, α i) (b : α a),
        (∀ i ∈ s, Bad i (Function.update ω a b)) ↔ ∀ i ∈ s, Bad i ω := by
      intro ω b
      refine forall₂_congr fun i hi => ?_
      refine hdep i (mem_insert_of_mem hi) _ _ fun j hj => ?_
      exact Function.update_of_ne (ne_of_lt (lt_of_le_of_lt hj (hlt i hi))) b ω
    calc prob (piW μ) (fun ω => ∀ i ∈ insert a s, Bad i ω)
        = ∑ ω, piW μ ω * (ind (Bad a ω) * ind (∀ i ∈ s, Bad i ω)) :=
          sum_congr rfl fun ω _ => by rw [hF]
      _ = ∑ ω, piW μ ω * ∑ b, μ a b * (ind (Bad a (Function.update ω a b)) *
            ind (∀ i ∈ s, Bad i (Function.update ω a b))) :=
          sum_piW_update a (hμ a).sum_one fun ω => ind (Bad a ω) * ind (∀ i ∈ s, Bad i ω)
      _ = ∑ ω, piW μ ω * ((∑ b, μ a b * ind (Bad a (Function.update ω a b))) *
            ind (∀ i ∈ s, Bad i ω)) := by
          refine sum_congr rfl fun ω _ => ?_
          congr 1
          rw [sum_mul]
          refine sum_congr rfl fun b _ => ?_
          rw [ind_congr (hupd ω b)]
          ring
      _ ≤ ∑ ω, piW μ ω * (q * ind (∀ i ∈ s, Bad i ω)) := by
          refine sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left ?_ (piW_nonneg (fun i => (hμ i).nonneg) ω)
          exact mul_le_mul_of_nonneg_right (hcond a (mem_insert_self a s) ω) (ind_nonneg _)
      _ = q * prob (piW μ) (fun ω => ∀ i ∈ s, Bad i ω) := by
          unfold prob
          rw [mul_sum]
          exact sum_congr rfl fun ω _ => by ring
      _ ≤ q ^ s.card * q := by
          rw [mul_comm q]
          exact mul_le_mul_of_nonneg_right ih' hq

open Classical in
/-- **At least `r` bad indices** (TeX 1362-1367). Under the hypotheses of
`prob_forall_le_pow` for the indices of `T`, the probability that `Bad i` holds
for at least `r` indices `i ∈ T` is at most `(|T| choose r) q^r`. -/
theorem prob_card_ge_le {μ : ∀ i, α i → ℝ} (hμ : ∀ i, IsLaw (μ i))
    (Bad : Fin n → (∀ i, α i) → Prop) {q : ℝ} (hq : 0 ≤ q) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∀ ω ω' : ∀ i, α i, (∀ j, j ≤ i → ω j = ω' j) → (Bad i ω ↔ Bad i ω'))
    (hcond : ∀ i ∈ T, ∀ ω : ∀ i, α i, ∑ a, μ i a * ind (Bad i (Function.update ω i a)) ≤ q)
    (r : ℕ) :
    prob (piW μ) (fun ω => r ≤ (T.filter fun i => Bad i ω).card)
      ≤ (T.card.choose r : ℝ) * q ^ r := by
  have hnn : ∀ ω : ∀ i, α i, 0 ≤ piW μ ω := piW_nonneg fun i => (hμ i).nonneg
  have hsub : ∀ ω : ∀ i, α i, r ≤ (T.filter fun i => Bad i ω).card →
      ∃ S ∈ T.powersetCard r, ∀ i ∈ S, Bad i ω := by
    intro ω h
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq h
    exact ⟨S, mem_powersetCard.mpr ⟨hS.trans (filter_subset _ _), hcard⟩,
      fun i hi => (mem_filter.mp (hS hi)).2⟩
  calc prob (piW μ) (fun ω => r ≤ (T.filter fun i => Bad i ω).card)
      ≤ prob (piW μ) (fun ω => ∃ S ∈ T.powersetCard r, ∀ i ∈ S, Bad i ω) :=
        prob_mono hnn hsub
    _ ≤ ∑ S ∈ T.powersetCard r, prob (piW μ) (fun ω => ∀ i ∈ S, Bad i ω) :=
        prob_exists_le hnn (T.powersetCard r) fun S ω => ∀ i ∈ S, Bad i ω
    _ ≤ ∑ _S ∈ T.powersetCard r, q ^ r := sum_le_sum fun S hS => by
        obtain ⟨hST, hc⟩ := mem_powersetCard.mp hS
        have h := prob_forall_le_pow hμ Bad hq S (fun i hi => hdep i (hST hi))
          (fun i hi => hcond i (hST hi))
        rwa [hc] at h
    _ = (T.card.choose r : ℝ) * q ^ r := by
        rw [sum_const, card_powersetCard, nsmul_eq_mul]

open Classical in
/-- The same with the binomial coefficient bounded by `2 ^ n`. -/
theorem prob_card_ge_le_two_pow {μ : ∀ i, α i → ℝ} (hμ : ∀ i, IsLaw (μ i))
    (Bad : Fin n → (∀ i, α i) → Prop) {q : ℝ} (hq : 0 ≤ q) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∀ ω ω' : ∀ i, α i, (∀ j, j ≤ i → ω j = ω' j) → (Bad i ω ↔ Bad i ω'))
    (hcond : ∀ i ∈ T, ∀ ω : ∀ i, α i, ∑ a, μ i a * ind (Bad i (Function.update ω i a)) ≤ q)
    (r : ℕ) :
    prob (piW μ) (fun ω => r ≤ (T.filter fun i => Bad i ω).card) ≤ (2 : ℝ) ^ n * q ^ r := by
  refine (prob_card_ge_le hμ Bad hq T hdep hcond r).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq r)
  have h1 : T.card.choose r ≤ 2 ^ T.card := Nat.choose_le_two_pow _ _
  have h2 : T.card ≤ n := by
    have := card_le_univ T
    rwa [Fintype.card_fin] at this
  have h3 : (2 : ℕ) ^ T.card ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h2
  exact_mod_cast h1.trans h3

end Sequential

end

end Tikhomirov.Averaging
