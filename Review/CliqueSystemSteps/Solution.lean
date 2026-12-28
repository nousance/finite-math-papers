module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Antichain
public import Mathlib.Topology.Defs.Basic
public import Review.CliqueTopologyProof.SystemBounds

@[expose] public section

/-! # Orders and their largest antichains, step by step

The lemmas behind the clique counts that no finite topology has. An order is described by a largest
antichain, called the core, and by the points outside it. Every other point lies above or below some
points of the core. -/

noncomputable section
namespace FiniteMath.Verification.CliqueSystemSteps

open Finset
open scoped Classical Topology

/-! ## Systems -/

/-- A system on the points `W` with core points in `K`: an order on `W`, a mark "upper" or "lower" for
each point (`upper p` or not), and a nonempty finite set `N p` of core points for each point `p`. The
last three conditions are the rules for two points of `W`. -/
structure System (W K : Type) where
  order : PartialOrder W
  upper : W → Prop
  N : W → Finset K
  nonempty : ∀ p, (N p).Nonempty
  above : ∀ p q, order.lt p q → upper p → upper q ∧ N p ⊆ N q
  below : ∀ p q, order.lt p q → ¬upper q → ¬upper p ∧ N q ⊆ N p
  across : ∀ p q, ¬upper p → upper q → (N p ∩ N q).Nonempty → order.lt p q

variable {W K : Type}

/-! The proof modules repeat the definitions of this file word for word, in the namespace
`CliqueTopology.Steps`. Systems are a type of their own there. The maps `up` and `down` carry them from one
copy to the other. -/

/-- The same system in the proof modules. -/
def System.up (σ : System W K) : CliqueTopology.Steps.System W K :=
  ⟨σ.order, σ.upper, σ.N, σ.nonempty, σ.above, σ.below, σ.across⟩

/-- The way back. -/
def System.down (σ : CliqueTopology.Steps.System W K) : System W K :=
  ⟨σ.order, σ.upper, σ.N, σ.nonempty, σ.above, σ.below, σ.across⟩

/-- The antichains of an order on a finite set, with the empty one. -/
def antichains {α : Type} [Fintype α] (P : PartialOrder α) : Finset (Finset α) :=
  univ.filter fun S => IsAntichain P.le (S : Set α)

/-- The number `d(S)` of core points in the union of the sets `N p` with `p` in `S`. -/
def System.d (σ : System W K) (S : Finset W) : ℕ := #(S.biUnion σ.N)

/-- A largest antichain `C` of an order gives a system on the other points. Here `N p` is the set of the
points of `C` that are comparable to `p`. They are all below `p` if `p` is upper, and all above `p`
otherwise. The antichains of the order are counted by those of the system. -/
theorem largest_antichain {α : Type} [Fintype α] [P : PartialOrder α] {C : Finset α}
    (hC : C ∈ antichains P) (most : ∀ S ∈ antichains P, #S ≤ #C) :
    ∃ σ : System {x // x ∉ C} {x // x ∈ C},
      (∀ p q, σ.order.lt p q ↔ p.val < q.val) ∧
      (∀ p c, c ∈ σ.N p ↔ c.val < p.val ∨ p.val < c.val) ∧
      (∀ p, (σ.upper p → ∀ c ∈ σ.N p, c.val < p.val) ∧ (¬σ.upper p → ∀ c ∈ σ.N p, p.val < c.val)) ∧
      (∀ S ∈ antichains σ.order, #S ≤ σ.d S ∧ σ.d S ≤ #C) ∧
      #(antichains P) = ∑ S ∈ antichains σ.order, 2^(#C - σ.d S) ∧
      (#(antichains P) : ℚ) ≤ 2^Fintype.card α * (3/4)^(Fintype.card α - #C) := by
  obtain ⟨σ, h⟩ := CliqueTopology.Steps.largest_antichain hC most
  exact ⟨System.down σ, h⟩

#print axioms largest_antichain

/-- Every system comes from an order on the core points and the points of `W` together. Each upper point
`p` is above the points of `N p`, each lower point is below them, and the core is an antichain. The
core need not be a largest antichain. -/
theorem system_order [Fintype W] [Fintype K] (σ : System W K) :
    ∃ P : PartialOrder (K ⊕ W),
      (∀ c c', ¬P.lt (.inl c) (.inl c')) ∧
      (∀ c p, P.lt (.inl c) (.inr p) ↔ σ.upper p ∧ c ∈ σ.N p) ∧
      (∀ c p, P.lt (.inr p) (.inl c) ↔ ¬σ.upper p ∧ c ∈ σ.N p) ∧
      (∀ p q, P.lt (.inr p) (.inr q) ↔ σ.order.lt p q) ∧
      #(antichains P) = ∑ S ∈ antichains σ.order, 2^(Fintype.card K - σ.d S) := by
  exact CliqueTopology.Steps.system_order σ.up

#print axioms system_order

/-! ## Sums of powers of two -/

/-- If `r` powers of two add up to `2^e`, then their exponents lie between `e - r + 1` and `e`. -/
theorem powers {r e : ℕ} (a : Fin r → ℕ) (sum : ∑ i, 2^a i = 2^e) (i : Fin r) :
    e + 1 ≤ a i + r ∧ a i ≤ e := by
  exact CliqueTopology.Steps.powers a sum i

#print axioms powers

/-- Let `r ≥ 1` powers of two add up to `k`, and let `k` have at least `r - 1` binary digits zero from
the place `a` on. Then one can cut the powers at a place `p` among them, such that the smaller
powers add up to the remainder of `k` modulo `2^a`. -/
theorem cut {r k a ℓ : ℕ} (hr : 1 ≤ r) (x : Fin r → ℕ) (sum : ∑ i, 2^x i = k) (long : r - 1 ≤ ℓ)
    (zero : ∀ j, a ≤ j → j < a + ℓ → k.testBit j = false) :
    ∃ p, a ≤ p ∧ p ≤ a + ℓ ∧ ∑ i with x i < p, 2^x i = k % 2^a := by
  exact CliqueTopology.Steps.cut hr x sum long zero

#print axioms cut

/-! ## All numbers of points together -/

/-- The number of open sets of a topology on `n` points. -/
def openCount {n : ℕ} (t : TopologicalSpace (Fin n)) : ℕ := {U : Set (Fin n) | IsOpen[t] U}.ncard

/-- The numbers of open sets of all topologies on `n` points. -/
def T (n : ℕ) : Set ℕ := {k | ∃ t : TopologicalSpace (Fin n), openCount t = k}

/-- The right side of the equation for a system, `2^(w+δ-n₀)·k₀`. -/
def share (k₀ n₀ δ w : ℕ) : ℚ := 2^((w + δ - n₀ : ℤ)) * k₀

/-- The equation: the sum of `2^(-d(S))` over all antichains `S` of the system. -/
def Scaled (k₀ n₀ δ : ℕ) {w : ℕ} (σ : System (Fin w) ℕ) : Prop :=
  ∑ S ∈ antichains σ.order, (2:ℚ)^(-(σ.d S : ℤ)) = share k₀ n₀ δ w

/-- The two conditions that leave only few points outside the core. -/
def FewOutside (k₀ n₀ δ : ℕ) {w : ℕ} (σ : System (Fin w) ℕ) : Prop :=
  (4/3:ℚ)^w * 2^δ ≤ 2^n₀/k₀ ∧ ∀ S ∈ antichains σ.order, #S ≤ σ.d S

/-- The number `2^i·k₀` is the number of open sets of a topology on `n₀ + i` points if and only if
there are a number `δ` and a system on `w` points that solves the equation and has at most
`n₀ + i - δ - w` core points in all sets `N p` together. Then they can be chosen with the two further
conditions as well. In the equation and in these conditions `i` does not occur. -/
theorem scales {k₀ n₀ : ℕ} (hk : 2 ≤ k₀) (hn : 1 ≤ n₀) (i : ℕ) :
    (2^i*k₀ ∈ T (n₀+i) ↔ ∃ (δ w : ℕ) (σ : System (Fin w) ℕ),
      σ.d univ + δ + w ≤ n₀ + i ∧ Scaled k₀ n₀ δ σ) ∧
    (2^i*k₀ ∈ T (n₀+i) → ∃ (δ w : ℕ) (σ : System (Fin w) ℕ),
      σ.d univ + δ + w ≤ n₀ + i ∧ Scaled k₀ n₀ δ σ ∧ FewOutside k₀ n₀ δ σ) := by
  obtain ⟨h1, h2⟩ := CliqueTopology.Steps.scales hk hn i
  refine ⟨h1.trans ⟨?_, ?_⟩, fun h => ?_⟩
  · rintro ⟨δ, w, σ, h⟩
    exact ⟨δ, w, System.down σ, h⟩
  · rintro ⟨δ, w, σ, h⟩
    exact ⟨δ, w, σ.up, h⟩
  · obtain ⟨δ, w, σ, h⟩ := h2 h
    exact ⟨δ, w, System.down σ, h⟩

#print axioms scales

/-- Two systems are the same up to renaming of the points outside the core and of the core points. -/
def Same (σ τ : Σ w : ℕ, System (Fin w) ℕ) : Prop :=
  ∃ (e : Fin σ.1 ≃ Fin τ.1) (f : ℕ ≃ ℕ),
    (∀ p q, σ.2.order.lt p q ↔ τ.2.order.lt (e p) (e q)) ∧ (∀ p, σ.2.upper p ↔ τ.2.upper (e p)) ∧
    ∀ p, τ.2.N (e p) = (σ.2.N p).map f.toEmbedding

/-- Up to renaming only finitely many systems satisfy the equation and the two conditions. -/
theorem finite_search (k₀ n₀ : ℕ) (hk : 2 ≤ k₀) (hn : 1 ≤ n₀) :
    ∃ F : Set (Σ w : ℕ, System (Fin w) ℕ), F.Finite ∧
      ∀ (δ w : ℕ) (σ : System (Fin w) ℕ), Scaled k₀ n₀ δ σ → FewOutside k₀ n₀ δ σ →
        ∃ τ ∈ F, Same ⟨w, σ⟩ τ := by
  have _ := hn
  obtain ⟨F, h1, h2⟩ := CliqueTopology.Steps.finite_search k₀ n₀ hk
  refine ⟨(fun σ => ⟨σ.1, System.down σ.2⟩) '' F, h1.image _, fun δ w σ scaled few => ?_⟩
  obtain ⟨τ, hτ, h⟩ := h2 δ w σ.up scaled few
  exact ⟨_, ⟨τ, hτ, rfl⟩, h⟩

#print axioms finite_search

/-- What is missing in the sum when only the points before `s` are given. -/
def missing (k₀ n₀ δ : ℕ) {w : ℕ} (σ : System (Fin w) ℕ) (s : Fin w) : ℚ :=
  share k₀ n₀ δ w - ∑ S ∈ antichains σ.order with ∀ p ∈ S, p < s, (2:ℚ)^(-(σ.d S : ℤ))

/-- The two bounds of the search. The points are numbered from 0 such that `d({p})` does not decrease.
If the points before `s` are given, then `s` cannot have a large `d({s})`, because the right sides
tend to zero as it grows. -/
theorem rest_bounds {k₀ n₀ δ w : ℕ} (hk : 2 ≤ k₀) (hn : 1 ≤ n₀) (σ : System (Fin w) ℕ)
    (scaled : Scaled k₀ n₀ δ σ) (few : FewOutside k₀ n₀ δ σ)
    (sorted : ∀ p q : Fin w, p ≤ q → σ.d {p} ≤ σ.d {q}) (s : Fin w) :
    0 < missing k₀ n₀ δ σ s ∧
    missing k₀ n₀ δ σ s ≤ (2^(w-s.val) - 1) *
      ∑ S ∈ antichains σ.order with ∀ p ∈ S, p < s, (2:ℚ)^(-(max (σ.d S) (σ.d {s}) : ℤ)) ∧
    missing k₀ n₀ δ σ s ≤ ∑ j ∈ Icc 1 (w-s.val), (w-s.val).choose j *
      ∑ S ∈ antichains σ.order with ∀ p ∈ S, p < s,
        (2:ℚ)^(-(max (#S + j) (max (σ.d S) (σ.d {s})) : ℤ)) := by
  have _ := hk
  have _ := hn
  exact CliqueTopology.Steps.rest_bounds σ.up scaled few sorted s

#print axioms rest_bounds

end FiniteMath.Verification.CliqueSystemSteps
