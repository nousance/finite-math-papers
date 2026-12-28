module

public import Review.CliqueTopologyProof.SearchStep
public import Review.CliqueTopologyProof.Outside

@[expose] public section

/-! # From an order to a system

An order with `2^i·k₀` antichains on at most `n₀+i` points gives, with a largest antichain as core, a
system with few points outside the core. Its sum depends only on `k₀`, on the number `w` of these points
and on the number `δ` of points that are not used. So a finite list of searches decides that `2^i·k₀` is
not the number of open sets of a topology on `n₀+i` points, for all `i` at once. -/

noncomputable section
namespace CliqueTopology.Search

open Finset CliqueCounts
open scoped Classical

section Order
variable {α : Type*} [PartialOrder α] [Fintype α] {C S : Finset α}

omit [Fintype α] in
lemma antichain_iff : IsAntichain (· ≤ ·) (S : Set α) ↔ ∀ p ∈ S, ∀ q ∈ S, ¬p < q := by
  constructor
  · intro h p hp q hq hl
    exact h hp hq hl.ne hl.le
  · intro h p hp q hq hne hle
    exact h p hp q hq (lt_of_le_of_ne hle hne)

lemma outside_iff : S ∈ outside (inc α) C ↔ S ⊆ Cᶜ ∧ ∀ p ∈ S, ∀ q ∈ S, ¬p < q := by
  rw [mem_outside, inc_clique, antichain_iff, subset_compl_iff_disjoint_right, and_comm]

/-- The points outside a largest antichain. -/
def system (hC : IsAntichain (· ≤ ·) (C : Set α)) (mx : ∀ T ∈ cliques (inc α), #T ≤ #C) : Sys α α where
  lt p q := p < q
  irrefl := lt_irrefl
  trans _ _ _ := lt_trans
  W := Cᶜ
  near := near C
  up := up C
  above _ _ _ _ h hp := rule_above hC h hp
  below _ _ _ _ h hq := rule_below h hq
  across _ _ _ _ hp hq h := rule_across hC hp hq h
  size S hS h := by
    have h1 := common_max (inc_clique.mpr hC) mx (outside_iff.mpr ⟨hS, h⟩)
    have h2 := common_near (subset_compl_iff_disjoint_right.mp hS)
    omega

variable (hC : IsAntichain (· ≤ ·) (C : Set α)) (mx : ∀ T ∈ cliques (inc α), #T ≤ #C)

lemma system_d : (system hC mx).d (system hC mx).W ≤ #C :=
  card_le_card (biUnion_subset.mpr fun _ _ => near_sub)

lemma system_sum : #(cliques (inc α)) = ∑ S ∈ (system hC mx).W.powerset, (system hC mx).term #C S := by
  have e : outside (inc α) C = (Cᶜ : Finset α).powerset.filter (system hC mx).AC := by
    ext S
    rw [outside_iff, mem_filter, mem_powerset]
    rfl
  rw [core_sum (inc_clique.mpr hC), e, sum_filter]
  refine sum_congr rfl fun S hS => ?_
  rw [Sys.term]
  split_ifs
  · have h2 := common_near (subset_compl_iff_disjoint_right.mp (mem_powerset.mp hS))
    congr 1
    exact Nat.eq_sub_of_add_eq h2
  · rfl

end Order

/-- The searches for all numbers `w` of points outside and `δ` of unused points exclude all orders. -/
theorem scaled_type {α : Type*} [PartialOrder α] [Fintype α] {n₀ k₀ i : ℕ} (hp : Fintype.card α ≤ n₀+i)
    (hk : #(cliques (inc α)) = k₀*2^i) (h40 : n₀ ≤ 40) (runs : ∀ w δ, 2^n₀ ≤ k₀*2^(w+δ) → k₀*4^w*2^δ ≤ 2^n₀*3^w →
      0 < w ∧ w ≤ 7 ∧ search 40 48 w (k₀*2^(w+δ+40-n₀)) = true) : False := by
  obtain ⟨C, hc, mx⟩ := largest (inc α)
  have hC := inc_clique.mp hc
  obtain ⟨w, hw⟩ : ∃ w, w = #(Cᶜ) := ⟨_, rfl⟩
  have card : #C + w = Fintype.card α := by rw [hw, card_add_card_compl]
  obtain ⟨δ, hδ⟩ : ∃ δ, Fintype.card α + δ = n₀ + i := ⟨n₀+i-Fintype.card α, by omega⟩
  have low := pow_core hc
  have upp := largest_clique_bound hc mx
  rw [hk] at low upp
  rw [← hw] at upp
  have e : 2^n₀ * 2^i = 2^#C * 2^(w+δ) := by rw [← pow_add, ← pow_add]; congr 1; omega
  obtain ⟨h1, h2, h3⟩ := runs w δ
    (by
      refine Nat.le_of_mul_le_mul_right (?_ : _ * 2^i ≤ _ * 2^i) (Nat.two_pow_pos i)
      rw [e, mul_right_comm]
      exact Nat.mul_le_mul_right _ low)
    (by
      refine Nat.le_of_mul_le_mul_right (?_ : _ * 2^i ≤ _ * 2^i) (Nat.two_pow_pos i)
      calc k₀*4^w*2^δ*2^i = k₀*2^i*2^w*2^(w+δ) := by
            rw [show (4:ℕ) = 2*2 by rfl, mul_pow, pow_add]; ring
        _ ≤ 2^#C*3^w*2^(w+δ) := Nat.mul_le_mul_right _ upp
        _ = 2^n₀*3^w*2^i := by rw [mul_right_comm, ← e]; ring)
  refine search_sound (σ := system hC mx) (K := #C) (by decide) (by decide) (system_d hC mx) hw.symm h1 h2 ?_ h3
  rw [← system_sum hC mx, hk]
  have h4 : n₀ ≤ w + δ + 40 := by omega
  have e5 : w + δ + 40 - n₀ + #C = 40 + i := by omega
  rw [mul_assoc, ← pow_add, mul_left_comm, ← pow_add, e5]

theorem scaled {n₀ k₀ i p : ℕ} (P : PartialOrder (Fin p)) (hp : p ≤ n₀+i) (hk : antichainCount P = k₀*2^i)
    (h40 : n₀ ≤ 40) (runs : ∀ w δ, 2^n₀ ≤ k₀*2^(w+δ) → k₀*4^w*2^δ ≤ 2^n₀*3^w →
      0 < w ∧ w ≤ 7 ∧ search 40 48 w (k₀*2^(w+δ+40-n₀)) = true) : False :=
  scaled_type (α := Fin p) (by rwa [Fintype.card_fin]) (by rw [← inc_count P, hk]) h40 runs

/-- The same for topologies, `T₀` or not. -/
theorem not_topology {n₀ k₀ n : ℕ} (h1 : 1 ≤ n₀) (hn : n₀ ≤ n) (h40 : n₀ ≤ 40)
    (runs : ∀ w δ, 2^n₀ ≤ k₀*2^(w+δ) → k₀*4^w*2^δ ≤ 2^n₀*3^w →
      0 < w ∧ w ≤ 7 ∧ search 40 48 w (k₀*2^(w+δ+40-n₀)) = true) : k₀*2^(n-n₀) ∉ T n := by
  intro h
  rw [T_eq (by omega)] at h
  obtain ⟨p, hp, h⟩ := Set.mem_iUnion₂.mp h
  rw [T₀_eq] at h
  obtain ⟨P, hP⟩ := h
  exact scaled P (i := n-n₀) (by have := hp.2; omega) hP h40 runs

/-- The two bounds on `w` and `δ`. -/
lemma few {n₀ k₀ w δ w₁ δ₁ : ℕ} (h : k₀*4^w*2^δ ≤ 2^n₀*3^w) (hw : 2^n₀*3^(w₁+1) < k₀*4^(w₁+1))
    (hδ : 2^n₀ < k₀*2^(δ₁+1)) : w ≤ w₁ ∧ δ ≤ δ₁ := by
  constructor
  · by_contra! hlt
    obtain ⟨j, rfl⟩ : ∃ j, w = w₁+1+j := Nat.exists_eq_add_of_le hlt
    have h1 : (3:ℕ)^j ≤ 4^j := Nat.pow_le_pow_left (by decide) j
    have h2 : 0 < (3:ℕ)^j := Nat.pow_pos (by decide)
    refine absurd h (not_le.mpr ?_)
    calc 2^n₀*3^(w₁+1+j) = 2^n₀*3^(w₁+1)*3^j := by rw [pow_add 3]; ring
      _ < k₀*4^(w₁+1)*3^j := Nat.mul_lt_mul_of_pos_right hw h2
      _ ≤ k₀*4^(w₁+1)*4^j := Nat.mul_le_mul_left _ h1
      _ = k₀*4^(w₁+1+j) := by rw [pow_add 4]; ring
      _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos δ)
  · by_contra! hlt
    obtain ⟨j, rfl⟩ : ∃ j, δ = δ₁+1+j := Nat.exists_eq_add_of_le hlt
    have h1 : (3:ℕ)^w ≤ 4^w := Nat.pow_le_pow_left (by decide) w
    have h2 : 0 < (3:ℕ)^w := Nat.pow_pos (by decide)
    refine absurd h (not_le.mpr ?_)
    calc 2^n₀*3^w < k₀*2^(δ₁+1)*3^w := Nat.mul_lt_mul_of_pos_right hδ h2
      _ ≤ k₀*2^(δ₁+1)*4^w := Nat.mul_le_mul_left _ h1
      _ ≤ k₀*2^(δ₁+1)*4^w*2^j := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
      _ = _ := by rw [pow_add 2]; ring

end CliqueTopology.Search
