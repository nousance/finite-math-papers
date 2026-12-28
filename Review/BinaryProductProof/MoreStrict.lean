module

public import Review.BinaryProductProof.OriginCount
public import Review.BinaryProductProof.DirectionList

@[expose] public section

/-! # The preceding level, with the exact excess -/

noncomputable section
namespace SignProjection.Origin

open Set Polytope

theorem excess (m j : ℕ) (e : (m+2)*2^(j+1) ≤ 2^(m+1)) :
    (2^(m+1)+j)*((m+2)*2^j) + 2^j*(m*(j+1)+(m+2)) =
      (2^m+(j+1))*2^(j+1)*(m+1) + 2^j*2^(m+1) ∧ m*(j+1)+(m+2) < 2^(m+1) := by
  constructor
  · rw [pow_succ 2 m, pow_succ 2 j]; ring
  · have grow : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    rw [pow_succ 2 j] at e
    nlinarith

theorem excess_lt {x y c p q : ℕ} (e : x + c*p = y + c*q) (lt : p < q) (hc : 0 < c) : y < x := by
  have := Nat.mul_lt_mul_of_pos_left lt hc
  omega

theorem strict_sets {d k : ℕ} (pos : 1 ≤ k) (le : k ≤ d) (e : (d-k+2)*2^k ≤ 2^(d-k+1)) :
    ∃ A B : Set (Space d), Pair A B ∧ Pair B A ∧
      A.ncard = 2^(d-k+1)+(k-1) ∧ B.ncard = (d-k+2)*2^(k-1) ∧
      2 * B.ncard = (d-k+2)*2^k ∧ (d-k+2)*2^k < 2 * A.ncard ∧
      A.ncard * B.ncard + 2^(k-1)*((d-k)*k+(d-k+2)) = size d k + 2^(k-1)*2^(d-k+1) ∧
      size d k < A.ncard * B.ncard := by
  obtain ⟨p, a, b⟩ := word_facts (d := d) (k := k-1) (by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' pos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' le
  simp only [Nat.add_sub_cancel, show m+(j+1)-j = m+1 by omega, size] at *
  obtain ⟨x, y⟩ := excess m j e
  refine ⟨_, _, p, p.swap, a, b, ?_, ?_, ?_, ?_⟩
  · rw [b, pow_succ]; ring
  · rw [a]
    have : 0 < 2^(m+1) := by positivity
    omega
  · rw [a, b]; exact x
  · rw [a, b]; exact excess_lt x y (by positivity)

end SignProjection.Origin

namespace SignProjection.Polytope

open Set Module Origin

variable {d k l : ℕ}

theorem strict_polytopes (pos : 1 ≤ k) (le : k ≤ d) (e : (d-k+2)*2^k ≤ 2^(d-k+1)) :
    ∃ K : Set (Space d), K = (if k = 1 then cube else prism (d-k+2)) ∧ TwoLevel K ∧
      (k = 1 → 2 * ((directions K).ncard + 1) = (d-k+2)*2^k ∧
        (d-k+2)*2^k < 2 * (vertices K).ncard) ∧
      (2 ≤ k → 2 * (vertices K).ncard = (d-k+2)*2^k ∧
        (d-k+2)*2^k < 2 * ((directions K).ncard + 1)) ∧
      (facets K).ncard = 2 * (directions K).ncard ∧
      (∀ x ∈ vertices K, (through K x).ncard = (directions K).ncard) ∧
      (vertices K).ncard * ((directions K).ncard + 1) + 2^(k-1)*((d-k)*k+(d-k+2)) =
        size d k + 2^(k-1)*2^(d-k+1) ∧
      size d k < (vertices K).ncard * ((directions K).ncard + 1) := by
  have dp : 1 ≤ d := pos.trans le
  suffices ∃ K : Set (Space d), K = (if k = 1 then cube else prism (d-k+2)) ∧ TwoLevel K ∧
      (k = 1 → (directions K).ncard + 1 = d + 1 ∧ (vertices K).ncard = 2^d) ∧
      (2 ≤ k → (vertices K).ncard = (d-k+2)*2^(k-1) ∧
        (directions K).ncard + 1 = 2^(d-k+1)+(k-1)) ∧
      (facets K).ncard = 2 * (directions K).ncard by
    obtain ⟨K, eq, two, one, more, f⟩ := this
    refine ⟨K, eq, two, ?_, ?_, f, fun x hx => two.through_eq dp hx f, ?_⟩
    · rintro rfl
      obtain ⟨u, v⟩ := one rfl
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' le
      rw [u, v]
      rw [Nat.add_sub_cancel] at *
      have : 0 < 2 ^ (m + 1) := by positivity
      constructor
      · ring
      · omega
    · intro hk
      obtain ⟨v, u⟩ := more hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' pos
      rw [u, v]
      rw [Nat.add_sub_cancel] at *
      have : 0 < 2 ^ (d - (j+1) + 1) := by positivity
      constructor
      · rw [pow_succ]; ring
      · omega
    · have prod : (vertices K).ncard * ((directions K).ncard + 1) =
          (2^(d-k+1)+(k-1))*((d-k+2)*2^(k-1)) := by
        rcases pos.eq_or_lt with rfl | hk
        · obtain ⟨u, v⟩ := one rfl
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' le
          rw [u, v]; simp
        · obtain ⟨v, u⟩ := more hk
          rw [u, v, mul_comm]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' pos
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' le
      rw [prod]
      simp only [Nat.add_sub_cancel, size] at *
      obtain ⟨x, y⟩ := excess m j e
      exact ⟨x, excess_lt x y (by positivity)⟩
  by_cases one : k = 1
  · subst one
    obtain ⟨-, -, -, h⟩ := direction_models (d := d) (s := d) (k := 1) rfl
    obtain ⟨a, v, u, f⟩ := h dp
    exact ⟨cube, by simp, a, fun _ => ⟨by rw [u], v⟩, fun h => by omega, by rw [f, u]⟩
  · obtain ⟨h, -⟩ := direction_models (d := d) (s := d-k+2) (k := k-1) (by omega)
    obtain ⟨a, v, u, f⟩ := h (by omega) (by omega)
    refine ⟨prism (d-k+2), by rw [ite_eq_right one], a, fun h => (one h).elim, fun _ => ⟨v, ?_⟩,
      by rw [f, u]⟩
    rw [u, show d-k+2-1 = d-k+1 by omega]
    have : 0 < 2 ^ (d - k + 1) := by positivity
    omega

theorem strict_facets (pos : 1 ≤ l) (small : l < d) (e : (d-l+1)*2^l ≤ 2^(d-l)) :
    TwoLevel (prism (d := d) (d-l+1)) ∧
      (vertices (prism (d := d) (d-l+1))).ncard = (d-l+1)*2^l ∧
      (d-l+1)*2^l < (facets (prism (d := d) (d-l+1))).ncard ∧
      (vertices (prism (d := d) (d-l+1))).ncard * (facets (prism (d := d) (d-l+1))).ncard +
          2^(l+1)*((d-l-1)*(l+1)+2) = 4*((d-l)*(2^(d-l-1)+l)*2^l) + 2^(l+1)*2^(d-l) ∧
      (d-l-1)*(l+1)+2 < 2^(d-l) := by
  obtain ⟨⟨a, v, f⟩, -⟩ := models (d := d) (s := d-l+1) (by omega) (by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' pos
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 + (j + 1) := ⟨d - (j + 2), by omega⟩
  simp only [Nat.add_sub_cancel, show m+1+(j+1)-(m+1+1) = j by omega] at *
  have grow : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have v' : 2 * ((m+1+1)*2^j) = (m+1+1)*2^(j+1) := by rw [pow_succ]; ring
  refine ⟨a, v.trans v', ?_, ?_, ?_⟩
  · rw [f, pow_succ 2 (m+1)]
    have : 0 < 2 ^ (m+1) := by positivity
    omega
  · rw [v, f]; simp only [pow_succ]; ring
  · rw [pow_succ 2 j] at e
    nlinarith

end SignProjection.Polytope
