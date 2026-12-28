module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
public import Review.SymmCountCollisionProof.Popular

@[expose] public section

/-! # The Balog-Szemerédi-Gowers theorem with polynomial bounds -/

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical Pointwise

variable {G : Type} [AddCommGroup G]

/-- Pairs in `A` with difference `x`. -/
def reps (A : Finset G) (x : G) : Finset (G × G) := (A ×ˢ A).filter fun p => p.1 - p.2 = x

/-- The additive energy, the number of quadruples with `a - b = c - d`. -/
def energy (A : Finset G) : ℕ := ∑ x ∈ A - A, (reps A x).card ^ 2

theorem reps_le (A : Finset G) (x : G) : (reps A x).card ≤ A.card := by
  refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) fun p hp q hq h => ?_
  · exact (mem_product.1 (mem_filter.1 hp).1).1
  · have h1 := (mem_filter.1 hp).2
    have h2 := (mem_filter.1 hq).2
    refine Prod.ext h ?_
    have : p.1 - p.2 = p.1 - q.2 := by rw [h1, h, h2]
    exact sub_right_injective this

theorem reps_neg (A : Finset G) (x : G) : (reps A (-x)).card = (reps A x).card := by
  refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    exact mem_filter.2 ⟨mem_product.2 ⟨h4, h3⟩, by rw [← neg_sub, h2, neg_neg]⟩
  · intro p _ q _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    exact ⟨(p.2, p.1), mem_filter.2 ⟨mem_product.2 ⟨h4, h3⟩, by rw [← neg_sub, h2]⟩, rfl⟩

theorem energy_eq (A : Finset G) :
    energy A = ∑ p ∈ A ×ˢ A, (reps A (p.1 - p.2)).card := by
  rw [← sum_fiberwise_of_maps_to (s := A ×ˢ A) (t := A - A) (g := fun p => p.1 - p.2)
    (fun p hp => sub_mem_sub (mem_product.1 hp).1 (mem_product.1 hp).2)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl (g := fun _ => (reps A x).card) (fun p hp => by rw [(mem_filter.1 hp).2]),
    sum_const, smul_eq_mul, sq]
  rfl

/-- Popular differences carry at least `|A|²/(2R)` pairs. -/
theorem popular_pairs (A : Finset G) (hA : A.Nonempty) (R : ℝ) (hR : 0 < R)
    (hE : (A.card:ℝ)^3 / R ≤ energy A) :
    (A.card:ℝ)^2 / (2*R) ≤ (((A ×ˢ A).filter fun p =>
      (A.card:ℝ)/(2*R) ≤ (reps A (p.1 - p.2)).card).card : ℝ) := by
  have hn0 : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [energy_eq] at hE
  push_cast at hE
  rw [← sum_filter_add_sum_filter_not (A ×ˢ A)
    (fun p => (A.card:ℝ)/(2*R) ≤ (reps A (p.1 - p.2)).card)] at hE
  have h1 : ∑ p ∈ (A ×ˢ A).filter (fun p => (A.card:ℝ)/(2*R) ≤ (reps A (p.1 - p.2)).card),
      ((reps A (p.1 - p.2)).card : ℝ) ≤ ((A ×ˢ A).filter fun p =>
      (A.card:ℝ)/(2*R) ≤ (reps A (p.1 - p.2)).card).card * A.card := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p _ => by exact_mod_cast reps_le A _
  have h2 : ∑ p ∈ (A ×ˢ A).filter (fun p => ¬ (A.card:ℝ)/(2*R) ≤ (reps A (p.1 - p.2)).card),
      ((reps A (p.1 - p.2)).card : ℝ) ≤ (A.card:ℝ)^2 * ((A.card:ℝ)/(2*R)) := by
    calc _ ≤ ∑ p ∈ (A ×ˢ A).filter (fun p => ¬ (A.card:ℝ)/(2*R) ≤ (reps A (p.1 - p.2)).card),
          (A.card:ℝ)/(2*R) := sum_le_sum fun p hp => (not_le.1 (mem_filter.1 hp).2).le
      _ = _ * ((A.card:ℝ)/(2*R)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        gcongr
        rw [sq]
        exact_mod_cast (card_filter_le _ _).trans (card_product _ _).le
  have h3 : (A.card:ℝ)^3 / R = (A.card:ℝ)^2/(2*R) * A.card + (A.card:ℝ)^2 * ((A.card:ℝ)/(2*R)) := by
    field_simp; ring
  rw [h3] at hE
  have : (A.card:ℝ)^2/(2*R) * A.card ≤ ((A ×ˢ A).filter fun p =>
      (A.card:ℝ)/(2*R) ≤ (reps A (p.1 - p.2)).card).card * A.card := by linarith
  exact le_of_mul_le_mul_right this hn0

/-- Sums of four differences equal to `x`. -/
def reps4 (A : Finset G) (x : G) : Finset ((G × G) × (G × G) × (G × G) × (G × G)) :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun p =>
    (p.1.1 - p.1.2) + (p.2.1.1 - p.2.1.2) + (p.2.2.1.1 - p.2.2.1.2) + (p.2.2.2.1 - p.2.2.2.2) = x

/-- Four popular steps through `(b₁, c, b₂)` give many representations. -/
theorem reps4_ge (A : Finset G) (a a' : G) (Q : ℕ)
    (P : Finset (G × G × G))
    (hP : ∀ t ∈ P, Q ≤ (reps A (a - t.1)).card ∧ Q ≤ (reps A (t.1 - t.2.1)).card ∧
      Q ≤ (reps A (t.2.1 - t.2.2)).card ∧ Q ≤ (reps A (t.2.2 - a')).card) :
    P.card * Q^4 ≤ (reps4 A (a - a')).card := by
  calc P.card * Q^4 = ∑ _t ∈ P, Q^4 := by rw [sum_const, smul_eq_mul]
    _ ≤ (P.sigma fun t => reps A (a - t.1) ×ˢ reps A (t.1 - t.2.1) ×ˢ
          reps A (t.2.1 - t.2.2) ×ˢ reps A (t.2.2 - a')).card := by
        rw [card_sigma]
        refine sum_le_sum fun t ht => ?_
        obtain ⟨h1, h2, h3, h4⟩ := hP t ht
        rw [card_product, card_product, card_product]
        calc Q^4 = Q * (Q * (Q * Q)) := by ring
          _ ≤ _ := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 (Nat.mul_le_mul h3 h4))
    _ ≤ _ := by
        refine card_le_card_of_injOn (fun x => x.2) ?_ ?_
        · rintro ⟨t, p⟩ h
          simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product, reps, mem_filter] at h
          simp only [reps4, mem_coe, mem_filter, mem_product]
          obtain ⟨-, ⟨h1, e1⟩, ⟨h2, e2⟩, ⟨h3, e3⟩, h4, e4⟩ := h
          exact ⟨⟨h1, h2, h3, h4⟩, by rw [e1, e2, e3, e4]; abel⟩
        · rintro ⟨t, p⟩ h ⟨t', p'⟩ h' e
          obtain rfl : p = p' := e
          simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product, reps, mem_filter] at h h'
          obtain ⟨-, ⟨-, e1⟩, ⟨-, e2⟩, ⟨-, e3⟩, -, e4⟩ := h
          obtain ⟨-, ⟨-, f1⟩, ⟨-, f2⟩, ⟨-, f3⟩, -, f4⟩ := h'
          have g1 : t.1 = t'.1 := sub_right_injective (e1.symm.trans f1)
          have g2 : t.2.1 = t'.2.1 := by
            have := e2.symm.trans f2
            rw [g1] at this; exact sub_right_injective this
          have g3 : t.2.2 = t'.2.2 := by
            have := e3.symm.trans f3
            rw [g2] at this; exact sub_right_injective this
          have : t = t' := Prod.ext g1 (Prod.ext g2 g3)
          subst this; rfl

theorem sum_reps4 (A S : Finset G) : ∑ x ∈ S, (reps4 A x).card ≤ A.card ^ 8 := by
  rw [← card_biUnion]
  · refine (card_le_card (biUnion_subset.2 fun x _ => filter_subset _ _)).trans ?_
    simp only [card_product]
    exact le_of_eq (by ring)
  · intro x _ y _ hxy
    refine disjoint_left.2 fun p hp hq => hxy ?_
    rw [← (mem_filter.1 hp).2, ← (mem_filter.1 hq).2]

/-- Large energy gives a large subset with small difference set. -/
theorem bsg (A : Finset G) (hA : A.Nonempty) (R : ℝ) (hR : 1 ≤ R)
    (hE : (A.card:ℝ)^3 / R ≤ energy A) :
    ∃ B ⊆ A, (A.card:ℝ) / (8*R) ≤ B.card ∧ ((B - B).card : ℝ) ≤ 2^25 * R^10 * B.card := by
  have hn0 : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hR0 : 0 < R := by linarith
  let E : G → G → Prop := fun a b => (A.card:ℝ)/(2*R) ≤ (reps A (a - b)).card
  have hsym : ∀ a b, E a b → E b a := fun a b h => by
    change _ ≤ ((reps A (b - a)).card : ℝ)
    rw [← neg_sub, reps_neg]; exact h
  obtain ⟨B, hB, hc, hp⟩ := path_set A hA E (2*R) (by linarith) (popular_pairs A hA R hR0 hE)
  have hc' : (A.card:ℝ) / (8*R) ≤ B.card := by
    refine le_trans (le_of_eq ?_) hc; ring
  refine ⟨B, hB, hc', ?_⟩
  set n : ℝ := (A.card : ℝ) with hn
  set Q : ℕ := ⌈n/(2*R)⌉₊ with hQ
  have hEQ : ∀ a b, E a b → Q ≤ (reps A (a - b)).card := fun a b h => Nat.ceil_le.2 h
  have low : ∀ x ∈ B - B, (n/(8*R)) * (n/(128*R^2))^2 * (n/(2*R))^4 ≤ ((reps4 A x).card : ℝ) := by
    intro x hx
    obtain ⟨a, ha, a', ha', rfl⟩ := mem_sub.1 hx
    have h := hp a ha a' ha'
    set C := A.filter fun c =>
        n/(32*(2*R)^2) ≤ ((A.filter fun b => E a b ∧ E c b).card : ℝ) ∧
        n/(32*(2*R)^2) ≤ ((A.filter fun b => E a' b ∧ E c b).card : ℝ) with hC
    let P : Finset (G × G × G) := (C.sigma fun c => (A.filter fun b => E a b ∧ E c b) ×ˢ
      (A.filter fun b => E a' b ∧ E c b)).image fun x => (x.2.1, x.1, x.2.2)
    have cP : (n/(8*R)) * (n/(128*R^2))^2 ≤ (P.card : ℝ) := by
      have e : P.card = ∑ c ∈ C, (A.filter fun b => E a b ∧ E c b).card *
          (A.filter fun b => E a' b ∧ E c b).card := by
        rw [card_image_of_injective, card_sigma]
        · simp only [card_product]
        · rintro ⟨c, u, v⟩ ⟨c', u', v'⟩ h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h; rfl
      rw [e]
      push_cast
      calc (n/(8*R)) * (n/(128*R^2))^2 ≤ (C.card : ℝ) * (n/(128*R^2))^2 := by
            gcongr
            refine le_trans (le_of_eq ?_) h; ring
        _ = ∑ _c ∈ C, (n/(128*R^2))^2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            refine sum_le_sum fun c hc => ?_
            obtain ⟨-, k1, k2⟩ := mem_filter.1 hc
            have e2 : n/(128*R^2) = n/(32*(2*R)^2) := by ring
            rw [e2, sq]
            gcongr
    have hr := reps4_ge A a a' Q P (by
      intro t ht
      obtain ⟨⟨c, u, v⟩, h1, rfl⟩ := mem_image.1 ht
      obtain ⟨-, h2⟩ := mem_sigma.1 h1
      obtain ⟨h3, h4⟩ := mem_product.1 h2
      have h3' := (mem_filter.1 h3).2
      have h4' := (mem_filter.1 h4).2
      exact ⟨hEQ _ _ h3'.1, hEQ _ _ (hsym _ _ h3'.2), hEQ _ _ h4'.2, hEQ _ _ (hsym _ _ h4'.1)⟩)
    calc _ ≤ (P.card : ℝ) * (Q:ℝ)^4 := by
          gcongr
          exact Nat.le_ceil _
      _ ≤ _ := by exact_mod_cast hr
  have tot : ((B - B).card : ℝ) * ((n/(8*R)) * (n/(128*R^2))^2 * (n/(2*R))^4) ≤ n^8 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum low).trans ?_
    rw [hn]; exact_mod_cast sum_reps4 A (B - B)
  have e : (n/(8*R)) * (n/(128*R^2))^2 * (n/(2*R))^4 = n^7 / (2^21 * R^9) := by
    field_simp; ring
  rw [e] at tot
  have h1 : ((B - B).card : ℝ) ≤ 2^21 * R^9 * n := by
    have : ((B - B).card : ℝ) * (n^7 / (2^21 * R^9)) ≤ (2^21 * R^9 * n) * (n^7 / (2^21 * R^9)) := by
      refine tot.trans (le_of_eq ?_); field_simp
    exact le_of_mul_le_mul_right this (by positivity)
  have h2 : n ≤ 8*R*B.card := by
    rw [div_le_iff₀ (by positivity)] at hc'; linarith
  calc _ ≤ _ := h1
    _ ≤ 2^21 * R^9 * (8*R*B.card) := by gcongr
    _ = 2^24 * R^10 * B.card := by ring
    _ ≤ _ := by gcongr <;> norm_num

end FiniteMath.SymmCount
