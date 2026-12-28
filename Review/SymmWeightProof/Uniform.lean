module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # From weighted density to density in two classes of almost constant weight

This holds for arbitrary weights in `[0,1]`, in particular for product weights that differ from
position to position. -/

noncomputable section
namespace FiniteMath.SymmWeight
open Finset
open scoped Classical

/-- The total weight of a finite set. -/
def mass {α : Type} (w : α → ℝ) (S : Finset α) : ℝ := ∑ x ∈ S, w x

theorem mass_nonneg {α : Type} {w : α → ℝ} (h : ∀ x, 0 ≤ w x) (S : Finset α) : 0 ≤ mass w S :=
  sum_nonneg fun x _ => h x

theorem mass_mono {α : Type} {w : α → ℝ} (h : ∀ x, 0 ≤ w x) {S T : Finset α} (hST : S ⊆ T) :
    mass w S ≤ mass w T := sum_le_sum_of_subset_of_nonneg hST fun x _ _ => h x

/-- The value `x` if `P` holds, zero otherwise. -/
def when (P : Prop) (x : ℝ) : ℝ := if P then x else 0

/-- The weight class number `k`. -/
def layer {α : Type} (w : α → ℝ) (S : Finset α) (k : ℕ) : Finset α :=
  S.filter fun x => (2:ℝ)⁻¹^(k+1) < w x ∧ w x ≤ (2:ℝ)⁻¹^k

theorem layer_or {w : ℝ} (h1 : w ≤ 1) (m : ℕ) : w ≤ (2:ℝ)⁻¹^m ∨
    ∃ k < m, (2:ℝ)⁻¹^(k+1) < w ∧ w ≤ (2:ℝ)⁻¹^k := by
  induction m with
  | zero => left; simpa using h1
  | succ m ih =>
    rcases ih with h | ⟨k, hk, h⟩
    · by_cases h' : w ≤ (2:ℝ)⁻¹^(m+1)
      · exact Or.inl h'
      · exact Or.inr ⟨m, Nat.lt_succ_self m, not_le.1 h', h⟩
    · exact Or.inr ⟨k, by omega, h⟩

variable {α β : Type}

theorem uniform_pair {w₁ : α → ℝ} {w₂ : β → ℝ} (p1 : ∀ x, 0 ≤ w₁ x) (q1 : ∀ x, w₁ x ≤ 1)
    (p2 : ∀ x, 0 ≤ w₂ x) (q2 : ∀ x, w₂ x ≤ 1) (S : Finset α) (T : Finset β) (r : α → β → Prop)
    {s : ℕ} (hs : 1 ≤ s) (cS : S.card ≤ 2^s) (cT : T.card ≤ 2^s) {η : ℝ} (h0 : 0 < η)
    (hS : (4:ℝ)⁻¹^s ≤ η/8 * mass w₁ S) (hT : (4:ℝ)⁻¹^s ≤ η/8 * mass w₂ T)
    (hd : η * (mass w₁ S * mass w₂ T) ≤
      ∑ q ∈ S ×ˢ T, when (r q.1 q.2) (w₁ q.1 * w₂ q.2)) :
    ∃ S' ⊆ S, ∃ T' ⊆ T, ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ (∀ x ∈ S', u ≤ w₁ x ∧ w₁ x ≤ 2*u) ∧
      (∀ x ∈ T', v ≤ w₂ x ∧ w₂ x ≤ 2*v) ∧ S'.Nonempty ∧ T'.Nonempty ∧
      mass w₁ S ≤ 36*(s:ℝ)^2/η * mass w₁ S' ∧ mass w₂ T ≤ 36*(s:ℝ)^2/η * mass w₂ T' ∧
      η/16 * (S'.card * T'.card) ≤ (((S' ×ˢ T').filter fun q => r q.1 q.2).card : ℝ) := by
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  unfold when at hd
  have low : ∀ {γ : Type} {w : γ → ℝ} (U : Finset γ), U.card ≤ 2^s →
      mass w (U.filter fun x => w x ≤ (2:ℝ)⁻¹^(3*s)) ≤ (4:ℝ)⁻¹^s := by
    intro γ w U hU
    calc mass w (U.filter fun x => w x ≤ (2:ℝ)⁻¹^(3*s)) ≤
        ∑ _x ∈ U.filter fun x => w x ≤ (2:ℝ)⁻¹^(3*s), (2:ℝ)⁻¹^(3*s) :=
          sum_le_sum fun x hx => (mem_filter.1 hx).2
      _ = ((U.filter fun x => w x ≤ (2:ℝ)⁻¹^(3*s)).card : ℝ) * (2:ℝ)⁻¹^(3*s) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2:ℝ)^s * (2:ℝ)⁻¹^(3*s) := by
          gcongr; exact_mod_cast (card_filter_le _ _).trans hU
      _ = _ := by
          rw [show 3*s = s+2*s by ring, pow_add, ← mul_assoc, ← mul_pow]
          rw [pow_mul]; norm_num
  have m1 : 0 < mass w₁ S := by
    have : (0:ℝ) < (4:ℝ)⁻¹^s := by positivity
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ η/8) (not_lt.1 h)
    linarith
  have m2 : 0 < mass w₂ T := by
    have : (0:ℝ) < (4:ℝ)⁻¹^s := by positivity
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ η/8) (not_lt.1 h)
    linarith
  let f : α × β → ℝ := fun q => if r q.1 q.2 then w₁ q.1 * w₂ q.2 else 0
  have f0 : ∀ q, 0 ≤ f q := fun q => by
    simp only [f]; split
    · exact mul_nonneg (p1 _) (p2 _)
    · exact le_rfl
  have f1 : ∀ q, f q ≤ w₁ q.1 * w₂ q.2 := fun q => by
    simp only [f]; split
    · exact le_rfl
    · exact mul_nonneg (p1 _) (p2 _)
  let A : ℕ → ℕ → ℝ := fun k l => ∑ q ∈ layer w₁ S k ×ˢ layer w₂ T l, f q
  let S₀ := S.filter fun x => w₁ x ≤ (2:ℝ)⁻¹^(3*s)
  let T₀ := T.filter fun x => w₂ x ≤ (2:ℝ)⁻¹^(3*s)
  have rect : ∀ (U : Finset α) (V : Finset β), ∑ q ∈ U ×ˢ V, f q ≤ mass w₁ U * mass w₂ V := by
    intro U V
    unfold mass
    rw [sum_mul_sum, ← sum_product']
    exact sum_le_sum fun q _ => f1 q
  have split : ∑ q ∈ S ×ˢ T, f q ≤ ∑ q ∈ S₀ ×ˢ T, f q + ∑ q ∈ S ×ˢ T₀, f q +
      ∑ k ∈ range (3*s), ∑ l ∈ range (3*s), A k l := by
    have conv : ∀ U ⊆ S, ∀ V ⊆ T, ∑ q ∈ U ×ˢ V, f q =
        ∑ q ∈ S ×ˢ T, if q.1 ∈ U ∧ q.2 ∈ V then f q else 0 := by
      intro U hU V hV
      refine Eq.trans ?_ (sum_filter (fun q : α × β => q.1 ∈ U ∧ q.2 ∈ V) f)
      refine sum_congr ?_ fun _ _ => rfl
      ext q
      simp only [mem_product, mem_filter]
      exact ⟨fun h => ⟨⟨hU h.1, hV h.2⟩, h⟩, fun h => h.2⟩
    have eA : ∀ k l, A k l = ∑ q ∈ S ×ˢ T, if q.1 ∈ layer w₁ S k ∧ q.2 ∈ layer w₂ T l then f q else 0 :=
      fun k l => conv _ (filter_subset _ _) _ (filter_subset _ _)
    simp only [eA]
    rw [conv S₀ (filter_subset _ _) T Subset.rfl, conv S Subset.rfl T₀ (filter_subset _ _)]
    have sw : ∑ k ∈ range (3*s), ∑ l ∈ range (3*s), ∑ q ∈ S ×ˢ T,
        (if q.1 ∈ layer w₁ S k ∧ q.2 ∈ layer w₂ T l then f q else 0) =
        ∑ q ∈ S ×ˢ T, ∑ k ∈ range (3*s), ∑ l ∈ range (3*s),
        (if q.1 ∈ layer w₁ S k ∧ q.2 ∈ layer w₂ T l then f q else 0) := by
      exact (sum_congr rfl fun k _ => sum_comm).trans sum_comm
    rw [sw, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq1, hq2⟩ := mem_product.1 hq
    have nn : ∀ (P : Prop) [Decidable P], 0 ≤ if P then f q else 0 := fun P _ => by
      split
      · exact f0 q
      · exact le_rfl
    have n3 : 0 ≤ ∑ k ∈ range (3*s), ∑ l ∈ range (3*s),
        (if q.1 ∈ layer w₁ S k ∧ q.2 ∈ layer w₂ T l then f q else 0) :=
      sum_nonneg fun k _ => sum_nonneg fun l _ => nn _
    rcases layer_or (q1 q.1) (3*s) with h | ⟨k, hk, h⟩
    · rw [ite_eq_left (show q.1 ∈ S₀ ∧ q.2 ∈ T from ⟨mem_filter.2 ⟨hq1, h⟩, hq2⟩)]
      linarith [nn (q.1 ∈ S ∧ q.2 ∈ T₀)]
    rcases layer_or (q2 q.2) (3*s) with h' | ⟨l, hl, h'⟩
    · rw [ite_eq_left (show q.1 ∈ S ∧ q.2 ∈ T₀ from ⟨hq1, mem_filter.2 ⟨hq2, h'⟩⟩)]
      linarith [nn (q.1 ∈ S₀ ∧ q.2 ∈ T)]
    · have g1 := single_le_sum (f := fun k => ∑ l ∈ range (3*s),
        (if q.1 ∈ layer w₁ S k ∧ q.2 ∈ layer w₂ T l then f q else 0))
        (fun k _ => sum_nonneg fun l _ => nn _) (mem_range.2 hk)
      have g2 := single_le_sum (f := fun l =>
        (if q.1 ∈ layer w₁ S k ∧ q.2 ∈ layer w₂ T l then f q else 0))
        (fun l _ => nn _) (mem_range.2 hl)
      have g3 : (if q.1 ∈ layer w₁ S k ∧ q.2 ∈ layer w₂ T l then f q else 0) = f q :=
        ite_eq_left ⟨mem_filter.2 ⟨hq1, h⟩, mem_filter.2 ⟨hq2, h'⟩⟩
      beta_reduce at g1 g2
      rw [g3] at g2
      linarith [nn (q.1 ∈ S₀ ∧ q.2 ∈ T), nn (q.1 ∈ S ∧ q.2 ∈ T₀)]
  have b1 : ∑ q ∈ S₀ ×ˢ T, f q ≤ η/8 * (mass w₁ S * mass w₂ T) := by
    calc _ ≤ mass w₁ S₀ * mass w₂ T := rect _ _
      _ ≤ (η/8 * mass w₁ S) * mass w₂ T := by gcongr; exact (low S cS).trans hS
      _ = _ := by ring
  have b2 : ∑ q ∈ S ×ˢ T₀, f q ≤ η/8 * (mass w₁ S * mass w₂ T) := by
    calc _ ≤ mass w₁ S * mass w₂ T₀ := rect _ _
      _ ≤ mass w₁ S * (η/8 * mass w₂ T) := by gcongr; exact (low T cT).trans hT
      _ = _ := by ring
  set P := mass w₁ S * mass w₂ T with hP
  have P0 : 0 < P := mul_pos m1 m2
  have lm : ∀ k, mass w₁ (layer w₁ S k) ≤ mass w₁ S := fun k => mass_mono p1 (filter_subset _ _)
  have lm' : ∀ k, mass w₂ (layer w₂ T k) ≤ mass w₂ T := fun k => mass_mono p2 (filter_subset _ _)
  have total : ∑ k ∈ range (3*s), mass w₁ (layer w₁ S k) ≤ mass w₁ S ∧
      ∑ k ∈ range (3*s), mass w₂ (layer w₂ T k) ≤ mass w₂ T := by
    have gen : ∀ {γ : Type} {w : γ → ℝ} (U : Finset γ), (∀ x, 0 ≤ w x) →
        ∑ k ∈ range (3*s), mass w (layer w U k) ≤ mass w U := by
      intro γ w U hw
      unfold mass
      rw [← sum_biUnion]
      · exact sum_le_sum_of_subset_of_nonneg (fun x hx => by
          obtain ⟨k, -, h⟩ := mem_biUnion.1 hx; exact (mem_filter.1 h).1) fun x _ _ => hw x
      · intro k _ l _ hkl
        refine disjoint_left.2 fun x h1 h2 => ?_
        obtain ⟨-, a1, a2⟩ := mem_filter.1 h1
        obtain ⟨-, a3, a4⟩ := mem_filter.1 h2
        rcases lt_or_gt_of_ne hkl with h | h
        · have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) (show k+1 ≤ l from h)
          linarith
        · have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) (show l+1 ≤ k from h)
          linarith
    exact ⟨gen S p1, gen T p2⟩
  obtain ⟨k, -, l, -, g1, g2⟩ : ∃ k ∈ range (3*s), ∃ l ∈ range (3*s),
      η/4 * (mass w₁ (layer w₁ S k) * mass w₂ (layer w₂ T l)) < A k l ∧
        η*P/(36*(s:ℝ)^2) < A k l := by
    by_contra hcon
    push Not at hcon
    have up : ∀ k ∈ range (3*s), ∀ l ∈ range (3*s), A k l ≤
        η/4 * (mass w₁ (layer w₁ S k) * mass w₂ (layer w₂ T l)) + η*P/(36*(s:ℝ)^2) := by
      intro k hk l hl
      have n1 : 0 ≤ η/4 * (mass w₁ (layer w₁ S k) * mass w₂ (layer w₂ T l)) := by
        have := mass_nonneg p1 (layer w₁ S k); have := mass_nonneg p2 (layer w₂ T l); positivity
      have n2 : 0 ≤ η*P/(36*(s:ℝ)^2) := by positivity
      by_cases h : η/4 * (mass w₁ (layer w₁ S k) * mass w₂ (layer w₂ T l)) < A k l
      · linarith [hcon k hk l hl h]
      · linarith [not_lt.1 h]
    have h1 : ∑ k ∈ range (3*s), ∑ l ∈ range (3*s), A k l ≤ η/4*P + η/4*P := by
      refine (sum_le_sum fun k hk => sum_le_sum fun l hl => up k hk l hl).trans ?_
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, ← sum_mul]
      refine add_le_add ?_ (le_of_eq ?_)
      · gcongr
        exact mul_le_mul total.1 total.2 (sum_nonneg fun k _ => mass_nonneg p2 _) m1.le
      · push_cast; field_simp; ring
    have := hd.trans split
    nlinarith
  have A0 : 0 < A k l := lt_of_le_of_lt (by positivity) g2
  have ApS : A k l ≤ mass w₁ (layer w₁ S k) * mass w₂ (layer w₂ T l) := rect _ _
  have M1 := mass_nonneg p1 (layer w₁ S k)
  have M2 := mass_nonneg p2 (layer w₂ T l)
  have ne1 : (layer w₁ S k).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h] at ApS; simp [mass] at ApS; linarith
  have ne2 : (layer w₂ T l).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h] at ApS; simp [mass] at ApS; linarith
  refine ⟨layer w₁ S k, filter_subset _ _, layer w₂ T l, filter_subset _ _, (2:ℝ)⁻¹^(k+1),
    (2:ℝ)⁻¹^(l+1), by positivity, by positivity, fun x hx => ?_, fun x hx => ?_, ne1, ne2, ?_, ?_, ?_⟩
  · obtain ⟨-, a1, a2⟩ := mem_filter.1 hx
    exact ⟨a1.le, a2.trans (le_of_eq (by rw [pow_succ]; ring))⟩
  · obtain ⟨-, a1, a2⟩ := mem_filter.1 hx
    exact ⟨a1.le, a2.trans (le_of_eq (by rw [pow_succ]; ring))⟩
  · have h1 : η*P/(36*(s:ℝ)^2) ≤ mass w₁ (layer w₁ S k) * mass w₂ T :=
      g2.le.trans (ApS.trans (mul_le_mul_of_nonneg_left (lm' l) M1))
    rw [div_le_iff₀ (by positivity), hP] at h1
    have h2 : (η * mass w₁ S) * mass w₂ T ≤ (mass w₁ (layer w₁ S k) * (36*(s:ℝ)^2)) * mass w₂ T := by
      linarith
    have h3 := le_of_mul_le_mul_right h2 m2
    rw [div_mul_eq_mul_div, le_div_iff₀ h0]; linarith
  · have h1 : η*P/(36*(s:ℝ)^2) ≤ mass w₁ S * mass w₂ (layer w₂ T l) :=
      g2.le.trans (ApS.trans (mul_le_mul_of_nonneg_right (lm k) M2))
    rw [div_le_iff₀ (by positivity), hP] at h1
    have h2 : (η * mass w₂ T) * mass w₁ S ≤ (mass w₂ (layer w₂ T l) * (36*(s:ℝ)^2)) * mass w₁ S := by
      linarith
    have h3 := le_of_mul_le_mul_right h2 m1
    rw [div_mul_eq_mul_div, le_div_iff₀ h0]; linarith
  · set S' := layer w₁ S k
    set T' := layer w₂ T l
    set y := (2:ℝ)⁻¹^(k+1) * (2:ℝ)⁻¹^(l+1) with hy
    have y0 : 0 < y := by positivity
    have c1 : (S'.card:ℝ) * (2:ℝ)⁻¹^(k+1) ≤ mass w₁ S' := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun x hx => (mem_filter.1 hx).2.1.le
    have c2 : (T'.card:ℝ) * (2:ℝ)⁻¹^(l+1) ≤ mass w₂ T' := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun x hx => (mem_filter.1 hx).2.1.le
    have c3 : A k l ≤ (((S' ×ˢ T').filter fun q => r q.1 q.2).card : ℝ) * (4*y) := by
      have e : A k l = ∑ q ∈ (S' ×ˢ T').filter fun q => r q.1 q.2, w₁ q.1 * w₂ q.2 :=
        (sum_filter _ _).symm
      rw [e, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq, -⟩ := mem_filter.1 hq
      obtain ⟨h1, h2⟩ := mem_product.1 hq
      have a1 := (mem_filter.1 h1).2.2
      have a2 := (mem_filter.1 h2).2.2
      calc w₁ q.1 * w₂ q.2 ≤ (2:ℝ)⁻¹^k * (2:ℝ)⁻¹^l := mul_le_mul a1 a2 (p2 _) (by positivity)
        _ = _ := by rw [hy, pow_succ, pow_succ]; ring
    have c4 : (S'.card:ℝ) * T'.card * y ≤ mass w₁ S' * mass w₂ T' := by
      calc _ = ((S'.card:ℝ) * (2:ℝ)⁻¹^(k+1)) * ((T'.card:ℝ) * (2:ℝ)⁻¹^(l+1)) := by rw [hy]; ring
        _ ≤ _ := mul_le_mul c1 c2 (by positivity) M1
    have c5 : η/4 * ((S'.card:ℝ) * T'.card * y) ≤ _ :=
      (mul_le_mul_of_nonneg_left c4 (by positivity)).trans (g1.le.trans c3)
    have c6 : (η/16 * ((S'.card:ℝ) * T'.card)) * (4*y) ≤
        (((S' ×ˢ T').filter fun q => r q.1 q.2).card : ℝ) * (4*y) := by linarith
    exact le_of_mul_le_mul_right c6 (by positivity)

end FiniteMath.SymmWeight
