module

public import Review.BinaryProductProof.SpanningBorder
public import Mathlib.Combinatorics.Enumerative.Stirling

@[expose] public section

/-! # Repeated and reversed rows

A list of sign vectors with `a` types is a reduced list of `a` vectors, a surjection of the
labels and a choice of signs. Stirling numbers of the second kind count the surjections. -/

noncomputable section
namespace SignProjection.Spanning

open Finset
open scoped Classical Nat

/-! ## Surjections -/

def onto (m a : ℕ) : ℕ := #{f : Fin m → Fin a | Function.Surjective f}

theorem maps_with_image {n : ℕ} (m : ℕ) (P : Finset (Fin n)) :
    #{f : Fin m → Fin n | univ.image f = P} = onto m #P := by
  symm
  refine card_nbij (fun f i => (P.equivFin.symm (f i)).val) ?_ ?_ ?_
  · intro f hf
    have hf := (mem_filter.mp hf).2
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact (P.equivFin.symm (f i)).property
    · intro hx
      obtain ⟨i, hi⟩ := hf (P.equivFin ⟨x, hx⟩)
      exact ⟨i, mem_univ i, by simp [hi]⟩
  · intro f _ g _ e
    funext i
    exact P.equivFin.symm.injective (Subtype.ext (congrFun e i))
  · intro g hg
    have hg := (mem_filter.mp (mem_coe.mp hg)).2
    have inP : ∀ i, g i ∈ P := fun i => hg ▸ mem_image_of_mem _ (mem_univ i)
    refine ⟨fun i => P.equivFin ⟨g i, inP i⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun k => ?_⟩), ?_⟩
    · obtain ⟨i, -, hi⟩ := mem_image.mp (hg.symm ▸ (P.equivFin.symm k).property :
        (P.equivFin.symm k).val ∈ univ.image g)
      exact ⟨i, by simp [hi]⟩
    · funext i
      simp

theorem pow_eq_sum_onto (m n : ℕ) : n^m = ∑ k ∈ range (n+1), n.choose k * onto m k := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin m → Fin n)))
    (t := (univ : Finset (Finset (Fin n)))) (f := fun f => univ.image f) fun _ _ => mem_coe.mpr (mem_univ _)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  rw [h, sum_congr rfl fun P _ => maps_with_image m P, ← powerset_univ,
    sum_powerset_apply_card, card_univ, Fintype.card_fin]
  rfl

theorem onto_eq (m a : ℕ) : onto m a = a ! * Nat.stirlingSecond m a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    have h := pow_eq_sum_onto m a
    have h' : a^m = ∑ k ∈ range (a+1), a.choose k * (k ! * Nat.stirlingSecond m k) := by
      have top : a^m = ∑ k ∈ range (m+1), Nat.stirlingSecond m k * a.descFactorial k :=
        Nat.pow_eq_sum_stirlingSecond_mul_descFactorial a m
      have term : ∀ k, Nat.stirlingSecond m k * a.descFactorial k =
          a.choose k * (k ! * Nat.stirlingSecond m k) := by
        intro k
        rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      rw [top, sum_congr rfl fun k _ => term k]
      have big1 : ∑ k ∈ range (m+1), a.choose k * (k ! * Nat.stirlingSecond m k) =
          ∑ k ∈ range (max m a + 1), a.choose k * (k ! * Nat.stirlingSecond m k) := by
        refine sum_subset (range_subset_range.mpr (by omega)) fun k _ hk => ?_
        rw [Nat.stirlingSecond_eq_zero_of_lt (by simpa using hk), mul_zero, mul_zero]
      have big2 : ∑ k ∈ range (a+1), a.choose k * (k ! * Nat.stirlingSecond m k) =
          ∑ k ∈ range (max m a + 1), a.choose k * (k ! * Nat.stirlingSecond m k) := by
        refine sum_subset (range_subset_range.mpr (by omega)) fun k _ hk => ?_
        rw [Nat.choose_eq_zero_of_lt (by simpa using hk), zero_mul]
      rw [big1, big2]
    rw [h', sum_range_succ, sum_range_succ, Nat.choose_self, one_mul, one_mul,
      ← sum_congr rfl fun k hk => congrArg (a.choose k * ·) (ih k (mem_range.mp hk))] at h
    exact (Nat.add_left_cancel h).symm

/-! ## Lists with a given set of types -/

variable {r m a : ℕ} {S : Finset (Space r)}

theorem trace_fibre (hS : ∀ x ∈ S, -x ∉ S) {P : Finset (Space r)} (sub : P ⊆ S) (m : ℕ) :
    #{C ∈ Fintype.piFinset fun _ : Fin m => S ∪ S.image Neg.neg | trace S C = P} =
      2^m * onto m #P := by
  have size : #((univ : Finset (Fin m → Bool)) ×ˢ
      ((univ : Finset (Fin m → Fin #P)).filter Function.Surjective)) = 2^m * onto m #P := by
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; rfl
  rw [← size]
  symm
  let v : Fin #P → Space r := fun k => (P.equivFin.symm k).val
  have vP : ∀ k, v k ∈ P := fun k => (P.equivFin.symm k).property
  have vinj : Function.Injective v := fun k l e => P.equivFin.symm.injective (Subtype.ext e)
  refine card_nbij (fun p i => if p.1 i then v (p.2 i) else -v (p.2 i)) ?_ ?_ ?_
  · rintro ⟨ε, f⟩ hp
    have hf := (mem_filter.mp (mem_product.mp (mem_coe.mp hp)).2).2
    refine mem_coe.mpr (mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩)
    · cases h : ε i <;> simp [h, sub (vP (f i))]
    · ext x
      simp only [trace, mem_image, mem_univ, true_and, pick_self hS (sub (vP _))]
      constructor
      · rintro ⟨i, rfl⟩; exact vP _
      · intro hx
        obtain ⟨i, hi⟩ := hf (P.equivFin ⟨x, hx⟩)
        exact ⟨i, by simp [v, show f i = _ from hi]⟩
  · rintro ⟨ε, f⟩ - ⟨ε', f'⟩ - e
    have same : ∀ i, v (f i) = v (f' i) := by
      intro i
      have h := congrArg (pick S) (congrFun e i)
      simpa only [pick_self hS (sub (vP _))] using h
    refine Prod.ext (funext fun i => ?_) (funext fun i => vinj (same i))
    have h := congrFun e i
    have n : v (f' i) ≠ -v (f' i) := fun e => hS _ (sub (vP (f' i))) (e ▸ sub (vP (f' i)))
    simp only [same i] at h
    cases a : ε i <;> cases c : ε' i <;> simp [a, c] at h ⊢
    · exact n h.symm
    · exact n h
  · intro C hC
    obtain ⟨hC, tr⟩ := mem_filter.mp (mem_coe.mp hC)
    have inP : ∀ i, pick S (C i) ∈ P := fun i => tr ▸ mem_image_of_mem _ (mem_univ i)
    refine ⟨(fun i => decide (C i ∈ S), fun i => P.equivFin ⟨pick S (C i), inP i⟩),
      mem_coe.mpr (mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, fun k => ?_⟩⟩),
      funext fun i => ?_⟩
    · obtain ⟨i, -, hi⟩ := mem_image.mp (show v k ∈ trace S C from tr.symm ▸ vP k)
      exact ⟨i, by simp [hi, v]⟩
    · by_cases h : C i ∈ S <;> simp [v, pick, h]

/-- An expansion of a reduced list: repeat by a surjection and change signs. -/
def Expands {k l : ℕ} (T : Fin k → Space r) (X : Fin l → Space r) : Prop :=
  ∃ (f : Fin l → Fin k) (ε : Fin l → ℝ), Function.Surjective f ∧ (∀ x, IsSign (ε x)) ∧
    ∀ x, X x = ε x • T (f x)

theorem expands_of_trace {P : Finset (Space r)} {T : Fin a → Space r}
    (hT : Dis T) (tT : trace S T = P) {X : Fin m → Space r} (tX : trace S X = P) :
    Expands T X := by
  have ex : ∀ x, ∃ k, pick S (T k) = pick S (X x) := by
    intro x
    have h : pick S (X x) ∈ trace S T := by
      rw [tT, ← tX]; exact mem_image_of_mem _ (mem_univ x)
    obtain ⟨k, -, h⟩ := mem_image.mp h
    exact ⟨k, h⟩
  choose f hf using ex
  have rel : ∀ x, ∃ ε : ℝ, IsSign ε ∧ X x = ε • T (f x) := by
    intro x
    have h := hf x
    rcases pick_eq (S := S) (T (f x)) with c | c <;> rcases pick_eq (S := S) (X x) with d | d <;>
      rw [c, d] at h
    · exact ⟨1, Or.inl rfl, by rw [one_smul, h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_smul, neg_neg]⟩
    · exact ⟨-1, Or.inr rfl, by rw [← h, neg_one_smul]⟩
    · exact ⟨1, Or.inl rfl, by rw [one_smul]; exact (neg_injective h).symm⟩
  choose ε hε using rel
  refine ⟨f, ε, fun k => ?_, fun x => (hε x).1, fun x => (hε x).2⟩
  obtain ⟨x, -, hx⟩ := mem_image.mp (show pick S (T k) ∈ trace S X by
    rw [tX, ← tT]; exact mem_image_of_mem _ (mem_univ k))
  exact ⟨x, pick_injective (S := S) hT ((hf x).trans hx)⟩

/-- Count lists of length `m` with `a` types by reduced lists. -/
theorem expansion_count (hS : ∀ x ∈ S, -x ∉ S) (Φ : ∀ k, (Fin k → Space r) → Prop)
    (inv : ∀ l (T : Fin a → Space r) (X : Fin l → Space r), Expands T X → (Φ l X ↔ Φ a T)) :
    #{X ∈ Fintype.piFinset fun _ : Fin m => S ∪ S.image Neg.neg | #(trace S X) = a ∧ Φ m X} * 2^a =
      2^m * Nat.stirlingSecond m a * #{T ∈ signed S a | Φ a T} := by
  let good : Finset (Finset (Space r)) := {P ∈ S.powersetCard a | ∃ T ∈ signed S a, trace S T = P ∧ Φ a T}
  have left : #{X ∈ Fintype.piFinset fun _ : Fin m => S ∪ S.image Neg.neg | #(trace S X) = a ∧ Φ m X} =
      #good * (2^m * onto m a) := by
    rw [card_eq_sum_card_fiberwise (f := trace S) (t := good)]
    · rw [← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun P hP => ?_
      obtain ⟨hP, T, hT, tT, ph⟩ := mem_filter.mp hP
      obtain ⟨sub, card⟩ := mem_powersetCard.mp hP
      rw [← card, ← trace_fibre hS sub m, card]
      congr 1
      ext X
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨h, -, -⟩, t⟩; exact ⟨h, t⟩
      · rintro ⟨h, t⟩
        exact ⟨⟨h, by rw [t, card], (inv m T X (expands_of_trace (mem_signed.mp hT).2 tT t)).mpr ph⟩, t⟩
    · intro X hX
      obtain ⟨hX, card, ph⟩ := mem_filter.mp (mem_coe.mp hX)
      have sub : trace S X ⊆ S := by
        intro x hx
        obtain ⟨i, -, rfl⟩ := mem_image.mp hx
        refine pick_mem ?_
        have := Fintype.mem_piFinset.mp hX i
        rw [mem_union, mem_image] at this
        exact this.imp id fun ⟨y, hy, e⟩ => by rwa [← e, neg_neg]
      have mem : trace S X ∈ S.powersetCard a := mem_powersetCard.mpr ⟨sub, card⟩
      have ne : ((signed S a).filter fun T => trace S T = trace S X).Nonempty := by
        rw [← card_pos, fibre_card hS mem]; positivity
      obtain ⟨T, hT⟩ := ne
      obtain ⟨hT, tT⟩ := mem_filter.mp hT
      exact mem_coe.mpr (mem_filter.mpr ⟨mem, T, hT, tT,
        (inv m T X (expands_of_trace (mem_signed.mp hT).2 tT rfl)).mp ph⟩)
  have right : #{T ∈ signed S a | Φ a T} = #good * (2^a * a !) := by
    rw [card_eq_sum_card_fiberwise (f := trace S) (t := good)]
    · rw [← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun P hP => ?_
      obtain ⟨hP, T, hT, tT, ph⟩ := mem_filter.mp hP
      rw [← fibre_card hS hP]
      congr 1
      ext X
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨h, -⟩, t⟩; exact ⟨h, t⟩
      · rintro ⟨h, t⟩
        exact ⟨⟨h, (inv a T X (expands_of_trace (mem_signed.mp hT).2 tT t)).mpr ph⟩, t⟩
    · intro T hT
      obtain ⟨hT, ph⟩ := mem_filter.mp (mem_coe.mp hT)
      exact mem_coe.mpr (mem_filter.mpr ⟨trace_mem hT, T, hT, rfl, ph⟩)
  rw [left, right, onto_eq]
  ring

end SignProjection.Spanning
