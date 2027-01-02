module

public import Review.BinaryProductProof.SpanningObserved

@[expose] public section

/-! # Lists with a marked beginning -/

noncomputable section
namespace SignProjection.Spanning

open Finset Module
open scoped Classical Nat

variable {r a b e q : ℕ}

def first {α : Type*} (W : Fin (b+e) → α) : Fin b → α := fun i => W (Fin.castAdd e i)

def rest {α : Type*} (W : Fin (b+e) → α) : Fin e → α := fun i => W (Fin.natAdd b i)

theorem first_append {α : Type*} (X : Fin b → α) (Z : Fin e → α) : first (Fin.append X Z) = X :=
  funext fun i => Fin.append_left X Z i

theorem rest_append {α : Type*} (X : Fin b → α) (Z : Fin e → α) : rest (Fin.append X Z) = Z :=
  funext fun i => Fin.append_right X Z i

theorem list_ext {α : Type*} {W W' : Fin (b+e) → α} (h : first W = first W') (g : rest W = rest W') :
    W = W' :=
  funext fun i => Fin.addCases (fun i => congrFun h i) (fun i => congrFun g i) i

variable {S : Finset (Space r)}

theorem trace_append (W : Fin (b+e) → Space r) :
    trace S W = trace S (first W) ∪ trace S (rest W) := by
  ext x
  rw [mem_union, trace, trace, trace, mem_image, mem_image, mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact Or.inl ⟨i, mem_univ _, rfl⟩
    · exact Or.inr ⟨i, mem_univ _, rfl⟩
  · rintro (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩)
    · exact ⟨_, mem_univ _, rfl⟩
    · exact ⟨_, mem_univ _, rfl⟩

theorem mem_append (hS : ∀ x ∈ S, -x ∉ S) {W : Fin (b+e) → Space r} : W ∈ signed S (b+e) ↔
    first W ∈ signed S b ∧ rest W ∈ signed S e ∧ Disjoint (trace S (first W)) (trace S (rest W)) := by
  rw [mem_signed, mem_signed, mem_signed]
  constructor
  · rintro ⟨mem, dis⟩
    refine ⟨⟨fun i => mem _, fun i j ne => dis _ _ fun h => ne (Fin.castAdd_injective b e h)⟩,
      ⟨fun i => mem _, fun i j ne => dis _ _ fun h => ne (Fin.natAdd_injective e b h)⟩, ?_⟩
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    obtain ⟨j, -, h⟩ := mem_image.mp hx'
    have h := congrArg Fin.val (pick_injective (S := S) dis h)
    rw [Fin.val_natAdd, Fin.val_castAdd] at h
    omega
  · rintro ⟨⟨m1, d1⟩, ⟨m2, d2⟩, disj⟩
    have cross : ∀ i j, W (Fin.castAdd e i) ≠ W (Fin.natAdd b j) ∧
        W (Fin.castAdd e i) ≠ -W (Fin.natAdd b j) := by
      intro i j
      have ne : pick S (W (Fin.castAdd e i)) ≠ pick S (W (Fin.natAdd b j)) := fun h =>
        disjoint_left.mp disj (mem_image_of_mem _ (mem_univ i))
          (mem_image.mpr ⟨j, mem_univ j, h.symm⟩)
      refine ⟨fun h => ne (by rw [h]), fun h => ne ?_⟩
      refine (pick_iff hS (m2 j)).mp ?_
      rw [h, neg_neg, Set.pair_comm]
      rfl
    refine ⟨fun i => Fin.addCases m1 m2 i, fun i j => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro ne
    · exact d1 i j fun h => ne (by rw [h])
    · exact cross i j
    · exact ⟨fun h => (cross j i).1 h.symm, fun h => (cross j i).2 (by rw [h, neg_neg])⟩
    · exact d2 i j fun h => ne (by rw [h])

theorem number_subsets (j : ℕ) (T : Finset (Space r)) :
    number j (T : Set (Space r)) = #((T.powersetCard j).filter Spans) := number_finset j T

/-- Orders and orientations of a set whose first `b` points span. -/
theorem start_fibre (hS : ∀ x ∈ S, -x ∉ S) {P : Finset (Space r)} (hP : P ∈ S.powersetCard (b+e)) :
    #((signed S (b+e)).filter fun W => trace S W = P ∧ Full (first W)) =
      2^(b+e) * (b ! * e !) * number b (P : Set (Space r)) := by
  obtain ⟨sub, card⟩ := mem_powersetCard.mp hP
  rw [card_eq_sum_card_fiberwise (f := fun W => trace S (first W)) (t := (P.powersetCard b).filter Spans)]
  · rw [number_subsets, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun A hA => ?_
    obtain ⟨hA, sp⟩ := mem_filter.mp hA
    obtain ⟨subA, cardA⟩ := mem_powersetCard.mp hA
    have one := fibre_card (b := b) hS (P := A) (mem_powersetCard.mpr ⟨subA.trans sub, cardA⟩)
    have two := fibre_card (b := e) hS (P := P \ A) (mem_powersetCard.mpr
      ⟨sdiff_subset.trans sub, by rw [card_sdiff_of_subset subA]; omega⟩)
    have size : 2^(b+e) * (b ! * e !) = #(((signed S b).filter fun C => trace S C = A) ×ˢ
        ((signed S e).filter fun C => trace S C = P \ A)) := by
      rw [card_product, one, two, pow_add]; ring
    rw [size]
    symm
    refine card_nbij (fun p => Fin.append p.1 p.2) ?_ ?_ ?_
    · rintro ⟨X, Z⟩ h
      obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp h)
      obtain ⟨h1, t1⟩ := mem_filter.mp h1
      obtain ⟨h2, t2⟩ := mem_filter.mp h2
      simp only at h1 t1 h2 t2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_append hS).mpr ?_, ?_, ?_⟩, ?_⟩)
      · rw [first_append, rest_append, t1, t2]
        exact ⟨h1, h2, disjoint_sdiff⟩
      · rw [trace_append, first_append, rest_append, t1, t2, union_sdiff_of_subset subA]
      · rw [first_append]
        exact (span_trace (S := S) X).mp (t1.symm ▸ sp)
      · beta_reduce
        rw [first_append, t1]
    · rintro ⟨X, Z⟩ - ⟨X', Z'⟩ - h
      have h1 := congrArg first h
      have h2 := congrArg rest h
      simp only [first_append, rest_append] at h1 h2
      rw [h1, h2]
    · intro W hW
      obtain ⟨hW, t1⟩ := mem_filter.mp (mem_coe.mp hW)
      obtain ⟨hW, t, -⟩ := mem_filter.mp hW
      obtain ⟨h1, h2, disj⟩ := (mem_append hS).mp hW
      refine ⟨(first W, rest W), mem_coe.mpr (mem_product.mpr ⟨mem_filter.mpr ⟨h1, t1⟩,
        mem_filter.mpr ⟨h2, ?_⟩⟩), list_ext (first_append _ _) (rest_append _ _)⟩
      rw [← t, trace_append, ← t1, union_sdiff_cancel_left disj]
  · intro W hW
    obtain ⟨hW, t, full⟩ := mem_filter.mp (mem_coe.mp hW)
    obtain ⟨h1, -, -⟩ := (mem_append hS).mp hW
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, (mem_powersetCard.mp (trace_mem h1)).2⟩,
      (span_trace _).mpr full⟩)
    rw [← t, trace_append]
    exact subset_union_left

/-! ## Tables with a condition that depends only on the table -/

theorem weights (hr : 1 ≤ r) (Φ : (Fin a → Fin b → ℝ) → Prop) :
    ({X | X ∈ tables r a b q ∧ Φ X}.ncard : ℚ) =
      ∑ p ∈ (marks r a b q).filter (fun p => Φ (table p.1 p.2)), 1 / (#(lists p.1 r) : ℚ) := by
  let good := (marks r a b q).filter fun p => Φ (table p.1 p.2)
  have im : {X | X ∈ tables r a b q ∧ Φ X} =
      (good.image fun p => table p.1 p.2 : Finset (Fin a → Fin b → ℝ)) := by
    ext X
    rw [tables_eq hr, mem_coe, mem_image]
    change (X ∈ ((marks r a b q).image fun p => table p.1 p.2 : Set _) ∧ Φ X) ↔ _
    rw [mem_coe, mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, h⟩; exact ⟨p, mem_filter.mpr ⟨hp, h⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, (mem_filter.mp hp).1, rfl⟩, (mem_filter.mp hp).2⟩
  rw [im, Set.ncard_coe_finset, ← sum_fiberwise_of_maps_to
    (g := fun p : Mark r a b => table p.1 p.2) (t := good.image fun p => table p.1 p.2)
    fun p hp => mem_image_of_mem _ hp, card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun X hX => ?_
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hX
  obtain ⟨hp, ph⟩ := mem_filter.mp hp
  have e : good.filter (fun p' => table p'.1 p'.2 = table p.1 p.2) =
      (marks r a b q).filter fun p' => table p'.1 p'.2 = table p.1 p.2 := by
    ext p'
    rw [mem_filter, mem_filter, mem_filter]
    constructor
    · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h, h' ▸ ph⟩, h'⟩
  have same : ∀ p' ∈ (marks r a b q).filter (fun p' => table p'.1 p'.2 = table p.1 p.2),
      1 / (#(lists p'.1 r) : ℚ) = 1 / #(lists p.1 r) := by
    intro p' hp'
    obtain ⟨hp', e⟩ := mem_filter.mp hp'
    rw [← fibre hr hp', ← fibre hr hp, e]
  rw [e, sum_congr rfl same, sum_const, fibre hr hp, nsmul_eq_mul, Nat.cast_one]
  have : (#(lists p.1 r) : ℚ) ≠ 0 := by
    rw [← fibre hr hp, Nat.cast_ne_zero, card_ne_zero]
    exact ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
  field_simp

theorem first_rank {W : Fin (b+e) → Space r} {C : Fin a → Space r} (hC : Full C) :
    finrank ℝ (Submodule.span ℝ (Set.range (first (table W C)))) = r ↔ Full (first W) := by
  have im : Set.range (first (table W C)) = values C '' Set.range (first W) := by
    rw [← Set.range_comp]
    refine congrArg Set.range (funext fun x => funext fun y => ?_)
    exact dotProduct_comm (C y) (first W x)
  rw [im, ← Submodule.map_span,
    ← (Submodule.equivMapOfInjective _ (values_injective hC) _).finrank_eq]
  constructor
  · intro h
    exact Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fin_fun])
  · intro h
    rw [show Submodule.span ℝ (Set.range (first W)) = ⊤ from h, finrank_top, Module.finrank_fin_fun]

/-- Tables whose first `b` rows have full rank, by spanning sets. -/
theorem started (hr : 1 ≤ r) (N : ℕ) (hN : ∀ W ∈ points r (b+e), #(forms W) ∈ range N) :
    ((∑ q ∈ range N, {X | X ∈ tables r (b+e) a q ∧
      finrank ℝ (Submodule.span ℝ (Set.range (first X))) = r}.ncard : ℕ) : ℚ) * (2^r * r !) =
      2^(b+e) * (b ! * e !) * (2^a * a !) * ∑ P ∈ (half r).powersetCard (b+e) with Spans P,
        (number b (P : Set (Space r)) * number a (tests P) : ℚ) / number r (tests P) := by
  have each : ∀ q, ({X | X ∈ tables r (b+e) a q ∧
      finrank ℝ (Submodule.span ℝ (Set.range (first X))) = r}.ncard : ℚ) =
      ∑ W ∈ (points r (b+e)).filter (fun W => #(forms W) = q), if Full (first W) then
        (#(lists W a) : ℚ) / #(lists W r) else 0 := by
    intro q
    rw [weights hr, sum_filter, marks, sum_sigma]
    refine sum_congr rfl fun W hW => ?_
    have full := ((mem_points hr).mp (mem_filter.mp hW).1).2.2
    refine (sum_congr rfl fun C hC => ?_ : _ = ∑ _C ∈ lists W a,
      if Full (first W) then 1 / (#(lists W r) : ℚ) else 0).trans ?_
    · have h := first_rank (b := b) (W := W) ((mem_lists hr full).mp hC).2.2
      by_cases g : Full (first W)
      · rw [ite_eq_left (h.mpr g), ite_eq_left g]
      · rw [ite_eq_right (fun g' => g (h.mp g')), ite_eq_right g]
    rw [sum_const, nsmul_eq_mul]
    split <;> ring
  rw [Nat.cast_sum, sum_congr rfl fun q _ => each q, sum_fiberwise_of_maps_to hN, points, sum_filter]
  let ψ : Finset (Space r) → ℚ := fun P => (2^a * a ! * number a (tests P)) / (2^r * r ! * number r (tests P))
  have term : ∀ W ∈ signed (half r) (b+e), (if Full W then if Full (first W) then
      (#(lists W a) : ℚ) / #(lists W r) else 0 else 0) =
      if Full (first W) then ψ (trace (half r) W) else 0 := by
    intro W _
    by_cases h : Full (first W)
    · have full : Full W := by
        refine top_le_iff.mp (h.symm.le.trans (Submodule.span_mono ?_))
        rintro _ ⟨i, rfl⟩
        exact ⟨_, rfl⟩
      simp only [full, h, ite_true, ψ, tests_trace, lists_card full]
      push_cast
      rfl
    · simp only [h, ite_false, ite_self]
  rw [sum_congr rfl term, ← sum_fiberwise_of_maps_to (g := trace (half r)) (t := (half r).powersetCard (b+e))
    fun C hC => trace_mem hC, sum_mul, mul_sum, sum_filter]
  refine sum_congr rfl fun P hP => ?_
  have inner : ∑ W ∈ (signed (half r) (b+e)).filter (fun W => trace (half r) W = P),
      (if Full (first W) then ψ (trace (half r) W) else 0) =
      (2^(b+e) * (b ! * e !) * number b (P : Set (Space r)) : ℕ) * ψ P := by
    rw [← start_fibre (half_proj hr) hP, ← nsmul_eq_mul, ← sum_const, ← sum_filter, filter_filter]
    exact sum_congr rfl fun W hW => by rw [(mem_filter.mp hW).2.1]
  rw [inner]
  by_cases sp : Spans P
  · rw [ite_eq_left sp]
    have : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    simp only [ψ]
    push_cast
    field_simp
  · rw [ite_eq_right sp]
    have z : number b (P : Set (Space r)) = 0 := by
      rw [number_subsets, card_eq_zero, filter_eq_empty_iff]
      intro A hA h
      exact sp (top_le_iff.mp (h.symm.le.trans (Submodule.span_mono
        (coe_subset.mpr (mem_powersetCard.mp hA).1))))
    rw [z]
    simp

end SignProjection.Spanning
