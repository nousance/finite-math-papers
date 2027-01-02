module

public import Review.BinaryProductProof.SpanningAppend
public import Review.BinaryProductProof.SpanningLabels

@[expose] public section

/-! # Capacities from the counts of the other side -/

noncomputable section
namespace SignProjection.Spanning

open Finset Module
open scoped Classical Nat

variable {r a b e q : ℕ}

def rowSpan {n : ℕ} (Y : Fin n → Space a) : Submodule ℝ (Space a) := Submodule.span ℝ (Set.range Y)

/-- The sign vectors of a subspace, one from each opposite pair. -/
def available (V : Submodule ℝ (Space a)) : Finset (Space a) := (half a).filter fun v => v ∈ V

theorem cap_available (ha : 1 ≤ a) (X : Fin a → Fin b → ℝ) : cap X = 2 * #(available (columns X)) := by
  rw [available, ← card_half ha (fun v => v ∈ columns X) fun x h => Submodule.neg_mem _ h, cap,
    ← Set.ncard_coe_finset]
  congr 1
  ext v
  rw [mem_coe, mem_filter, mem_cube]
  rfl

/-- Lists of `b` columns that form a reduced table of rank `r`. -/
def bases' (r a b : ℕ) : Finset (Fin b → Space a) :=
  (signed (half a) b).filter fun X => Dis (turned X) ∧ finrank ℝ (rowSpan X) = r

/-- Lists of `b+e` columns that form a reduced table of rank `r`, with rank `r` on the first `b`. -/
def extended (r a b e : ℕ) : Finset (Fin (b+e) → Space a) :=
  (signed (half a) (b+e)).filter fun Y => Dis (turned Y) ∧ finrank ℝ (rowSpan Y) = r ∧
    finrank ℝ (rowSpan (first Y)) = r

theorem mem_bases' (ha : 1 ≤ a) {X : Fin b → Space a} :
    X ∈ bases' r a b ∧ #(available (rowSpan X)) = q ↔ turned X ∈ tables r a b q := by
  rw [bases', mem_filter, mem_signed]
  have c := cap_available ha (turned X)
  change cap (turned X) = 2 * #(available (rowSpan X)) at c
  unfold tables
  constructor
  · rintro ⟨⟨⟨sg, dis⟩, row, rk⟩, hq⟩
    exact ⟨fun x y => (half_or ha).mp (sg y) x, row, dis, rk, by rw [c, hq]⟩
  · rintro ⟨sg, row, dis, rk, hq⟩
    exact ⟨⟨⟨fun y => (half_or ha).mpr fun x => sg x y, dis⟩, row, rk⟩, by omega⟩

theorem tables_turned (ha : 1 ≤ a) :
    (tables r a b q).ncard = #((bases' r a b).filter fun X => #(available (rowSpan X)) = q) := by
  rw [show tables r a b q = {X | X ∈ tables r a b q} from rfl, turned_ncard (fun X => X ∈ tables r a b q),
    ← Set.ncard_coe_finset]
  congr 1
  ext X
  rw [mem_coe, mem_filter]
  exact (mem_bases' ha).symm

theorem extended_iff (ha : 1 ≤ a) {Y : Fin (b+e) → Space a} : Y ∈ extended r a b e ↔
    Y ∈ signed (half a) (b+e) ∧ first Y ∈ bases' r a b ∧
      trace (half a) (rest Y) ⊆ available (rowSpan (first Y)) := by
  have le : rowSpan (first Y) ≤ rowSpan Y := by
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  have inside : Y ∈ signed (half a) (b+e) → ((trace (half a) (rest Y) ⊆ available (rowSpan (first Y))) ↔
      rowSpan Y = rowSpan (first Y)) := by
    intro hY
    have pick_in : ∀ (y : Space a) (V : Submodule ℝ (Space a)), pick (half a) y ∈ V ↔ y ∈ V := by
      intro y V
      rcases pick_eq (S := half a) y with h | h <;> rw [h]
      exact Submodule.neg_mem_iff V
    constructor
    · intro h
      refine le_antisymm (Submodule.span_le.mpr ?_) le
      rintro _ ⟨i, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact Submodule.subset_span ⟨i, rfl⟩
      · exact (pick_in _ _).mp (mem_filter.mp (h (mem_image_of_mem _ (mem_univ i)))).2
    · intro h v hv
      obtain ⟨i, -, rfl⟩ := mem_image.mp hv
      refine mem_filter.mpr ⟨pick_mem ((mem_signed.mp hY).1 _), (pick_in _ _).mpr ?_⟩
      rw [← h]
      exact Submodule.subset_span ⟨_, rfl⟩
  rw [extended, mem_filter, bases', mem_filter]
  constructor
  · rintro ⟨hY, row, rk, rk'⟩
    have eq : rowSpan Y = rowSpan (first Y) :=
      (Submodule.eq_of_le_of_finrank_eq le (by rw [rk, rk'])).symm
    refine ⟨hY, ⟨((mem_append (half_proj ha)).mp hY).1, ?_, rk'⟩, (inside hY).mpr eq⟩
    -- equality of two rows on the first columns holds on all columns
    have ext : ∀ (x x' : Fin a) (c : ℝ), (∀ i, first Y i x = c * first Y i x') →
        ∀ i, Y i x = c * Y i x' := by
      intro x x' c h i
      have mem : Y i ∈ rowSpan (first Y) := eq ▸ Submodule.subset_span ⟨i, rfl⟩
      generalize Y i = v at mem ⊢
      induction mem using Submodule.span_induction with
      | mem v hv => obtain ⟨i, rfl⟩ := hv; exact h i
      | zero => simp
      | add v w _ _ hv hw => rw [Pi.add_apply, Pi.add_apply, hv, hw, mul_add]
      | smul t v _ hv => rw [Pi.smul_apply, Pi.smul_apply, hv, smul_eq_mul, smul_eq_mul]; ring
    intro x x' ne
    refine ⟨fun h => (row x x' ne).1 (funext fun i => ?_), fun h => (row x x' ne).2 (funext fun i => ?_)⟩
    · have := ext x x' 1 (fun i => (congrFun h i).trans (one_mul _).symm) i
      exact this.trans (one_mul _)
    · have := ext x x' (-1) (fun i => (congrFun h i).trans (neg_one_mul _).symm) i
      exact this.trans (neg_one_mul _)
  · rintro ⟨hY, ⟨-, row, rk⟩, sub⟩
    have eq := (inside hY).mp sub
    refine ⟨hY, fun x x' ne => ⟨fun h => ?_, fun h => ?_⟩, by rw [eq, rk], rk⟩
    · exact (row x x' ne).1 (funext fun i => congrFun h _)
    · exact (row x x' ne).2 (funext fun i => congrFun h _)

/-- The number of ways to append `e` columns. -/
theorem extensions (ha : 1 ≤ a) {X : Fin b → Space a} (hX : X ∈ bases' r a b) :
    #((extended r a b e).filter fun Y => first Y = X) =
      2^e * e ! * (#(available (rowSpan X)) - b).choose e := by
  have hS := half_proj ha
  obtain ⟨hX', -, -⟩ := mem_filter.mp hX
  have known : trace (half a) X ⊆ available (rowSpan X) := by
    intro v hv
    refine mem_filter.mpr ⟨(mem_powersetCard.mp (trace_mem hX')).1 hv, ?_⟩
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    have h : X i ∈ rowSpan X := Submodule.subset_span ⟨i, rfl⟩
    rcases pick_eq (S := half a) (X i) with e | e <;> rw [e]
    · exact h
    · exact Submodule.neg_mem _ h
  let U := available (rowSpan X) \ trace (half a) X
  have sizeU : #U = #(available (rowSpan X)) - b := by
    rw [card_sdiff_of_subset known, (mem_powersetCard.mp (trace_mem hX')).2]
  have total := sum_signed (b := e) hS fun P => if P ⊆ U then 1 else 0
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    mul_one] at total
  have sets : (powersetCard e (half a)).filter (fun P => P ⊆ U) = U.powersetCard e := by
    ext P
    rw [mem_filter, mem_powersetCard, mem_powersetCard]
    constructor
    · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨⟨h'.trans (sdiff_subset.trans (filter_subset _ _)), h⟩, h'⟩
  rw [sets, card_powersetCard, sizeU] at total
  have total : #((signed (half a) e).filter fun Z => trace (half a) Z ⊆ U) =
      2^e * e ! * (#(available (rowSpan X)) - b).choose e := by exact_mod_cast total
  rw [← total]
  symm
  refine card_nbij (fun Z => Fin.append X Z) ?_ ?_ ?_
  · intro Z hZ
    obtain ⟨hZ, sub⟩ := mem_filter.mp (mem_coe.mp hZ)
    refine mem_coe.mpr (mem_filter.mpr ⟨(extended_iff ha).mpr ⟨(mem_append hS).mpr ?_, ?_, ?_⟩, ?_⟩)
    · rw [first_append, rest_append]
      exact ⟨hX', hZ, disjoint_of_subset_right sub disjoint_sdiff⟩
    · rw [first_append]; exact hX
    · rw [first_append, rest_append]; exact sub.trans sdiff_subset
    · exact first_append X Z
  · intro Z _ Z' _ h
    have := congrArg rest h
    simpa only [rest_append] using this
  · intro Y hY
    obtain ⟨hY, h1⟩ := mem_filter.mp (mem_coe.mp hY)
    obtain ⟨hY, -, sub⟩ := (extended_iff ha).mp hY
    obtain ⟨-, h2, disj⟩ := (mem_append hS).mp hY
    rw [h1] at sub disj
    refine ⟨rest Y, mem_coe.mpr (mem_filter.mpr ⟨h2, subset_sdiff.mpr ⟨sub, disj.symm⟩⟩), ?_⟩
    exact list_ext (by rw [first_append, h1]) (rest_append _ _)

theorem available_le (ha : 1 ≤ a) (V : Submodule ℝ (Space a)) : #(available V) ≤ 2^(a-1) := by
  rw [← half_card ha]; exact card_filter_le _ _

/-- Count the extended tables by their first columns. -/
theorem extended_card (ha : 1 ≤ a) : #(extended r a b e) =
    ∑ q ∈ range (2^(a-1)+1), (tables r a b q).ncard * (2^e * e ! * (q-b).choose e) := by
  rw [card_eq_sum_card_fiberwise (f := first) (t := bases' r a b)
    fun Y hY => mem_coe.mpr ((extended_iff ha).mp (mem_coe.mp hY)).2.1,
    sum_congr rfl fun X hX => extensions ha hX,
    ← sum_fiberwise_of_maps_to (g := fun X => #(available (rowSpan X))) (t := range (2^(a-1)+1))
      fun X _ => mem_range.mpr (by have := available_le ha (rowSpan X); omega)]
  refine sum_congr rfl fun q _ => ?_
  rw [tables_turned ha]
  exact sum_const_nat fun X hX => by rw [(mem_filter.mp hX).2]

theorem span_ranks (Y : Fin b → Fin a → ℝ) : finrank ℝ (columns Y) = finrank ℝ (rowSpan Y) := by
  have h1 : finrank ℝ (columns Y) = (Matrix.of Y).rank := Matrix.finrank_span_range_col (Matrix.of Y)
  have h2 : finrank ℝ (rowSpan Y) = (Matrix.of Y).transpose.rank :=
    Matrix.finrank_span_range_col (Matrix.of Y).transpose
  rw [h1, h2, Matrix.rank_transpose]

/-- Count the extended tables by their transposes. -/
theorem extended_tables (ha : 1 ≤ a) (hb : 1 ≤ b) : #(extended r a b e) =
    ∑ q ∈ range (2^(b+e-1)+1), {X | X ∈ tables r (b+e) a q ∧
      finrank ℝ (rowSpan (first X)) = r}.ncard := by
  have hk : 1 ≤ b+e := by omega
  rw [card_eq_sum_card_fiberwise (f := fun Y => #(available (columns Y))) (t := range (2^(b+e-1)+1))
    fun Y _ => mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (available_le hk (columns Y))))]
  refine sum_congr rfl fun q _ => ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext Y
  rw [mem_coe, mem_filter, extended, mem_filter, mem_signed]
  have c := cap_available hk Y
  change _ ↔ Y ∈ tables r (b+e) a q ∧ _
  unfold tables
  constructor
  · rintro ⟨⟨⟨sg, dis⟩, row, rk, rk'⟩, hq⟩
    exact ⟨⟨fun x y => (half_or ha).mp (sg x) y, dis, row, by rw [span_ranks, rk], by rw [c, hq]⟩, rk'⟩
  · rintro ⟨⟨sg, dis, row, rk, hq⟩, rk'⟩
    exact ⟨⟨⟨fun x => (half_or ha).mpr (sg x), dis⟩, row, by rw [← span_ranks, rk], rk'⟩, by omega⟩

/-- The inversion formula, `k = b+e`. -/
theorem inversion (hr : 1 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b) (e : ℕ) :
    ((∑ q ∈ range (2^(a-1)+1), (q-b).choose e * J (r-1) a b q : ℕ) : ℚ) =
      (a ! * b ! : ℚ) / (2^(r-1) * r !) * ∑ P ∈ (half r).powersetCard (b+e) with Spans P,
        (number b (P : Set (Space r)) * number a (tests P) : ℚ) / number r (tests P) := by
  have small : ∀ W ∈ points r (b+e), #(forms W) ∈ range (2^(b+e-1)+1) := by
    intro W hW
    have full := ((mem_points hr).mp hW).2.2
    have ax : (fun k => Pi.single k 1 : Fin r → Space r) ∈ lists W r := by
      refine (mem_lists hr full).mpr ⟨fun k x => ?_, ?_, ?_⟩
      · rw [single_one_dotProduct]; exact ((mem_points hr).mp hW).1 x k
      · exact coordinates_dis (LinearEquiv.refl _ _) fun w k => by rw [single_one_dotProduct]; rfl
      · exact coordinates_full (LinearEquiv.refl _ _) fun w k => by rw [single_one_dotProduct]; rfl
    have h1 := cap_table hr full ((mem_lists hr full).mp ax).2.2
    rw [cap_available (show 1 ≤ b+e by omega)] at h1
    have h2 := available_le (show 1 ≤ b+e by omega)
      (columns (table W (fun k => Pi.single k 1 : Fin r → Space r)))
    exact mem_range.mpr (by omega)
  have h := started (r := r) (a := a) (b := b) (e := e) hr _ small
  rw [show (∑ q ∈ range (2^(b+e-1)+1), {X | X ∈ tables r (b+e) a q ∧
    finrank ℝ (Submodule.span ℝ (Set.range (first X))) = r}.ncard) = #(extended r a b e) from
      (extended_tables ha hb).symm, extended_card ha,
    sum_congr rfl fun q _ => by rw [tables_ncard hr ha hb]] at h
  have pull : (∑ q ∈ range (2^(a-1)+1), 2^(a+b-1) * J (r-1) a b q * (2^e * e ! * (q-b).choose e)) =
      2^(a+b-1) * 2^e * e ! * ∑ q ∈ range (2^(a-1)+1), (q-b).choose e * J (r-1) a b q := by
    rw [mul_sum]
    exact sum_congr rfl fun q _ => by ring
  rw [pull] at h
  obtain ⟨d, rfl⟩ : ∃ d, r = d+1 := ⟨r-1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, a = i+1 := ⟨a-1, by omega⟩
  rw [show i+1+b-1 = i+b by omega] at h
  have n1 : ((d+1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have n2 : (e ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  apply mul_left_cancel₀ (show ((2 : ℚ)^(i+b+e+1) * e !) ≠ 0 by positivity)
  simp only [Nat.add_sub_cancel] at h ⊢
  rw [Nat.cast_mul] at h
  generalize ((∑ q ∈ range (2^i+1), (q-b).choose e * J d (i+1) b q : ℕ) : ℚ) = L at h ⊢
  push_cast at h
  rw [pow_add, pow_add, pow_add, pow_one]
  rw [pow_add, pow_add, pow_add, pow_add, pow_one] at h
  linear_combination h

end SignProjection.Spanning
