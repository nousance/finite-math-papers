module

public import Review.BinaryProductProof.SpanningLinear

@[expose] public section

/-! # Tables of sign vectors and compatible forms -/

noncomputable section
namespace SignProjection.Spanning

open Finset
open scoped Classical Nat

variable {r a b : ℕ}

/-! ## The compatible forms of a list of points -/

theorem normal_or {f : Space r} (nz : f ≠ 0) : Normal f ∨ Normal (-f) := by
  have : (univ.filter fun i => f i ≠ 0).Nonempty := by
    by_contra h
    apply nz
    funext i
    by_contra e
    exact h ⟨i, mem_filter.mpr ⟨mem_univ i, e⟩⟩
  let i := (univ.filter fun i => f i ≠ 0).min' this
  have hi : f i ≠ 0 := (mem_filter.mp (min'_mem _ this)).2
  have below : ∀ j < i, f j = 0 := by
    intro j hj
    by_contra e
    exact absurd (min'_le _ j (mem_filter.mpr ⟨mem_univ j, e⟩)) (not_le.mpr hj)
  rcases hi.lt_or_gt with h | h
  · exact Or.inr ⟨i, by simpa using h, fun j hj => by simp [below j hj]⟩
  · exact Or.inl ⟨i, h, below⟩

theorem Normal.not_neg {f : Space r} (h : Normal f) : ¬ Normal (-f) := by
  rintro ⟨j, hj, zj⟩
  obtain ⟨i, hi, zi⟩ := h
  simp only [Pi.neg_apply] at hj zj
  rcases lt_trichotomy i j with l | e | l
  · linarith [zj i l]
  · rw [e] at hi; linarith
  · linarith [zi j l]

def testsOf (W : Fin a → Space r) : Set (Space r) := {f | Normal f ∧ ∀ x, IsSign (f ⬝ᵥ W x)}

theorem tests_trace (S : Finset (Space r)) (W : Fin a → Space r) :
    tests (trace S W) = testsOf W := by
  ext f
  refine and_congr Iff.rfl ?_
  simp only [trace, mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun x => ?_
  rcases pick_eq (S := S) (W x) with h | h <;> rw [h]
  rw [dotProduct_neg, isSign_neg]

theorem compatible_finite {W : Fin a → Space r} (hW : Full W) :
    {c : Space r | ∀ x, IsSign (c ⬝ᵥ W x)}.Finite := by
  refine Set.Finite.of_injOn (f := fun c x => c ⬝ᵥ W x) (t := (cube (Fin a) : Set (Fin a → ℝ)))
    (fun c hc => ?_) (fun c _ d _ e => hW.ext' fun i => congrFun e i) (finite_toSet _)
  exact mem_coe.mpr (mem_cube.mpr hc)

theorem testsOf_finite {W : Fin a → Space r} (hW : Full W) : (testsOf W).Finite :=
  (compatible_finite hW).subset fun _ h => h.2

def forms (W : Fin a → Space r) : Finset (Space r) :=
  if h : (testsOf W).Finite then h.toFinset else ∅

theorem coe_forms {W : Fin a → Space r} (hW : Full W) : (forms W : Set (Space r)) = testsOf W := by
  rw [forms, dite_eq_left (testsOf_finite hW), Set.Finite.coe_toFinset]

theorem mem_forms {W : Fin a → Space r} (hW : Full W) {f : Space r} :
    f ∈ forms W ↔ Normal f ∧ ∀ x, IsSign (f ⬝ᵥ W x) := by
  rw [← mem_coe, coe_forms hW]; rfl

theorem number_finset (j : ℕ) (T : Finset (Space r)) :
    number j (T : Set (Space r)) = #((T.powersetCard j).filter Spans) := by
  rw [number, ← Set.ncard_coe_finset]
  congr 1
  ext S
  simp only [Set.mem_ofPred_eq, coe_subset, mem_coe, mem_filter, mem_powersetCard, and_assoc]

theorem Full.nonempty (hr : 1 ≤ r) {W : Fin a → Space r} (h : Full W) : Nonempty (Fin a) := by
  by_contra no
  rw [not_nonempty_iff] at no
  have e : (Pi.single ⟨0, hr⟩ 1 : Space r) = 0 := h.ext fun i => (no.false i).elim
  have := congrFun e ⟨0, hr⟩
  simp at this

theorem compatible_ne (hr : 1 ≤ r) {W : Fin a → Space r} (h : Full W) {c : Space r}
    (hc : ∀ x, IsSign (c ⬝ᵥ W x)) : c ≠ 0 := by
  rintro rfl
  obtain ⟨x⟩ := h.nonempty hr
  exact sign_ne_zero (hc x) (zero_dotProduct _)

theorem compatible_iff (hr : 1 ≤ r) {W : Fin a → Space r} (h : Full W) {c : Space r} :
    (∀ x, IsSign (c ⬝ᵥ W x)) ↔ c ∈ forms W ∨ -c ∈ forms W := by
  rw [mem_forms h, mem_forms h]
  simp only [neg_dotProduct, isSign_neg]
  constructor
  · intro hc
    exact (normal_or (compatible_ne hr h hc)).imp (fun n => ⟨n, hc⟩) (fun n => ⟨n, hc⟩)
  · rintro (h | h) <;> exact h.2

theorem forms_proj {W : Fin a → Space r} (h : Full W) : ∀ x ∈ forms W, -x ∉ forms W :=
  fun _ hx hx' => ((mem_forms h).mp hx).1.not_neg ((mem_forms h).mp hx').1

/-! ## Lists of points and lists of forms -/

def points (r a : ℕ) : Finset (Fin a → Space r) := (signed (half r) a).filter Full

def lists (W : Fin a → Space r) (b : ℕ) : Finset (Fin b → Space r) := (signed (forms W) b).filter Full

theorem half_proj (hr : 1 ≤ r) : ∀ x ∈ half r, -x ∉ half r := by
  intro _ hx hx'
  have a := (mem_half.mp hx).2 ⟨r-1, by omega⟩ (by simp; omega)
  have b := (mem_half.mp hx').2 ⟨r-1, by omega⟩ (by simp; omega)
  rw [Pi.neg_apply, a] at b
  norm_num at b

theorem half_or (hr : 1 ≤ r) {x : Space r} : (x ∈ half r ∨ -x ∈ half r) ↔ ∀ k, IsSign (x k) := by
  constructor
  · rintro (h | h)
    · exact (mem_half.mp h).1
    · exact fun k => isSign_neg.mp ((mem_half.mp h).1 k)
  · intro h
    rcases h ⟨r-1, by omega⟩ with e | e
    · refine Or.inl (mem_half.mpr ⟨h, fun i hi => ?_⟩)
      rwa [show i = ⟨r-1, by omega⟩ from Fin.ext (by simp; omega)]
    · refine Or.inr (mem_half.mpr ⟨fun k => (h k).opp, fun i hi => ?_⟩)
      rw [show i = ⟨r-1, by omega⟩ from Fin.ext (by simp; omega), Pi.neg_apply, e, neg_neg]

theorem mem_points (hr : 1 ≤ r) {W : Fin a → Space r} :
    W ∈ points r a ↔ (∀ x k, IsSign (W x k)) ∧ Dis W ∧ Full W := by
  rw [points, mem_filter, mem_signed, and_assoc]
  exact and_congr (forall_congr' fun _ => half_or hr) Iff.rfl

theorem mem_lists (hr : 1 ≤ r) {W : Fin a → Space r} (h : Full W) {C : Fin b → Space r} :
    C ∈ lists W b ↔ (∀ y x, IsSign (C y ⬝ᵥ W x)) ∧ Dis C ∧ Full C := by
  rw [lists, mem_filter, mem_signed, and_assoc]
  exact and_congr (forall_congr' fun y => (compatible_iff hr h).symm) Iff.rfl

theorem lists_card {W : Fin a → Space r} (h : Full W) (b : ℕ) :
    (#(lists W b) : ℚ) = (2^b * b ! : ℕ) * number b (testsOf W) := by
  have e := sum_signed (b := b) (forms_proj h) fun P => if Spans P then 1 else 0
  simp only [span_trace] at e
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    mul_one, ← number_finset, coe_forms h] at e
  exact e

/-! ## The table and its column span -/

def table (W : Fin a → Space r) (C : Fin b → Space r) : Fin a → Fin b → ℝ := fun x y => C y ⬝ᵥ W x

def columns (X : Fin a → Fin b → ℝ) : Submodule ℝ (Fin a → ℝ) :=
  Submodule.span ℝ (Set.range fun y x => X x y)

/-- The sign vectors in the column span, both orientations counted. -/
def cap (X : Fin a → Fin b → ℝ) : ℕ := {v : Fin a → ℝ | (∀ x, IsSign (v x)) ∧ v ∈ columns X}.ncard

def values (W : Fin a → Space r) : Space r →ₗ[ℝ] (Fin a → ℝ) where
  toFun c x := c ⬝ᵥ W x
  map_add' c d := by funext k; simp [add_dotProduct]
  map_smul' t c := by funext k; simp [smul_dotProduct]

theorem values_injective {W : Fin a → Space r} (h : Full W) : Function.Injective (values W) :=
  fun _ _ e => h.ext' fun i => congrFun e i

theorem columns_table (W : Fin a → Space r) {C : Fin b → Space r} (h : Full C) :
    columns (table W C) = LinearMap.range (values W) := by
  have e : (Set.range fun y x => table W C x y) = values W '' Set.range C := by
    rw [← Set.range_comp]; rfl
  rw [columns, e, ← Submodule.map_span, show _ = _ from h, Submodule.map_top]

theorem cap_table (hr : 1 ≤ r) {W : Fin a → Space r} (hW : Full W) {C : Fin b → Space r}
    (h : Full C) : cap (table W C) = 2 * #(forms W) := by
  have e : {v : Fin a → ℝ | (∀ x, IsSign (v x)) ∧ v ∈ columns (table W C)} =
      values W '' ((forms W ∪ (forms W).image Neg.neg : Finset (Space r)) : Set (Space r)) := by
    ext v
    rw [columns_table W h]
    constructor
    · rintro ⟨sg, c, rfl⟩
      refine ⟨c, ?_, rfl⟩
      rw [mem_coe, mem_union, mem_image]
      refine ((compatible_iff hr hW).mp sg).imp id fun h => ⟨_, h, neg_neg c⟩
    · rintro ⟨c, hc, rfl⟩
      refine ⟨(compatible_iff hr hW).mpr ?_, c, rfl⟩
      rw [mem_coe, mem_union, mem_image] at hc
      refine hc.imp id ?_
      rintro ⟨d, hd, rfl⟩
      rwa [neg_neg]
  rw [cap, e, Set.ncard_image_of_injective _ (values_injective hW), Set.ncard_coe_finset,
    card_union_of_disjoint, card_image_of_injective _ neg_injective]
  · ring
  · refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
    exact forms_proj hW y hy hx

/-- Reduced sign tables of rank `r` and capacity `q`. -/
def tables (r a b q : ℕ) : Set (Fin a → Fin b → ℝ) :=
  {X | (∀ x y, IsSign (X x y)) ∧ Dis X ∧ (Dis fun y x => X x y) ∧
    Module.finrank ℝ (columns X) = r ∧ cap X = 2*q}

theorem table_mem (hr : 1 ≤ r) {W : Fin a → Space r} (hW : W ∈ points r a) {C : Fin b → Space r}
    (hC : C ∈ lists W b) : table W C ∈ tables r a b #(forms W) := by
  have hW' := (mem_points hr).mp hW
  have hC' := (mem_lists hr hW'.2.2).mp hC
  refine ⟨fun x y => hC'.1 y x, fun x x' ne => ⟨fun e => ?_, fun e => ?_⟩,
    fun y y' ne => ⟨fun e => ?_, fun e => ?_⟩, ?_, cap_table hr hW'.2.2 hC'.2.2⟩
  · exact (hW'.2.1 x x' ne).1 (hC'.2.2.ext fun i => congrFun e i)
  · refine (hW'.2.1 x x' ne).2 (hC'.2.2.ext fun i => ?_)
    rw [dotProduct_neg]
    exact congrFun e i
  · exact (hC'.2.1 y y' ne).1 (hW'.2.2.ext' fun i => congrFun e i)
  · refine (hC'.2.1 y y' ne).2 (hW'.2.2.ext' fun i => ?_)
    rw [neg_dotProduct]
    exact congrFun e i
  · rw [columns_table W hC'.2.2, LinearMap.finrank_range_of_inj (values_injective hW'.2.2),
      Module.finrank_fin_fun]

theorem exists_table (hr : 1 ≤ r) {q : ℕ} {X : Fin a → Fin b → ℝ} (hX : X ∈ tables r a b q) :
    ∃ W ∈ points r a, ∃ C ∈ lists W b, #(forms W) = q ∧ table W C = X := by
  obtain ⟨sg, row, col, rank, hq⟩ := hX
  have key : ∃ f : Fin r → Fin a → ℝ, (∀ i, f i ∈ Set.range fun y x => X x y) ∧
      Submodule.span ℝ (Set.range f) = columns X ∧ LinearIndependent ℝ f := by
    rw [← rank]
    exact Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range fun y x => X x y)
  obtain ⟨f, mem, span, ind⟩ := key
  choose y hy using mem
  let W : Fin a → Space r := fun x k => f k x
  have full : Full W := by
    refine full_of_ext fun c hc => ?_
    have z : ∑ k, c k • f k = 0 := by
      funext x
      rw [Finset.sum_apply]
      have := hc x
      rw [dotProduct_comm] at this
      exact this
    funext k
    exact Fintype.linearIndependent_iff.mp ind c z k
  have ex : ∀ j, ∃ c : Space r, (fun x => c ⬝ᵥ W x) = fun x => X x j := by
    intro j
    have h : (fun x => X x j) ∈ Submodule.span ℝ (Set.range f) := by
      rw [span]; exact Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h
    refine ⟨c, ?_⟩
    rw [← hc]
    funext x
    rw [Finset.sum_apply]
    rfl
  choose C hC using ex
  have tab : table W C = X := by
    funext x j
    exact congrFun (hC j) x
  have fullC : Full C := by
    refine full_of_ext fun w hw => ?_
    funext k
    have e : C (y k) = Pi.single k 1 := by
      refine full.ext' fun x => ?_
      rw [congrFun (hC (y k)) x, single_one_dotProduct]
      exact congrFun (hy k) x
    have := hw (y k)
    rwa [e, single_one_dotProduct] at this
  have hW : W ∈ points r a := by
    refine (mem_points hr).mpr ⟨fun x k => ?_, fun x x' ne => ⟨fun e => ?_, fun e => ?_⟩, full⟩
    · have := sg x (y k)
      rwa [show X x (y k) = W x k from congrFun (hy k) x] at this
    · refine (row x x' ne).1 (funext fun j => ?_)
      rw [← tab, table, table, e]
    · refine (row x x' ne).2 (funext fun j => ?_)
      rw [← tab, Pi.neg_apply, table, table, e, dotProduct_neg]
  refine ⟨W, hW, C, (mem_lists hr full).mpr ⟨fun j x => ?_, fun j j' ne => ⟨fun e => ?_, fun e => ?_⟩,
    fullC⟩, ?_, tab⟩
  · rw [show C j ⬝ᵥ W x = X x j from congrFun (hC j) x]; exact sg x j
  · refine (col j j' ne).1 ?_
    change (fun x => X x j) = fun x => X x j'
    rw [← hC j, ← hC j', e]
  · refine (col j j' ne).2 ?_
    change (fun x => X x j) = -fun x => X x j'
    rw [← hC j, ← hC j', e]
    funext x
    exact neg_dotProduct _ _
  · have := cap_table hr full fullC
    rw [tab, hq] at this
    omega

end SignProjection.Spanning
