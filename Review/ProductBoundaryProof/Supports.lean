module

public import Review.ProductBoundaryProof.Count

@[expose] public section

/-! # Smallest sets of columns that meet every spanning set

An affine function on the stable sets of the graph of a word is given by numbers `c₀` and `c i`.
Its support is the set of the stable sets where it does not vanish. -/

noncomputable section
namespace SignProjection.Boundary

open Set SignProjection.Front SignProjection.Reconstruct SignProjection.Quota
open scoped Classical

/-- The stable sets of the graph of a word. -/
def family (w : List Bool) : Finset (Finset ℕ) := cliqueSets (wordGraph w)ᶜ (Finset.range w.length)

theorem family_sub {w : List Bool} {D : Finset ℕ} (h : D ∈ family w) {i : ℕ} (hi : i ∈ D) :
    i < w.length := Finset.mem_range.1 ((mem_cliqueSets.1 h).1 hi)

theorem empty_family (w : List Bool) : ∅ ∈ family w := empty_mem _ _

theorem single_family {w : List Bool} {i : ℕ} (h : i < w.length) : {i} ∈ family w :=
  single_mem _ (Finset.mem_range.2 h)

theorem family_nil : family [] = {∅} := by
  ext D
  rw [family, mem_cliqueSets]
  simp only [List.length_nil, Finset.range_zero, Finset.subset_empty, Finset.mem_singleton]
  exact and_iff_left_of_imp fun h => by simp [h]

theorem family_snoc (w : List Bool) (b : Bool) {D : Finset ℕ} (h : w.length ∉ D) :
    D ∈ family (w ++ [b]) ↔ D ∈ family w := by
  rw [family, family, mem_cliqueSets, mem_cliqueSets, List.length_append, List.length_singleton]
  have sub : D ⊆ Finset.range (w.length+1) ↔ D ⊆ Finset.range w.length := by
    rw [Finset.range_add_one, Finset.subset_insert_iff_of_notMem h]
  rw [sub]
  refine and_congr_right fun s => ?_
  have k := graph_snoc w b
  constructor
  · intro c v hv u hu ne
    exact ⟨ne, fun z => (c hv hu ne).2 ((k v (s hv) u (s hu)).1 z)⟩
  · intro c v hv u hu ne
    exact ⟨ne, fun z => (c hv hu ne).2 ((k v (s hv) u (s hu)).2 z)⟩

/-- With an isolated vertex each stable set gives two. -/
theorem family_isolated (w : List Bool) :
    family (w ++ [false]) = family w ∪ (family w).image (insert w.length) := by
  ext D
  rw [Finset.mem_union, Finset.mem_image]
  by_cases h : w.length ∈ D
  · have out : D ∉ family w := fun k => lt_irrefl _ (family_sub k h)
    constructor
    · intro hD
      refine .inr ⟨D.erase w.length, ?_, Finset.insert_erase h⟩
      rw [← family_snoc w false (Finset.notMem_erase _ _)]
      obtain ⟨a, b⟩ := mem_cliqueSets.1 hD
      exact mem_cliqueSets.2 ⟨(Finset.erase_subset _ _).trans a,
        b.subset (Finset.coe_subset.2 (Finset.erase_subset _ _))⟩
    · rintro (k | ⟨C, hC, rfl⟩)
      · exact absurd k out
      · obtain ⟨a, b⟩ := mem_cliqueSets.1 ((family_snoc w false fun k =>
          lt_irrefl _ (family_sub hC k)).2 hC)
        refine mem_cliqueSets.2 ⟨Finset.insert_subset (by simp) a, ?_⟩
        rw [Finset.coe_insert]
        refine b.insert fun u hu ne => ⟨ne, fun k => ?_⟩
        have := k.2
        rw [max_eq_left (family_sub hC hu).le] at this
        simpa using (places_last w false).1 this
  · rw [family_snoc w false h]
    exact ⟨.inl, fun k => k.elim id fun ⟨C, _, e⟩ => absurd (e ▸ Finset.mem_insert_self _ _) h⟩

/-- With a universal vertex there is one more. -/
theorem family_universal (w : List Bool) :
    family (w ++ [true]) = insert {w.length} (family w) := by
  ext D
  rw [Finset.mem_insert]
  by_cases h : w.length ∈ D
  · constructor
    · intro hD
      left
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨h, fun u hu => ?_⟩
      by_contra ne
      have lt := family_sub hD hu
      rw [List.length_append, List.length_singleton] at lt
      refine ((mem_cliqueSets.1 hD).2 h hu (Ne.symm ne)).2 ⟨Ne.symm ne, ?_⟩
      rw [max_eq_left (by omega)]
      exact (places_last w true).2 rfl
    · rintro (rfl | k)
      · exact single_family (by simp)
      · exact absurd (family_sub k h) (lt_irrefl _)
  · rw [family_snoc w true h]
    exact ⟨.inr, fun k => k.elim (fun e => absurd (by rw [e]; simp) h) id⟩

abbrev Affine := ℝ × (ℕ → ℝ)

def eval (c : Affine) (D : Finset ℕ) : ℝ := c.1 + ∑ i ∈ D, c.2 i

/-- The function is not zero on the space of the word. -/
def NonZero (n : ℕ) (c : Affine) : Prop := c.1 ≠ 0 ∨ ∃ i < n, c.2 i ≠ 0

def support (w : List Bool) (c : Affine) : Finset (Finset ℕ) :=
  (family w).filter fun D => eval c D ≠ 0

/-- The supports with `k` elements. -/
def smallest (w : List Bool) (k : ℕ) : Set (Finset (Finset ℕ)) :=
  {A | A.card = k ∧ ∃ c, NonZero w.length c ∧ support w c = A}

theorem support_sub (w : List Bool) (c : Affine) : support w c ⊆ family w := Finset.filter_subset _ _

theorem smallest_finite (w : List Bool) (k : ℕ) : (smallest w k).Finite :=
  ((family w).powerset.finite_toSet).subset fun A ⟨_, c, _, h⟩ =>
    Finset.mem_coe.2 (Finset.mem_powerset.2 (h ▸ support_sub w c))

theorem support_nonempty {w : List Bool} {c : Affine} (h : NonZero w.length c) :
    (support w c).Nonempty := by
  by_contra no
  rw [Finset.not_nonempty_iff_eq_empty, support, Finset.filter_eq_empty_iff] at no
  have zero : c.1 = 0 := by simpa [eval] using no (empty_family w)
  rcases h with h | ⟨i, hi, h⟩
  · exact h zero
  · have := no (single_family hi)
    simp [eval, zero] at this
    exact h this

/-- The smallest size of a support is `k`, and `e` supports have this size. -/
def Least (w : List Bool) (k e : ℕ) : Prop :=
  (∀ c, NonZero w.length c → k ≤ (support w c).card) ∧ (smallest w k).ncard = e

theorem least_nil : Least [] 1 1 := by
  refine ⟨fun c hc => Finset.card_pos.2 (support_nonempty hc), ?_⟩
  have : smallest [] 1 = {{∅}} := by
    ext A
    rw [mem_singleton_iff]
    constructor
    · rintro ⟨card, c, -, rfl⟩
      have s := support_sub [] c
      rw [family_nil] at s
      exact Finset.eq_of_subset_of_card_le s (by rw [card]; simp)
    · rintro rfl
      refine ⟨rfl, (1, 0), .inl one_ne_zero, ?_⟩
      rw [support, family_nil]
      ext D; simp [eval]
  rw [this, ncard_singleton]

theorem eval_congr {c c' : Affine} {D : Finset ℕ} (h : c.1 = c'.1) (h' : ∀ i ∈ D, c.2 i = c'.2 i) :
    eval c D = eval c' D := by rw [eval, eval, h, Finset.sum_congr rfl h']

/-- A universal vertex. -/
theorem least_universal {w : List Bool} {k e : ℕ} (h : Least w k e) (pos : 1 ≤ k) :
    Least (w ++ [true]) 1 (if k = 1 then e + 1 else 1) := by
  refine ⟨fun c hc => Finset.card_pos.2 (support_nonempty hc), ?_⟩
  set n := w.length with hn
  have new : ({n} : Finset ℕ) ∉ family w := fun k =>
    lt_irrefl _ (family_sub k (Finset.mem_singleton_self n))
  have len : (w ++ [true]).length = n + 1 := by simp [hn]
  have split (c : Affine) : support (w ++ [true]) c =
      if eval c {n} ≠ 0 then insert {n} (support w c) else support w c := by
    rw [support, family_universal, Finset.filter_insert]; rfl
  have eq : smallest (w ++ [true]) 1 = insert {{n}} (smallest w 1) := by
    ext A
    rw [mem_insert_iff]
    constructor
    · rintro ⟨card, c, hc, rfl⟩
      by_cases nz : NonZero n c
      · right
        have p := Finset.card_pos.2 (support_nonempty nz)
        rw [split] at card ⊢
        split_ifs at card ⊢ with z
        · rw [Finset.card_insert_of_notMem fun k => new (support_sub _ _ k)] at card
          omega
        · exact ⟨card, c, nz, rfl⟩
      · left
        have zero : support w c = ∅ := by
          rw [support, Finset.filter_eq_empty_iff]
          intro D hD
          unfold NonZero at nz
          push Not at nz
          rw [not_not, eval, nz.1, zero_add]
          exact Finset.sum_eq_zero fun i hi => nz.2 i (family_sub hD hi)
        rw [split, zero] at card ⊢
        split_ifs at card ⊢ with z
        · rfl
        · simp at card
    · rintro (rfl | ⟨card, c, nz, rfl⟩)
      · refine ⟨by simp, (0, fun i => if i = n then 1 else 0), .inr ⟨n, by rw [len]; omega, by simp⟩, ?_⟩
        rw [split, if_pos (by simp [eval])]
        have : support w (0, fun i => if i = n then 1 else 0) = ∅ := by
          rw [support, Finset.filter_eq_empty_iff]
          intro D hD
          rw [not_not, eval, zero_add]
          exact Finset.sum_eq_zero fun i hi => if_neg (family_sub hD hi).ne
        rw [this]; rfl
      · -- the value at the new vertex can be zero
        let c' : Affine := (c.1, fun i => if i = n then -c.1 else c.2 i)
        have same : support w c' = support w c := by
          refine Finset.filter_congr fun D hD => ?_
          rw [eval_congr (c := c') (c' := c) rfl fun i hi => if_neg (family_sub hD hi).ne]
        refine ⟨card, c', ?_, ?_⟩
        · rcases nz with z | ⟨i, hi, z⟩
          · exact .inl z
          · exact .inr ⟨i, by rw [len]; omega, by change (if i = n then _ else _) ≠ 0; rwa [if_neg hi.ne]⟩
        · rw [split, same, if_neg (by simp [eval, c'])]
  have out : ({{n}} : Finset (Finset ℕ)) ∉ smallest w 1 := by
    rintro ⟨-, c, -, h⟩
    exact new (support_sub w c (h ▸ Finset.mem_singleton_self _))
  rw [eq, ncard_insert_of_notMem out (smallest_finite w 1)]
  split_ifs with one
  · subst one; rw [h.2]
  · have : smallest w 1 = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro A ⟨card, c, nz, rfl⟩
      have := h.1 c nz
      omega
    rw [this, ncard_empty]

/-! ## Isolated vertices -/

/-- The two copies of a set of stable sets. -/
def lift (n : ℕ) (A : Finset (Finset ℕ)) : Finset (Finset ℕ) := A ∪ A.image (insert n)

section
variable {w : List Bool}

theorem insert_inj {D D' : Finset ℕ} (h : D ∈ family w) (h' : D' ∈ family w)
    (e : insert w.length D = insert w.length D') : D = D' := by
  have a : w.length ∉ D := fun k => lt_irrefl _ (family_sub h k)
  have b : w.length ∉ D' := fun k => lt_irrefl _ (family_sub h' k)
  rw [← Finset.erase_insert a, e, Finset.erase_insert b]

theorem mem_lift {A : Finset (Finset ℕ)} (hA : A ⊆ family w) {D : Finset ℕ} (hD : D ∈ family w) :
    (D ∈ lift w.length A ↔ D ∈ A) ∧ (insert w.length D ∈ lift w.length A ↔ D ∈ A) := by
  have a : w.length ∉ D := fun k => lt_irrefl _ (family_sub hD k)
  constructor
  · rw [lift, Finset.mem_union, Finset.mem_image]
    exact ⟨fun k => k.elim id fun ⟨C, _, e⟩ => absurd (e ▸ Finset.mem_insert_self _ _) a, .inl⟩
  · rw [lift, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (k | ⟨C, hC, e⟩)
      · exact absurd (family_sub (hA k) (Finset.mem_insert_self _ _)) (lt_irrefl _)
      · rwa [← insert_inj (hA hC) hD e]
    · exact fun k => .inr ⟨D, k, rfl⟩

theorem lift_card {A : Finset (Finset ℕ)} (hA : A ⊆ family w) :
    (lift w.length A).card = 2 * A.card := by
  rw [lift, Finset.card_union_of_disjoint, Finset.card_image_of_injOn, two_mul]
  · exact fun D hD D' hD' e => insert_inj (hA hD) (hA hD') e
  · rw [Finset.disjoint_left]
    intro D hD k
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 k
    exact lt_irrefl _ (family_sub (hA hD) (Finset.mem_insert_self _ _))

theorem family_lift (w : List Bool) : family (w ++ [false]) = lift w.length (family w) :=
  family_isolated w

theorem card_isolated (w : List Bool) : (family (w ++ [false])).card = 2 * (family w).card := by
  rw [family_lift, lift_card subset_rfl]

theorem eval_insert {c : Affine} {D : Finset ℕ} (hD : D ∈ family w) :
    eval c (insert w.length D) = eval c D + c.2 w.length := by
  rw [eval, eval, Finset.sum_insert fun k => lt_irrefl _ (family_sub hD k)]; ring

/-- The support when the new coefficient is zero. -/
theorem support_lift {c : Affine} (h : c.2 w.length = 0) :
    support (w ++ [false]) c = lift w.length (support w c) := by
  ext D
  rw [support, Finset.mem_filter, family_isolated, Finset.mem_union, Finset.mem_image, lift,
    Finset.mem_union, Finset.mem_image, support]
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨k | ⟨C, hC, rfl⟩, z⟩
    · exact .inl ⟨k, z⟩
    · rw [eval_insert hC, h, add_zero] at z
      exact .inr ⟨C, ⟨hC, z⟩, rfl⟩
  · rintro (⟨k, z⟩ | ⟨C, ⟨hC, z⟩, rfl⟩)
    · exact ⟨.inl k, z⟩
    · exact ⟨.inr ⟨C, hC, rfl⟩, by rwa [eval_insert hC, h, add_zero]⟩

theorem support_large {c : Affine} (h : c.2 w.length ≠ 0) :
    (family w).card ≤ (support (w ++ [false]) c).card ∧
      ((support (w ++ [false]) c).card = (family w).card →
        ∀ D ∈ family w, eval c D = 0 ∨ eval c D = -c.2 w.length) := by
  -- count by the two copies
  have eq : (support (w ++ [false]) c).card = ((family w).filter fun D => eval c D ≠ 0).card +
      ((family w).filter fun D => eval c D + c.2 w.length ≠ 0).card := by
    rw [support, family_isolated, Finset.filter_union, Finset.card_union_of_disjoint]
    · congr 1
      rw [Finset.filter_image, Finset.card_image_of_injOn]
      · congr 1
        exact Finset.filter_congr fun D hD => by rw [eval_insert hD]
      · intro D hD D' hD' e
        exact insert_inj (Finset.mem_filter.1 hD).1 (Finset.mem_filter.1 hD').1 e
    · rw [Finset.disjoint_left]
      intro D hD k
      obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 k).1
      exact lt_irrefl _ (family_sub (Finset.mem_filter.1 hD).1 (Finset.mem_insert_self _ _))
  have cover : (family w).filter (fun D => eval c D ≠ 0) ∪
      (family w).filter (fun D => eval c D + c.2 w.length ≠ 0) = family w := by
    rw [← Finset.filter_or, Finset.filter_true_of_mem]
    intro D _
    by_contra no
    push Not at no
    rw [no.1, zero_add] at no
    exact h no.2
  have ui := Finset.card_union_add_card_inter ((family w).filter fun D => eval c D ≠ 0)
    ((family w).filter fun D => eval c D + c.2 w.length ≠ 0)
  rw [cover] at ui
  refine ⟨by omega, fun e D hD => ?_⟩
  have zero : ((family w).filter (fun D => eval c D ≠ 0) ∩
      (family w).filter (fun D => eval c D + c.2 w.length ≠ 0)) = ∅ :=
    Finset.card_eq_zero.1 (by omega)
  by_contra no
  push Not at no
  have : D ∈ ((family w).filter (fun D => eval c D ≠ 0) ∩
      (family w).filter (fun D => eval c D + c.2 w.length ≠ 0)) :=
    Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hD, no.1⟩,
      Finset.mem_filter.2 ⟨hD, fun k => no.2 (by linarith)⟩⟩
  rw [zero] at this
  simp at this

/-- The supports of the first kind. -/
theorem lift_smallest (k : ℕ) : lift w.length '' smallest w k =
    {A | A.card = 2*k ∧ ∃ c, NonZero (w ++ [false]).length c ∧ c.2 w.length = 0 ∧
      support (w ++ [false]) c = A} := by
  have len : (w ++ [false]).length = w.length + 1 := by simp
  ext A
  constructor
  · rintro ⟨A, ⟨card, c, nz, rfl⟩, rfl⟩
    refine ⟨by rw [lift_card (support_sub w c), card],
      (c.1, fun i => if i = w.length then 0 else c.2 i), ?_, by simp, ?_⟩
    · rcases nz with z | ⟨i, hi, z⟩
      · exact .inl z
      · exact .inr ⟨i, by rw [len]; omega, by
          change (if i = w.length then _ else _) ≠ 0; rwa [if_neg hi.ne]⟩
    · rw [support_lift (by simp)]
      congr 1
      refine Finset.filter_congr fun D hD => ?_
      rw [eval_congr (c := (c.1, fun i => if i = w.length then 0 else c.2 i)) (c' := c) rfl
        fun i hi => if_neg (family_sub hD hi).ne]
  · rintro ⟨card, c, nz, z, rfl⟩
    rw [support_lift z] at card ⊢
    rw [lift_card (support_sub w c)] at card
    refine ⟨_, ⟨by omega, c, ?_, rfl⟩, rfl⟩
    rcases nz with y | ⟨i, hi, y⟩
    · exact .inl y
    · refine .inr ⟨i, ?_, y⟩
      rw [len] at hi
      have : i ≠ w.length := by rintro rfl; exact y z
      omega

theorem lift_injOn (k : ℕ) : InjOn (lift w.length) (smallest w k) := by
  rintro A ⟨-, c, -, rfl⟩ B ⟨-, c', -, rfl⟩ e
  ext D
  by_cases hD : D ∈ family w
  · rw [← (mem_lift (support_sub w c) hD).1, e, (mem_lift (support_sub w c') hD).1]
  · exact iff_of_false (fun k => hD (support_sub w c k)) fun k => hD (support_sub w c' k)

/-- An isolated vertex doubles the smallest size, if this is less than half. -/
theorem least_isolated {k e : ℕ} (h : Least w k e) (half : 2 * k < (family w).card) :
    Least (w ++ [false]) (2*k) e := by
  have len : (w ++ [false]).length = w.length + 1 := by simp
  constructor
  · intro c nz
    by_cases z : c.2 w.length = 0
    · rw [support_lift z, lift_card (support_sub w c)]
      refine Nat.mul_le_mul_left 2 (h.1 c ?_)
      rcases nz with y | ⟨i, hi, y⟩
      · exact .inl y
      · refine .inr ⟨i, ?_, y⟩
        rw [len] at hi
        have : i ≠ w.length := by rintro rfl; exact y z
        omega
    · have := (support_large z).1; omega
  · rw [← h.2, ← (lift_injOn k).ncard_image, lift_smallest]
    congr 1
    ext A
    constructor
    · rintro ⟨card, c, nz, rfl⟩
      refine ⟨card, c, nz, ?_, rfl⟩
      by_contra z
      have := (support_large z).1
      omega
    · rintro ⟨card, c, nz, -, rfl⟩
      exact ⟨card, c, nz, rfl⟩

end
end SignProjection.Boundary
