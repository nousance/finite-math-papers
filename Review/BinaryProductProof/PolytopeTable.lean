module

public import Review.BinaryProductProof.PolytopeDual
public import Review.BinaryProductProof.SlabClass

@[expose] public section

/-! # The sign table of a two-level polytope

Rows are vertices and columns are facet directions. Opposite normals share
one column. The table satisfies `Slab.Table`, and the numbers of facets and of
unpaired facets are recovered from the columns. -/

noncomputable section
namespace SignProjection.Polytope

open Set Module
open scoped Classical

variable {d : ℕ} {K F G : Set (Space d)} {o y z : Space d}

/-- Whenever a hyperplane cuts out a facet, all vertices lie on it or on one
parallel hyperplane. -/
def TwoLevel (K : Set (Space d)) : Prop :=
  Body K ∧ ∀ (a : Space d) (b : ℝ), (∀ x ∈ K, a ⬝ᵥ x ≤ b) → Facet K {x ∈ K | a ⬝ᵥ x = b} →
    ∃ c, ∀ x ∈ vertices K, a ⬝ᵥ x = b ∨ a ⬝ᵥ x = c

/-- Distinct facets with the same directions. -/
def Parallel (F G : Set (Space d)) : Prop := F ≠ G ∧ vectorSpan ℝ F = vectorSpan ℝ G

/-! ## Vertices determine affine functions -/

theorem Body.vanish (h : Body K) (ho : o ∈ interior K) {u : Space d} {t : ℝ}
    (hz : ∀ x ∈ vertices K, t + u ⬝ᵥ (x - o) = 0) : t = 0 ∧ u = 0 := by
  have all : ∀ x ∈ K, t + u ⬝ᵥ (x - o) = 0 := by
    intro x hx
    have a := (h.le_iff u (u ⬝ᵥ o - t)).2 (fun x hx => by
      have := hz x hx; rw [dotProduct_sub] at this; linarith) x hx
    have b := (h.le_iff (-u) (t - u ⬝ᵥ o)).2 (fun x hx => by
      have := hz x hx; rw [dotProduct_sub] at this; rw [neg_dotProduct]; linarith) x hx
    rw [neg_dotProduct] at b
    rw [dotProduct_sub]; linarith
  have t0 : t = 0 := by simpa using all o (interior_subset ho)
  refine ⟨t0, funext fun i => ?_⟩
  obtain ⟨r, hr, hb⟩ := ball ho
  have := all _ (hb (Pi.single i r) (by rw [Pi.norm_single, Real.norm_of_nonneg hr.le]))
  rw [t0, zero_add, add_sub_cancel_left, dotProduct_single] at this
  exact (mul_eq_zero.1 this).resolve_right hr.ne'

theorem normal_ne (hs : Submodule.span ℝ (tight K o y) = ⊤) (dp : 1 ≤ d) : y ≠ 0 := by
  obtain ⟨x, -, one⟩ := tight_nonempty dp hs
  rintro rfl; simp at one

theorem TwoLevel.level (h : TwoLevel K) (dp : 1 ≤ d) (ho : o ∈ interior K)
    (hy : y ∈ normals K o) :
    ∃ c < 1, (∀ x ∈ vertices K, y ⬝ᵥ (x - o) = 1 ∨ y ⬝ᵥ (x - o) = c) ∧
      ∃ x ∈ vertices K, y ⬝ᵥ (x - o) = c := by
  have fc := h.1.facet dp hy
  have set : face K o y = {x ∈ K | y ⬝ᵥ x = 1 + y ⬝ᵥ o} := face_ext.symm
  rw [set] at fc
  obtain ⟨c, hc⟩ := h.2 y (1 + y ⬝ᵥ o) (fun x hx => by
    have := hy.1 x hx; rw [dotProduct_sub] at this; linarith) fc
  have ne : ∃ x ∈ vertices K, y ⬝ᵥ (x - o) ≠ 1 := by
    by_contra all
    push Not at all
    have := h.1.vanish ho (u := y) (t := -1) fun x hx => by rw [all x hx]; ring
    linarith [this.1]
  obtain ⟨x, hx, hne⟩ := ne
  have low : ∀ x ∈ vertices K, y ⬝ᵥ (x - o) = 1 ∨ y ⬝ᵥ (x - o) = c - y ⬝ᵥ o := by
    intro x hx
    rw [dotProduct_sub]
    rcases hc x hx with e | e
    · left; rw [e]; ring
    · right; rw [e]
  have val := (low x hx).resolve_left hne
  refine ⟨c - y ⬝ᵥ o, ?_, low, x, hx, val⟩
  rw [← val]
  exact lt_of_le_of_ne (hy.1 x (extremePoints_subset hx)) hne

/-! ## Opposite normals -/

def Mate (y z : Space d) : Prop := ∃ t < 0, z = (t : ℝ) • y

theorem Mate.symm (h : Mate y z) : Mate z y := by
  obtain ⟨t, neg, rfl⟩ := h
  exact ⟨t⁻¹, inv_lt_zero.2 neg, by rw [smul_smul, inv_mul_cancel₀ neg.ne, one_smul]⟩

theorem Body.ray (h : Body K) (dp : 1 ≤ d) (hy : y ∈ normals K o) (hz : z ∈ normals K o)
    {r : ℝ} (rp : 0 < r) (e : z = r • y) : z = y := by
  obtain ⟨x, hx, one⟩ := tight_nonempty dp (h.tight_span hy)
  obtain ⟨w, hw, one'⟩ := tight_nonempty dp (h.tight_span hz)
  have a := hz.1 x (extremePoints_subset hx)
  have b := hy.1 w (extremePoints_subset hw)
  rw [e, smul_dotProduct, smul_eq_mul] at a one'
  rw [one, mul_one] at a
  have : r = 1 := by nlinarith
  rw [e, this, one_smul]

theorem Body.mate_unique (h : Body K) (dp : 1 ≤ d) {w : Space d} (hz : z ∈ normals K o)
    (hw : w ∈ normals K o) (a : Mate y z) (b : Mate y w) : z = w := by
  obtain ⟨t, tn, rfl⟩ := a
  obtain ⟨s, sn, rfl⟩ := b
  refine h.ray dp hw hz (div_pos_of_neg_of_neg tn sn) ?_
  rw [smul_smul, div_mul_cancel₀ _ sn.ne]

theorem Body.mate_ne (h : Body K) (dp : 1 ≤ d) (hy : y ∈ normals K o) (m : Mate y z) : y ≠ z := by
  rintro rfl
  obtain ⟨t, neg, e⟩ := m
  have : (1 - t) • y = 0 := by rw [sub_smul, one_smul, ← e, sub_self]
  rcases smul_eq_zero.1 this with h0 | h0
  · linarith
  · exact normal_ne (h.tight_span hy) dp h0

theorem Body.parallel_iff (h : Body K) (dp : 1 ≤ d) (hy : y ∈ normals K o)
    (hz : z ∈ normals K o) : Parallel (Polytope.face K o y) (Polytope.face K o z) ↔ Mate y z := by
  have sy := h.tight_span hy
  have sz := h.tight_span hz
  have y0 := normal_ne sy dp
  have z0 := normal_ne sz dp
  rw [Parallel, vectorSpan_face sy, vectorSpan_face sz]
  constructor
  · rintro ⟨ne, eq⟩
    have yy : y ⬝ᵥ y ≠ 0 := fun e => y0 (dotProduct_self_eq_zero.1 e)
    set t := (z ⬝ᵥ y) / (y ⬝ᵥ y) with ht
    have wy : y ⬝ᵥ (z - t • y) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, ht, div_mul_cancel₀ _ yy,
        dotProduct_comm, sub_self]
    have wz : z ⬝ᵥ (z - t • y) = 0 := by
      have : z - t • y ∈ Polytope.level z := eq ▸ wy
      exact this
    have e : z = t • y := by
      refine sub_eq_zero.1 (dotProduct_self_eq_zero.1 ?_)
      conv_lhs => rw [sub_dotProduct, smul_dotProduct, wy, wz, smul_zero, sub_zero]
    refine ⟨t, ?_, e⟩
    by_contra nn
    rcases (not_lt.1 nn).eq_or_lt with z' | pos
    · rw [← z', zero_smul] at e; exact z0 e
    · exact ne (by rw [h.ray dp hy hz pos e])
  · intro m
    refine ⟨fun e => h.mate_ne dp hy m (h.face_injective hy hz e), ?_⟩
    obtain ⟨t, neg, rfl⟩ := m
    ext w
    rw [mem_level, mem_level, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right neg.ne]

/-- The two facets of a pair share out the vertices. -/
theorem TwoLevel.mate_value (h : TwoLevel K) (dp : 1 ≤ d) (ho : o ∈ interior K)
    (hy : y ∈ normals K o) (hz : z ∈ normals K o) (m : Mate y z) {x : Space d}
    (hx : x ∈ vertices K) : z ⬝ᵥ (x - o) = 1 ↔ y ⬝ᵥ (x - o) ≠ 1 := by
  obtain ⟨c, -, two, -⟩ := h.level dp ho hy
  obtain ⟨w, hw, one⟩ := tight_nonempty dp (h.1.tight_span hz)
  obtain ⟨t, neg, rfl⟩ := m
  rw [smul_dotProduct, smul_eq_mul] at one ⊢
  have cv : t * c = 1 := by
    rcases two w hw with e | e
    · rw [e] at one; linarith
    · rwa [e] at one
  constructor
  · intro e e'; rw [e'] at e; linarith
  · intro e; rw [(two x hx).resolve_left e]; exact cv

/-! ## One normal for each direction -/

/-- The first of the one or two normals in a direction. -/
def First (K : Set (Space d)) (o y : Space d) : Prop :=
  y ∈ normals K o ∧ ∀ z ∈ normals K o, Mate y z → toLex y ≤ toLex z

def Paired (K : Set (Space d)) (o y : Space d) : Prop := ∃ z ∈ normals K o, Mate y z

theorem first_or {y : Space d} (hy : y ∈ normals K o) (hz : z ∈ normals K o) (m : Mate y z)
    (h : Body K) (dp : 1 ≤ d) : First K o y ∨ First K o z := by
  rcases le_total (toLex y) (toLex z) with le | le
  · exact Or.inl ⟨hy, fun w hw m' => by rwa [h.mate_unique dp hw hz m' m]⟩
  · exact Or.inr ⟨hz, fun w hw m' => by rwa [h.mate_unique dp hw hy m' m.symm]⟩

theorem not_both (h : Body K) (dp : 1 ≤ d) (hy : First K o y) (hz : First K o z)
    (m : Mate y z) : False :=
  h.mate_ne dp hy.1 m (toLex.injective ((hy.2 z hz.1 m).antisymm (hz.2 y hy.1 m.symm)))

theorem Body.first_span (h : Body K) (dp : 1 ≤ d) (ho : o ∈ interior K) :
    Submodule.span ℝ {y | First K o y} = ⊤ := by
  rw [eq_top_iff, ← h.normals_span ho, Submodule.span_le]
  intro y hy
  by_cases f : First K o y
  · exact Submodule.subset_span f
  · have : Paired K o y := by
      by_contra no
      exact f ⟨hy, fun z hz m => (no ⟨z, hz, m⟩).elim⟩
    obtain ⟨z, hz, m⟩ := this
    have fz := (first_or hy hz m h dp).resolve_left f
    obtain ⟨t, -, rfl⟩ := m.symm
    exact Submodule.smul_mem _ t (Submodule.subset_span fz)

/-! ## Rank from spanning columns -/

theorem rank_of_span {E S J : Type} [AddCommGroup E] [Module ℝ E]
    [Fintype S] [Fintype J] (A : Matrix S J ℝ) (L : E →ₗ[ℝ] (S → ℝ))
    (inj : Function.Injective L) (e : J → E) (he : ∀ j, L (e j) = A.col j)
    (sp : Submodule.span ℝ (range e) = ⊤) : A.rank = finrank ℝ E := by
  rw [← Matrix.finrank_span_range_col]
  have : range A.col = L '' range e := by
    rw [← range_comp]; exact congrArg range (funext fun j => (he j).symm)
  rw [this, ← Submodule.map_span, sp, Submodule.map_top, LinearMap.finrank_range_of_inj inj]

/-- Evaluation at a family of points. -/
def evaluate {S : Type} (p : S → Space d) : Space d →ₗ[ℝ] (S → ℝ) where
  toFun w s := w ⬝ᵥ p s
  map_add' a b := funext fun s => add_dotProduct a b (p s)
  map_smul' c a := funext fun s => smul_dotProduct c a (p s)

theorem evaluate_injective {S : Type} {p : S → Space d}
    (sp : Submodule.span ℝ (range p) = ⊤) : Function.Injective (evaluate p) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine zero_of_span sp ?_
  rintro _ ⟨s, rfl⟩
  rw [dotProduct_comm]
  exact congrFun hw s

theorem side_rank {S J : Type} [Fintype S] [Fintype J] (p : S → Space d) (z : Space d)
    (hz : ∀ s, z ⬝ᵥ p s = 1) (sp : Submodule.span ℝ (range p) = ⊤) (A : Matrix S J ℝ)
    (n : J → Space d) (sn : Submodule.span ℝ (range n) = ⊤) (a b : J → ℝ) (ha : ∀ j, a j ≠ 0)
    (hA : ∀ s j, A s j = a j * (n j ⬝ᵥ p s) + b j) (j₀ : J) (c : ℝ) (hc : c ≠ 0)
    (const : ∀ s, A s j₀ = c) : A.rank = d := by
  have inj := evaluate_injective sp
  have he : ∀ j, evaluate p (a j • n j + b j • z) = A.col j := by
    intro j; funext s
    change (a j • n j + b j • z) ⬝ᵥ p s = A s j
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hz, hA, smul_eq_mul, smul_eq_mul, mul_one]
  rw [rank_of_span A (evaluate p) inj (fun j => a j • n j + b j • z) he, finrank_fin_fun]
  set U := Submodule.span ℝ (range fun j => a j • n j + b j • z)
  have mem : ∀ j, a j • n j + b j • z ∈ U := fun j => Submodule.subset_span ⟨j, rfl⟩
  have zU : z ∈ U := by
    have e : a j₀ • n j₀ + b j₀ • z = c • z := inj (by
      rw [he]; funext s
      change A s j₀ = (c • z) ⬝ᵥ p s
      rw [const, smul_dotProduct, hz, smul_eq_mul, mul_one])
    have := U.smul_mem c⁻¹ (mem j₀)
    rwa [e, smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  rw [eq_top_iff, ← sn, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have := U.smul_mem (a j)⁻¹ (U.sub_mem (mem j) (U.smul_mem (b j) zU))
  rwa [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ (ha j), one_smul] at this

/-! ## The table -/

abbrev Vertex (K : Set (Space d)) := {x // x ∈ vertices K}
abbrev Direction (K : Set (Space d)) (o : Space d) := {y // First K o y}

def table (K : Set (Space d)) (o : Space d) : Matrix (Vertex K) (Direction K o) ℝ :=
  Matrix.of fun x y => if y.val ⬝ᵥ (x.val - o) = 1 then 1 else -1

@[instance_reducible] def Body.fintype_vertex (h : Body K) : Fintype (Vertex K) := h.finite.fintype
@[instance_reducible] def Body.fintype_direction (h : Body K) : Fintype (Direction K o) :=
  (h.normals_finite.subset (fun _ hy => hy.1 : {y | First K o y} ⊆ normals K o)).fintype

theorem table_one {x : Vertex K} {y : Direction K o} :
    table K o x y = 1 ↔ y.val ⬝ᵥ (x.val - o) = 1 := by
  simp only [table, Matrix.of_apply]; split_ifs with h
  · simp [h]
  · simp only [h, iff_false]; norm_num

theorem table_neg {x : Vertex K} {y : Direction K o} :
    table K o x y = -1 ↔ y.val ⬝ᵥ (x.val - o) ≠ 1 := by
  simp only [table, Matrix.of_apply]; split_ifs with h
  · simp only [h, ne_eq, not_true_eq_false, iff_false]; norm_num
  · exact iff_of_true rfl h

theorem table_sign (x : Vertex K) (y : Direction K o) : IsSign (table K o x y) := by
  simp only [table, Matrix.of_apply]; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

variable [Fintype (Vertex K)] [Fintype (Direction K o)]

theorem TwoLevel.table (h : TwoLevel K) (dp : 1 ≤ d) (ho : o ∈ interior K) :
    Slab.Table (Polytope.table K o)
      (Finset.univ.filter fun y : Direction K o => Paired K o y.val) d := by
  have lev := fun y : Direction K o => h.level dp ho y.property.1
  choose c lt two att using lev
  have ne : ∀ y, 1 - c y ≠ 0 := fun y => (sub_pos.2 (lt y)).ne'
  have form : ∀ x y, Polytope.table K o x y =
      2 / (1 - c y) * (y.val ⬝ᵥ (x.val - o)) + -(1 + c y) / (1 - c y) := by
    intro x y
    rcases two y x.val x.property with e | e
    · rw [table_one.2 e, e]; field_simp [ne y]; ring
    · rw [table_neg.2 (by rw [e]; exact (lt y).ne), e]; field_simp [ne y]; ring
  have spanD : Submodule.span ℝ (range fun y : Direction K o => y.val) = ⊤ := by
    rw [Subtype.range_coe_subtype]; exact h.1.first_span dp ho
  refine ⟨dp, table_sign, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x x' e
    have e : ∀ y, Polytope.table K o x y = Polytope.table K o x' y := fun y => congrFun e y
    refine Subtype.ext (sub_eq_zero.1 (zero_of_span spanD ?_))
    rintro _ ⟨y, rfl⟩
    have := e y
    rw [form, form, add_left_inj] at this
    have := mul_left_cancel₀ (div_ne_zero two_ne_zero (ne y)) this
    change y.val ⬝ᵥ (x.val - x'.val) = 0
    rw [show x.val - x'.val = (x.val - o) - (x'.val - o) by abel, dotProduct_sub, this, sub_self]
  · intro y z e
    refine Subtype.ext (eq_of_tight (h.1.tight_span z.property.1) fun x hx one => ?_)
    have : Polytope.table K o ⟨x, hx⟩ y = Polytope.table K o ⟨x, hx⟩ z := e ⟨x, hx⟩
    exact table_one.1 (this.trans (table_one.2 one))
  · intro y z e
    have e : ∀ x, Polytope.table K o x y = -Polytope.table K o x z := e
    have zero := h.1.vanish ho (u := (2 / (1 - c y)) • y.val + (2 / (1 - c z)) • z.val)
      (t := -(1 + c y) / (1 - c y) + -(1 + c z) / (1 - c z)) fun x hx => by
        have := e ⟨x, hx⟩
        rw [form, form] at this
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        linarith
    refine not_both h.1 dp y.property z.property
      ⟨-((2 / (1 - c y)) / (2 / (1 - c z))), ?_, ?_⟩
    · have := div_pos two_pos (sub_pos.2 (lt y))
      have := div_pos two_pos (sub_pos.2 (lt z))
      exact neg_lt_zero.2 (by positivity)
    · have nz : 2 / (1 - c z) ≠ 0 := div_ne_zero two_ne_zero (ne z)
      have e := eq_neg_of_add_eq_zero_right zero.2
      have : z.val = (2 / (1 - c z))⁻¹ • ((2 / (1 - c z)) • z.val) := by
        rw [smul_smul, inv_mul_cancel₀ nz, one_smul]
      rw [this, e, smul_neg, smul_smul, neg_smul]
      congr 2; field_simp
  · intro y b
    cases b
    · obtain ⟨x, hx, one⟩ := tight_nonempty dp (h.1.tight_span y.property.1)
      exact ⟨⟨⟨x, hx⟩, by simpa [turn] using table_one.2 one⟩⟩
    · obtain ⟨x, hx, e⟩ := att y
      exact ⟨⟨⟨x, hx⟩, by simpa [turn] using table_neg.2 (by rw [e]; exact (lt y).ne)⟩⟩
  · let L : (ℝ × Space d) →ₗ[ℝ] (Vertex K → ℝ) :=
      { toFun := fun w x => w.1 + w.2 ⬝ᵥ (x.val - o)
        map_add' := fun a b => funext fun x => by
          change a.1 + b.1 + (a.2 + b.2) ⬝ᵥ _ = (a.1 + _) + (b.1 + _)
          rw [add_dotProduct]; ring
        map_smul' := fun r a => funext fun x => by
          change r * a.1 + (r • a.2) ⬝ᵥ _ = r * (a.1 + _)
          rw [smul_dotProduct, smul_eq_mul]; ring }
    have inj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      obtain ⟨a, b⟩ := h.1.vanish ho (u := w.2) (t := w.1) fun x hx => congrFun hw ⟨x, hx⟩
      exact Prod.ext a b
    let e : Option (Direction K o) → ℝ × Space d := fun j =>
      j.elim (1, 0) fun y => (-(1 + c y) / (1 - c y), (2 / (1 - c y)) • y.val)
    rw [rank_of_span (Slab.augment (Polytope.table K o)) L inj e ?_ ?_, finrank_prod, finrank_self,
      finrank_fin_fun, add_comm]
    · rintro (_ | y)
      · funext x
        change (1 : ℝ) + (0 : Space d) ⬝ᵥ _ = 1
        rw [zero_dotProduct, add_zero]
      · funext x
        change -(1 + c y) / (1 - c y) + ((2 / (1 - c y)) • y.val) ⬝ᵥ (x.val - o) =
          Polytope.table K o x y
        rw [form, smul_dotProduct, smul_eq_mul, add_comm]
    · set U := Submodule.span ℝ (range e)
      have one : ((1, 0) : ℝ × Space d) ∈ U := Submodule.subset_span ⟨none, rfl⟩
      have dir : ∀ y : Direction K o, ((0, y.val) : ℝ × Space d) ∈ U := by
        intro y
        have my : ((-(1 + c y) / (1 - c y), (2 / (1 - c y)) • y.val) : ℝ × Space d) ∈ U :=
          Submodule.subset_span ⟨some y, rfl⟩
        have := U.smul_mem (2 / (1 - c y))⁻¹
          (U.sub_mem my (U.smul_mem (-(1 + c y) / (1 - c y)) one))
        convert this using 1
        refine Prod.ext ?_ ?_
        · simp
        · change y.val = (2 / (1 - c y))⁻¹ • ((2 / (1 - c y)) • y.val - _ • (0 : Space d))
          rw [smul_zero, sub_zero, smul_smul, inv_mul_cancel₀ (div_ne_zero two_ne_zero (ne y)),
            one_smul]
      have sec : ∀ w : Space d, ((0, w) : ℝ × Space d) ∈ U := by
        have : Submodule.span ℝ (range fun y : Direction K o => y.val) ≤
            U.comap (LinearMap.inr ℝ ℝ (Space d)) := by
          rw [Submodule.span_le]; rintro _ ⟨y, rfl⟩; exact dir y
        rw [spanD] at this
        exact fun w => this (trivial : w ∈ (⊤ : Submodule ℝ (Space d)))
      rw [eq_top_iff]
      rintro ⟨t, w⟩ -
      have := U.add_mem (U.smul_mem t one) (sec w)
      simpa using this
  · intro y hy b
    obtain ⟨z, hz, m⟩ := (Finset.mem_filter.1 hy).2
    have aux : ∀ (n : Space d), n ∈ normals K o →
        (∀ x : Vertex K, Polytope.table K o x y = turn b 1 ↔ n ⬝ᵥ (x.val - o) = 1) →
        (Slab.face (Polytope.table K o) y b).rank = d := by
      intro n hn iff
      refine side_rank (fun s : Slab.Side (Polytope.table K o) y b => s.val.val - o) n
        (fun s => (iff s.val).1 s.property) ?_ _ (fun y : Direction K o => y.val) spanD
        (fun y => 2 / (1 - c y)) (fun y => -(1 + c y) / (1 - c y))
        (fun y => div_ne_zero two_ne_zero (ne y)) (fun s j => form s.val j) y (turn b 1)
        (by cases b <;> norm_num [turn]) (fun s => s.property)
      rw [← h.1.tight_span hn]
      congr 1
      ext w; constructor
      · rintro ⟨s, rfl⟩
        exact ⟨s.val.val, s.val.property, (iff s.val).1 s.property, rfl⟩
      · rintro ⟨x, hx, one, rfl⟩
        exact ⟨⟨⟨x, hx⟩, (iff _).2 one⟩, rfl⟩
    cases b
    · exact aux y.val y.property.1 fun x => by simpa [turn] using table_one
    · refine aux z hz fun x => ?_
      rw [h.mate_value dp ho y.property.1 hz m x.property]
      simpa [turn] using table_neg

end SignProjection.Polytope
