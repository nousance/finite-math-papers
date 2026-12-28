module

public import Review.BinaryProductProof.FrontComplete

@[expose] public section

/-! # Points and functions exchanged

The functions that vanish at a point `p` of a configuration become points, and the points become
functions. A triangle at `p` is numbered backwards. If the graph of a triangle has no isolated
vertex and the sizes are a pair in `F_m`, then the graph of the reversed triangle has one. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

variable {m : ℕ} {X : Type} {Φ : Set (X → ℝ)}

/-- The functions that vanish at `p`. -/
abbrev At (Φ : Set (X → ℝ)) (p : X) := {φ : X → ℝ | φ ∈ Φ ∧ φ p = 0}

section
variable [Fintype X]

theorem dual_config (c : Config m Φ) {φ : Fin m → X → ℝ} (mem : ∀ i, φ i ∈ Φ) {p : X}
    {q : Fin m → X} (hp : ∀ i, φ i p = 0) (low : ∀ i j, j < i → φ j (q i) = 0)
    (diag : ∀ i, φ i (q i) = 1) : Config m (dual Φ p) where
  bin := by
    rintro _ ⟨x, rfl | rfl⟩ φ
    · exact c.bin _ φ.property.1 x
    · rcases c.bin _ φ.property.1 x with e | e <;> simp [e]
  compl := by
    rintro _ ⟨x, rfl | rfl⟩
    · exact ⟨x, .inr rfl⟩
    · exact ⟨x, .inl (by funext φ; simp)⟩
  zero := ⟨p, .inl (funext fun φ => φ.property.2.symm)⟩
  sep φ ψ h := Subtype.ext (funext fun x => h _ ⟨x, .inl rfl⟩)
  rank := by
    obtain ⟨C, -, -, eval⟩ := c.coordinates mem hp low diag
    let b : Fin (m+1) → At Φ p → ℝ := Fin.cons 1 fun l φ => φ.val (q l)
    have one : (1 : At Φ p → ℝ) ∈ Submodule.span ℝ (range b) := Submodule.subset_span ⟨0, rfl⟩
    have point : ∀ x, (fun φ : At Φ p => φ.val x) ∈ Submodule.span ℝ (range b) := fun x => by
      have : (fun ψ : At Φ p => ψ.val x) = ∑ l, (∑ k, C k l * φ k x) • b (Fin.succ l) := by
        funext ψ
        rw [Finset.sum_apply, eval ψ.val (Submodule.subset_span ψ.property.1) ψ.property.2 x,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rfl
      rw [this]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨l.succ, rfl⟩)
    have le : Submodule.span ℝ (dual Φ p) ≤ Submodule.span ℝ (range b) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, rfl | rfl⟩
      · exact point x
      · exact Submodule.sub_mem _ one (point x)
    have fin : FiniteDimensional ℝ (Submodule.span ℝ (range b)) :=
      FiniteDimensional.span_of_finite ℝ (finite_range b)
    refine (Submodule.finrank_mono le).trans ?_
    simpa [Set.finrank] using finrank_range_le_card (R := ℝ) b

omit [Fintype X] in
/-- The triangle backwards. -/
theorem dual_flag (c : Config m Φ) {φ : Fin m → X → ℝ} (mem : ∀ i, φ i ∈ Φ) {p : X}
    {q : Fin m → X} (hp : ∀ i, φ i p = 0) (low : ∀ i j, j < i → φ j (q i) = 0)
    (diag : ∀ i, φ i (q i) = 1) :
    Flag (dual Φ p) fun i (ψ : At Φ p) => ψ.val (q i.rev) :=
  ⟨fun i => ⟨q i.rev, .inl rfl⟩, ⟨0, c.zero, rfl⟩, fun i => ⟨φ i.rev, mem _, hp _⟩,
    fun _ => rfl, fun _ _ h => low _ _ (Fin.rev_lt_rev.2 h), fun _ => diag _⟩

theorem dual_ncard (c : Config m Φ) (p : X) : (dual Φ p).ncard = 2 * Fintype.card X := by
  let f : X → At Φ p → ℝ := fun x φ => φ.val x
  have inj : Function.Injective f := fun x x' h => c.sep x x' fun g hg => by
    rcases c.bin g hg p with e | e
    · exact congrFun h ⟨g, hg, e⟩
    · have := congrFun h ⟨1 - g, c.compl g hg, by simp [e]⟩
      simpa [f] using this
  have eq : dual Φ p = range f ∪ range fun x => 1 - f x := by
    ext g
    constructor
    · rintro ⟨x, rfl | rfl⟩
      · exact .inl ⟨x, rfl⟩
      · exact .inr ⟨x, rfl⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact ⟨x, .inl rfl⟩
      · exact ⟨x, .inr rfl⟩
  have disj : Disjoint (range f) (range fun x => 1 - f x) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨x', h⟩
    have := congrFun h ⟨0, c.zero, rfl⟩
    simp [f] at this
  have inj' : Function.Injective fun x => 1 - f x := fun x x' h => inj (sub_right_injective h)
  have card : ∀ {g : X → At Φ p → ℝ}, Function.Injective g → (range g).ncard = Fintype.card X :=
    fun h => by
      rw [← image_univ, ncard_image_of_injective _ h, ncard_univ, Nat.card_eq_fintype_card]
  rw [eq, ncard_union_eq disj (finite_range _) (finite_range _), card inj, card inj']
  ring

/-- Lemma 10 for a configuration and its dual. -/
theorem Config.dual_graph (c : Config m Φ) {φ : Fin m → X → ℝ} (mem : ∀ i, φ i ∈ Φ) {p : X}
    {q : Fin m → X} (hp : ∀ i, φ i p = 0) (low : ∀ i j, j < i → φ j (q i) = 0)
    (diag : ∀ i, φ i (q i) = 1) {w : Fin m → ℤ} (hw : Weight w) (i j : Fin m) :
    ¬ ((graph w φ).Adj i j ∧ (graph (-w) fun i (ψ : At Φ p) => ψ.val (q i)).Adj i j) := by
  obtain ⟨C, upper, one, eval⟩ := c.coordinates mem hp low diag
  have fin : (At Φ p).Finite := c.finite.subset fun φ h => h.1
  let _ : Fintype (At Φ p) := fin.fintype
  exact two_orders (M := fun x (ψ : At Φ p) => ψ.val x)
    (fun x ψ => congrFun (c.mul_self ψ.property.1) x) (fun i => c.mul_self (mem i))
    (fun i => funext fun ψ => congrFun (c.mul_self ψ.property.1) (q i)) upper one
    (fun x ψ => eval ψ.val (Submodule.subset_span ψ.property.1) ψ.property.2 x) hw i j
end

/-! ## Numbering backwards -/

theorem lex_rev (i : Fin m) : lex m i = (-colex m) i.rev := by
  simp only [lex, Pi.neg_apply, colex, Fin.val_rev]
  congr 2
  omega

theorem graph_rev {Y : Type} (z : Fin m → Y → ℝ) :
    graph (lex m) (fun i => z i.rev) = (graph (-colex m) z).comap Fin.rev := by
  ext i j
  have set : ({1} ∪ range (fun i : Fin m => z i.rev) ∪ {f | ∃ k l : Fin m, k ≠ l ∧
      lex m k + lex m l < lex m i + lex m j ∧ f = z k.rev * z l.rev} : Set (Y → ℝ)) =
      {1} ∪ range z ∪ {f | ∃ k l : Fin m, k ≠ l ∧ (-colex m) k + (-colex m) l <
        (-colex m) i.rev + (-colex m) j.rev ∧ f = z k * z l} := by
    congr 1
    · congr 1
      exact (Fin.rev_surjective).range_comp z
    · ext f
      constructor
      · rintro ⟨k, l, ne, lt, rfl⟩
        exact ⟨k.rev, l.rev, fun h => ne (Fin.rev_injective h), by simpa only [lex_rev] using lt,
          rfl⟩
      · rintro ⟨k, l, ne, lt, rfl⟩
        refine ⟨k.rev, l.rev, fun h => ne (Fin.rev_injective h), ?_, by simp⟩
        simpa only [lex_rev, Fin.rev_rev] using lt
  change (i ≠ j ∧ _ ∉ Submodule.span ℝ _) ↔ (i.rev ≠ j.rev ∧ _ ∉ Submodule.span ℝ _)
  rw [set, Fin.rev_injective.ne_iff]

/-! ## The other side has an isolated vertex -/

/-- A threshold graph with a vertex has an isolated vertex, or its complement has one. -/
theorem Threshold.isolated {V : Type} [Fintype V] {G : SimpleGraph V} (t : Threshold G)
    (pos : 0 < Fintype.card V) : Isolated G ∨ Isolated Gᶜ := by
  obtain ⟨e, U, h⟩ := t
  let v := e.symm ⟨Fintype.card V - 1, by omega⟩
  have ev : e v = ⟨Fintype.card V - 1, by omega⟩ := e.apply_symm_apply _
  have last : ∀ w, w ≠ v → e w < e v := fun w ne => by
    refine lt_of_le_of_ne ?_ fun h => ne (e.injective h)
    rw [ev]; exact Nat.le_sub_one_of_lt (e w).isLt
  by_cases hU : e v ∈ U
  · refine .inr ⟨v, fun w a => a.2 ?_⟩
    exact ((h w v (last w a.1.symm)).2 hU).symm
  · refine .inl ⟨v, fun w a => hU ?_⟩
    exact (h w v (last w a.ne.symm)).1 a.symm

/-- If the sizes are a pair in `F_m` and the graph of the triangle has no isolated vertex, then
the graph of the reversed triangle has one. -/
theorem dual_isolated [Fintype X] (c : Config m Φ) {φ : Fin m → X → ℝ} (mem : ∀ i, φ i ∈ Φ)
    {p : X} {q : Fin m → X} (hp : ∀ i, φ i p = 0) (low : ∀ i j, j < i → φ j (q i) = 0)
    (diag : ∀ i, φ i (q i) = 1) {b : ℕ} (hb : Φ.ncard = 2*b)
    (h : (Fintype.card X, b) ∈ front m) (pos : 0 < m) (no : ¬ Isolated (graph (lex m) φ)) :
    Isolated (graph (lex m) fun i (ψ : At Φ p) => ψ.val (q i.rev)) := by
  have f : Flag Φ φ := ⟨mem, p, q, hp, low, diag⟩
  -- the two orders have equality in both bounds
  have equal : ∀ {w : Fin m → ℤ}, Weight w → Fintype.card X = cl (graph w φ) Finset.univ ∧
      b = cl (graph w φ)ᶜ Finset.univ ∧ Threshold (graph w φ) := by
    intro w hw
    obtain ⟨points, functions⟩ := c.sizes f hw
    rw [hb] at functions
    have below := graph_below (graph w φ)
    rw [Fintype.card_fin] at below
    have eq := antichain h ⟨points, Nat.le_of_mul_le_mul_left functions two_pos⟩ below
    obtain ⟨e1, e2⟩ := Prod.mk.inj eq
    refine ⟨e1.symm, e2.symm, graph_threshold _ ?_⟩
    rw [Fintype.card_fin, eq]; exact h
  obtain ⟨e, -, t⟩ := equal (lex_weight m)
  obtain ⟨e', eb, t'⟩ := equal (colex_weight m)
  have no' : ¬ Isolated (graph (colex m) φ) := fun iso =>
    no ((same_type c f f (lex_weight m) (colex_weight m) e e' t t').2 iso)
  obtain ⟨v, hv⟩ := (t'.isolated (by rwa [Fintype.card_fin])).resolve_left no'
  -- the graph of the dual for the reverse order is the complement
  have fin : (At Φ p).Finite := c.finite.subset fun φ h => h.1
  let _ : Fintype (At Φ p) := fin.fintype
  let z : Fin m → At Φ p → ℝ := fun i ψ => ψ.val (q i)
  have disj := c.dual_graph mem hp low diag (colex_weight m)
  have d := dual_config c mem hp low diag
  have g := dual_flag c mem hp low diag
  have card : Fintype.card (At Φ p) = b := by
    have := c.half p
    rw [hb, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at this
    exact (Nat.eq_of_mul_eq_mul_left two_pos this).symm
  have binz : ∀ i, z i * z i = z i := fun i =>
    funext fun ψ => congrFun (c.mul_self ψ.property.1) (q i)
  have sepz : ∀ ψ ψ' : At Φ p, (∀ i, z i ψ = z i ψ') → ψ = ψ' := fun ψ ψ' e =>
    d.flag_sep g fun i => e i.rev
  have many : cl (graph (colex m) φ)ᶜ Finset.univ ≤ cl (graph (-colex m) z) Finset.univ := by
    rw [← eb, ← card]
    exact card_le binz sepz (N := Finset.univ) (fun i h => absurd (Finset.mem_univ i) h)
      fun i _ j _ h => h
  have same : graph (-colex m) z = (graph (colex m) φ)ᶜ :=
    cl_graph_eq (fun i j a => ⟨a.1, fun a' => disj i j ⟨a', a⟩⟩) many
  change Isolated (graph (lex m) fun i => z i.rev)
  rw [graph_rev, same]
  exact ⟨v.rev, fun w a => hv w.rev (by simpa using a)⟩

end SignProjection.Front
