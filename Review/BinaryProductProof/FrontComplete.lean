module

public import Review.BinaryProductProof.FrontCompleteType

@[expose] public section

/-! # Tight configurations are complete

If both numbers are those of the graph, then no function and no point can be added. At the end a
point is removed from a configuration with a triangle. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

variable {m : ℕ} {X : Type} {Φ : Set (X → ℝ)}

/-- An edge on some of the points is an edge. The map can be any map of points. -/
theorem graph_pull {ι Y : Type} {w : ι → ℤ} {z : ι → Y → ℝ} (h : X → Y) {i j : ι}
    (adj : (graph w fun i x => z i (h x)).Adj i j) : (graph w z).Adj i j := by
  refine ⟨adj.1, fun mem => adj.2 ?_⟩
  have mem' := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℝ ℝ h) mem
  rw [Submodule.map_span] at mem'
  refine Submodule.span_mono ?_ mem'
  rintro _ ⟨g, (rfl | ⟨k, rfl⟩) | ⟨k, l, ne, lt, rfl⟩, rfl⟩
  · exact .inl (.inl rfl)
  · exact .inl (.inr ⟨k, rfl⟩)
  · exact .inr ⟨k, l, ne, lt, rfl⟩

variable [Fintype X]

/-- Lemma 17 (a). -/
theorem TightAt.complete (c : Config m Φ) {φ : Fin m → X → ℝ} (f : Flag Φ φ) (t : TightAt Φ φ)
    {g : X → ℝ} (hg : g ∈ Submodule.span ℝ Φ) (bin : ∀ x, g x = 0 ∨ g x = 1) : g ∈ Φ := by
  let Ψ := Φ ∪ {g, 1 - g}
  have sub : Φ ⊆ Ψ := subset_union_left
  have span : Submodule.span ℝ Ψ = Submodule.span ℝ Φ := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono sub)
    rintro h (h' | rfl | h')
    · exact Submodule.subset_span h'
    · exact hg
    · rw [mem_singleton_iff.1 h']
      exact Submodule.sub_mem _ (Submodule.subset_span c.one) hg
  have c' : Config m Ψ := by
    refine ⟨?_, ?_, .inl c.zero, fun x x' h => c.sep x x' fun φ hφ => h φ (.inl hφ), ?_⟩
    · rintro h (h' | rfl | h') x
      · exact c.bin h h' x
      · exact bin x
      · rw [mem_singleton_iff.1 h']
        rcases bin x with e | e <;> simp [e]
    · rintro h (h' | rfl | h')
      · exact .inl (c.compl h h')
      · exact .inr (.inr rfl)
      · rw [mem_singleton_iff.1 h', sub_sub_cancel]; exact .inr (.inl rfl)
    · rw [span]; exact c.rank
  have f' : Flag Ψ φ := ⟨fun i => .inl (f.1 i), f.2⟩
  have := (c'.sizes f' (lex_weight m)).2
  have same := eq_of_subset_of_ncard_le sub (by rw [t.functions]; exact this) c'.finite
  rw [same]
  exact .inr (.inl rfl)

/-- Lemma 17 (b). A point of the space is a linear form with value one at the constant one. -/
theorem TightAt.point (c : Config m Φ) {φ : Fin m → X → ℝ} (f : Flag Φ φ) (t : TightAt Φ φ)
    (L : (X → ℝ) →ₗ[ℝ] ℝ) (one : L 1 = 1) (bin : ∀ g ∈ Φ, L g = 0 ∨ L g = 1) :
    ∃ x, ∀ g ∈ Φ, L g = g x := by
  by_contra no
  push Not at no
  -- one more point, where a function has the value of the form
  let E : (X → ℝ) →ₗ[ℝ] (Option X → ℝ) :=
    { toFun := fun g o => o.elim (L g) g
      map_add' := fun g h => funext fun o => by cases o <;> simp
      map_smul' := fun a g => funext fun o => by cases o <;> simp }
  have some : ∀ g x, E g (some x) = g x := fun _ _ => rfl
  have none : ∀ g, E g none = L g := fun _ => rfl
  have inj : Function.Injective E := fun g h e => funext fun x => congrFun e (Option.some x)
  have E1 : E 1 = 1 := funext fun o => by cases o <;> [exact one; rfl]
  have c' : Config m (E '' Φ) := by
    refine ⟨?_, ?_, ⟨0, c.zero, map_zero E⟩, fun x x' h => ?_, ?_⟩
    · rintro _ ⟨g, hg, rfl⟩ (_ | x)
      · exact bin g hg
      · exact c.bin g hg x
    · rintro _ ⟨g, hg, rfl⟩
      exact ⟨1 - g, c.compl g hg, by rw [map_sub, E1]⟩
    · have h : ∀ g ∈ Φ, E g x = E g x' := fun g hg => h _ ⟨g, hg, rfl⟩
      cases x with
      | none => cases x' with
        | none => rfl
        | some x' => obtain ⟨g, hg, ne⟩ := no x'; exact absurd (h g hg) ne
      | some x => cases x' with
        | none => obtain ⟨g, hg, ne⟩ := no x; exact absurd (h g hg).symm ne
        | some x' => rw [c.sep x x' h]
    · rw [← Submodule.map_span]
      exact (Submodule.finrank_map_le _ _).trans c.rank
  have f' : Flag (E '' Φ) (fun i => E (φ i)) := by
    obtain ⟨mem, p, q, hp, low, diag⟩ := f
    exact ⟨fun i => ⟨φ i, mem i, rfl⟩, p, fun i => q i, hp, low, diag⟩
  obtain ⟨points, functions⟩ := c'.sizes f' (lex_weight m)
  rw [ncard_image_of_injective _ inj, t.functions] at functions
  have sub : ∀ i j, (graph (lex m) φ).Adj i j → (graph (lex m) fun i => E (φ i)).Adj i j :=
    fun i j h => graph_pull (z := fun i => E (φ i)) Option.some h
  have eq := cl_graph_eq (G := (graph (lex m) fun i => E (φ i))ᶜ) (H := (graph (lex m) φ)ᶜ)
    (fun i j h => ⟨h.1, fun h' => h.2 (sub i j h')⟩) (by omega)
  rw [compl_inj_iff.1 eq, ← t.points, Fintype.card_option] at points
  omega

/-! ## Without one point -/

omit [Fintype X] in
/-- If a function that vanishes at all points but one is a combination, then the dimension is lower
without this point. -/
theorem Config.remove_config [Finite X] {Φ : Set (X → ℝ)} (c : Config (m+1) Φ) {r : X}
    (a : Apex Φ r) : Config m (trace Φ {x | x ≠ r}) where
  bin := by rintro _ ⟨g, hg, rfl⟩ x; exact c.bin g hg _
  compl := by rintro _ ⟨g, hg, rfl⟩; exact ⟨1 - g, c.compl g hg, rfl⟩
  zero := ⟨0, c.zero, rfl⟩
  sep x x' h := Subtype.ext (c.sep _ _ fun g hg => h _ ⟨g, hg, rfl⟩)
  rank := by
    have := trace_rank a (fun e => by have := congrFun e r; simp at this)
      (S := {x | x ≠ r}) fun x hx => Pi.single_eq_of_ne hx _
    have := c.rank
    omega

/-- A triangle without one point: one of the functions is left out. -/
theorem Config.remove_flag (c : Config (m+1) Φ) {φ : Fin (m+1) → X → ℝ} (f : Flag Φ φ) (r : X) :
    ∃ j : Fin (m+1), Flag (trace Φ {x | x ≠ r}) (fun i x => φ (j.succAbove i) x.val) := by
  obtain ⟨mem, p, q, hp, low, diag⟩ := id f
  have mem' : ∀ j i, (fun x : {x | x ≠ r} => φ (Fin.succAbove j i) x.val) ∈ trace Φ {x | x ≠ r} :=
    fun j i => ⟨_, mem _, rfl⟩
  by_cases rp : r = p
  · -- the last point of the triangle takes the place of the origin
    subst rp
    refine ⟨Fin.last m, mem' _, ⟨q (Fin.last m), fun e => ?_⟩, fun i => ⟨q i.castSucc, fun e => ?_⟩,
      fun i => ?_, fun i j h => ?_, fun i => ?_⟩
    · have := diag (Fin.last m); rw [e, hp] at this; exact zero_ne_one this
    · have := diag i.castSucc; rw [e, hp] at this; exact zero_ne_one this
    · rw [Fin.succAbove_last]; exact low _ _ (Fin.castSucc_lt_last i)
    · rw [Fin.succAbove_last]; exact low _ _ (Fin.castSucc_lt_castSucc_iff.2 h)
    · rw [Fin.succAbove_last]; exact diag _
  · have ex : ∃ j, φ j r = 1 := by
      by_contra none
      push Not at none
      exact rp (c.flag_sep f fun i => by
        rw [hp, (c.bin _ (mem i) r).resolve_right (none i)])
    obtain ⟨j, hj, first⟩ : ∃ j, φ j r = 1 ∧ ∀ i < j, φ i r = 0 := by
      obtain ⟨j, hj, min⟩ := WellFounded.has_min wellFounded_lt {j | φ j r = 1} ex
      exact ⟨j, hj, fun i lt => (c.bin _ (mem i) r).resolve_right fun e => min i e lt⟩
    have away : ∀ i, q (j.succAbove i) ≠ r := by
      intro i e
      rcases lt_or_gt_of_ne (Fin.succAbove_ne j i) with h | h
      · have := diag (j.succAbove i)
        rw [e, first _ h] at this
        exact zero_ne_one this
      · have := low _ _ h
        rw [e, hj] at this
        exact one_ne_zero this
    exact ⟨j, mem' j, ⟨p, Ne.symm rp⟩, fun i => ⟨q (j.succAbove i), away i⟩, fun i => hp _,
      fun i i' h => low _ _ (Fin.strictMono_succAbove j h), fun i => diag _⟩

/-- Lemma 20. -/
theorem Config.remove (c : Config (m+1) Φ) {φ : Fin (m+1) → X → ℝ} (f : Flag Φ φ) {r : X}
    (_a : Apex Φ r) : ∃ ψ : Fin m → {x | x ≠ r} → ℝ, Flag (trace Φ {x | x ≠ r}) ψ := by
  obtain ⟨j, h⟩ := c.remove_flag f r
  exact ⟨_, h⟩

end SignProjection.Front
