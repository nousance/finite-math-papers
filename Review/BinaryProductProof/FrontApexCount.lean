module

public import Review.BinaryProductProof.FrontComplete

@[expose] public section

/-! # An apex from a count of dimensions

In the first half a threshold graph with a vertex whose only neighbour is the first vertex. In the
second half a set of points at which every combination that is constant on `R` has one value. If
only few points of the cut are outside of it, one of them is an apex. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

/-! ## Isolated vertices of a threshold graph -/

section Graphs
variable {V : Type} [Fintype V]

theorem Threshold.nested {G : SimpleGraph V} (t : Threshold G) : Nested G := by
  obtain ⟨e, U, inj, h⟩ := threshold_iff.1 t
  have key : ∀ u w, e u < e w → (∀ v, v ≠ w → G.Adj u v → G.Adj w v) ∨
      ∀ v, v ≠ u → G.Adj w v → G.Adj u v := by
    intro u w lt
    by_cases mem : w ∈ U
    · refine .inl fun v ne adj => ?_
      rcases lt_or_gt_of_ne (inj.ne ne) with g | g
      · exact ((h v w g).2 mem).symm
      · exact (h w v g).2 ((h u v (lt.trans g)).1 adj)
    · refine .inr fun v _ adj => ?_
      rcases lt_or_gt_of_ne (inj.ne adj.ne) with g | g
      · exact (h u v (lt.trans g)).2 ((h w v g).1 adj)
      · exact absurd ((h v w g).1 adj.symm) mem
  intro u w
  rcases lt_trichotomy (e u) (e w) with g | g | g
  · exact key u w g
  · rw [inj g]; exact .inl fun _ _ h => h
  · exact (key w u g).symm

omit [Fintype V] in
/-- Isolated vertices add one clique each. -/
theorem cl_isolated (G : SimpleGraph V) {A S T : Finset V} (hA : ∀ v, v ∈ A ↔ v ∈ S ∨ v ∈ T)
    (disj : Disjoint S T) (iso : ∀ v ∈ T, ∀ w, ¬ G.Adj v w) : cl G A = cl G S + T.card := by
  rw [show A = S ∪ T by ext v; rw [hA, Finset.mem_union]]
  clear hA
  induction T using Finset.induction_on with
  | empty => simp
  | insert v T hv ih =>
    rw [Finset.disjoint_insert_right] at disj
    rw [Finset.union_insert, cl_apart G (by simp [disj.1, hv]) fun w _ =>
      iso v (Finset.mem_insert_self _ _) w, ih disj.2 fun w hw => iso w (Finset.mem_insert_of_mem hw),
      Finset.card_insert_of_notMem hv, add_assoc]
end Graphs

/-- (counts), l. 896: if a neighbour of the vertex `0` has no other neighbour, then the vertices that
are not adjacent to `0` are isolated. -/
theorem cl_rest {m : ℕ} {G : SimpleGraph (Fin (m+1))} (t : Threshold G) {N : Finset (Fin m)}
    (hN : ∀ l, l ∈ N ↔ G.Adj 0 l.succ) {a : Fin m} (ha : a ∈ N)
    (alone : ∀ k, ¬ (G.comap Fin.succ).Adj a k) :
    cl (G.comap Fin.succ) Finset.univ = cl (G.comap Fin.succ) N + Nᶜ.card := by
  refine cl_isolated _ (fun v => ⟨fun _ => ?_, fun _ => Finset.mem_univ v⟩)
    (Finset.disjoint_left.2 fun v h h' => Finset.mem_compl.1 h' h) fun l hl k adj => ?_
  · rw [Finset.mem_compl]; exact em _
  have hl : l ∉ N := Finset.mem_compl.1 hl
  rcases t.nested a.succ l.succ with g | g
  · exact hl ((hN l).2 (g 0 (Fin.succ_ne_zero l).symm ((hN a).1 ha).symm).symm)
  · refine alone k (g k.succ (fun e => ?_) adj)
    have e : k = a := Fin.succ_injective m e
    rw [e] at adj
    exact alone l adj.symm

/-! ## The count of dimensions -/

variable {m : ℕ} {X : Type} [Fintype X] {Φ : Set (X → ℝ)}

omit [Fintype X] in
/-- A combination that is an indicator on the cut and constant on `R` gives an apex. -/
theorem apex_of (c : Config (m+1) Φ) {φ : Fin (m+1) → X → ℝ} (f : Flag Φ φ) {g : X → ℝ}
    (hg : g ∈ Submodule.span ℝ Φ) {s : ℝ} (const : ∀ x, φ 0 x = 1 → g x = s) {r : X}
    (hr : φ 0 r = 0) (one : g r = 1) (rest : ∀ x, φ 0 x = 0 → x ≠ r → g x = 0) : Apex Φ r := by
  have : (Pi.single r 1 : X → ℝ) = g - s • φ 0 := by
    funext x
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases e : x = r
    · rw [e, hr, one, Pi.single_eq_same]; ring
    · rw [Pi.single_eq_of_ne e]
      rcases c.bin _ (f.1 0) x with z | z
      · rw [rest x z e, z]; ring
      · rw [const x z, z]; ring
  rw [Apex, this]
  exact Submodule.sub_mem _ hg (Submodule.smul_mem _ _ (Submodule.subset_span (f.1 0)))

/-- The last step in the proof of Proposition 21. -/
theorem apex_of_count (c : Config (m+1) Φ) {φ : Fin (m+1) → X → ℝ} (f : Flag Φ φ) {ρ : X}
    {Y : Finset X} (hY : ∀ y ∈ Y, φ 0 y = 0) (hρ : φ 0 ρ = 0)
    (same : ∀ x, φ 0 x = 0 → x ∉ Y → ∀ g ∈ Submodule.span ℝ Φ,
      (∃ s, ∀ y, φ 0 y = 1 → g y = s) → g x = g ρ)
    (count : Y.card + (directions φ).card ≤ m) (few : (directions φ).card < m) :
    ∃ r, Apex Φ r := by
  let R := {x : X | φ 0 x = 1}
  let V := Submodule.span ℝ Φ
  let W := (R → ℝ) ⧸ Submodule.span ℝ {(1 : R → ℝ)}
  -- functions on `R` modulo the constants
  let T : (X → ℝ) →ₗ[ℝ] W :=
    (Submodule.mkQ _).comp (LinearMap.funLeft ℝ ℝ (Subtype.val : R → X))
  have ker : ∀ g, T g = 0 ↔ ∃ s : ℝ, ∀ x, φ 0 x = 1 → g x = s := by
    intro g
    change Submodule.Quotient.mk (p := Submodule.span ℝ {(1 : R → ℝ)}) (fun x : R => g x.val) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨s, fun x hx => by simpa using (congrFun hs ⟨x, hx⟩).symm⟩
    · rintro ⟨s, hs⟩
      exact ⟨s, funext fun x => by simpa using (hs x.val x.property).symm⟩
  let U := Submodule.span ℝ (((directions φ).image fun l => T (φ l.succ) : Finset W) : Set W)
  have rankU : finrank ℝ U ≤ (directions φ).card :=
    (finrank_span_finset_le_card _).trans Finset.card_image_le
  have mem : ∀ l : Fin m, T (φ l.succ) ∈ U := by
    intro l
    induction l using WellFoundedLT.induction with
    | _ l ih =>
      by_cases hl : l ∈ directions φ
      · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, hl, rfl⟩))
      · have h := not_not.1 fun no => hl (Finset.mem_filter.2 ⟨Finset.mem_univ l, no⟩)
        have h := Submodule.mem_map_of_mem (f := Submodule.mkQ (Submodule.span ℝ {(1 : R → ℝ)})) h
        rw [Submodule.map_span] at h
        refine Submodule.span_le.2 ?_ h
        rintro _ ⟨g, rfl | ⟨j, hj, rfl⟩, rfl⟩
        · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2
            (Submodule.mem_span_singleton_self _)]
          exact Submodule.zero_mem _
        · exact ih j hj
  have into : ∀ g ∈ V, T g ∈ U := by
    intro g hg
    have hg : g ∈ Submodule.span ℝ (insert 1 (range φ)) := by rw [(c.basis f).2]; exact hg
    have h := Submodule.mem_map_of_mem (f := T) hg
    rw [Submodule.map_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨g, rfl | ⟨k, rfl⟩, rfl⟩
    · rw [(ker 1).2 ⟨1, fun _ _ => rfl⟩]; exact Submodule.zero_mem _
    · refine Fin.cases ?_ mem k
      rw [(ker (φ 0)).2 ⟨1, fun x hx => hx⟩]; exact Submodule.zero_mem _
  let M : V →ₗ[ℝ] U × ℝ × (Y → ℝ) := ((T.domRestrict V).codRestrict U fun g => into g.val g.property).prod
    (((LinearMap.proj ρ).comp V.subtype).prod
      ((LinearMap.funLeft ℝ ℝ (Subtype.val : Y → X)).comp V.subtype))
  have value : ∀ g : V, M g = 0 → (∃ s, ∀ x, φ 0 x = 1 → g.val x = s) ∧ ∀ x, φ 0 x = 0 → g.val x = 0 := by
    intro g hg
    have h1 : T g.val = 0 := congrArg (fun v => (v.1 : W)) hg
    have h2 : g.val ρ = 0 := congrArg (fun v => v.2.1) hg
    have h3 : ∀ y : Y, g.val y.val = 0 := fun y => congrFun (congrArg (fun v => v.2.2) hg) y
    have const := (ker g.val).1 h1
    refine ⟨const, fun x hx => ?_⟩
    by_cases hy : x ∈ Y
    · exact h3 ⟨x, hy⟩
    · rw [same x hx hy g.val g.property const, h2]
  have rankV : finrank ℝ V = m+2 := by
    have := finrank_span_eq_card (flag_independent f)
    rwa [Fin.range_cons, (c.basis f).2, Fintype.card_fin] at this
  have rankK : finrank ℝ (LinearMap.ker M) ≤ 1 := by
    let z : V := ⟨φ 0, Submodule.subset_span (f.1 0)⟩
    have hz : M z = 0 := by
      refine Prod.ext (Subtype.ext ((ker (φ 0)).2 ⟨1, fun x hx => hx⟩)) (Prod.ext ?_ ?_)
      · exact hρ
      · exact funext fun y => hY y.val y.property
    refine finrank_le_one (⟨z, hz⟩ : LinearMap.ker M) fun g => ?_
    obtain ⟨-, zero⟩ := value g.val g.property
    obtain ⟨s, hs⟩ := c.kernel f g.val.property zero
    exact ⟨s, Subtype.ext (Subtype.ext hs.symm)⟩
  have sum := LinearMap.finrank_range_add_finrank_ker M
  rw [rankV] at sum
  have rankC : finrank ℝ (U × ℝ × (Y → ℝ)) = finrank ℝ U + (1 + Y.card) := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_self, finrank_fintype_fun_eq_card,
      Fintype.card_coe]
  have le := Submodule.finrank_le (LinearMap.range M)
  have onto : LinearMap.range M = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  obtain ⟨r, hr⟩ : Y.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨g, hg⟩ := LinearMap.range_eq_top.1 onto (0, 0, Pi.single ⟨r, hr⟩ 1)
  have h1 : T g.val = 0 := congrArg (fun v => (v.1 : W)) hg
  have h2 : g.val ρ = 0 := congrArg (fun v => v.2.1) hg
  have h3 : ∀ y : Y, g.val y.val = (Pi.single ⟨r, hr⟩ 1 : Y → ℝ) y := fun y =>
    congrFun (congrArg (fun v => v.2.2) hg) y
  obtain ⟨s, hs⟩ := (ker g.val).1 h1
  refine ⟨r, apex_of c f g.property hs (hY r hr) (by rw [h3 ⟨r, hr⟩, Pi.single_eq_same]) ?_⟩
  intro x hx ne
  by_cases hy : x ∈ Y
  · rw [h3 ⟨x, hy⟩, Pi.single_eq_of_ne fun e => ne (congrArg Subtype.val e)]
  · rw [same x hx hy g.val g.property ⟨s, hs⟩, h2]

end SignProjection.Front
