module

public import Review.BinaryProductProof.FrontApexCoset
public import Review.BinaryProductProof.FrontApexCount

@[expose] public section

/-! # An apex

If a configuration is tight for every triangle and the graphs have an isolated vertex, then the
indicator of one of the points is a combination of the functions. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

variable {m : ℕ} {X : Type} [Fintype X] {Φ : Set (X → ℝ)}

/-- The indicator of a point. As a definition it has one instance of decidable equality. -/
def indicator {X : Type} (r : X) : X → ℝ := Pi.single r 1

omit [Fintype X] in
theorem indicator_self (r : X) : indicator r r = 1 := Pi.single_eq_same r 1
omit [Fintype X] in
theorem indicator_ne {r x : X} (h : x ≠ r) : indicator r x = 0 := Pi.single_eq_of_ne h 1
omit [Fintype X] in
theorem apex_iff {r : X} : Apex Φ r ↔ indicator r ∈ Submodule.span ℝ Φ := Iff.rfl

theorem Config.card_split (c : Config m Φ) {φ : X → ℝ} (h : φ ∈ Φ) :
    Fintype.card X = Fintype.card {x | φ x = 0} + Fintype.card {x | φ x = 1} := by
  have h1 := Fintype.card_subtype_compl fun x => φ x = 0
  have h2 := Fintype.card_subtype_le fun x => φ x = 0
  have h3 : Fintype.card {x | φ x = 1} = Fintype.card {x // ¬ φ x = 0} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    rcases c.bin _ h x with e | e <;> simp [e]
  change _ = Fintype.card {x // φ x = 0} + _
  omega

/-- No neighbour of the first vertex: there is one point where the first function is one. -/
theorem Tight.apex_first (t : Tight (m+1) Φ) {φ : Fin (m+1) → X → ℝ} (f : Flag Φ φ)
    (iso : ∀ w, ¬ (graph (lex (m+1)) φ).Adj 0 w) : ∃ r, Apex Φ r := by
  obtain ⟨-, -, card, -⟩ := (t.tight φ f).cut t.toConfig f
  rw [Finset.filter_false_of_mem fun w _ => iso w, cl_empty, Fintype.card_eq_one_iff] at card
  obtain ⟨r, hr⟩ := card
  refine ⟨r.val, ?_⟩
  have : (Pi.single r.val 1 : X → ℝ) = φ 0 := by
    funext x
    by_cases e : x = r.val
    · rw [e, Pi.single_eq_same]; exact r.property.symm
    · rw [Pi.single_eq_of_ne e]
      exact ((t.bin _ (f.1 0) x).resolve_right fun h => e (congrArg Subtype.val (hr ⟨x, h⟩))).symm
  rw [Apex, this]
  exact Submodule.subset_span (f.1 0)

/-- The step of the induction, when the isolated vertex is not the first one. -/
theorem Tight.apex_step (ih : ∀ {X : Type} [Fintype X] {Φ : Set (X → ℝ)}, Tight (m+1) Φ →
      ∀ {φ : Fin (m+1) → X → ℝ}, Flag Φ φ → Isolated (graph (lex (m+1)) φ) → ∃ r, Apex Φ r)
    (t : Tight (m+2) Φ) {φ : Fin (m+2) → X → ℝ} (f : Flag Φ φ) {l : Fin (m+1)}
    (iso : ∀ w, ¬ (graph (lex (m+2)) φ).Adj l.succ w) : ∃ r, Apex Φ r := by
  have c := t.toConfig
  let S := {x : X | φ 0 x = 0}
  obtain ⟨t₁, e₁, -, -⟩ := (t.tight φ f).cut c f
  have t' : Tight (m+1) (trace Φ S) := t.cut f
  have c' := t'.toConfig
  -- an apex `ρ` of the cut, and a function `h` with its indicator as restriction
  obtain ⟨ρ, hρ⟩ := ih t' f.cut ⟨l, fun w h => iso w.succ (by rw [e₁] at h; exact h)⟩
  have mem : (indicator ρ : S → ℝ) ∈ trace Φ S := t₁.complete c' f.cut (apex_iff.1 hρ) fun x => by
    by_cases e : x = ρ
    · right; rw [e, indicator_self]
    · left; rw [indicator_ne e]
  obtain ⟨h, hh, eq⟩ := id mem
  have val : ∀ x : S, h x.val = indicator ρ x := fun x => congrFun eq x
  have one : h ρ.val = 1 := by rw [val, indicator_self]
  have rest : ∀ x, φ 0 x = 0 → x ≠ ρ.val → h x = 0 := fun x hx ne => by
    rw [val ⟨x, hx⟩, indicator_ne fun e => ne (congrArg Subtype.val e)]
  by_cases const : ∃ s, ∀ x, φ 0 x = 1 → h x = s
  · obtain ⟨s, hs⟩ := const
    exact ⟨ρ.val, apex_of c f (Submodule.subset_span hh) hs ρ.property one rest⟩
  obtain ⟨a, b, ha, hb, ha', hb'⟩ : ∃ a b, φ 0 a = 1 ∧ φ 0 b = 1 ∧ h a = 1 ∧ h b = 0 := by
    by_contra no
    push Not at no
    by_cases ex : ∃ a, φ 0 a = 1 ∧ h a = 1
    · obtain ⟨a, ha, ha'⟩ := ex
      exact const ⟨1, fun x hx => (c.bin h hh x).resolve_left (no a x ha hx ha')⟩
    · push Not at ex
      exact const ⟨0, fun x hx => (c.bin h hh x).resolve_right (ex x hx)⟩
  have big := coset_card c f (t.tight φ f) t₁ hh ρ.property one rest ha hb ha' hb'
  -- another triangle, with the same first cut and `ρ` as the second one
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin m → {x : S | indicator ρ x = 0} → ℝ,
      Flag (trace (trace Φ S) {x : S | indicator ρ x = 0}) ψ := by
    have : {x : S | indicator ρ x = 0} = {x | x ≠ ρ} := by
      ext x
      change indicator ρ x = 0 ↔ x ≠ ρ
      by_cases e : x = ρ
      · rw [e, indicator_self]; simp
      · rw [indicator_ne e]; simp [e]
    rw [this]
    exact c'.remove f.cut hρ
  obtain ⟨ψ', fψ, -⟩ := Flag.lift mem (q := ρ) (indicator_self ρ) hψ
  obtain ⟨θ', fθ, same⟩ := Flag.lift (f.1 0) ha fψ
  let θ : Fin (m+2) → X → ℝ := Fin.cons (φ 0) θ'
  have fθ : Flag Φ θ := fθ
  have second : ∀ x : S, θ (Fin.succ 0) x.val = indicator ρ x := same 0
  have tθ := t.tight θ fθ
  obtain ⟨u₁, u₂, -, u₄⟩ := tθ.cut c fθ
  obtain ⟨-, -, v₃, -⟩ := u₁.cut c' fθ.cut
  let G := graph (lex (m+2)) θ
  -- the vertex `1` has no neighbour in the graph of the cut
  have alone : ∀ k, ¬ (G.comap Fin.succ).Adj 0 k := by
    have card : Fintype.card {x : S | θ (Fin.succ 0) x.val = 1} = 1 := by
      refine Fintype.card_eq_one_iff.2 ⟨⟨ρ, (second ρ).trans (indicator_self ρ)⟩, ?_⟩
      rintro ⟨x, hx⟩
      refine Subtype.ext ?_
      by_contra ne
      have hx : θ (Fin.succ 0) x.val = 1 := hx
      rw [second, indicator_ne ne] at hx
      exact zero_ne_one hx
    have empty := cl_set_eq (Finset.empty_subset _) ((v₃.symm.trans card).trans_le (cl_empty _).ge)
    intro k hk
    have hk := cast (congrArg (fun H : SimpleGraph (Fin (m+1)) => H.Adj 0 k) u₂).symm hk
    have : k ∈ (∅ : Finset (Fin (m+1))) := by
      rw [empty]; exact Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩
    exact absurd this (Finset.notMem_empty k)
  -- the vertices `0` and `1` are adjacent
  have first : (0 : Fin (m+1)) ∈ directions θ := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun mem => ?_⟩
    have equal : ∀ g ∈ Submodule.span ℝ ({1} ∪ {g | ∃ j < (0 : Fin (m+1)),
        g = fun x : {x | θ 0 x = 1} => θ j.succ x.val}), g ⟨a, ha⟩ = g ⟨b, hb⟩ := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        rcases hg with rfl | ⟨j, hj, _⟩
        · rfl
        · exact absurd hj (Fin.not_lt_zero j)
      | zero => rfl
      | add g g' _ _ e e' => rw [Pi.add_apply, Pi.add_apply, e, e']
      | smul s g _ e => rw [Pi.smul_apply, Pi.smul_apply, e]
    have ab : θ (Fin.succ 0) a = θ (Fin.succ 0) b := equal _ mem
    obtain ⟨s, hs⟩ := c.kernel f (Submodule.sub_mem _ (Submodule.subset_span (fθ.1 (Fin.succ 0)))
      (Submodule.subset_span hh)) fun x hx => by
        rw [Pi.sub_apply, second ⟨x, hx⟩, ← val, sub_self]
    have h1 := congrFun hs a
    have h2 := congrFun hs b
    rw [Pi.sub_apply, Pi.smul_apply, ha, ha'] at h1
    rw [Pi.sub_apply, Pi.smul_apply, hb, hb'] at h2
    linarith
  have few : (directions θ).card < m+1 := by
    obtain ⟨v, hv⟩ := (same_type c f fθ (lex_weight _) (lex_weight _) (t.tight φ f).points tθ.points
      (t.threshold φ f) (t.threshold θ fθ)).1 ⟨l.succ, iso⟩
    have ne : v ≠ 0 := by rintro rfl; exact hv _ ((u₄ 0).1 first)
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 ne
    have := Finset.card_lt_univ_of_notMem fun mem => hv 0 ((u₄ k).1 mem).symm
    rwa [Fintype.card_fin] at this
  -- the numbers of points
  have rest' : cl (G.comap Fin.succ) Finset.univ =
      cl (G.comap Fin.succ) (directions θ) + (directions θ)ᶜ.card :=
    cl_rest (t.threshold θ fθ) u₄ first alone
  have total : Fintype.card X =
      cl (G.comap Fin.succ) Finset.univ + cl (G.comap Fin.succ) (directions θ) :=
    tθ.points.trans (cl_first G u₄)
  have cut : Fintype.card S = cl (G.comap Fin.succ) Finset.univ := by rw [← u₂]; exact u₁.points
  have split := c.card_split (f.1 0)
  have compl := Finset.card_compl (directions θ)
  rw [Fintype.card_fin] at compl
  let Y := Finset.univ.filter fun x => φ 0 x = 0 ∧ x ∉ coset Φ (φ 0) ρ.val
  have parts : Y.card + (coset Φ (φ 0) ρ.val).card = Fintype.card S := by
    rw [← Finset.card_union_of_disjoint]
    · change _ = Fintype.card {x // φ 0 x = 0}
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp only [Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact (Finset.mem_filter.1 h).2.1
      · exact fun h => (em (x ∈ coset Φ (φ 0) ρ.val)).symm.imp (fun h' => ⟨h, h'⟩) id
    · rw [Finset.disjoint_left]
      exact fun x h => (Finset.mem_filter.1 h).2.2
  refine apex_of_count c fθ (Y := Y) (ρ := ρ.val) (fun y hy => (Finset.mem_filter.1 hy).2.1)
    ρ.property (fun x hx hy g hg con => ?_) ?_ few
  · have : x ∈ coset Φ (φ 0) ρ.val := by
      by_contra no
      exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx, no⟩)
    exact (Finset.mem_filter.1 this).2.2 g hg con
  · change Fintype.card X = Fintype.card S + _ at split
    omega

/-- Proposition 21. -/
theorem Tight.apex (t : Tight (m+1) Φ) {φ : Fin (m+1) → X → ℝ} (f : Flag Φ φ)
    (iso : Isolated (graph (lex (m+1)) φ)) : ∃ r, Apex Φ r := by
  induction m generalizing X with
  | zero =>
    obtain ⟨v, hv⟩ := iso
    exact t.apex_first f (by rwa [Fin.eq_zero v] at hv)
  | succ m ih =>
    obtain ⟨v, hv⟩ := iso
    by_cases e : v = 0
    · exact t.apex_first f (by rwa [e] at hv)
    · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 e
      exact t.apex_step (fun t _ f iso => ih t f iso) f hv

end SignProjection.Front
