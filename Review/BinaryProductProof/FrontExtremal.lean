module

public import Review.BinaryProductProof.FrontBalanced
public import Review.BinaryProductProof.FrontFactor
public import Review.BinaryProductProof.FrontTable

@[expose] public section

/-! # The last sentence of Theorem D

A two-level polytope whose numbers are a maximal pair has a centre. The vertices of a facet and
the normals, seen from the centre, have the table of a threshold graph. The sequentially Hanner
polytope of this graph has the same table, so there is a linear map between the two. -/

noncomputable section
namespace SignProjection.Front

open Set Module SignProjection.Polytope
open scoped Classical

variable {d : ℕ} {K : Set (Space d)} {a b : ℕ}

theorem extremal (pos : 1 ≤ d) (h : TwoLevel K) (hab : (a, b) ∈ front (d-1))
    (hv : (vertices K).ncard = 2*a) (hf : (facets K).ncard = 2*b) :
    ∃ Q : Set (Space d), Hanner Q ∧ AffineEquivalent K Q := by
  obtain ⟨-, -, o, ho, sym⟩ := balanced h pos hab hv hf
  let _ : Fintype (vertices K) := h.1.finite.fintype
  have s := slack_all h pos
  have hv' : Fintype.card (vertices K) = 2*a := by
    rw [← hv, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have half := (s.all_parallel pos hab hv' hf).2
  have p := h.pairing pos ho sym
  -- a normal is a function with the values one and minus one
  have sign : ∀ {y : Space d}, y ∈ normals K o → ∃ F : facets K,
      F.val = Polytope.face K o y ∧ ∀ x : vertices K, y ⬝ᵥ (x.val - o) = 1 - 2 * slackOf K F x := by
    intro y hy
    obtain ⟨F, face, t, tp, value⟩ := normal_slack h pos ho hy
    refine ⟨F, face, fun x => ?_⟩
    obtain ⟨z, hz⟩ := s.high F
    have vz := value z
    have t2 : t = 2 := by
      rcases p.sign _ ⟨z.val, z.property, rfl⟩ y hy with e | e
      · rw [e, hz] at vz; linarith
      · rw [e, hz] at vz; linarith
    rw [value x, t2]
  have normal : ∀ F : facets K, ∃ y ∈ normals K o,
      ∀ x : vertices K, y ⬝ᵥ (x.val - o) = 1 - 2 * slackOf K F x := by
    intro F
    obtain ⟨y, hy, face⟩ := h.1.exists_normal ho F.property
    obtain ⟨F', face', value⟩ := sign hy
    have : F' = F := Subtype.ext (by rw [face', face])
    exact ⟨y, hy, by rw [← this]; exact value⟩
  -- one facet and its table
  obtain ⟨F, -, -⟩ := s.some_parallel pos hab hv' hf
  obtain ⟨y0, hy0, value0⟩ := normal F
  obtain ⟨c, φ, f⟩ := s.side pos F
  obtain ⟨-, count, onto⟩ := s.full_side pos hab hf F (half F).ge
  obtain ⟨G, th, e, r, hr, iff⟩ := c.table f count (by rw [half F]; exact hab)
  -- the vertices of the facet span
  have spans : ∀ z : Space d, (∀ x : {x | slackOf K F x = 0}, z ⬝ᵥ (x.val.val - o) = 0) → z = 0 := by
    intro z hz
    refine zero_of_span (h.1.tight_span hy0) ?_
    rintro _ ⟨x, hx, one, rfl⟩
    have : slackOf K F ⟨x, hx⟩ = 0 := by
      have := value0 ⟨x, hx⟩
      simp only [one] at this
      linarith
    rw [dotProduct_comm]
    exact hz ⟨⟨x, hx⟩, this⟩
  -- a normal for each stable set
  have some : ∀ I : {I : Finset (Fin (d-1)) // G.IsIndepSet (I : Set (Fin (d-1)))},
      ∃ y ∈ normals K o, ∀ x : {x | slackOf K F x = 0},
        y ⬝ᵥ (x.val.val - o) = r x * (1 - 2 * (((e x).val ∩ I.val).card : ℝ)) := by
    intro I
    obtain ⟨H, hH⟩ := onto _ ((iff fun x => (1 - r x * (1 - 2 * (((e x).val ∩ I.val).card : ℝ))) / 2).2
      ⟨I.val, 1, I.property, .inl rfl, fun x => by ring⟩)
    obtain ⟨y, hy, value⟩ := normal H
    refine ⟨y, hy, fun x => ?_⟩
    have := congrFun hH x
    rw [value, this]; ring
  choose L normalL valueL using some
  -- these are all normals up to signs
  have all : ∀ y ∈ normals K o, ∃ I, y = L I ∨ y = -L I := by
    intro y hy
    obtain ⟨H, -, value⟩ := sign hy
    obtain ⟨I, t, hI, ht, table⟩ := (iff _).1 (subset_close _ ⟨slackOf K H, ⟨H, rfl⟩, rfl⟩)
    have same : ∀ x : {x | slackOf K F x = 0},
        y ⬝ᵥ (x.val.val - o) = t * (L ⟨I, hI⟩ ⬝ᵥ (x.val.val - o)) := fun x => by
      have := table x
      rw [value, valueL, this]; ring
    refine ⟨⟨I, hI⟩, ?_⟩
    rcases ht with rfl | rfl
    · left
      refine sub_eq_zero.1 (spans _ fun x => ?_)
      rw [sub_dotProduct, same]; ring
    · right
      refine sub_eq_zero.1 (spans _ fun x => ?_)
      rw [sub_dotProduct, neg_dotProduct, same]; ring
  -- the polytope of the graph
  obtain ⟨d, rfl⟩ : ∃ e, d = e+1 := ⟨d-1, by omega⟩
  obtain ⟨Q, hQ, P', L', value', points', forms', rep'⟩ := threshold_factor th
  let P : {K : Finset (Fin d) // G.IsClique (K : Set (Fin d))} → Space (d+1) := fun C =>
    r (e.symm C) • ((e.symm C).val.val - o)
  obtain ⟨T, hT⟩ := transfer P L (fun C => P' C.val) (fun I => L' I.val)
    (span_top fun z hz => spans z fun x => by
      have := hz _ ⟨e x, rfl⟩
      change (r (e.symm (e x)) • ((e.symm (e x)).val.val - o)) ⬝ᵥ z = 0 at this
      rw [e.symm_apply_apply, smul_dotProduct, smul_eq_mul, dotProduct_comm] at this
      refine (mul_eq_zero.1 this).resolve_left fun h0 => ?_
      rcases hr x with h | h <;> rw [h] at h0 <;> norm_num at h0)
    (span_top fun z hz => zero_of_span (h.1.normals_span ho) fun y hy => by
      obtain ⟨I, rfl | rfl⟩ := all y hy
      · exact hz _ ⟨I, rfl⟩
      · rw [neg_dotProduct, hz _ ⟨I, rfl⟩, neg_zero])
    (span_top fun z hz => points' z fun C _ hC => by
      rw [dotProduct_comm]; exact hz _ ⟨⟨C, hC⟩, rfl⟩)
    (span_top fun z hz => forms' z fun I _ hI => hz _ ⟨⟨I, hI⟩, rfl⟩)
    (fun C I => by
      change L I ⬝ᵥ (r (e.symm C) • ((e.symm C).val.val - o)) = L' I.val ⬝ᵥ P' C.val
      rw [dotProduct_smul, smul_eq_mul, valueL, ← mul_assoc, sign_mul_self (hr _), one_mul,
        e.apply_symm_apply, value' _ _ (Finset.subset_univ _) (Finset.subset_univ _) C.property
          I.property]
      congr!)
  refine ⟨Q, hQ, h.1.equivalent ho T fun w => ?_⟩
  rw [rep']
  constructor
  · intro hw I _ hI
    have hT := hT ⟨I, hI⟩ w
    rw [hT, abs_le]
    have := hw _ (p.neg' _ (normalL ⟨I, hI⟩))
    rw [neg_dotProduct] at this
    exact ⟨by linarith, hw _ (normalL ⟨I, hI⟩)⟩
  · intro hw y hy
    obtain ⟨I, eq⟩ := all y hy
    have hw := hw I.val (Finset.subset_univ _) I.property
    have hT := hT I w
    rw [hT, abs_le] at hw
    rcases eq with rfl | rfl
    · exact hw.2
    · rw [neg_dotProduct]; linarith [hw.1]

end SignProjection.Front
