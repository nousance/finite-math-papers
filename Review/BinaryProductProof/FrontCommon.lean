module

public import Review.BinaryProductProof.FrontCarry

@[expose] public section

/-! # Independent columns from opposite orders of pairs

For each common edge, take two linear forms witnessing that the pair
product is new. On applying them to the matrix of first carries, the
opposite orders leave a triangular matrix with nonzero diagonal. -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical


variable {m : ℕ} {X Y : Type} {w : Fin m → ℤ}
  {p : Fin m → X → K} {q : Fin m → Y → K}

/-- The separating form supplied by an edge of the graph. -/
structure Witness (p : Fin m → X → K) (w : Fin m → ℤ) (i j : Fin m)
    (f : (X → K) →ₗ[K] K) : Prop where
  nz : f (p i * p j) ≠ 0
  lower : ∀ k, f (p k) = 0
  earlier : ∀ k l, k ≠ l → f (p k * p l) ≠ 0 → w i + w j ≤ w k + w l

private theorem witness {i j : Fin m} (h : (graph w p).Adj i j) :
    ∃ f, Witness p w i j f := by
  obtain ⟨f, hn, hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h.2 inferInstance
  have zero (t : X → K) (ht : t ∈ ({1} ∪ range p ∪
      {g | ∃ k l, k ≠ l ∧ w k + w l < w i + w j ∧ g = p k * p l})) : f t = 0 := by
    have h' := Submodule.mem_map_of_mem (f := f) (Submodule.subset_span (R := K) ht)
    rwa [hz, Submodule.mem_bot] at h'
  refine ⟨f, hn, fun k => zero _ (.inl (.inr ⟨k, rfl⟩)), ?_⟩
  exact fun k l ne nz => not_lt.1 fun lt => nz (zero _ (.inr ⟨k,l,ne,lt,rfl⟩))

private theorem evaluate (p : Fin m → X → K) (q : Fin m → Y → K)
    (f : (X → K) →ₗ[K] K) (g : (Y → K) →ₗ[K] K) :
    f (project p q g) = ∑ ij : Fin m × Fin m, if ij.1 < ij.2 then
      f (p ij.1 * p ij.2) * g (q ij.1 * q ij.2) else 0 := by
  have first (x : X) : quad p q x =
      ∑ ij : Fin m × Fin m, if ij.1 < ij.2 then
        (p ij.1 * p ij.2) x • (q ij.1 * q ij.2) else 0 := by
    funext y
    simp only [quad, Finset.sum_apply, ite_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have second : project p q g =
      ∑ ij : Fin m × Fin m, if ij.1 < ij.2 then
        g (q ij.1 * q ij.2) • (p ij.1 * p ij.2) else 0 := by
    funext x
    simp only [project, first, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ij _ => ?_
    split <;> simp [mul_comm]
  rw [second, map_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  split <;> simp [mul_comm]

abbrev Shared (p : Fin m → X → K) (q : Fin m → Y → K) (w : Fin m → ℤ) :=
  Common (graph w p) (graph (-w) q)

private theorem triangular (hw : Weight w) {i j : Shared p q w}
    {f : (X → K) →ₗ[K] K} {g : (Y → K) →ₗ[K] K}
    (hf : Witness p w i.val.1 i.val.2 f) (hg : Witness q (-w) j.val.1 j.val.2 g)
    (le : w j.val.1 + w j.val.2 ≤ w i.val.1 + w i.val.2) :
    f (project p q g) ≠ 0 ↔ i = j := by
  rw [evaluate]
  have supp (a b : Fin m) (lt : a < b)
      (hp : f (p a * p b) ≠ 0) (hq : g (q a * q b) ≠ 0) :
      i.val = (a,b) ∧ j.val = (a,b) := by
    have lo := hf.earlier _ _ lt.ne hp
    have hi := hg.earlier _ _ lt.ne hq
    simp only [Pi.neg_apply] at hi
    constructor
    · obtain ⟨hx,hy⟩ := hw.sums _ _ _ _ i.property.1 lt (by linarith)
      exact Prod.ext hx hy
    · obtain ⟨hx,hy⟩ := hw.sums _ _ _ _ j.property.1 lt (by linarith)
      exact Prod.ext hx hy
  rw [Fintype.sum_eq_single i.val, ite_eq_left i.property.1]
  · constructor
    · intro h
      have eq := supp _ _ i.property.1 hf.nz (mul_ne_zero_iff.1 h).2
      exact Subtype.ext eq.2.symm
    · rintro rfl
      exact mul_ne_zero hf.nz hg.nz
  · rintro ⟨a,b⟩ ne
    dsimp
    split
    · rename_i lt
      by_contra h
      have h' := mul_ne_zero_iff.1 h
      exact ne (supp a b lt h'.1 h'.2).1.symm
    · rfl

/-- The old columns and one first carry per common edge are independent modulo two. -/
theorem independent_shared (hw : Weight w) (hp : LinearIndependent K p)
    (q : Fin m → Y → K) :
    ∃ g : Shared p q w → (Y → K) →ₗ[K] K,
      LinearIndependent K (Sum.elim p (fun e => project p q (g e))) := by
  choose f hf using fun e : Shared p q w => witness e.property.2.1
  choose g hg using fun e : Shared p q w => witness e.property.2.2
  refine ⟨g, Fintype.linearIndependent_iff.2 ?_⟩
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl, Sum.elim_inr] at hc
  have last : ∀ e, c (.inr e) = 0 := by
    by_contra! h
    obtain ⟨e, he⟩ := h
    let weight (a : Shared p q w) := w a.val.1 + w a.val.2
    let T := Finset.univ.filter fun a => c (.inr a) ≠ 0
    obtain ⟨i, hi, largest⟩ := Finset.exists_max_image T weight
      ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
    have eq := congrArg (f i) hc
    rw [map_add, map_sum, map_sum, map_zero] at eq
    simp only [map_smul, smul_eq_mul, (hf i).lower, mul_zero, Finset.sum_const_zero,
      zero_add] at eq
    rw [Fintype.sum_eq_single i] at eq
    · exact mul_ne_zero (Finset.mem_filter.1 hi).2
        ((triangular hw (hf i) (hg i) le_rfl).2 rfl) eq
    · intro j ne
      by_cases zero : c (.inr j) = 0
      · rw [zero, zero_mul]
      have le := largest j (Finset.mem_filter.2 ⟨Finset.mem_univ _, zero⟩)
      exact mul_eq_zero_of_right _ (not_not.1 fun h' => ne
        ((triangular hw (hf i) (hg j) le).1 h').symm)
  simp only [last, zero_smul, Finset.sum_const_zero, add_zero] at hc
  rintro (i | e)
  · exact Fintype.linearIndependent_iff.1 hp (fun i => c (.inl i)) hc i
  · exact last e

/-- The rank pays for all common edges, not just disjoint edges. -/
theorem common_bound [Fintype X] [Fintype Y] (hw : Weight w) (N : Matrix X Y K)
    (hp : LinearIndependent K p) (choice : ∀ i, ∃ y, p i = N.col y)
    (fac : ∀ x y, N x y = ∑ i, p i x * q i y)
    (S : Submodule ℝ (X → ℝ)) (hn : ∀ y, (fun x => (rep (N x y) : ℝ)) ∈ S) :
    m + Fintype.card (Shared p q w) ≤ finrank ℝ S := by
  have hp' (i : Fin m) : (fun x => (rep (p i x) : ℝ)) ∈ S := by
    obtain ⟨y, hy⟩ := choice i
    rw [hy]
    exact hn y
  obtain ⟨D, hd, modD⟩ := carry_columns p q N fac S hp' hn
  obtain ⟨g, lin⟩ := independent_shared hw hp q
  choose v member red using fun e => project_lift p q S D hd modD (g e)
  let a := Sum.elim (fun i x => rep (p i x)) v
  have eq : (fun i x => (a i x : K)) = Sum.elim p (fun e => project p q (g e)) := by
    funext i
    cases i with
    | inl i => funext x; exact rep_cast _
    | inr e => exact red e
  have lift := lift_independent a (by rwa [eq])
  have le : Submodule.span ℝ (range (fun i x => (a i x : ℝ))) ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨(i|e), rfl⟩
    · exact hp' i
    · exact member e
  have dim := Submodule.finrank_mono le
  rwa [finrank_span_eq_card lift, Fintype.card_sum, Fintype.card_fin] at dim

end SignProjection.Front.Parity
