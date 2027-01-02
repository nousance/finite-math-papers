module

public import Review.BinaryProductProof.SpanningTuples

@[expose] public section

/-! # Points and forms with a common table

`W` lists points and `C` lists forms of the same space. The table of `C y ⬝ᵥ W x` determines
the pair up to one change of basis. -/

noncomputable section
namespace SignProjection.Spanning

open Finset
open scoped Classical

variable {r a b : ℕ}

def Full (C : Fin b → Space r) : Prop := Submodule.span ℝ (Set.range C) = ⊤

theorem Full.ext {C : Fin b → Space r} (h : Full C) {x y : Space r}
    (e : ∀ i, C i ⬝ᵥ x = C i ⬝ᵥ y) : x = y := by
  have all : ∀ c : Space r, c ⬝ᵥ (x - y) = 0 := by
    intro c
    have hc : c ∈ Submodule.span ℝ (Set.range C) := by rw [show _ = _ from h]; trivial
    induction hc using Submodule.span_induction with
    | mem c hc => obtain ⟨i, rfl⟩ := hc; rw [dotProduct_sub, e, sub_self]
    | zero => simp
    | add c d _ _ hc hd => rw [add_dotProduct, hc, hd, add_zero]
    | smul t c _ hc => rw [smul_dotProduct, hc, smul_zero]
  have z := dotProduct_self_eq_zero.mp (all (x - y))
  exact sub_eq_zero.mp z

theorem Full.ext' {C : Fin b → Space r} (h : Full C) {x y : Space r}
    (e : ∀ i, x ⬝ᵥ C i = y ⬝ᵥ C i) : x = y :=
  h.ext fun i => by rw [dotProduct_comm, e, dotProduct_comm]

theorem full_of_ext {C : Fin b → Space r}
    (h : ∀ x : Space r, (∀ i, C i ⬝ᵥ x = 0) → x = 0) : Full C := by
  by_contra no
  have no' : ¬ Spans (univ.image C) := by
    unfold Spans
    rwa [coe_image, coe_univ, Set.image_univ]
  obtain ⟨f, nz, hf⟩ := exists_zero no'
  exact nz (h f fun i => by rw [dotProduct_comm]; exact hf _ (mem_image_of_mem _ (mem_univ i)))

/-- A coordinate change of points has an inverse transpose. -/
theorem exists_adjoint (A : Space r ≃ₗ[ℝ] Space r) :
    ∃ S : Space r ≃ₗ[ℝ] Space r, ∀ c w, S c ⬝ᵥ A w = c ⬝ᵥ w := by
  let L : Space r →ₗ[ℝ] Space r := {
    toFun := fun c k => c ⬝ᵥ A.symm (Pi.single k 1)
    map_add' := fun c d => by funext k; simp [add_dotProduct]
    map_smul' := fun t c => by funext k; simp [smul_dotProduct] }
  have h : ∀ c w, L c ⬝ᵥ w = c ⬝ᵥ A.symm w := by
    intro c w
    conv_rhs => rw [show w = ∑ i, w i • Pi.single i (1 : ℝ) by funext j; simp [Pi.single_apply]]
    rw [map_sum, dotProduct_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, dotProduct_smul, smul_eq_mul, mul_comm]
    rfl
  have inj : Function.Injective L := by
    intro c d e
    have : ∀ w, (c - d) ⬝ᵥ w = 0 := by
      intro w
      have := h c (A w)
      rw [e, h, LinearEquiv.symm_apply_apply] at this
      rw [sub_dotProduct, this, sub_self]
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (this _))
  refine ⟨LinearEquiv.ofInjectiveEndo L inj, fun c w => ?_⟩
  change L c ⬝ᵥ A w = _
  rw [h, LinearEquiv.symm_apply_apply]

/-- The coordinates given by a spanning list of `r` forms. -/
theorem exists_coordinates {D : Fin r → Space r} (h : Full D) :
    ∃ A : Space r ≃ₗ[ℝ] Space r, ∀ w k, A w k = D k ⬝ᵥ w := by
  let L : Space r →ₗ[ℝ] Space r := {
    toFun := fun w k => D k ⬝ᵥ w
    map_add' := fun c d => by funext k; simp [dotProduct_add]
    map_smul' := fun t c => by funext k; simp [dotProduct_smul] }
  exact ⟨LinearEquiv.ofInjectiveEndo L fun x y e => h.ext fun i => congrFun e i, fun _ _ => rfl⟩

theorem coordinates_full (A : Space r ≃ₗ[ℝ] Space r) {D : Fin r → Space r}
    (h : ∀ w k, A w k = D k ⬝ᵥ w) : Full D := by
  refine full_of_ext fun x hx => ?_
  apply A.injective
  rw [map_zero]
  funext k
  rw [h, hx]
  rfl

theorem coordinates_dis (A : Space r ≃ₗ[ℝ] Space r) {D : Fin r → Space r}
    (h : ∀ w k, A w k = D k ⬝ᵥ w) : Dis D := by
  intro i j ne
  have a := h (A.symm (Pi.single i 1)) i
  have b := h (A.symm (Pi.single i 1)) j
  rw [LinearEquiv.apply_symm_apply] at a b
  rw [Pi.single_eq_same] at a
  rw [Pi.single_eq_of_ne ne.symm] at b
  constructor
  · intro e
    rw [e, ← b] at a
    norm_num at a
  · intro e
    rw [e, neg_dotProduct, ← b] at a
    norm_num at a

theorem exists_row (A : Space r ≃ₗ[ℝ] Space r) :
    ∃ D : Fin r → Space r, ∀ w k, A w k = D k ⬝ᵥ w := by
  refine ⟨fun k i => A (Pi.single i 1) k, fun w k => ?_⟩
  conv_lhs => rw [show w = ∑ i, w i • Pi.single i (1 : ℝ) by funext j; simp [Pi.single_apply]]
  rw [map_sum, Finset.sum_apply]
  exact sum_congr rfl fun i _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem Dis.map {C : Fin b → Space r} (h : Dis C) (A : Space r ≃ₗ[ℝ] Space r) :
    Dis fun i => A (C i) := by
  intro i j ne
  refine ⟨fun e => (h i j ne).1 (A.injective e), fun e => (h i j ne).2 (A.injective ?_)⟩
  rw [map_neg]
  exact e

theorem Full.map {C : Fin b → Space r} (h : Full C) (A : Space r ≃ₗ[ℝ] Space r) :
    Full fun i => A (C i) := by
  have e : Set.range (fun i => A (C i)) = A '' Set.range C := by rw [← Set.range_comp]; rfl
  unfold Full
  rw [e, show Submodule.span ℝ (A '' Set.range C) = (Submodule.span ℝ (Set.range C)).map A.toLinearMap
    from (Submodule.map_span A.toLinearMap _).symm, show _ = _ from h, Submodule.map_top]
  exact LinearEquiv.range A

/-- Two pairs with the same table differ by a coordinate change. -/
theorem exists_change {W W' : Fin a → Space r} {C C' : Fin b → Space r}
    (hW : Full W) (hC : Full C) (hW' : Full W') (hC' : Full C')
    (e : ∀ x y, C' y ⬝ᵥ W' x = C y ⬝ᵥ W x) :
    ∃ A : Space r ≃ₗ[ℝ] Space r, ∀ x, A (W x) = W' x := by
  let G : (Fin b → Space r) → Space r →ₗ[ℝ] (Fin b → ℝ) := fun C => {
    toFun := fun w y => C y ⬝ᵥ w
    map_add' := fun c d => by funext k; simp [dotProduct_add]
    map_smul' := fun t c => by funext k; simp [dotProduct_smul] }
  have inj : Function.Injective (G C) := fun x y e => hC.ext fun i => congrFun e i
  have inj' : Function.Injective (G C') := fun x y e => hC'.ext fun i => congrFun e i
  have same : ∀ x, G C' (W' x) = G C (W x) := fun x => funext fun y => e x y
  have rng : LinearMap.range (G C) = LinearMap.range (G C') := by
    have key : ∀ {b' : ℕ} (C : Fin b → Space r) (W : Fin b' → Space r), Full W →
        LinearMap.range (G C) = Submodule.span ℝ (Set.range fun x => G C (W x)) := by
      intro b' C W hW
      rw [show Set.range (fun x => G C (W x)) = G C '' Set.range W by rw [← Set.range_comp]; rfl,
        ← Submodule.map_span, show _ = _ from hW, Submodule.map_top]
    rw [key C W hW, key C' W' hW']
    simp only [same]
  refine ⟨((LinearEquiv.ofInjective _ inj).trans (LinearEquiv.ofEq _ _ rng)).trans
    (LinearEquiv.ofInjective _ inj').symm, fun x => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  exact (same x).symm

end SignProjection.Spanning
