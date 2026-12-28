module

public import Review.BinaryProductProof.FrontSignRank

@[expose] public section

/-! # Spanning pairs of vectors, without a triangle -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical


variable {m : ℕ} {A B : Set (Fin m → ℝ)}

private def eval (A : Set (Fin m → ℝ)) : (Fin m → ℝ) →ₗ[ℝ] (A → ℝ) where
  toFun := fun x y => x ⬝ᵥ y.val
  map_add' x y := funext fun z => add_dotProduct x y z.val
  map_smul' a x := funext fun z => smul_dotProduct a x z.val

private theorem separates (h : Submodule.span ℝ A = ⊤) : Function.Injective (eval A) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  rw [← dotProduct_eq_zero_iff]
  intro x
  have hx : x ∈ Submodule.span ℝ A := by rw [h]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => exact congrFun hv ⟨y,hy⟩
  | zero => simp
  | add x y _ _ sx sy => rw [dotProduct_add, sx, sy, add_zero]
  | smul a x _ sx => rw [dotProduct_smul, sx, smul_zero]

private theorem finite_side (h : Submodule.span ℝ B = ⊤)
    (bin : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1) : A.Finite := by
  obtain ⟨S, sub, eq, lin⟩ := exists_linearIndependent ℝ B
  let _ : Finite S := lin.finite
  let f : A → S → Bool := fun x y => decide (x.val ⬝ᵥ y.val = 0)
  apply Set.finite_coe_iff.1
  apply Finite.of_injective f
  intro x x' he
  apply Subtype.ext
  apply separates (eq.trans h)
  funext y
  have e := congrFun he y
  change x.val ⬝ᵥ y.val = x'.val ⬝ᵥ y.val
  rcases bin x x.property y (sub y.property) with a | a <;>
    rcases bin x' x'.property y (sub y.property) with b | b <;> simp [f,a,b] at e ⊢

private theorem bound_sets (hA : Submodule.span ℝ A = ⊤) (hB : Submodule.span ℝ B = ⊤)
    (bin : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1) :
    A.Finite ∧ B.Finite ∧ Below m (A.ncard,B.ncard) := by
  have ha := finite_side hB bin
  have hb := finite_side hA (A := B) fun y hy x hx => by
    rw [dotProduct_comm]
    exact bin x hx y hy
  let _ := ha.fintype
  let _ := hb.fintype
  let M : Matrix A B ℝ := Matrix.of fun x y => x.val ⬝ᵥ y.val
  have row : Function.Injective M.row := fun _ _ e => Subtype.ext (separates hB e)
  have col : Function.Injective M.col := by
    intro x y e
    apply Subtype.ext
    apply separates hA
    funext z
    change x.val ⬝ᵥ z.val = y.val ⬝ᵥ z.val
    rw [dotProduct_comm, dotProduct_comm y.val]
    exact congrFun e z
  have dim : M.rank = m := by
    have eq : range M.row = eval B '' A := by rw [image_eq_range]; rfl
    rw [← Matrix.finrank_span_range_row, eq, Submodule.span_image, hA, Submodule.map_top,
      LinearMap.finrank_range_of_inj (separates hB), Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have h := sizes M (fun i j => bin i i.property j j.property) row col
  rw [dim, Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard] at h
  exact ⟨ha, hb, h⟩

theorem sets (hA : Submodule.span ℝ A = ⊤) (hB : Submodule.span ℝ B = ⊤)
    (bin : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1) :
    A.Finite ∧ B.Finite ∧ Below m ((insert 0 A).ncard,(insert 0 B).ncard) := by
  have ext : ∀ x ∈ insert 0 A, ∀ y ∈ insert 0 B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1 := by
    rintro x (rfl|hx) y (rfl|hy) <;> first | simp | exact bin x hx y hy
  obtain ⟨ha,hb,hh⟩ := bound_sets (A := insert 0 A) (B := insert 0 B)
    (by rwa [Submodule.span_insert_zero]) (by rwa [Submodule.span_insert_zero]) ext
  exact ⟨ha.subset (subset_insert _ _), hb.subset (subset_insert _ _), hh⟩

end SignProjection.Front.Parity
