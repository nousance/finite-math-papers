module
public import Review.ExpansionProof.CoreCopies

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Core

open Module Finset Function
open scoped Classical

variable {m k : ℕ}

/-!
# Count of distinct sign vectors modulo a signed copy system

The map `residual` realizes the quotient by subtracting the oriented
representative of every block. On each block there are exactly 2^l - 1
distinct possibilities, since the two constant words become one.
-/

namespace SignedCopy

variable (C : SignedCopy m k)

abbrev Block (j : Fin k) := {i : Fin m // C.block i = j}

def size (j : Fin k) := Fintype.card (C.Block j)

def residual : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun x := x - C.lift (x ∘ C.rep)
  map_add' x y := by
    change (x + y) - C.lift ((x ∘ C.rep) + (y ∘ C.rep)) = _
    rw [map_add]
    abel
  map_smul' a x := by
    change a • x - C.lift (a • (x ∘ C.rep)) = _
    rw [map_smul]
    exact (smul_sub ..).symm

theorem residual_apply (x : Fin m → ℝ) (i : Fin m) :
    C.residual x i = x i - sign (C.orient i) * x (C.rep (C.block i)) := rfl

theorem residual_eq_zero {x : Fin m → ℝ} : C.residual x = 0 ↔ x ∈ C.space := by
  rw [C.mem_iff,funext_iff]
  simp only [residual_apply, Pi.zero_apply, sub_eq_zero]

theorem residual_idem (x : Fin m → ℝ) :
    C.residual (C.residual x) = C.residual x := by
  change C.residual (x - C.lift (x ∘ C.rep)) = _
  rw [map_sub, C.residual_eq_zero.mpr (show C.lift _ ∈ C.space from ⟨_,rfl⟩), sub_zero]

def images : Finset (Fin m → ℝ) := univ.image (fun x => C.residual (signs x))

theorem mem_images {v : Fin m → ℝ} :
    v ∈ C.images ↔ ∃ x, C.residual (signs x) = v := by simp [images]

theorem zero_mem : 0 ∈ C.images := by
  refine C.mem_images.mpr ⟨C.duplicate (fun _ => true), C.residual_eq_zero.mpr ?_⟩
  rw [C.signs_duplicate]
  exact ⟨_,rfl⟩

theorem neg_mem {v : Fin m → ℝ} (hv : v ∈ C.images) : -v ∈ C.images := by
  obtain ⟨x,rfl⟩ := C.mem_images.mp hv
  have he : signs (fun i => !(x i)) = - signs x := by
    funext i
    simp only [signs, comp_apply,Pi.neg_apply]
    cases x i <;> norm_num [sign,FiniteMath.Review.ExpansionGeometry.sign]
  exact C.mem_images.mpr ⟨_, by rw [he,map_neg]⟩

theorem residual_of_mem {v : Fin m → ℝ} (hv : v ∈ C.images) : C.residual v = v := by
  obtain ⟨x,rfl⟩ := C.mem_images.mp hv
  exact C.residual_idem _

/-- A code assigns a sign word to each block, excluding only the all-minus word. -/
abbrev Code := (j : Fin k) → {a : C.Block j → Bool // a ≠ fun _ => false}

theorem card_code : Fintype.card C.Code = ∏ j, (2 ^ C.size j - 1) := by
  unfold Code
  rw [Fintype.card_pi]
  refine prod_congr rfl ?_
  intro j _
  rw [Fintype.card_subtype_compl (fun a => a = fun _ => false), Fintype.card_subtype_eq,
    Fintype.card_fun,Fintype.card_bool]
  rfl

/-- Apply the fixed orientations. -/
def twist (x : Fin m → Bool) (i : Fin m) : Bool :=
  if C.orient i then x i else !(x i)

@[simp] theorem twist_twist (x : Fin m → Bool) : C.twist (C.twist x) = x := by
  funext i
  simp only [twist]
  cases C.orient i <;> simp

theorem residual_twist (x : Fin m → Bool) (i : Fin m) :
    C.residual (signs (C.twist x)) i =
      sign (C.orient i) * (sign (x i) - sign (x (C.rep (C.block i)))) := by
  rw [C.residual_apply]
  simp only [signs, comp_apply, twist, orient_rep, ↓reduceIte, mul_sub]
  cases C.orient i <;> cases x i <;>
    norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]

def flatten (a : C.Code) (i : Fin m) : Bool := (a (C.block i)).val ⟨i,rfl⟩

theorem flatten_block (a : C.Code) {j : Fin k} (i : C.Block j) :
    C.flatten a i.val = (a j).val i := by
  rcases i with ⟨i,rfl⟩
  rfl

def decode (a : C.Code) := C.residual (signs (C.twist (C.flatten a)))

theorem code_hit (a : C.Code) (j : Fin k) : ∃ i, (a j).val i = true := by
  by_contra! h
  exact (a j).property (funext fun i => Bool.eq_false_iff.mpr (h i))

theorem decode_injective : Injective C.decode := by
  intro a b h
  funext j
  apply Subtype.ext
  have he (i : C.Block j) :
      sign ((a j).val i) - sign (C.flatten a (C.rep j)) =
      sign ((b j).val i) - sign (C.flatten b (C.rep j)) := by
    have hi := congrFun h i.val
    simp only [decode, C.residual_twist, i.property, C.flatten_block] at hi
    exact mul_left_cancel₀ (sign_ne_zero _) hi
  obtain ⟨u,hu⟩ := C.code_hit a j
  obtain ⟨v,hv⟩ := C.code_hit b j
  have h1 := he u
  have h2 := he v
  rw [hu] at h1
  rw [hv] at h2
  have hh : sign (C.flatten a (C.rep j)) = sign (C.flatten b (C.rep j)) := by
    have ht : sign true = 1 := rfl
    rcases sign_cases ((b j).val u) with h3|h3 <;>
      rcases sign_cases ((a j).val v) with h4|h4 <;> linarith
  funext i
  apply FiniteMath.Review.ExpansionGeometry.sign_injective
  exact sub_left_inj.mp (show sign ((a j).val i) - sign (C.flatten a (C.rep j)) =
    sign ((b j).val i) - sign (C.flatten a (C.rep j)) by rw [he,hh])

/-- Replace each all-minus block with an all-plus block. -/
def normalize (x : Fin m → Bool) : C.Code :=
  fun j => if h : ∃ i : C.Block j, x i.val = true then
    ⟨fun i => x i.val, by
      obtain ⟨i,hi⟩ := h
      intro he
      exact Bool.false_ne_true ((congrFun he i).symm.trans hi)⟩
  else ⟨fun _ => true, fun he => Bool.false_ne_true
    (congrFun he ⟨C.rep j,C.block_rep j⟩).symm⟩

theorem decode_normalize (x : Fin m → Bool) :
    C.decode (C.normalize x) = C.residual (signs (C.twist x)) := by
  funext i
  rw [decode,C.residual_twist,C.residual_twist]
  let j := C.block i
  let a : C.Block j := ⟨i,rfl⟩
  let b : C.Block j := ⟨C.rep j,C.block_rep j⟩
  have h (t : C.Block j) := C.flatten_block (C.normalize x) t
  rw [show C.flatten (C.normalize x) i = _ from h a,
    show C.flatten (C.normalize x) (C.rep (C.block i)) = _ from h b]
  change _ = sign (C.orient i) * (sign (x a.val) - sign (x b.val))
  by_cases h' : ∃ t : C.Block j, x t.val = true
  · simp [normalize,h']
  · have hf (t : C.Block j) : x t.val = false := by
      cases he : x t.val
      · rfl
      · exact (h' ⟨t,he⟩).elim
    simp [normalize,hf]

theorem card_images : C.images.card = ∏ j, (2 ^ C.size j - 1) := by
  have he : C.images = univ.image C.decode := by
    ext v
    constructor
    · intro h
      obtain ⟨x,rfl⟩ := C.mem_images.mp h
      exact mem_image.mpr ⟨C.normalize (C.twist x),mem_univ _,by rw [C.decode_normalize,C.twist_twist]⟩
    · intro h
      obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact C.mem_images.mpr ⟨_,rfl⟩
  rw [he, card_image_of_injective _ C.decode_injective, card_univ, C.card_code]

end SignedCopy

end FiniteMath.Boundary.Core
end
