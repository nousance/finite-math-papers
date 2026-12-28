module
public import Review.ExpansionProof.LiftDefs
public import Review.ExpansionProof.ClassSymmetry

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Pent

open Module Finset Function Core
open scoped Classical


/-!
# The eight-label normal form

Labels 0 through 3 are the singleton directions, ordered as a two by two
array. The remaining two pairs record its first row and first column sums.
A code gives each position an actual label and a sign.
-/

abbrev Label := Fin 8
abbrev Vec := Label → ℝ
abbrev Code := Equiv.Perm Label × (Label → Bool)

def OK (x : Vec) : Prop :=
  x 0 + x 1 + x 2 + x 3 = 0 ∧ x 4 + x 5 = x 0 + x 1 ∧ x 6 + x 7 = x 0 + x 2

def model : Space 8 where
  carrier := {x | OK x}
  zero_mem' := by simp [OK]
  add_mem' := by
    rintro x y ⟨h,i,j⟩ ⟨h',i',j'⟩
    simp only [Set.mem_ofPred_eq, OK, Pi.add_apply]
    exact ⟨by linarith, by linarith, by linarith⟩
  smul_mem' := by
    rintro a x ⟨h,i,j⟩
    simp only [Set.mem_ofPred_eq, OK, Pi.smul_apply, smul_eq_mul, ← mul_add, h,i,j,mul_zero,
      and_self]

theorem mem_model {x : Vec} : x ∈ model ↔ OK x := Iff.rfl

def put (c : Code) : Vec ≃ₗ[ℝ] Vec where
  toFun x i := sign (c.2 (c.1.symm i)) * x (c.1.symm i)
  invFun x i := sign (c.2 i) * x (c.1 i)
  left_inv x := by ext i; simp [← mul_assoc]
  right_inv x := by ext i; simp [← mul_assoc]
  map_add' x y := by ext i; simp [mul_add]
  map_smul' a x := by ext i; simp [mul_left_comm]

@[simp] theorem put_at (c : Code) (x : Vec) (i : Label) :
    put c x (c.1 i) = sign (c.2 i) * x i := by simp [put]

@[simp] theorem read_at (c : Code) (x : Vec) (i : Label) :
    (put c).symm x i = sign (c.2 i) * x (c.1 i) := rfl

def decode (c : Code) := model.map (put c).toLinearMap

theorem mem_decode {c : Code} {x : Vec} :
    x ∈ decode c ↔ OK ((put c).symm x) := by
  rw [decode, Submodule.map_equiv_eq_comap_symm]
  rfl

@[simp] theorem put_mem (c : Code) (x : Vec) : put c x ∈ decode c ↔ OK x := by
  rw [mem_decode, LinearEquiv.symm_apply_apply]

@[simp] theorem rank_decode (c : Code) : finrank ℝ (decode c) = finrank ℝ model :=
  (put c).finrank_map_eq _

def thenCode (c d : Code) : Code :=
  (c.1.trans d.1, fun i => Classes.orient (d.2 (c.1 i)) (c.2 i))

def back (c : Code) : Code := (c.1.symm, c.2 ∘ c.1.symm)

@[simp] theorem idx_then (c d : Code) (i : Label) :
    (thenCode c d).1 i = d.1 (c.1 i) := rfl

@[simp] theorem sign_then (c d : Code) (i : Label) :
    sign ((thenCode c d).2 i) = sign (d.2 (c.1 i)) * sign (c.2 i) :=
  Classes.sign_orient _ _

@[simp] theorem idx_back (c : Code) (i : Label) : (back c).1 i = c.1.symm i := rfl

@[simp] theorem bit_back (c : Code) (i : Label) : (back c).2 i = c.2 (c.1.symm i) := rfl

@[simp] theorem put_back (c : Code) : put (back c) = (put c).symm := by
  ext x i
  simp [put,back]

@[simp] theorem put_then (c d : Code) (x : Vec) :
    put (thenCode c d) x = put d (put c x) := by
  ext i
  obtain ⟨j,rfl⟩ := (thenCode c d).1.surjective i
  rw [put_at,idx_then,put_at,put_at,sign_then,mul_assoc]

def Stable (c : Code) := ∀ x : Vec, OK x → OK (put c x)

theorem stable_iff {c : Code} : Stable c ↔ decode c = model := by
  constructor
  · intro h
    refine Submodule.eq_of_le_of_finrank_le ?_ (rank_decode c).ge
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  · intro he x hx
    rw [← mem_model, ← he, put_mem]
    exact hx

theorem stable_relative {c d : Code} :
    Stable (thenCode c (back d)) ↔ decode c = decode d := by
  constructor
  · intro h
    refine Submodule.eq_of_le_of_finrank_le ?_ (by simp)
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_decode]
    have hh := h x hx
    rw [put_then,put_back] at hh
    exact hh
  · intro he x hx
    rw [put_then,put_back,← mem_decode,← he,put_mem]
    exact hx

theorem Stable.back_stable {c : Code} (h : Stable c) : Stable (back c) := by
  intro x hx
  rw [put_back, ← mem_decode, stable_iff.mp h]
  exact hx

theorem Stable.trans {c d : Code} (h : Stable c) (g : Stable d) :
    Stable (thenCode c d) := by
  intro x hx
  rw [put_then]
  exact g _ (h _ hx)

theorem Stable.keep {c : Code} (h : Stable c) (d : Code) :
    decode (thenCode c d) = decode d := by
  apply stable_relative.mp
  intro x hx
  rw [put_then,put_then,put_back,LinearEquiv.symm_apply_apply]
  exact h x hx

theorem code_ext {c d : Code} (hi : ∀ i, c.1 i = d.1 i)
    (hb : ∀ i, sign (c.2 i) = sign (d.2 i)) : c = d :=
  Prod.ext (Equiv.ext hi) (funext fun i => FiniteMath.Review.ExpansionGeometry.sign_injective (hb i))

end FiniteMath.Boundary.Pent
end
