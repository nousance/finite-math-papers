module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

/-!
# Prime-power coordinates of normal graphs

A graph has one r-vector for each column of a residual matrix.
Restriction lowers the precision of every entry. The quietness
test uses complex additive characters directly.
-/

noncomputable section
namespace JSS

abbrev D (q J : ℕ) := ZMod (q ^ J)
abbrev G (q J r : ℕ) := Fin r → D q J

variable {q i j J r b : ℕ}

def lower (h : i ≤ J) : D q J →+* D q i :=
  ZMod.castHom (pow_dvd_pow q h) (D q i)

def reduce (h : i ≤ J) : G q J r →+ G q i r where
  toFun x k := lower h (x k)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def modQ (h : 0 < J) : D q J →+* ZMod q :=
  ZMod.castHom (dvd_pow_self q h.ne') (ZMod q)

variable [Fact q.Prime]

def bias {ι : Type} [Fintype ι] (w : ι → ℝ) (a : ι → ℤ_[q])
    (χ : AddChar (G q J r) ℂ) (v : G q J r) : ℝ :=
  ‖∑ x, (w x : ℂ) * χ ((PadicInt.toZModPow J (a x)).val • v)‖

def Quiet {ι : Type} [Fintype ι] (w : ι → ℝ) (a : ι → ℤ_[q])
    (ρ : ℝ) (V : Fin b → G q J r) : Prop :=
  ∀ χ : AddChar (G q J r) ℂ, χ ≠ 0 → ∏ t, bias w a χ (V t) ≤ ρ

end JSS
