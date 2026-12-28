module

public import Std

@[expose] public section

/-!
Exact coefficient checks for the two displacement estimates in Appendix B.
All arithmetic here uses integers. The main checks compare *polynomials*,
including inverse transforms and cancelled factors, with no external data.
-/

namespace FiniteMath.WalkDisplacement

/-- Dense coefficients, with the constant term at the head. -/
abbrev Row := List Int

/-- The outer index is the power of t, the inner one the power of v. -/
structure Poly where
  rows : List Row

namespace Dense
variable {α : Type}

def add (plus : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => plus a b :: add plus p q

def mul (plus times : α → α → α) : List α → List α → List α
  | [], _ => []
  | _ :: _, [] => []
  | a :: p, b :: q => times a b ::
      add plus (q.map (times a)) (mul plus times p (b :: q))

/-- Multiplication by 1 + s x, retaining both extreme coefficients. -/
def step (plus : α → α → α) (scale : α → α) : List α → List α
  | [] => []
  | a :: p => a :: add plus p ((a :: p).map scale)

/-- Substitute x/(1+s x) and clear (1+s x)^degree. -/
def change (plus : α → α → α) (scale : α → α) (zero one : α)
    (times : α → α → α) : List α → List α × List α
  | [] => ([], [one])
  | a :: p =>
    let (v, w) := change plus scale zero one times p
    (add plus (zero :: v) (w.map (times a)), step plus scale w)
end Dense

namespace Row
def add := Dense.add Int.add
def mul := Dense.mul Int.add Int.mul
def neg (p : Row) := p.map Int.neg
def scale (n : Int) (p : Row) := p.map (Int.mul n)
def stretch (u : Int) : Row → Row
  | [] => []
  | a :: p => u*a :: stretch (2*u) p
def change (s : Int) (p : Row) := (Dense.change Int.add (Int.mul s) 0 1 Int.mul p).1
end Row

namespace Poly

def C (a : Int) : Poly := ⟨[[a]]⟩
def t : Poly := ⟨[[], [1]]⟩
def v : Poly := ⟨[[0, 1]]⟩

instance (n : Nat) : OfNat Poly n := ⟨C (.ofNat n)⟩
instance : Add Poly := ⟨fun p q => ⟨Dense.add Row.add p.rows q.rows⟩⟩
instance : Neg Poly := ⟨fun p => ⟨p.rows.map Row.neg⟩⟩
instance : Sub Poly := ⟨fun p q => p + -q⟩
instance : Mul Poly := ⟨fun p q => ⟨Dense.mul Row.add Row.mul p.rows q.rows⟩⟩
def pow (p : Poly) : Nat → Poly
  | 0 => 1
  | 1 => p
  | n+2 => p * pow p (n+1)

instance : Pow Poly Nat := ⟨pow⟩

def diffFrom (n : Nat) : List Row → List Row
  | [] => []
  | a :: p => Row.scale (.ofNat n) a :: diffFrom (n+1) p

def dt (p : Poly) : Poly := ⟨diffFrom 1 p.rows.tail⟩
/-- Drop t v^r. Each use below is checked by multiplying back. -/
def cancel (p : Poly) (r : Nat) : Poly := ⟨p.rows.tail.map (List.drop r)⟩
def pad (p : Poly) (n : Nat) : Poly :=
  ⟨p.rows.map (Row.add (List.replicate n 0))⟩
/-- For a polynomial of v-degree at most 24, substitute v/2 and multiply by 2^24. -/
def half (p : Poly) : Poly :=
  ⟨p.rows.map (fun r => (r.mapIdx fun i a => a * 2^(24-i)))⟩
/-- Double the second variable, moving from [0,1/2] to [0,1]. -/
def doubleV (p : Poly) : Poly := ⟨p.rows.map (Row.stretch 1)⟩
def change (s : Int) (p : Poly) : Poly :=
  let rows := p.rows.map (Row.change s)
  ⟨(Dense.change Row.add (Row.scale s) [] [1] Row.mul rows).1⟩
def isZero (p : Poly) : Bool := p.rows.all (fun r => r.all (· == 0))
def positive (p : Poly) (n m : Nat) : Bool :=
  p.rows.length == n && p.rows.all fun r => r.length == m && r.all (0 < ·)

/-- Check the stated polynomial of row minima, the global minimum num/den
and its indices. The first column is the coefficient of z^0. -/
def minima (p : Poly) (unit num den : Int) (indices : List Nat) (base : Poly) : Bool :=
  let col := p.rows.map (·.headD 0)
  p.rows.all (fun r => r.tail.all fun a => r.headD 0 < a) &&
    col.all (fun a => unit*num ≤ den*a) &&
    (col.zipIdx.filterMap fun (a, i) =>
      if den*a = unit*num then some i else none) == indices &&
    (C den * (⟨col.map (fun a => [a])⟩ : Poly) - C (unit*num) * base).isZero

end Poly

open Poly

/-- With inputs H b, l H L, a m and r H R in place of b, L, m and R,
respectively, this returns a l r³ H⁸ t Q. Here H, a, l, r are independent of t. -/
def numerator (c H b L m R r l a : Poly) : Poly :=
  let s := 1+c
  let U := r*H + c*((1-2*t)*R + 2*t*(1-t)*R.dt)
  let G := 2*s^2*H - b*t
  let T := t*(1-t)*(G*R+2*s*H^2*r)^2
  2*(s+1)*L*G^3*U.dt*H^3*a*r^2 +
    m*b*U*((s+1)*(l*G-2*L)*G^2*H^3*r^2 - c*L*(G*T.dt+2*b*T))

def fair : Poly :=
  let R := 30 + 20*t + 15*t^2 + 3*((5-31*v)*t^3 + (23*v-9)*t^4)
  numerator v 1 1 (13-10*t) (8+3*v*(13+3*v)) R 30 13 8

def biased : Poly :=
  let c := v^2
  let H := 1+3*v
  let N := 4*v
  let R := H*(3+2*t)+6*v*t^2
  numerator c H N (H-N*t) (3+6*c) R 3 1 2

def W : Poly := (1+t^2)*(1+16*t^2+128*t^4+16*t^6+t^8)
def fairTable := W * ((fair.cancel 0).pad 14).change 1
def biasedTable := (((biased.cancel 2).pad 25).half).change 1

def fairScale : Int := 8*13*30^3
def biasedScale : Int := 2*3^3

/- In each identity, checking the difference allows ragged rows and
trailing zeros. The inverse identities certify the entire expansion
used for the sign proof, independently of how its terms were found. -/
set_option maxHeartbeats 2500000 in
theorem fairCheck :
    fairTable.positive 28 14 = true ∧
    fairTable.minima fairScale 14 13 [27] ((2+t)^2*(1+t)^15*W) = true ∧
    (fair - t * fair.cancel 0).isZero = true ∧
    (fairTable.change (-1) - W.change (-1) * fair.cancel 0).isZero = true := by
  decide +kernel

set_option maxHeartbeats 2500000 in
theorem biasedCheck :
    biasedTable.positive 12 25 = true ∧
    biasedTable.minima (biasedScale * 2^24) 64 3 [0, 11] ((1+t)^11) = true ∧
    (biased - t * v^2 * biased.cancel 2).isZero = true ∧
    ((biasedTable.change (-1)).doubleV - C (2^24) * biased.cancel 2).isZero = true := by
  decide +kernel

theorem weightCheck :
    (W.change (-1) -
      ((1-t)^2+t^2)*((1-t)^8+16*t^2*(1-t)^6+128*t^4*(1-t)^4+
                       16*t^6*(1-t)^2+t^8)).isZero = true := by
  decide +kernel

end FiniteMath.WalkDisplacement
