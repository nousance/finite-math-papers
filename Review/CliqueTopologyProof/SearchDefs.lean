module

public import Review.CliqueMoreProof.CliqueRows

@[expose] public section

/-! # The search for systems with a given number of antichains

A state describes the points outside the core that are placed so far. The point placed as number `i`
has the weight `2^i`, and a set of placed points has the sum of its weights as its code. All sets `S` of
placed points are kept in one number with fields of `b` binary digits: field `S` of `v` is `2^(U-d(S))` if
`S` is an antichain and 0 otherwise. Field `S` of `u` is 1 or 0. With `F = 2^b - 1` the sum of all fields is
the remainder modulo `F`, and a core point that is comparable to a new point `x` and to exactly the placed
points in `A` halves the fields of `S ∪ {x}` with `S ∩ A = ∅`.

All functions are written for fast evaluation in the kernel. -/

namespace CliqueTopology.Search

open CliqueMore (force)

/-- Choose by a truth value. -/
def pick {α : Type} (c : Bool) (x y : α) : α := Bool.rec y x c

/-- The constants of a level with `s` placed points: `X = 2^s`, the shift `b·2^s`, the number with 1 in every
field, the pairs of `C(r,j)` and the number with `2^(U-|S|-j) - 1` in field `S` for `j = 1, …, r`, where `r`
points are missing, the second of these for `j = 1` alone, and three marks. -/
structure Level where
  X : ℕ
  shift : ℕ
  ones : ℕ
  caps : List (ℕ × ℕ)
  cap : ℕ
  first : Bool
  last : Bool
  quick : Bool

/-- A state: number of core points in use, the two numbers `v` and `u`, the number of antichains, the
missing sum, `d` and the side of the last point, the code of the upper points, the lower and the upper
sets with their masks, and for each kind `A` of core points its number and its mask. -/
abbrev Next := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → Bool

/-- All members of a list pass a test. -/
def every {α : Type} (p : α → Bool) (l : List α) : Bool :=
  List.rec true (fun x _ ih => pick (p x) ih false) l

/-- The bound for the missing sum if all missing points have at least a certain `d`, from which
`K` is made. -/
def bound (F : ℕ) (caps : List (ℕ × ℕ)) (u vu K : ℕ) : ℕ :=
  force (Nat.land vu K) fun w =>
    List.rec 0 (fun p _ ih => Nat.add (Nat.mul p.1 (Nat.mod (Nat.add (Nat.land w p.2) u) F)) ih) caps

/-- The first `d` for which the bound is too small. -/
def top (F U : ℕ) (L : Level) (u vu E : ℕ) (fuel d : ℕ) : ℕ :=
  Nat.rec (fun d => d) (fun _ next d =>
    pick (Nat.ble E (bound F L.caps u vu (Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub U d)) 1) L.ones)))
      (force (Nat.succ d) next) d) fuel d

/-- The larger of two numbers. -/
def larger (x y : ℕ) : ℕ := pick (Nat.ble x y) y x

/-- A mask for one more point. -/
def wide (sh m : ℕ) : ℕ := Nat.add m (Nat.shiftLeft m sh)

/-- The sets of one kind after a new point: all old ones, and with the new point those with a property. -/
def growSome (X sh : ℕ) (p : ℕ → Bool) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec [] (fun q _ ih => (q.1, wide sh q.2) :: pick (p q.1) ((Nat.add q.1 X, q.2) :: ih) ih) l

/-- The sets of the other kind: all old ones with the new point, and without it those with a property. -/
def growAll (X sh : ℕ) (p : ℕ → Bool) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec [] (fun q _ ih => (Nat.add q.1 X, q.2) :: pick (p q.1) ((q.1, wide sh q.2) :: ih) ih) l

/-- One choice of the number `f` of new core points. -/
def value (F P : ℕ) (L : Level) (next : Next) (c v u a E dl sl ups : ℕ) (dn up : List (ℕ × ℕ))
    (side : Bool) (Q ux cnt m vx : ℕ) (T : List (ℕ × ℕ × ℕ)) (σ f : ℕ) : Bool :=
  force (Nat.shiftRight σ f) fun σ' =>
  pick L.last
    (pick (Nat.beq σ' E)
      (pick (pick (Nat.ble (Nat.add m f) dl) (Nat.ble sl (pick side 1 0)) true)
        (force (Nat.sub (Nat.shiftRight vx f) ux) fun y => pick (Nat.beq (Nat.land y L.cap) y) false true)
        true)
      true)
    (pick (Nat.ble E σ') true
      (force (Nat.sub E σ') fun E' => force (Nat.add a cnt) fun a' => force (Nat.add c f) fun c' =>
        pick (pick L.quick (Nat.ble E' (Nat.mul (Nat.mul a' (Nat.pow 2 c')) (Nat.gcd E' P))) true)
          (pick (pick (Nat.ble (Nat.add m f) dl) (Nat.ble sl (pick side 1 0)) true)
            (force (Nat.shiftRight vx f) fun vf => force (Nat.sub vf ux) fun y =>
              pick (Nat.beq (Nat.land y L.cap) y)
                (force (Nat.add v (Nat.shiftLeft vf L.shift)) fun v' =>
                  force (Nat.add u (Nat.shiftLeft ux L.shift)) fun u' =>
                  force (Nat.add m f) fun d =>
                  force (pick side (Nat.add ups L.X) ups) fun ups' =>
                  next c' v' u' a' E' d (pick side 1 0) ups'
                    (pick side (growSome L.X L.shift (fun R => Nat.beq (Nat.land R Q) Q) dn)
                      (growAll L.X L.shift (fun R => Nat.beq (Nat.land R Q) 0) dn))
                    (pick side (growAll L.X L.shift (fun R => Nat.beq (Nat.land R Q) 0) up)
                      (growSome L.X L.shift (fun R => Nat.beq (Nat.land R Q) Q) up))
                    (pick (Nat.beq f 0) T ((L.X, f, Nat.mul F L.ones) :: T)))
                true)
            true)
          true))

/-- All choices of `f` with `lo ≤ m + f < hi`. -/
def leaf (F lo hi : ℕ) (val : ℕ → ℕ → List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool)
    (m vx : ℕ) (T : List (ℕ × ℕ × ℕ)) : Bool :=
  force (Nat.mod vx F) fun σ => force (Nat.sub lo m) fun f₀ =>
    Nat.rec (fun _ => true) (fun _ ih f => pick (val m vx T σ f) (force (Nat.succ f) ih) false)
      (Nat.sub (Nat.sub hi m) f₀) f₀

/-- All choices of the number of core points of the free kinds. -/
def free (X sh hi : ℕ) (lf : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool) (l : List (ℕ × ℕ × ℕ)) :
    ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool :=
  List.rec lf (fun e _ ih m vx T =>
    Nat.rec (fun _ m vx => ih m vx ((Nat.add e.1 X, e.2.1, e.2.2) :: T))
      (fun _ rest j m vx =>
        pick (ih m vx (pick (Nat.beq j 0) ((e.1, e.2.1, wide sh e.2.2) :: T)
            ((Nat.add e.1 X, j, e.2.2) :: (e.1, Nat.sub e.2.1 j, wide sh e.2.2) :: T)))
          (force (Nat.succ m) fun m' => pick (Nat.ble hi m') true
            (force (Nat.sub vx (Nat.shiftRight (Nat.land vx e.2.2) 1)) fun vx' => rest (Nat.succ j) m' vx'))
          false)
      e.2.1 0 m vx) l

/-- Separate the kinds of core points that are decided by the side and the set `Q`. Kinds that meet `full`
belong to the new point, and kinds that meet `none` do not. -/
def sort (X sh hi full none : ℕ) (fr : List (ℕ × ℕ × ℕ) → ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool)
    (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool :=
  List.rec fr (fun e _ ih l' m vx T =>
    pick (Nat.beq (Nat.land e.1 full) 0)
      (pick (Nat.beq (Nat.land e.1 none) 0) (ih (e :: l') m vx T) (ih l' m vx ((e.1, e.2.1, wide sh e.2.2) :: T)))
      (pick (Nat.beq (Nat.land e.1 none) 0)
        (force (Nat.add m e.2.1) fun m' => pick (Nat.ble hi m') true
          (force (Nat.land vx e.2.2) fun w => force (Nat.add (Nat.sub vx w) (Nat.shiftRight w e.2.1)) fun vx' =>
            ih l' m' vx' ((Nat.add e.1 X, e.2.1, e.2.2) :: T)))
        true)) l

/-- All ways to add one point. -/
def step (F U P : ℕ) (L : Level) (next : Next) : Next := fun c v u a E dl sl ups dn up T =>
  force (Nat.sub v u) fun vu =>
  force (larger dl (larger (Nat.sub U (Nat.log2 E))
    (pick L.last (Nat.sub (Nat.sub U c) (Nat.log2 (Nat.gcd E P))) 0))) fun lo =>
  force (top F U L u vu E U lo) fun hi =>
  pick (Nat.ble hi lo) true
    (pick (Nat.ble (Nat.add c hi) U)
      (force (Nat.sub (Nat.sub L.X 1) ups) fun lows =>
        pick (every (fun q => force (Nat.land q.1 lows) fun full =>
            force (Nat.sub ups (Nat.land q.1 ups)) fun none =>
            force (Nat.land v q.2) fun vx => force (Nat.land u q.2) fun ux => force (Nat.mod ux F) fun cnt =>
            sort L.X L.shift hi full none (free L.X L.shift hi (leaf F lo hi
              (value F P L next c v u a E dl sl ups dn up false q.1 ux cnt))) T [] 0 vx []) up)
          (pick L.first true
            (every (fun q => force (Nat.land q.1 ups) fun full =>
              force (Nat.sub lows (Nat.land q.1 lows)) fun none =>
              force (Nat.land v q.2) fun vx => force (Nat.land u q.2) fun ux => force (Nat.mod ux F) fun cnt =>
              sort L.X L.shift hi full none (free L.X L.shift hi (leaf F lo hi
                (value F P L next c v u a E dl sl ups dn up true q.1 ux cnt))) T [] 0 vx []) dn))
          false)
      false)

/-! ## The constants of the levels -/

/-- The number whose field `S` is `g |S|`, for `S < 2^s`. -/
def fields (b : ℕ) (g : ℕ → ℕ) : ℕ → (ℕ → ℕ)
  | 0 => fun k => g k
  | s+1 => fun k => fields b g s k + fields b g s (k+1) * 2^(b*2^s)

/-- The constants. -/
def level (U b w s : ℕ) : Level where
  X := 2^s
  shift := b*2^s
  ones := fields b (fun _ => 1) s 0
  caps := (List.range (w-s)).map fun j => ((w-s).choose (j+1), fields b (fun k => 2^(U-(k+j+1))-1) s 0)
  cap := fields b (fun k => 2^(U-(k+1))-1) s 0
  first := Nat.beq s 0
  last := Nat.beq (w-s) 1
  quick := Nat.beq (w-s) 2

/-- Evaluate the members of a list of pairs. -/
def forceList {α : Type} (l : List (ℕ × ℕ)) (f : List (ℕ × ℕ) → α) : α :=
  List.rec (fun f => f []) (fun p _ ih f => force p.1 fun x => force p.2 fun y => ih fun l => f ((x, y) :: l)) l f

/-- Evaluate the constants of a level. -/
def forceLevel {α : Type} (L : Level) (f : Level → α) : α :=
  force L.X fun X => force L.shift fun sh => force L.ones fun o => forceList L.caps fun cs =>
  force L.cap fun cap => pick L.first
    (pick L.last (f ⟨X, sh, o, cs, cap, true, true, false⟩)
      (pick L.quick (f ⟨X, sh, o, cs, cap, true, false, true⟩) (f ⟨X, sh, o, cs, cap, true, false, false⟩)))
    (pick L.last (f ⟨X, sh, o, cs, cap, false, true, false⟩)
      (pick L.quick (f ⟨X, sh, o, cs, cap, false, false, true⟩) (f ⟨X, sh, o, cs, cap, false, false, false⟩)))

/-- The search from the level with `s` placed points on, if `f` is the search from the next level on. -/
def build (F U P b w : ℕ) (s : ℕ) (f : Next) : Next :=
  Nat.rec (fun f => f) (fun s ih f => forceLevel (level U b w s) fun L => ih (step F U P L f)) s f

/-- There is no system with `w` points and the sum `t·2^(-U)`. -/
def search (U b w t : ℕ) : Bool :=
  force (2^b-1) fun F => force (2^U) fun P => force (t-P) fun E =>
    build F U P b w w (fun _ _ _ _ _ _ _ _ _ _ _ => true) 0 P 1 1 E 1 0 0 [(0, F)] [(0, F)] []

end CliqueTopology.Search
