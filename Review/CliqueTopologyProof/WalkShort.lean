module

public import Review.CliqueTopologyProof.WalkDefs

@[expose] public section

/-! # A shorter walk through the graphs, in parts

`WalkDefs` has a walk through all graphs with at least `f` cliques. In most of them some vertex is adjacent
to all others, and then the number is twice a number for one vertex less. The walk here leaves out these
graphs. In the others every core point has a neighbour among the placed points, so in the end no point is
left. A table says how large the sum of a state with `r` unused points must be, and `WalkBound` proves it.

The walk is cut into parts. A part has a window for each of the first points. It looks only at the graphs for
which a key of the state after the first point lies in the first window, that of the state after the second
point in the second window, and so on. The key is the number `v` of the state modulo a number `K`. -/

namespace CliqueTopology.Walk

open CliqueMore (force)
open CliqueTopology.Search (pick larger wide forceList)

/-- The number `r` of a table. Each number has 16 binary digits. -/
def look (U r : ℕ) : ℕ := Nat.land (Nat.shiftRight U (Nat.mul 16 r)) 65535

/-- The least of the numbers `2^g * (2^s * u (r-g) - a)` for `g ≤ r`. -/
def least (U s a r : ℕ) : ℕ :=
  Nat.rec (Nat.sub (Nat.shiftLeft (look U 0) s) a)
    (fun j ih => force (Nat.sub (Nat.shiftLeft (look U (Nat.succ j)) s) a) fun x => force (Nat.mul 2 ih) fun y =>
      pick (Nat.ble x y) x y) r

/-- All numbers `g` of new core points. With `r` unused points after the step the new sum must be large enough. -/
def freshShort (U s a : ℕ) (val : ℕ → ℕ → Bool) (σ k g : ℕ) : Bool :=
  Nat.rec (fun _ => true) (fun r ih g => force (Nat.add a (Nat.shiftRight σ g)) fun a' =>
    pick (pick (Nat.ble (Nat.shiftLeft (look U r) s) a') (val g a') true) (force (Nat.succ g) ih) false) k g

/-- The end of a step. The degree of the new point must be at least `lo`. -/
def finishShort (n F U s sh c v a : ℕ) (next : Node) : Part := fun m lo vx P T =>
  force (Nat.sub lo m) fun g₀ => force (Nat.mod vx F) fun σ => force (Nat.succ s) fun s' =>
    freshShort U s' a (fun g a' =>
      force (Nat.sub (Nat.pow 2 sh) 1) fun full => forceList P fun P => forceTriples T fun T =>
      force (Nat.mul 2 sh) fun sh' => force (Nat.add c g) fun c' =>
      force (Nat.add v (Nat.shiftLeft (Nat.shiftRight vx g) sh)) fun v' => force (Nat.add m g) fun d =>
        next s' sh' c' v' a' ((d, full) :: P) (pick (Nat.beq g 0) T ((1, g, full) :: T)))
      σ (Nat.sub (Nat.sub n (Nat.add s c)) g₀) g₀

/-- A state. Without unused points its number of cliques must be allowed: `M` has a binary digit 1 for each number
that is allowed. Otherwise all steps are made, and `next` looks at the states after the next point. -/
def stepShort (n U M F : ℕ) (next : Node) : Node := fun s sh c v a P T =>
  Nat.rec (Nat.beq (Nat.land (Nat.shiftRight M (Nat.shiftRight a s)) 1) 1)
    (fun r _ => force (least U (Nat.succ s) a r) fun need =>
      placed F sh need (kinds F sh need (finishShort n F U s sh c v a next) T) P 0 1 v [] [])
    (Nat.sub n (Nat.add s c))

/-- A state and all states after it, for at most `fuel` states one after the other. -/
def nodeShort (n U M F fuel : ℕ) : Node :=
  Nat.rec (fun _ _ _ _ _ _ _ => false) (fun _ next => stepShort n U M F next) fuel

/-- As `nodeShort`, but a state whose key is not in its window is left out. The first window is for this state. -/
def nodeShortIn (K n U M F fuel : ℕ) (W : List (ℕ × ℕ)) : Node :=
  List.rec (nodeShort n U M F fuel) (fun w _ next s sh c v a P T =>
    pick (force (Nat.mod v K) fun k => pick (Nat.ble w.1 k) (Nat.ble w.2 k) true) true
      (stepShort n U M F next s sh c v a P T)) W

/-- The part of the walk with the windows `W` for the states after the first, second, … point. After them `fuel` more
states are looked at one after the other. -/
def walkShort (K b n U fuel : ℕ) (l : List ℕ) (W : List (ℕ × ℕ)) : Bool :=
  force (digits l) fun M => force (Nat.sub (Nat.pow 2 b) 1) fun F => force (Nat.pow 2 n) fun v =>
    stepShort n U M F (nodeShortIn K n U M F fuel W) 0 b 0 v v [] []

end CliqueTopology.Walk
