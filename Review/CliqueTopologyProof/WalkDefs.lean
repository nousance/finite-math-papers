module

public import Review.CliqueTopologyProof.SearchDefs

@[expose] public section

/-! # A walk through all graphs with many cliques

Let `H` be the complement of a graph on `n` vertices. Take away vertices of largest degree in `H` until
no edge of `H` is left. The rest is the core. Backwards, the vertices outside the core are placed one by
one, and each has the largest degree in the part of `H` that is there. The walk goes through all ways to
place them.

Sets of placed points and fields are as in `SearchDefs`: the point placed as number `i` has the weight
`2^i`, and field `S` of `v` is `2^(n-d(S))` if `S` has no edge of `H` and 0 otherwise, where `d(S)` is the
number of core points with a neighbour in `S`. With `s` placed points the sum `a` of the fields is `2^s`
times the number of cliques, if there is no further edge. Every choice makes the final number smaller.
So a choice is given up when the number of cliques becomes smaller than `f`. -/

namespace CliqueTopology.Walk

open CliqueMore (force)
open CliqueTopology.Search (pick larger wide forceList)

/-- A state: the number `s` of placed points, the width `b·2^s` of `v`, the number of core points in use,
`v`, the sum of the fields, for each placed point its degree and the mask of the sets without it, and for
each kind of core points their degree, their number and the mask of the sets without a neighbour. -/
abbrev Node := ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → Bool

/-- A state inside of a step: the number of neighbours of the new point so far, the largest degree so far,
the fields of the sets with the new point, and the two lists. -/
abbrev Part := ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → Bool

/-- Evaluate the members of a list of triples. -/
def forceTriples (l : List (ℕ × ℕ × ℕ)) (f : List (ℕ × ℕ × ℕ) → Bool) : Bool :=
  List.rec (fun f => f []) (fun p _ ih f => force p.1 fun x => force p.2.1 fun y => force p.2.2 fun z =>
    ih fun l => f ((x, y, z) :: l)) l f

/-- All numbers `g` of new core points, as long as the sum is large enough. -/
def fresh (need : ℕ) (val : ℕ → ℕ → Bool) (σ fuel g : ℕ) : Bool :=
  Nat.rec (fun _ => true) (fun _ ih g => force (Nat.shiftRight σ g) fun q =>
    pick (Nat.ble need q) (pick (val g q) (force (Nat.succ g) ih) false) true) fuel g

/-- The end of a step. The degree of the new point must be at least `lo`. -/
def finish (n F s sh c v a need : ℕ) (next : Node) : Part := fun m lo vx P T =>
  force (Nat.sub lo m) fun g₀ => force (Nat.mod vx F) fun σ =>
    fresh need (fun g q =>
      force (Nat.sub (Nat.pow 2 sh) 1) fun full => forceList P fun P => forceTriples T fun T =>
      force (Nat.succ s) fun s' => force (Nat.mul 2 sh) fun sh' => force (Nat.add c g) fun c' =>
      force (Nat.add v (Nat.shiftLeft (Nat.shiftRight vx g) sh)) fun v' => force (Nat.add a q) fun a' =>
      force (Nat.add m g) fun d =>
        next s' sh' c' v' a' ((d, full) :: P) (pick (Nat.beq g 0) T ((1, g, full) :: T)))
      σ (Nat.sub (Nat.sub n (Nat.add s c)) g₀) g₀

/-- For each kind of core points, all numbers of neighbours of the new point. -/
def kinds (F sh need : ℕ) (fin : Part) (l : List (ℕ × ℕ × ℕ)) : Part :=
  List.rec fin (fun e _ ih m lo vx P T =>
    force (larger lo e.1) fun lo₀ => force (larger lo (Nat.succ e.1)) fun lo₁ =>
    Nat.rec (fun _ m vx => ih m lo₁ vx P ((Nat.succ e.1, e.2.1, e.2.2) :: T))
      (fun _ rest j m vx =>
        pick (pick (Nat.beq j 0) (ih m lo₀ vx P ((e.1, e.2.1, wide sh e.2.2) :: T))
            (ih m lo₁ vx P ((Nat.succ e.1, j, e.2.2) :: (e.1, Nat.sub e.2.1 j, wide sh e.2.2) :: T)))
          (force (Nat.sub vx (Nat.shiftRight (Nat.land vx e.2.2) 1)) fun vx' =>
            pick (Nat.ble need (Nat.mod vx' F)) (force (Nat.succ m) fun m' => rest (Nat.succ j) m' vx') true)
          false)
      e.2.1 0 m vx) l

/-- For each placed point the choice whether it is a neighbour of the new point. -/
def placed (F sh need : ℕ) (fin : Part) (l : List (ℕ × ℕ)) : Part :=
  List.rec fin (fun e _ ih m lo vx P T =>
    pick (force (larger lo e.1) fun lo => ih m lo vx ((e.1, wide sh e.2) :: P) T)
      (force (Nat.land vx e.2) fun vx' => pick (Nat.ble need (Nat.mod vx' F))
        (force (Nat.succ e.1) fun d => force (larger lo d) fun lo => force (Nat.succ m) fun m =>
          ih m lo vx' ((d, wide sh e.2) :: P) T) true)
      false) l

/-- A state with its test and all steps. `M` has a binary digit 1 for each number that is allowed. -/
def node (n f M F : ℕ) (fuel : ℕ) : Node :=
  Nat.rec (fun _ _ _ _ _ _ _ => false) (fun _ next s sh c v a P T =>
    pick (Nat.beq (Nat.land (Nat.shiftRight M (Nat.shiftRight a s)) 1) 1)
      (force (Nat.sub (Nat.mul f (Nat.pow 2 (Nat.succ s))) a) fun need =>
        placed F sh need (kinds F sh need (finish n F s sh c v a need next) T) P 0 1 v [] [])
      false) fuel

/-- The number with the digits 1 at the places of a list. -/
def digits (l : List ℕ) : ℕ := List.rec 0 (fun k _ ih => Nat.lor (Nat.pow 2 k) ih) l

/-- Every clique count on `n` vertices that is at least `f` is in the list. -/
def walk (b n f fuel : ℕ) (l : List ℕ) : Bool :=
  force (digits l) fun M => force (Nat.sub (Nat.pow 2 b) 1) fun F => force (Nat.pow 2 n) fun v =>
    node n f M F fuel 0 b 0 v v [] []

end CliqueTopology.Walk
