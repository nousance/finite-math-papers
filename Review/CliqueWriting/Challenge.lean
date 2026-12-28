module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.ModEq
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Writing one word at a time

The last section of the paper on clique counts. The contribution of a block of a plan has a fixed part and
a part for each set of points of the block that some data point sees. The words of `t` digits are chosen
one after another, each from the current count, and at the end the count agrees with the target at all
places of the plan. All antichains are counted, with the empty one. -/

noncomputable section
namespace FiniteMath.Verification.CliqueWriting

open Finset
open scoped Classical

variable {C X : Type} {ℓ t g : ℕ}

/-! ## Orders with a core, blocks and plans

These definitions are those of `CliqueOrderSteps`. -/

/-- A frame with core `C` and further points `X`. Each further point has a level, which is a nonzero
real number, and sees some core points. The points of positive level form one side of the core, those
of negative level the other. On each side the points of smaller absolute level are nearer, and nearer
points see more. -/
structure Frame (C X : Type) where
  level : X → ℝ
  sees : X → Finset C
  level_ne : ∀ x, level x ≠ 0
  nested : ∀ x y, (0 < level x ↔ 0 < level y) → |level x| < |level y| → sees y ⊆ sees x

/-- The further points of the same level as `x`. -/
def Frame.same [Fintype X] (F : Frame C X) (x : X) : Finset X :=
  univ.filter fun y => F.level y = F.level x

/-- The core points that every point of `S` sees. -/
def Frame.common [Fintype C] (F : Frame C X) (S : Finset X) : Finset C :=
  univ.filter fun c => ∀ x ∈ S, c ∈ F.sees x

/-- The sum of `2^|common S|` over the nonempty subsets `S` of `R`. -/
def Frame.part [Fintype C] (F : Frame C X) (R : Finset X) : ℕ :=
  ∑ S ∈ R.powerset with S.Nonempty, 2^#(F.common S)

/-- The sum of these numbers over the sets `R` of all further points of one level. -/
def Frame.meeting [Fintype C] [Fintype X] (F : Frame C X) : ℕ :=
  ∑ R ∈ univ.image F.same, F.part R

/-- The number of antichains of a frame, by the lemma on frames. -/
def Frame.count [Fintype C] [Fintype X] (F : Frame C X) : ℕ := 2^Fintype.card C + F.meeting

/-- The set `P` of a block: two parity points (`false` is number 0, `true` is number 1), the positions
`1, …, ℓ-1` (where `i` stands for the position `i + 1`), and `g` pairs of checks. -/
abbrev Names (ℓ g : ℕ) := Bool ⊕ Fin (ℓ-1) ⊕ Fin g × Bool

/-- The positions with digit zero in `r`. -/
def zeros (ℓ r : ℕ) : Finset (Fin (ℓ-1)) := univ.filter fun i => r.testBit (i.val+1) = false

/-- The address of `r`: the parity point of its last digit, these positions, and the checks that name
the digits of their number. -/
def address (ℓ g r : ℕ) : Finset (Names ℓ g) :=
  univ.filter fun x => match x with
    | .inl b => b = r.testBit 0
    | .inr (.inl i) => i ∈ zeros ℓ r
    | .inr (.inr (j, b)) => (#(zeros ℓ r)).testBit j = b

/-- The weight of a point of `P`. -/
def weight (t : ℕ) : Names ℓ g → ℕ
  | .inl b => if b then 2*t else 3*t
  | .inr (.inl i) => t*2^(i.val+1)
  | .inr (.inr _) => 2*t

/-- The points of a block: the set `P` and `2t` selectors, numbered from 0. -/
abbrev Block (ℓ t g : ℕ) := Names ℓ g ⊕ Fin (2*t)

/-- The groups of core points for one block, as in the table: shift points, offset points (where `j`
stands for the offset `j + 1`), a group for each point of `P`, data points, and the core points that no
point of the block sees. -/
inductive Group (ℓ t g : ℕ)
  | shift
  | offset (j : Fin (2*t-1))
  | group (p : Names ℓ g)
  | data (r : Fin (2^ℓ))
  | outside

/-- The points of the block that see a core point of the given group, as in the table. The data bits
are `c i r`. -/
def seenBy (c : ℕ → ℕ → Bool) : Group ℓ t g → Block ℓ t g → Prop
  | .shift, _ => True
  | .offset _, .inl _ => True
  | .offset j, .inr i => j.val + 1 ≤ i.val
  | .group p, .inl p' => p' ≠ p
  | .group _, .inr _ => True
  | .data r, .inl p => p ∈ address ℓ g r
  | .data r, .inr i => ∃ i' < t, i.val = 2*i' + (c i' r).toNat
  | .outside, _ => False

/-- The sizes of the groups, as in the table. The groups may lie in the core in any order. -/
def Sizes [Fintype C] (h : ℕ) (group : C → Group ℓ t g) : Prop :=
  #{c | group c = .shift} = h ∧ (∀ j, #{c | group c = .offset j} = 1) ∧
  (∀ p, #{c | group c = .group p} = weight t p) ∧ ∀ r, #{c | group c = .data r} = 1

/-- The block, with `h` shift points and the data bits `c`, is the set of all points of one level of the
frame. The function `at_` names its points, and `group` gives the group of each core point. -/
def IsBlock [Fintype C] (F : Frame C X) (h : ℕ) (group : C → Group ℓ t g) (at_ : Block ℓ t g → X)
    (c : ℕ → ℕ → Bool) : Prop :=
  Sizes h group ∧ at_.Injective ∧
  (∀ p x, F.level x = F.level (at_ p) ↔ x ∈ Set.range at_) ∧
  ∀ k p, k ∈ F.sees (at_ p) ↔ seenBy c (group k) p

/-- A plan: `a₀` single points and `K` blocks. The block `k`, for `1 ≤ k ≤ K`, has the parameters `ℓ k`,
`t k` and `g k`. Other values of the three functions are not used. -/
structure Plan where
  a₀ : ℕ
  K : ℕ
  ℓ : ℕ → ℕ
  t : ℕ → ℕ
  g : ℕ → ℕ

namespace Plan

/-- The first place `a_k` of the block `k`, for `k ≥ 1`. It has the value `a₀` for `k = 0` as well. -/
def place (p : Plan) : ℕ → ℕ
  | 0 => p.a₀
  | 1 => p.a₀
  | k+2 => p.place (k+1) + p.t (k+1) * 2^p.ℓ (k+1)

/-- The number `b` of places that the plan sets. -/
def b (p : Plan) : ℕ := p.place (p.K+1)

/-- The number `h_k` of shift points of the block `k`. In an admissible plan nothing is cut off. -/
def shift (p : Plan) (k : ℕ) : ℕ := p.place k + 1 - p.t k * (2*p.g k+3)

/-- The number `m_k` of core points up to the last active one of the unit `k`. -/
def last (p : Plan) (k : ℕ) : ℕ :=
  if k = 0 then p.a₀ else p.place (k+1) + 2^p.ℓ k + p.t k * (2*p.g k+2)

/-- The plan is a plan on the first `m` core points and is admissible. -/
def Admissible (p : Plan) (m : ℕ) : Prop :=
  p.a₀ ≤ m ∧
  (∀ k, 1 ≤ k → k ≤ p.K → 1 ≤ p.ℓ k ∧ 1 ≤ p.t k ∧ p.ℓ k ≤ 2^p.g k ∧
    p.last k ≤ m ∧ p.t k * (2*p.g k+3) ≤ p.place k + 1) ∧
  (∀ k, k + 2 ≤ p.K → p.last k ≤ p.shift (k+2)) ∧
  (1 ≤ p.K → p.last (p.K-1) ≤ p.b)

/-- The further points of a plan: the single points and the points of the blocks. Here `k` stands for
the block `k + 1`. -/
abbrev Points (p : Plan) := Fin p.a₀ ⊕ Σ k : Fin p.K, Block (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1))

/-- The frame `F` belongs to the plan with the data bits `c`, one for each place below `b`. The core has
`κ` points, numbered from 0. The single point `j` sees the first `j` of them, and one more if its bit is
one. The block `k` has the first `h_k` core points as shift points, and its active points are the next
ones, up to `m_k`. Its bit `c i r` is that of the place `a_k + t_k r + i`. The blocks with even number are
on the positive side together with the single points, and those with larger number are nearer. -/
def IsFrame (p : Plan) {κ : ℕ} (c : ℕ → Bool) (F : Frame (Fin κ) p.Points) : Prop :=
  (∀ j : Fin p.a₀, F.level (.inl j) = p.K + p.a₀ - j.val ∧
    ∀ x, x ∈ F.sees (.inl j) ↔ x.val < j.val + (c j).toNat) ∧
  ∀ k : Fin p.K, (∀ x, F.level (.inr ⟨k, x⟩) = (-1)^(k.val+1) * (p.K - k.val : ℝ)) ∧
    ∃ group : Fin κ → Group (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1)),
      (∀ x, group x = .shift ↔ x.val < p.shift (k+1)) ∧
      (∀ x, group x = .outside ↔ p.last (k+1) ≤ x.val) ∧
      IsBlock F (p.shift (k+1)) group (fun x => .inr ⟨k, x⟩)
        fun i r => c (p.place (k+1) + p.t (k+1) * r + i)

end Plan

/-! ## The contribution of a block -/

/-- The set `J_r` of the selectors that the data point `r` sees. -/
def selectors (t : ℕ) (c : ℕ → ℕ → Bool) (r : ℕ) : Finset ℕ :=
  (range t).image fun i => 2*i + (c i r).toNat

/-- The number `off(J)`: the smallest number in `J`, and `2t - 1` for the empty set. -/
def off (t : ℕ) (J : Finset ℕ) : ℕ := if h : J.Nonempty then J.min' h else 2*t-1

/-- The missing weight `W(S)`. -/
def missing (t : ℕ) (S : Finset (Names ℓ g)) : ℕ := ∑ p ∈ Sᶜ, weight t p

/-- The set `I(S)` of the data points that all points of `S` see. -/
def through (S : Finset (Names ℓ g)) : Finset ℕ := (range (2^ℓ)).filter fun r => S ⊆ address ℓ g r

/-- The number `D(I)`. The sum is over all sets `J` of selectors, the empty one included. -/
def gain (t : ℕ) (c : ℕ → ℕ → Bool) (I : Finset ℕ) : ℤ :=
  ∑ J ∈ (range (2*t)).powerset, 2^off t J * (2^#(I.filter fun r => J ⊆ selectors t c r) - 1)

/-- The starting value of a block. It can be negative. -/
def start (h ℓ t g : ℕ) : ℤ :=
  2^(h+2*t-1) * ((2*t+1) * ∏ p : Names ℓ g, (1 + 2^weight t p) -
    2^(missing t (∅ : Finset (Names ℓ g)) + 2^ℓ))

/-- What is added for the set `S`. -/
def term (h t : ℕ) (c : ℕ → ℕ → Bool) (S : Finset (Names ℓ g)) : ℤ :=
  2^(h + missing t S) * gain t c (through S)

/-- The word `d_r`, whose binary digits are the data bits at the address of `r`. -/
def word (t : ℕ) (c : ℕ → ℕ → Bool) (r : ℕ) : ℕ := ∑ i ∈ range t, 2^i * (c i r).toNat

/-- The number of antichains that meet a block is the starting value plus the terms of all sets `S` that
some data point sees. -/
theorem block_value [Fintype C] [Fintype X] (ht : 1 ≤ t) {F : Frame C X} {h : ℕ}
    {group : C → Group ℓ t g} {at_ : Block ℓ t g → X} {c : ℕ → ℕ → Bool}
    (block : IsBlock F h group at_ c) (p : Block ℓ t g) :
    (F.part (F.same (at_ p)) : ℤ) = start h ℓ t g +
      ∑ S : Finset (Names ℓ g) with (through S).Nonempty, term h t c S := by
  sorry

/-- The key case. Only the data point `r` sees all of the full address `S_r`. The value of `D` for one data
point, and the contribution of the address, with `a = h + t(2g+3) - 1`. At its own `t` places the address
adds `d_r - 1`. -/
theorem address_value (h : ℕ) (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) (room : ℓ ≤ 2^g) (c : ℕ → ℕ → Bool) {r : ℕ}
    (hr : r < 2^ℓ) :
    let a := h + t*(2*g+3) - 1
    through (address ℓ g r) = {r} ∧
      gain t c {r} = 2^(t-1) * (2^(t+1) - 1 + word t c r) ∧
      term h t c (address ℓ g r) = 2^(a+t*r) * (2^(t+1) - 1 + word t c r) ∧
      term h t c (address ℓ g r) ≡ 2^(a+t*r) * (word t c r - 1) [ZMOD 2^(a+t*r+t)] := by
  sorry

/-- The sets `S` that some data point sees and that are not a full address, so proper subsets of one. -/
def Part (S : Finset (Names ℓ g)) : Prop := (through S).Nonempty ∧ ∀ r < 2^ℓ, S ≠ address ℓ g r

/-- The groups of proper subsets. The missing weight of such a set is `t(j+2g+2)` for some `j`, and only
data points up to `j - 2` see all of it. So its term depends only on the words up to `j - 2`. -/
theorem group_index (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) {S : Finset (Names ℓ g)} (hS : Part S) :
    ∃ j, missing t S = t*(j+2*g+2) ∧ (∀ r ∈ through S, r+2 ≤ j) ∧
      ∀ (h : ℕ) (c c' : ℕ → ℕ → Bool), (∀ r, r+2 ≤ j → ∀ i < t, c i r = c' i r) →
        term h t c S = term h t c' S := by
  sorry

/-- The set `S` has at most one parity point and at most one check of each pair. -/
def Candidate (S : Finset (Names ℓ g)) : Prop :=
  ¬(.inl false ∈ S ∧ .inl true ∈ S) ∧
    ∀ j, ¬(.inr (.inr (j, false)) ∈ S ∧ .inr (.inr (j, true)) ∈ S)

/-- Every set that some data point sees is a candidate, and there are `2^(ℓ-1)·3^(g+1)` candidates. -/
theorem candidates (ℓ g : ℕ) :
    (∀ S : Finset (Names ℓ g), (through S).Nonempty → Candidate S) ∧
      #{S : Finset (Names ℓ g) | Candidate S} = 2^(ℓ-1) * 3^(g+1) := by
  sorry

/-! ## The algorithm

The core has `κ` points. As in `CliqueOrderSteps`, the data bit `c j` belongs to the place `j`, and `k`
stands for the block `k + 1`. -/

/-- The groups through `j`: the terms of the sets of `Part` with missing weight at most `t(j+2g+2)`. -/
def groups (ℓ h g t : ℕ) (c : ℕ → ℕ → Bool) (j : ℕ) : ℤ :=
  ∑ S : Finset (Names ℓ g) with Part S ∧ missing t S ≤ t*(j+2*g+2), term h t c S

/-- All groups of a block. -/
def allGroups (ℓ h g t : ℕ) (c : ℕ → ℕ → Bool) : ℤ :=
  ∑ S : Finset (Names ℓ g) with Part S, term h t c S

/-- The term of a full address. -/
def addressTerm (ℓ h g t : ℕ) (c : ℕ → ℕ → Bool) (r : ℕ) : ℤ := term h t c (address ℓ g r)

namespace Plan

/-- The data bits of the block `k + 1`. -/
def bits (p : Plan) (c : ℕ → Bool) (k i r : ℕ) : Bool := c (p.place (k+1) + p.t (k+1) * r + i)

/-- The start of the algorithm: the core, the zero settings of the single points, and the starting values of
all blocks. -/
def initial (p : Plan) (κ : ℕ) : ℤ :=
  2^κ + ∑ j ∈ range p.a₀, 2^j +
    ∑ k ∈ range p.K, start (p.shift (k+1)) (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1))

/-- What the block `k + 1` adds: all its groups and the terms of all its addresses. -/
def added (p : Plan) (c : ℕ → Bool) (k : ℕ) : ℤ :=
  allGroups (p.ℓ (k+1)) (p.shift (k+1)) (p.g (k+1)) (p.t (k+1)) (p.bits c k) +
    ∑ r ∈ range (2^p.ℓ (k+1)),
      addressTerm (p.ℓ (k+1)) (p.shift (k+1)) (p.g (k+1)) (p.t (k+1)) (p.bits c k) r

/-- The count after the single points and the first `k` blocks. -/
def after (p : Plan) (κ : ℕ) (c : ℕ → Bool) (k : ℕ) : ℤ :=
  p.initial κ + ∑ j ∈ range p.a₀, 2^j * ((c j).toNat : ℤ) + ∑ k' ∈ range k, p.added c k'

/-- The current count `B` before the word `r` of the block `k + 1` is chosen. The groups through `r + 1` and
the terms of the earlier addresses have been added. -/
def current (p : Plan) (κ : ℕ) (c : ℕ → Bool) (k r : ℕ) : ℤ :=
  p.after κ c k + groups (p.ℓ (k+1)) (p.shift (k+1)) (p.g (k+1)) (p.t (k+1)) (p.bits c k) (r+1) +
    ∑ r' ∈ range r, addressTerm (p.ℓ (k+1)) (p.shift (k+1)) (p.g (k+1)) (p.t (k+1)) (p.bits c k) r'

/-- The data follow the rules of the algorithm for the target `y`. The single points add the required low
`a₀` bits. Each word is `⌊(y-B)/2^(a+tr)⌋ + 1` modulo `2^t`. -/
def Follows (p : Plan) (κ : ℕ) (y : ℕ) (c : ℕ → Bool) : Prop :=
  (∑ j ∈ range p.a₀, 2^j * ((c j).toNat : ℤ)) = (y - p.initial κ) % 2^p.a₀ ∧
  ∀ k < p.K, ∀ r < 2^p.ℓ (k+1), (word (p.t (k+1)) (p.bits c k) r : ℤ) =
    ((y - p.current κ c k r) / 2^(p.place (k+1) + p.t (k+1)*r) + 1) % 2^p.t (k+1)

/-- The current count before a word depends only on the bits that have been chosen before it. So the rules
determine the words one after another. -/
theorem current_early (p : Plan) {m κ : ℕ} (adm : p.Admissible m) {c c' : ℕ → Bool} {k r : ℕ}
    (hk : k < p.K) (hr : r < 2^p.ℓ (k+1))
    (same : ∀ j < p.place (k+1) + p.t (k+1)*r, c j = c' j) : p.current κ c k r = p.current κ c' k r := by
  sorry

/-- The rules can be followed, for every target `y`. -/
theorem can_follow (p : Plan) {m κ : ℕ} (adm : p.Admissible m) (y : ℕ) : ∃ c, p.Follows κ y c := by
  sorry

/-- The algorithm is right. If the data follow the rules, then the value after all blocks is the number of
antichains of the frame with these data, and it agrees with the target modulo `2^b`. -/
theorem follow_count (p : Plan) {m κ : ℕ} (adm : p.Admissible m) (hκ : m ≤ κ) {y : ℕ} {c : ℕ → Bool}
    (h : p.Follows κ y c) {F : Frame (Fin κ) p.Points} (hF : p.IsFrame c F) :
    (F.count : ℤ) = p.after κ c p.K ∧ F.count ≡ y [MOD 2^p.b] := by
  sorry

end Plan

/-! ## The recount -/

/-- The recount of one level: exclude or include each point of the list, and keep the core points that all
included points see. -/
def tally (F : Frame C X) : List X → Finset C → ℕ
  | [], A => 2^#A
  | x :: l, A => tally F l A + tally F l (A ∩ F.sees x)

/-- For a list of different points of one level the recount gives the number of antichains that meet them, plus
the number of all sets of core points. -/
theorem recount [Fintype C] (F : Frame C X) {l : List X} (hl : l.Nodup) :
    tally F l univ = F.part l.toFinset + 2^Fintype.card C := by
  sorry

end FiniteMath.Verification.CliqueWriting
