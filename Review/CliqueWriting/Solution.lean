module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.ModEq
public import Mathlib.Basic.Real.Basic
public import Review.CliqueWritingProof.Algorithm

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

/-- The same frame in the proof modules. -/
def Frame.up (F : Frame C X) : CliqueTopology.Frame C X := ⟨F.level, F.sees, F.level_ne, F.nested⟩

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

/-- The same group in the proof modules. -/
def Group.up : Group ℓ t g → CliqueTopology.Group ℓ t g
  | .shift => .shift
  | .offset j => .offset j
  | .group p => .group p
  | .data r => .data r
  | .outside => .outside

/-- The way back. -/
def Group.down : CliqueTopology.Group ℓ t g → Group ℓ t g
  | .shift => .shift
  | .offset j => .offset j
  | .group p => .group p
  | .data r => .data r
  | .outside => .outside

theorem Group.down_up (x : Group ℓ t g) : Group.down x.up = x := by cases x <;> rfl

theorem Group.up_down (x : CliqueTopology.Group ℓ t g) : (Group.down x).up = x := by cases x <;> rfl

theorem Group.up_inj {x y : Group ℓ t g} : x.up = y.up ↔ x = y :=
  ⟨fun h => by rw [← x.down_up, h, y.down_up], congrArg _⟩

theorem seenBy_iff (c : ℕ → ℕ → Bool) (x : Group ℓ t g) (p : Block ℓ t g) :
    CliqueTopology.seenBy c x.up p ↔ seenBy c x p := by
  cases x <;> rcases p with p | i <;> exact Iff.rfl

theorem sizes_iff [Fintype C] {h : ℕ} (group : C → Group ℓ t g) :
    CliqueTopology.Sizes h (fun x => (group x).up) ↔ Sizes h group := by
  have key (y : Group ℓ t g) : #{c | (group c).up = y.up} = #{c | group c = y} :=
    congrArg card (filter_congr fun c _ => Group.up_inj)
  refine and_congr ?_ (and_congr (forall_congr' fun j => ?_) (and_congr (forall_congr' fun p => ?_)
    (forall_congr' fun r => ?_)))
  · rw [← key]; rfl
  · rw [← key]; rfl
  · rw [← key]; rfl
  · rw [← key]; rfl

theorem block_iff [Fintype C] {F : Frame C X} {h : ℕ} {group : C → Group ℓ t g}
    {at_ : Block ℓ t g → X} {c : ℕ → ℕ → Bool} :
    CliqueTopology.IsBlock F.up h (fun x => (group x).up) at_ c ↔ IsBlock F h group at_ c :=
  and_congr (sizes_iff group) (and_congr Iff.rfl (and_congr Iff.rfl
    (forall₂_congr fun _ _ => iff_congr Iff.rfl (seenBy_iff ..))))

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

/-- The same plan in the proof modules. -/
def up (p : Plan) : CliqueTopology.Plan := ⟨p.a₀, p.K, p.ℓ, p.t, p.g⟩

theorem up_place (p : Plan) : ∀ k, p.up.place k = p.place k
  | 0 => rfl
  | 1 => rfl
  | k+2 => congrArg (· + p.t (k+1) * 2^p.ℓ (k+1)) (up_place p (k+1))

theorem up_b (p : Plan) : p.up.b = p.b := up_place p _

theorem up_shift (p : Plan) (k : ℕ) : p.up.shift k = p.shift k :=
  congrArg (· + 1 - p.t k * (2*p.g k+3)) (up_place p k)

theorem up_last (p : Plan) (k : ℕ) : p.up.last k = p.last k := by
  unfold CliqueTopology.Plan.last last
  rw [up_place]
  rfl

theorem up_admissible (p : Plan) {m : ℕ} : p.up.Admissible m ↔ p.Admissible m := by
  unfold CliqueTopology.Plan.Admissible Admissible
  simp only [up_place, up_shift, up_last, up_b]
  exact Iff.rfl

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

theorem off_eq {J : Finset ℕ} (hJ : J ⊆ range (2*t)) : off t J = CliqueTopology.off t J := by
  unfold off
  split
  · rename_i h
    have h1 := mem_range.mp (hJ (J.min'_mem h))
    have e : J = insert (J.min' h) (J.erase (J.min' h)) := (insert_erase (J.min'_mem h)).symm
    conv_rhs => rw [e]
    refine (CliqueTopology.off_insert (by omega) fun i hi => ?_).symm
    exact J.min'_lt_of_mem_erase_min' h hi
  · rename_i h
    rw [not_nonempty_iff_eq_empty.mp h, CliqueTopology.off_empty]

theorem gain_eq (c : ℕ → ℕ → Bool) (I : Finset ℕ) : gain t c I = CliqueTopology.Writing.gain t c I := by
  unfold gain CliqueTopology.Writing.gain
  refine sum_congr rfl fun J hJ => ?_
  rw [off_eq (mem_powerset.mp hJ)]
  rfl

theorem term_eq (h : ℕ) (c : ℕ → ℕ → Bool) (S : Finset (Names ℓ g)) :
    term h t c S = CliqueTopology.Writing.term h t c S := by
  rw [term, gain_eq]
  rfl

/-- The number of antichains that meet a block is the starting value plus the terms of all sets `S` that
some data point sees. -/
theorem block_value [Fintype C] [Fintype X] (ht : 1 ≤ t) {F : Frame C X} {h : ℕ}
    {group : C → Group ℓ t g} {at_ : Block ℓ t g → X} {c : ℕ → ℕ → Bool}
    (block : IsBlock F h group at_ c) (p : Block ℓ t g) :
    (F.part (F.same (at_ p)) : ℤ) = start h ℓ t g +
      ∑ S : Finset (Names ℓ g) with (through S).Nonempty, term h t c S := by
  simp only [term_eq]
  exact CliqueTopology.Writing.block_value ht (block_iff.mpr block) p

#print axioms block_value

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
  intro a
  have h1 := CliqueTopology.Writing.address_value h hℓ ht room c hr
  have h1 : term h t c (address ℓ g r) = 2^(a+t*r) * (2^(t+1) - 1 + word t c r) := by
    rw [term_eq]
    exact h1
  refine ⟨CliqueTopology.Writing.through_address hℓ room hr, ?_, h1, ?_⟩
  · rw [gain_eq]
    exact CliqueTopology.Writing.gain_one ht c r
  · rw [h1]
    refine (Int.modEq_iff_dvd.mpr ⟨-2, ?_⟩)
    rw [pow_add 2 (a+t*r) t, pow_succ]
    ring

#print axioms address_value

/-- The sets `S` that some data point sees and that are not a full address, so proper subsets of one. -/
def Part (S : Finset (Names ℓ g)) : Prop := (through S).Nonempty ∧ ∀ r < 2^ℓ, S ≠ address ℓ g r

/-- The groups of proper subsets. The missing weight of such a set is `t(j+2g+2)` for some `j`, and only
data points up to `j - 2` see all of it. So its term depends only on the words up to `j - 2`. -/
theorem group_index (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) {S : Finset (Names ℓ g)} (hS : Part S) :
    ∃ j, missing t S = t*(j+2*g+2) ∧ (∀ r ∈ through S, r+2 ≤ j) ∧
      ∀ (h : ℕ) (c c' : ℕ → ℕ → Bool), (∀ r, r+2 ≤ j → ∀ i < t, c i r = c' i r) →
        term h t c S = term h t c' S := by
  obtain ⟨j, h1, h2⟩ := CliqueTopology.Writing.group_index hℓ ht hS
  refine ⟨j, h1, h2, fun h c c' same => ?_⟩
  rw [term_eq, term_eq, CliqueTopology.Writing.term, CliqueTopology.Writing.term,
    CliqueTopology.Writing.gain_congr (I := CliqueTopology.Writing.through S)
      fun r hr => same r (h2 r hr)]

#print axioms group_index

/-- The set `S` has at most one parity point and at most one check of each pair. -/
def Candidate (S : Finset (Names ℓ g)) : Prop :=
  ¬(.inl false ∈ S ∧ .inl true ∈ S) ∧
    ∀ j, ¬(.inr (.inr (j, false)) ∈ S ∧ .inr (.inr (j, true)) ∈ S)

/-- Every set that some data point sees is a candidate, and there are `2^(ℓ-1)·3^(g+1)` candidates. -/
theorem candidates (ℓ g : ℕ) :
    (∀ S : Finset (Names ℓ g), (through S).Nonempty → Candidate S) ∧
      #{S : Finset (Names ℓ g) | Candidate S} = 2^(ℓ-1) * 3^(g+1) := by
  exact ⟨fun _ h => CliqueTopology.Writing.through_candidate h, CliqueTopology.Writing.candidate_card⟩

#print axioms candidates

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

theorem groups_eq (ℓ h g t : ℕ) (c : ℕ → ℕ → Bool) (j : ℕ) :
    groups ℓ h g t c j = CliqueTopology.Writing.groups ℓ h g t c j :=
  sum_congr rfl fun S _ => term_eq h c S

theorem allGroups_eq (ℓ h g t : ℕ) (c : ℕ → ℕ → Bool) :
    allGroups ℓ h g t c = CliqueTopology.Writing.allGroups ℓ h g t c :=
  sum_congr rfl fun S _ => term_eq h c S

theorem addressTerm_eq {ℓ h g t : ℕ} (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) (room : ℓ ≤ 2^g) (c : ℕ → ℕ → Bool)
    {r : ℕ} (hr : r < 2^ℓ) : addressTerm ℓ h g t c r = CliqueTopology.Writing.addressValue h g t c r := by
  rw [addressTerm, term_eq]
  exact CliqueTopology.Writing.address_value h hℓ ht room c hr

theorem up_bits (p : Plan) (c : ℕ → Bool) (k : ℕ) : p.up.bits c k = p.bits c k := by
  funext i r
  unfold CliqueTopology.Plan.bits bits
  rw [up_place]
  rfl

theorem initial_eq (p : Plan) (κ : ℕ) :
    p.initial κ = CliqueTopology.Writing.initial p.up κ + ∑ j ∈ range p.a₀, 2^j := by
  unfold initial CliqueTopology.Writing.initial
  simp only [up_shift]
  exact add_right_comm _ _ _

theorem added_eq (p : Plan) {m : ℕ} (adm : p.Admissible m) (c : ℕ → Bool) {k : ℕ} (hk : k < p.K) :
    p.added c k = CliqueTopology.Writing.added p.up c k := by
  obtain ⟨h1, h2, h3, -⟩ := adm.2.1 (k+1) (by omega) hk
  unfold added CliqueTopology.Writing.added
  rw [up_bits, up_shift, allGroups_eq]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun r hr => ?_)
  exact addressTerm_eq h1 h2 h3 _ (mem_range.mp hr)

theorem after_eq (p : Plan) {m κ : ℕ} (adm : p.Admissible m) {c : ℕ → Bool} {k : ℕ} (hk : k ≤ p.K) :
    p.after κ c k = CliqueTopology.Writing.count p.up κ c k := by
  have h1 : ∑ k' ∈ range k, p.added c k' = ∑ k' ∈ range k, CliqueTopology.Writing.added p.up c k' :=
    sum_congr rfl fun k' hk' => added_eq p adm c ((mem_range.mp hk').trans_le hk)
  have h2 : ∑ j ∈ range p.a₀, (2:ℤ)^(j + (c j).toNat) =
      ∑ j ∈ range p.a₀, 2^j + ∑ j ∈ range p.a₀, 2^j * ((c j).toNat : ℤ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases c j <;> simp [pow_succ]
    ring
  rw [after, initial_eq, h1, CliqueTopology.Writing.count]
  change _ = _ + ∑ j ∈ range p.a₀, (2:ℤ)^(j + (c j).toNat) + _
  rw [h2]
  ring

theorem current_eq (p : Plan) {m κ : ℕ} (adm : p.Admissible m) {c : ℕ → Bool} {k r : ℕ} (hk : k < p.K)
    (hr : r < 2^p.ℓ (k+1)) : p.current κ c k r = CliqueTopology.Writing.current p.up κ c k r := by
  obtain ⟨h1, h2, h3, -⟩ := adm.2.1 (k+1) (by omega) hk
  unfold current CliqueTopology.Writing.current CliqueTopology.Writing.before
  rw [up_bits, up_shift, after_eq p adm hk.le, groups_eq]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun r' hr' => ?_)
  exact addressTerm_eq h1 h2 h3 _ ((mem_range.mp hr').trans hr)

theorem follows_iff (p : Plan) {m κ : ℕ} (adm : p.Admissible m) {y : ℕ} {c : ℕ → Bool} :
    p.Follows κ y c ↔ CliqueTopology.Writing.Follows p.up κ c y := by
  unfold Follows CliqueTopology.Writing.Follows
  rw [initial_eq]
  refine and_congr Iff.rfl (forall₂_congr fun k hk => forall₂_congr fun r hr => ?_)
  rw [current_eq p adm hk hr, up_place, up_bits]
  exact Iff.rfl

theorem isFrame_up {p : Plan} {κ : ℕ} {c : ℕ → Bool} {F : Frame (Fin κ) p.Points} (h : p.IsFrame c F) :
    p.up.IsFrame c F.up := by
  refine ⟨h.1, fun k => ⟨(h.2 k).1, ?_⟩⟩
  obtain ⟨group, h1, h2, h3⟩ := (h.2 k).2
  refine ⟨fun x => (group x).up, fun x => ?_, fun x => ?_, ?_⟩
  · rw [up_shift]
    exact Group.up_inj.trans (h1 x)
  · rw [up_last]
    exact Group.up_inj.trans (h2 x)
  · simp only [up_shift, up_place]
    exact block_iff.mpr h3

/-- The current count before a word depends only on the bits that have been chosen before it. So the rules
determine the words one after another. -/
theorem current_early (p : Plan) {m κ : ℕ} (adm : p.Admissible m) {c c' : ℕ → Bool} {k r : ℕ}
    (hk : k < p.K) (hr : r < 2^p.ℓ (k+1))
    (same : ∀ j < p.place (k+1) + p.t (k+1)*r, c j = c' j) : p.current κ c k r = p.current κ c' k r := by
  rw [current_eq p adm hk hr, current_eq p adm hk hr]
  exact CliqueTopology.Writing.current_congr (up_admissible p |>.mpr adm) hk
    fun j hj => same j (by rwa [up_place] at hj)

#print axioms current_early

/-- The rules can be followed, for every target `y`. -/
theorem can_follow (p : Plan) {m κ : ℕ} (adm : p.Admissible m) (y : ℕ) : ∃ c, p.Follows κ y c := by
  exact ⟨_, (follows_iff p adm).mpr
    (CliqueTopology.Writing.run_follows (up_admissible p |>.mpr adm) y)⟩

#print axioms can_follow

/-- The algorithm is right. If the data follow the rules, then the value after all blocks is the number of
antichains of the frame with these data, and it agrees with the target modulo `2^b`. -/
theorem follow_count (p : Plan) {m κ : ℕ} (adm : p.Admissible m) (hκ : m ≤ κ) {y : ℕ} {c : ℕ → Bool}
    (h : p.Follows κ y c) {F : Frame (Fin κ) p.Points} (hF : p.IsFrame c F) :
    (F.count : ℤ) = p.after κ c p.K ∧ F.count ≡ y [MOD 2^p.b] := by
  have h1 := CliqueTopology.Writing.count_final (up_admissible p |>.mpr adm) hκ (isFrame_up hF)
  have h2 := CliqueTopology.Writing.follows_count (up_admissible p |>.mpr adm)
    ((follows_iff p adm).mp h) p.K le_rfl
  have h3 : (F.count : ℤ) = p.after κ c p.K := by
    rw [after_eq p adm le_rfl]
    exact h1
  refine ⟨h3, ?_⟩
  rw [← after_eq p adm le_rfl, ← h3, up_place] at h2
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by exact_mod_cast h2))

#print axioms follow_count

end Plan

/-! ## The recount -/

/-- The recount of one level: exclude or include each point of the list, and keep the core points that all
included points see. -/
def tally (F : Frame C X) : List X → Finset C → ℕ
  | [], A => 2^#A
  | x :: l, A => tally F l A + tally F l (A ∩ F.sees x)

theorem tally_eq (F : Frame C X) : ∀ l A, tally F l A = CliqueTopology.Writing.tally F.up l A
  | [], _ => rfl
  | x :: l, A => by
    rw [tally, tally_eq F l, tally_eq F l]
    rfl

/-- For a list of different points of one level the recount gives the number of antichains that meet them, plus
the number of all sets of core points. -/
theorem recount [Fintype C] (F : Frame C X) {l : List X} (hl : l.Nodup) :
    tally F l univ = F.part l.toFinset + 2^Fintype.card C := by
  rw [tally_eq]
  exact (CliqueTopology.Writing.recount F.up hl).symm

#print axioms recount

end FiniteMath.Verification.CliqueWriting
