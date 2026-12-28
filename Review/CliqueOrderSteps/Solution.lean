module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Antichain
public import Mathlib.Basic.Real.Basic
public import Review.CliqueTopologyProof.SmallOrders
public import Review.CliqueTopologyProof.OrderPlanTarget
public import Review.CliqueTopologyProof.OrderSchedule

@[expose] public section

/-! # The construction of orders with a prescribed number of antichains, step by step

The numbered statements of the appendix of the paper on clique counts that constructs orders. An
order has a core, whose points are pairwise incomparable, and further points on both sides of it. All
antichains are counted, with the empty one. -/

noncomputable section
namespace FiniteMath.Verification.CliqueOrderSteps

open Finset
open scoped Classical

variable {C X : Type} {ℓ t g : ℕ}

/-! ## Orders with a core -/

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

/-- The number `γ` of a frame. The next theorem says that it is the number of antichains. -/
def Frame.count [Fintype C] [Fintype X] (F : Frame C X) : ℕ := 2^Fintype.card C + F.meeting

/-! The proof modules repeat all definitions of this file word for word, in the namespace
`CliqueTopology`. Frames, groups and plans are types of their own there. The maps `up` and `down`
carry them from one copy to the other. -/

/-- The same frame in the proof modules. -/
def Frame.up (F : Frame C X) : CliqueTopology.Frame C X := ⟨F.level, F.sees, F.level_ne, F.nested⟩

/-- The way back. -/
def Frame.down (F : CliqueTopology.Frame C X) : Frame C X := ⟨F.level, F.sees, F.level_ne, F.nested⟩

/-- The lemma on frames. The relation of a frame is an order. Further points are ordered by their
levels. A core point that a further point does not see lies below it if the level is positive, and
above it if the level is negative. An antichain consists of further points of one level and of core
points that all of them see. The numbers `count` and `part` count the antichains, and those that meet
the points of one level. -/
theorem frame_count [Fintype C] [Fintype X] (F : Frame C X) :
    ∃ P : PartialOrder (C ⊕ X),
      (∀ c c', ¬P.lt (.inl c) (.inl c')) ∧
      (∀ x y, P.lt (.inr x) (.inr y) ↔ F.level x < F.level y) ∧
      (∀ c x, P.lt (.inl c) (.inr x) ↔ 0 < F.level x ∧ c ∉ F.sees x) ∧
      (∀ c x, P.lt (.inr x) (.inl c) ↔ F.level x < 0 ∧ c ∉ F.sees x) ∧
      (∀ A : Set (C ⊕ X), IsAntichain P.le A ↔
        (∀ x y, .inr x ∈ A → .inr y ∈ A → F.level x = F.level y) ∧
        ∀ c x, .inl c ∈ A → .inr x ∈ A → c ∈ F.sees x) ∧
      {A : Set (C ⊕ X) | IsAntichain P.le A}.ncard = F.count ∧
      ∀ x, {A : Set (C ⊕ X) | IsAntichain P.le A ∧ ∃ y ∈ F.same x, .inr y ∈ A}.ncard =
        F.part (F.same x) := by
  exact CliqueTopology.frame_count F.up

#print axioms frame_count

/-- The lemma on correction points. The core has `κ` points, numbered from 0. The points on one side
(`side` says whether it is the positive one) see only the first `b` of them. Then `ν` further points
can be added on this side such that the number of antichains grows by `Δ`. -/
theorem corrections {κ b ν Δ : ℕ} [Fintype X] (F : Frame (Fin κ) X) (side : Prop) (hb : b ≤ κ)
    (low : ∀ x, (0 < F.level x ↔ side) → ∀ c ∈ F.sees x, c.val < b)
    (multiple : 2^b ∣ Δ) (large : 2^(κ+1) ≤ Δ) (small : Δ < 2^(κ+3))
    (enough : κ - b + 7 ≤ ν) (few : ν ≤ 2^(κ+1-b)) :
    ∃ F' : Frame (Fin κ) (X ⊕ Fin ν),
      (∀ x, F'.level (.inl x) = F.level x ∧ F'.sees (.inl x) = F.sees x) ∧
      (∀ j, 0 < F'.level (.inr j) ↔ side) ∧ F'.count = F.count + Δ := by
  obtain ⟨F', h1, h2, h3⟩ :=
    CliqueTopology.corrections F.up side hb low multiple large small enough few
  exact ⟨Frame.down F', h1, h2, h3⟩

#print axioms corrections

/-! ## Small targets -/

/-- The number of antichains of an order on `n` points, counting the empty one. An antichain is a
set of points no two of which are comparable. Orders are written as `≤`, so distinct points are
meant. -/
def antichainCount {n : ℕ} (P : PartialOrder (Fin n)) : ℕ :=
  {S : Set (Fin n) | IsAntichain P.le S}.ncard

/-- Let `y` have `w` binary digits one, and let `z` be its binary logarithm, rounded down. For every `n`
with `z + w - 1 ≤ n ≤ y - 1` there is an order on `n` points with exactly `y` antichains. In particular
this holds whenever `2z ≤ n < y`. -/
theorem small_orders {y : ℕ} (hy : 1 ≤ y) :
    (∀ n, Nat.log 2 y + (Nat.digits 2 y).count 1 ≤ n + 1 → n + 1 ≤ y →
      ∃ P : PartialOrder (Fin n), antichainCount P = y) ∧
    ∀ n, 2*Nat.log 2 y ≤ n → n < y → ∃ P : PartialOrder (Fin n), antichainCount P = y := by
  exact CliqueTopology.small_orders hy

#print axioms small_orders

/-! ## Addresses -/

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

/-- The lemma on addresses. No address contains another one, and the missing weight of an address
and of its proper subsets is as in the paper. -/
theorem order_addresses (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) (room : ℓ ≤ 2^g) (r : Fin (2^ℓ)) :
    (∀ r' : Fin (2^ℓ), address ℓ g r ⊆ address ℓ g r' → r = r') ∧
    ∑ p ∈ (address ℓ g r)ᶜ, weight t p = t*(r.val+2*g+2) ∧
    ∀ S, S ⊂ address ℓ g r → t*(r.val+2*g+2) + 2*t ≤ ∑ p ∈ Sᶜ, weight t p := by
  exact CliqueTopology.order_addresses hℓ ht room r

#print axioms order_addresses

/-! ## One block -/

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

theorem Group.down_eq {x : CliqueTopology.Group ℓ t g} {y : Group ℓ t g} :
    Group.down x = y ↔ x = y.up := by
  rw [← Group.up_inj, Group.up_down]

theorem block_down [Fintype C] {F : CliqueTopology.Frame C X} {h : ℕ}
    {group : C → CliqueTopology.Group ℓ t g} {at_ : Block ℓ t g → X} {c : ℕ → ℕ → Bool}
    (block : CliqueTopology.IsBlock F h group at_ c) :
    IsBlock (Frame.down F) h (fun x => Group.down (group x)) at_ c := by
  refine block_iff.mp ?_
  simp only [Group.up_down]
  exact block

/-- The number of points of a block, and the number of its active core points, which are those of the
offsets, of the groups of `P` and of the data. -/
theorem block_numbers (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) : Fintype.card (Block ℓ t g) = ℓ+1+2*g+2*t ∧
    (2*t-1) + ∑ p : Names ℓ g, weight t p + 2^ℓ = (t+1)*2^ℓ + t*(4*g+5) - 1 := by
  exact CliqueTopology.block_numbers hℓ ht

#print axioms block_numbers

/-- The lemma on one bit. Two frames are the same, except that the data bit `c i r` of a block is zero in
the first and one in the second. Then the numbers of antichains differ by `2^p` modulo `2^(p+1)`,
where `p = a + tr + i` and `a = h + t(2g+3) - 1`. -/
theorem order_switch [Fintype C] [Fintype X] (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) (room : ℓ ≤ 2^g)
    {F F' : Frame C X} {h : ℕ} {group : C → Group ℓ t g} {at_ : Block ℓ t g → X}
    {c c' : ℕ → ℕ → Bool} (block : IsBlock F h group at_ c) (block' : IsBlock F' h group at_ c')
    (levels : F.level = F'.level) (rest : ∀ x ∉ Set.range at_, F.sees x = F'.sees x)
    {i r : ℕ} (hi : i < t) (hr : r < 2^ℓ) (zero : c i r = false) (one : c' i r = true)
    (others : ∀ i' r', (i', r') ≠ (i, r) → c' i' r' = c i' r') :
    let p := h + t*(2*g+3) - 1 + t*r + i
    F'.count ≡ F.count + 2^p [MOD 2^(p+1)] := by
  exact CliqueTopology.order_switch hℓ ht room (block_iff.mpr block) (block_iff.mpr block') levels
    rest hi hr zero one others

#print axioms order_switch

/-- The bound for the number of antichains that meet a block. -/
def blockBound (h ℓ t g : ℕ) : ℕ :=
  (2*t+1) * 2^(h+2^ℓ+2*t-1) * ∏ p : Names ℓ g, (1 + 2^weight t p)

/-- The lemma on the size of a block. -/
theorem block_size [Fintype C] [Fintype X] (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) (room : ℓ ≤ 2^g)
    {F : Frame C X} {h : ℕ} {group : C → Group ℓ t g} {at_ : Block ℓ t g → X}
    {c : ℕ → ℕ → Bool} (block : IsBlock F h group at_ c) (p : Block ℓ t g) :
    F.part (F.same (at_ p)) ≤ blockBound h ℓ t g := by
  exact CliqueTopology.block_size hℓ ht room (block_iff.mpr block) p

#print axioms block_size

/-! ## Plans -/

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

/-- The number `X` of further points. -/
def points (p : Plan) : ℕ := p.a₀ + ∑ k ∈ Icc 1 p.K, (p.ℓ k+1+2*p.g k+2*p.t k)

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

/-- The way back. -/
def down (p : CliqueTopology.Plan) : Plan := ⟨p.a₀, p.K, p.ℓ, p.t, p.g⟩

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

theorem isFrame_down {p : Plan} {κ : ℕ} {c : ℕ → Bool}
    {F : CliqueTopology.Frame (Fin κ) p.up.Points} (h : p.up.IsFrame c F) :
    p.IsFrame c (Frame.down F) := by
  refine ⟨h.1, fun k => ⟨(h.2 k).1, ?_⟩⟩
  obtain ⟨group, h1, h2, h3⟩ := (h.2 k).2
  simp only [up_shift, up_last, up_place] at h1 h2 h3
  exact ⟨fun x => Group.down (group x), fun x => Group.down_eq.trans (h1 x),
    fun x => Group.down_eq.trans (h2 x), block_down h3⟩

/-- The lemma on plans. An admissible plan gives a frame for every choice of the data bits. Each bit sets
one place, and every integer is reached modulo `2^b`. -/
theorem plan_frame (p : Plan) {m κ : ℕ} (adm : p.Admissible m) (hκ : m ≤ κ) :
    ∃ F : (ℕ → Bool) → Frame (Fin κ) p.Points, (∀ c, p.IsFrame c (F c)) ∧
      (∀ c, ∀ j < p.b, c j = false →
        (F (Function.update c j true)).count ≡ (F c).count + 2^j [MOD 2^(j+1)]) ∧
      ∀ y, ∃ c, (F c).count ≡ y [MOD 2^p.b] := by
  obtain ⟨F, h1, h2, h3⟩ := CliqueTopology.Plan.plan_frame p.up (up_admissible p |>.mpr adm) hκ
  rw [up_b] at h2 h3
  exact ⟨fun c => Frame.down (F c), fun c => isFrame_down (h1 c), h2, h3⟩

#print axioms plan_frame

/-- The condition on the number `n` of points. -/
def Room (p : Plan) (n z : ℕ) : Prop :=
  2*z + p.points + 3 ≤ n + p.b ∧ n + 2 ≤ z + p.points + 2^(z-1-p.b)

theorem up_room (p : Plan) {n z : ℕ} : p.up.Room n z ↔ p.Room n z := by
  unfold CliqueTopology.Plan.Room Room
  rw [up_b]
  exact Iff.rfl

/-- The proposition on plans. If at most `2^(z-2)` antichains meet the further points, for all data, then
every `y` with `z` as its binary logarithm, rounded down, is the number of antichains of an order on `n`
points. The core that is used has `z - 2` points. -/
theorem plan_to_order (p : Plan) {m n z : ℕ} (adm : p.Admissible m) (hz : m + 2 ≤ z)
    (few : ∀ c, ∀ F : Frame (Fin (z-2)) p.Points, p.IsFrame c F → F.meeting ≤ 2^(z-2))
    (room : p.Room n z) {y : ℕ} (hy : Nat.log 2 y = z) :
    ∃ P : PartialOrder (Fin n), antichainCount P = y := by
  exact CliqueTopology.Plan.plan_to_order p.up (up_admissible p |>.mpr adm) hz
    (fun c F hF => few c (Frame.down F) (isFrame_down hF)) (up_room p |>.mpr room) hy

#print axioms plan_to_order

/-- The bound `U` for the number of antichains that meet the further points. -/
def bound (p : Plan) : ℕ :=
  2^(p.a₀+1) + ∑ k ∈ Icc 1 p.K, blockBound (p.shift k) (p.ℓ k) (p.t k) (p.g k)

/-- A certificate for the pair `(n, z)`: an admissible plan with at least one block on the first `m` core
points, for some `m ≤ z - 2`, whose bound is at most `2^(z-2)`, with the condition on `n`. -/
def Certifies (p : Plan) (n z : ℕ) : Prop :=
  1 ≤ p.K ∧ (∃ m, p.Admissible m ∧ m + 2 ≤ z) ∧ p.bound ≤ 2^(z-2) ∧ p.Room n z

theorem up_bound (p : Plan) : p.up.bound = p.bound :=
  congrArg (2^(p.a₀+1) + ·) (sum_congr rfl fun k _ =>
    congrArg (blockBound · (p.ℓ k) (p.t k) (p.g k)) (up_shift p k))

theorem up_certifies (p : Plan) {n z : ℕ} : p.up.Certifies n z ↔ p.Certifies n z := by
  unfold CliqueTopology.Plan.Certifies Certifies
  rw [up_bound, up_room]
  simp only [up_admissible]
  exact Iff.rfl

/-- The proposition on certificates. -/
theorem certified {n z : ℕ} (hn : 1 ≤ n) (hz : 1 ≤ z) (h : ∃ p : Plan, p.Certifies n z) {y : ℕ}
    (hy : Nat.log 2 y = z) : ∃ P : PartialOrder (Fin n), antichainCount P = y := by
  obtain ⟨p, hp⟩ := h
  exact CliqueTopology.Plan.certified hn hz ⟨p.up, up_certifies p |>.mpr hp⟩ hy

#print axioms certified

/-- The proposition on the schedule. Let `s`, `g`, `N` be positive with `N ≤ 2^g`, and let `m < 2^N`. There
is an admissible plan on the first `m` core points with few further points that leaves few places
free. Here `e = 2g + 10·2^s - 9`, and the quotient is rounded down. -/
theorem order_plan {s g N m : ℕ} (hs : 0 < s) (hg : 0 < g) (hN : 0 < N) (hNg : N ≤ 2^g)
    (hm : m < 2^N) :
    let e := 2*g + 10*2^s - 9
    ∃ p : Plan, p.Admissible m ∧ (∀ k, 1 ≤ k → k ≤ p.K → p.g k = g) ∧
      m < p.b + 200*(2*g+3) ∧ p.K < N ∧
      (∀ k, 1 ≤ k → k ≤ p.K → p.ℓ k+1+2*g+2*p.t k ≤ N+e+g+26) ∧
      p.points ≤ 10*g + 14 + N + e + N*(N+s+2*e)/(2*s) + (2*s+1)*(2*s+3*g+18) := by
  obtain ⟨p, h1, h2, h3, h4⟩ := CliqueTopology.Plan.order_plan hs hg hN hNg hm
  exact ⟨down p, (up_admissible (down p)).mp h1, h2, (up_b (down p)).symm ▸ h3, h4⟩

#print axioms order_plan

end Plan
end FiniteMath.Verification.CliqueOrderSteps
