module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Antichain
public import Mathlib.Basic.Real.Basic
public import Review.CliqueWindowProof.Lemma

@[expose] public section

/-! # Few points for many digits

The lemma on windows and the point budget of the last appendix of the paper on clique counts. Further
points on one side of the core write a word of `w` digits with four points for nine digits. All antichains
are counted, with the empty one. -/

noncomputable section
namespace FiniteMath.Verification.CliqueWindows

open Finset
open scoped Classical

variable {C X : Type} {ℓ t g : ℕ}

/-! ## Windows -/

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

/-- The same frame in this file. -/
def Frame.down (F : CliqueTopology.Frame C X) : Frame C X := ⟨F.level, F.sees, F.level_ne, F.nested⟩

/-- The number `H(v)` of ones in the binary expansion of `v`. -/
def ones (v : ℕ) : ℕ := (Nat.digits 2 v).count 1

/-- The bound `C(w)`. The first values are 0, 1, 2, 2, 3, 3, 4, 4, 4, 5, and nine more digits cost four more
points. -/
def cap : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 3 | 5 => 3 | 6 => 4 | 7 => 4 | 8 => 4 | 9 => 5
  | w+10 => 4 + cap (w+1)

theorem cap_eq (w : ℕ) : cap w = CliqueTopology.Windows.cap w := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases Nat.lt_or_ge w 10 with h | h
    · interval_cases w <;> rfl
    · obtain ⟨k, rfl⟩ : ∃ k, w = k+10 := ⟨w-10, by omega⟩
      rw [cap, CliqueTopology.Windows.cap, ih (k+1) (by omega)]

/-- The first claim of the lemma on windows. The core has `κ` points, numbered from 0. The points on one side
of a frame (`side` says whether it is the positive one) see only the first `j` of them, and the window is
the `w` core points after these. Let `v < 2^w`. For every `ν` from `min(C(w), H(v))` to `H(v)` one can add `ν`
further points on this side that see the first `j` core points, called the prefix, and part of the window
such that the number of antichains grows by `2^j·v`. -/
theorem window_lemma {κ j w v ν : ℕ} [Fintype X] (F : Frame (Fin κ) X) (side : Prop) (core : j + w ≤ κ)
    (low : ∀ x, (0 < F.level x ↔ side) → ∀ c ∈ F.sees x, c.val < j) (hv : v < 2^w)
    (few : min (cap w) (ones v) ≤ ν) (many : ν ≤ ones v) :
    ∃ F' : Frame (Fin κ) (X ⊕ Fin ν),
      (∀ x, F'.level (.inl x) = F.level x ∧ F'.sees (.inl x) = F.sees x) ∧
      (∀ i, (0 < F'.level (.inr i) ↔ side) ∧ (∀ c : Fin κ, c.val < j → c ∈ F'.sees (.inr i)) ∧
        ∀ c ∈ F'.sees (.inr i), c.val < j+w) ∧ F'.count = F.count + 2^j*v := by
  rw [cap_eq] at few
  obtain ⟨F', h1, h2, h3⟩ := CliqueTopology.window_added F.up side core low hv few many
  exact ⟨Frame.down F', h1, h2, h3⟩

#print axioms window_lemma

/-- The second claim of the lemma on windows. The core has nine points, and there are at most four further
points, all on one side of it. The only number below 512 that is not the number of antichains that meet
the further points of such a frame is 507. -/
theorem only_507 : {v : ℕ | v < 512 ∧ ¬∃ ν ≤ 4, ∃ F : Frame (Fin 9) (Fin ν),
    (∀ x y, 0 < F.level x ↔ 0 < F.level y) ∧ F.meeting = v} = {507} := by
  rw [← CliqueTopology.missing_value]
  ext v
  refine and_congr_right fun _ => not_congr (exists_congr fun ν => and_congr_right fun _ => ?_)
  exact ⟨fun ⟨F, h⟩ => ⟨F.up, h⟩, fun ⟨F, h⟩ => ⟨Frame.down F, h⟩⟩

#print axioms only_507

/-! ## The point budget -/

/-- The number of antichains of an order on `n` points, counting the empty one. An antichain is a
set of points no two of which are comparable. Orders are written as `≤`, so distinct points are
meant. -/
def antichainCount {n : ℕ} (P : PartialOrder (Fin n)) : ℕ :=
  {S : Set (Fin n) | IsAntichain P.le S}.ncard

/-- The first case of the proposition on the point budget, without a plan. Here `z` is the binary logarithm
of `y`, rounded down. -/
theorem budget_without_plan {n y : ℕ} (hn : 1 ≤ n) (hy : n < y)
    (room : Nat.log 2 y + min (cap (Nat.log 2 y)) (ones y - 1) ≤ n) :
    ∃ P : PartialOrder (Fin n), antichainCount P = y := by
  rw [cap_eq] at room
  exact CliqueTopology.budget_small hy room

#print axioms budget_without_plan

/-- The set `P` of a block: two parity points (`false` is number 0, `true` is number 1), the positions
`1, …, ℓ-1` (where `i` stands for the position `i + 1`), and `g` pairs of checks. -/
abbrev Names (ℓ g : ℕ) := Bool ⊕ Fin (ℓ-1) ⊕ Fin g × Bool

/-- The weight of a point of `P`. -/
def weight (t : ℕ) : Names ℓ g → ℕ
  | .inl b => if b then 2*t else 3*t
  | .inr (.inl i) => t*2^(i.val+1)
  | .inr (.inr _) => 2*t

/-- The bound for the number of antichains that meet a block. -/
def blockBound (h ℓ t g : ℕ) : ℕ :=
  (2*t+1) * 2^(h+2^ℓ+2*t-1) * ∏ p : Names ℓ g, (1 + 2^weight t p)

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

/-- The bound `U` for the number of antichains that meet the further points. -/
def bound (p : Plan) : ℕ :=
  2^(p.a₀+1) + ∑ k ∈ Icc 1 p.K, blockBound (p.shift k) (p.ℓ k) (p.t k) (p.g k)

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

theorem up_bound (p : Plan) : p.up.bound = p.bound :=
  congrArg (2^(p.a₀+1) + ·) (sum_congr rfl fun k _ =>
    congrArg (blockBound · (p.ℓ k) (p.t k) (p.g k)) (up_shift p k))

/-- The second case of the proposition on the point budget. An admissible plan on the first `m ≤ z - 2` core
points has `X` further points, and its bound `U` is at most `2^(z-2)`, as in a certificate. The lower bound
for `n` is `z + X + 5 + C(z-2-b)`, and the upper bound is that of a certificate, `z - 2 + X + 2^(z-1-b)`.
The plan may also have no block. -/
theorem budget_with_plan (p : Plan) {m n y : ℕ} (hn : 1 ≤ n) (hy : n < y) (adm : p.Admissible m)
    (core : m + 2 ≤ Nat.log 2 y) (size : p.bound ≤ 2^(Nat.log 2 y - 2))
    (few : Nat.log 2 y + p.points + 5 + cap (Nat.log 2 y - 2 - p.b) ≤ n)
    (many : n + 2 ≤ Nat.log 2 y + p.points + 2^(Nat.log 2 y - 1 - p.b)) :
    ∃ P : PartialOrder (Fin n), antichainCount P = y := by
  rw [cap_eq] at few
  refine CliqueTopology.Plan.budget (up_admissible p |>.mpr adm) core ((up_bound p).le.trans size) ⟨?_, ?_⟩ rfl
  · rw [up_b]
    exact few
  · rw [up_b]
    exact many

#print axioms budget_with_plan

end Plan
end FiniteMath.Verification.CliqueWindows
