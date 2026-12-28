module

public import Review.CliqueTopologyProof.OrderBlockSize

@[expose] public section

/-! # Plans and their frames

A plan puts single points and several blocks on one core, on alternating sides, such that their
places follow one another. -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical

variable {ℓ t g : ℕ}

/-! ## The groups of a block at a given place of the core -/

/-- The active core points of a block. -/
abbrev Act (ℓ t g : ℕ) := Fin (2*t-1) ⊕ (Σ p : Names ℓ g, Fin (weight t p)) ⊕ Fin (2^ℓ)

/-- Their groups. -/
def Act.group : Act ℓ t g → Group ℓ t g
  | .inl j => .offset j
  | .inr (.inl p) => .group p.1
  | .inr (.inr r) => .data r

/-- The number of active core points. -/
def active (ℓ t g : ℕ) : ℕ := (2*t-1) + ∑ p : Names ℓ g, weight t p + 2^ℓ

theorem Act.card : Fintype.card (Act ℓ t g) = active ℓ t g := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, active]
  omega

/-- The first `h` core points are the shift points, and the active ones come next. -/
def groupAt (h ℓ t g : ℕ) (x : ℕ) : Group ℓ t g :=
  if x < h then .shift else
  if hx : x - h < active ℓ t g then
    Act.group ((Fintype.equivFinOfCardEq (Act.card (ℓ := ℓ) (t := t) (g := g))).symm ⟨x-h, hx⟩)
  else .outside

theorem Act.group_ne (a : Act ℓ t g) : a.group ≠ .shift ∧ a.group ≠ .outside := by
  rcases a with _ | _ | _ <;> exact ⟨nofun, nofun⟩

theorem groupAt_shift {h x : ℕ} : groupAt h ℓ t g x = .shift ↔ x < h := by
  unfold groupAt
  split
  · simp [*]
  · split
    · simp [*, (Act.group_ne _).1]
    · simp [*]

theorem groupAt_outside {h x : ℕ} : groupAt h ℓ t g x = .outside ↔ h + active ℓ t g ≤ x := by
  unfold groupAt
  split
  · simp only [reduceCtorEq, false_iff]
    omega
  · split
    · simp only [(Act.group_ne _).2, false_iff]
      omega
    · simp only [true_iff]
      omega

theorem groupAt_card {h κ : ℕ} (hκ : h + active ℓ t g ≤ κ) {γ : Group ℓ t g} (h1 : γ ≠ .shift)
    (h2 : γ ≠ .outside) : #{x : Fin κ | groupAt h ℓ t g x = γ} = #{a : Act ℓ t g | a.group = γ} := by
  let e := Fintype.equivFinOfCardEq (Act.card (ℓ := ℓ) (t := t) (g := g))
  symm
  refine card_bij (fun a _ => ⟨h + (e a).val, by have := (e a).2; omega⟩) ?_ ?_ ?_
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have := (e a).2
    simp only [groupAt, Nat.not_lt.mpr (Nat.le_add_right h _), ite_false, Nat.add_sub_cancel_left,
      (e a).2, dite_true, Fin.eta]
    rw [Equiv.symm_apply_apply]
    exact (mem_filter.mp ha).2
  · intro a _ b _ hab
    have := Fin.ext_iff.mp hab
    exact e.injective (Fin.ext (by simpa using this))
  · intro x hx
    have hx := (mem_filter.mp hx).2
    have hs : ¬x.val < h := fun hlt => h1 (hx.symm.trans (groupAt_shift.mpr hlt))
    have ho : x.val - h < active ℓ t g := by
      by_contra hlt
      exact h2 (hx.symm.trans (groupAt_outside.mpr (by omega)))
    refine ⟨e.symm ⟨x.val - h, ho⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [← hx]
      simp only [groupAt, hs, ite_false, ho, dite_true]
      rfl
    · refine Fin.ext ?_
      simp only [Equiv.apply_symm_apply]
      omega

theorem Act.mem {a : Act ℓ t g} {γ : Group ℓ t g} :
    a ∈ univ.filter (fun a : Act ℓ t g => a.group = γ) ↔ a.group = γ := by
  simp

theorem groupAt_sizes {h κ : ℕ} (hκ : h + active ℓ t g ≤ κ) :
    Sizes h (fun x : Fin κ => groupAt h ℓ t g x) := by
  refine ⟨?_, fun j => ?_, fun p => ?_, fun r => ?_⟩
  · simp only [groupAt_shift]
    rw [Fin.card_filter_val_lt]
    exact min_eq_right (by omega)
  · refine (groupAt_card (γ := .offset j) hκ nofun nofun).trans ?_
    refine card_eq_one.mpr ⟨.inl j, ?_⟩
    ext a
    rw [Act.mem]
    rcases a with _ | _ | _ <;> simp [Act.group]
  · refine (groupAt_card (γ := .group p) hκ nofun nofun).trans ?_
    refine (card_bij (s := (univ : Finset (Fin (weight t p)))) (fun i _ => .inr (.inl ⟨p, i⟩))
      ?_ ?_ ?_).symm.trans (by simp)
    · intro i _
      exact Act.mem.mpr rfl
    · intro i _ j _ h
      simpa using h
    · rintro (_ | ⟨q, i⟩ | _) hb <;> rw [Act.mem] at hb
      · simp [Act.group] at hb
      · obtain rfl : q = p := by simpa [Act.group] using hb
        exact ⟨i, mem_univ _, rfl⟩
      · simp [Act.group] at hb
  · refine (groupAt_card (γ := .data r) hκ nofun nofun).trans ?_
    refine card_eq_one.mpr ⟨.inr (.inr r), ?_⟩
    ext a
    rw [Act.mem]
    rcases a with _ | _ | _ <;> simp [Act.group]

/-! ## Plans -/

/-- A plan: `a₀` single points and `K` blocks with the parameters `ℓ k`, `t k`, `g k`. -/
structure Plan where
  a₀ : ℕ
  K : ℕ
  ℓ : ℕ → ℕ
  t : ℕ → ℕ
  g : ℕ → ℕ

namespace Plan

/-- The first place `a_k` of the block `k`. -/
def place (p : Plan) : ℕ → ℕ
  | 0 => p.a₀
  | 1 => p.a₀
  | k+2 => p.place (k+1) + p.t (k+1) * 2^p.ℓ (k+1)

/-- The number `b` of places that the plan sets. -/
def b (p : Plan) : ℕ := p.place (p.K+1)

/-- The number `h_k` of shift points of the block `k`. -/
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

/-- The further points of a plan. -/
abbrev Points (p : Plan) := Fin p.a₀ ⊕ Σ k : Fin p.K, Block (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1))

/-- The frame `F` belongs to the plan with the data bits `c`. -/
def IsFrame (p : Plan) {κ : ℕ} (c : ℕ → Bool) (F : Frame (Fin κ) p.Points) : Prop :=
  (∀ j : Fin p.a₀, F.level (.inl j) = p.K + p.a₀ - j.val ∧
    ∀ x, x ∈ F.sees (.inl j) ↔ x.val < j.val + (c j).toNat) ∧
  ∀ k : Fin p.K, (∀ x, F.level (.inr ⟨k, x⟩) = (-1)^(k.val+1) * (p.K - k.val : ℝ)) ∧
    ∃ group : Fin κ → Group (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1)),
      (∀ x, group x = .shift ↔ x.val < p.shift (k+1)) ∧
      (∀ x, group x = .outside ↔ p.last (k+1) ≤ x.val) ∧
      IsBlock F (p.shift (k+1)) group (fun x => .inr ⟨k, x⟩)
        fun i r => c (p.place (k+1) + p.t (k+1) * r + i)

/-! ## Places -/

theorem place_succ (p : Plan) (k : ℕ) :
    p.place (k+2) = p.place (k+1) + p.t (k+1) * 2^p.ℓ (k+1) := rfl

theorem place_one (p : Plan) : p.place 1 = p.a₀ := rfl

theorem place_mono (p : Plan) {i j : ℕ} (h : i ≤ j) : p.place (i+1) ≤ p.place (j+1) := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (p.place_succ j ▸ Nat.le_add_right _ _)

theorem last_succ (p : Plan) (k : ℕ) :
    p.last (k+1) = p.place (k+2) + 2^p.ℓ (k+1) + p.t (k+1) * (2*p.g (k+1)+2) := by
  simp [last]

section
variable {p : Plan} {m : ℕ} (adm : p.Admissible m)
include adm

theorem last_eq {k : ℕ} (hk : k < p.K) :
    p.last (k+1) = p.shift (k+1) + active (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1)) := by
  obtain ⟨h1, h2, -, -, h5⟩ := adm.2.1 (k+1) (by omega) hk
  have h := (block_numbers (g := p.g (k+1)) h1 h2).2
  rw [last_succ, place_succ, shift, active, h]
  have e1 : (p.t (k+1) + 1) * 2^p.ℓ (k+1) = p.t (k+1) * 2^p.ℓ (k+1) + 2^p.ℓ (k+1) := by ring
  have e2 : p.t (k+1) * (4*p.g (k+1)+5) = p.t (k+1) * (2*p.g (k+1)+3) + p.t (k+1) * (2*p.g (k+1)+2) := by
    ring
  have : 1 ≤ p.t (k+1) * (2*p.g (k+1)+3) := Nat.mul_pos h2 (by omega)
  omega

theorem shift_le_last {k : ℕ} (hk : k < p.K) : p.shift (k+1) ≤ p.last (k+1) := by
  rw [last_eq adm hk]
  exact Nat.le_add_right _ _

/-- The condition on two units of one side that follow one another holds for any two units of one side. -/
theorem last_le_shift {i : ℕ} (d : ℕ) (h : i + 2*(d+1) ≤ p.K) :
    p.last i ≤ p.shift (i + 2*(d+1)) := by
  induction d with
  | zero => exact adm.2.2.1 i h
  | succ d ih =>
    refine (ih (by omega)).trans ?_
    have h1 := shift_le_last adm (k := i + 2*d + 1) (by omega)
    have h2 := adm.2.2.1 (i + 2*(d+1)) (by omega)
    exact h1.trans h2

theorem b_le : p.b ≤ m := by
  unfold b
  rcases Nat.eq_zero_or_pos p.K with h | h
  · rw [h]
    exact adm.1
  · obtain ⟨k, hk⟩ : ∃ k, p.K = k+1 := ⟨p.K-1, by omega⟩
    have h1 := (adm.2.1 (k+1) (by omega) hk.ge).2.2.2.1
    rw [last_succ] at h1
    rw [hk]
    exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans h1

end

/-! ## The frame -/

/-- The levels of the further points. -/
def level (p : Plan) : p.Points → ℝ
  | .inl j => p.K + p.a₀ - j.val
  | .inr ⟨k, _⟩ => (-1)^(k.val+1) * (p.K - k.val : ℝ)

/-- The core points that the further points see. -/
def sees (p : Plan) (κ : ℕ) (c : ℕ → Bool) : p.Points → Finset (Fin κ)
  | .inl j => univ.filter fun x => x.val < j.val + (c j).toNat
  | .inr ⟨k, y⟩ => univ.filter fun x => seenBy (fun i r => c (p.place (k+1) + p.t (k+1) * r + i))
      (groupAt (p.shift (k+1)) (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1)) x) y

theorem level_single (p : Plan) (j : Fin p.a₀) : (p.K:ℝ) < p.level (.inl j) := by
  have : (j.val:ℝ) < p.a₀ := by exact_mod_cast j.2
  change (p.K:ℝ) < p.K + p.a₀ - j.val
  linarith

theorem level_abs (p : Plan) (k : Fin p.K) (y) :
    |p.level (.inr ⟨k, y⟩)| = p.K - k.val ∧ (0:ℝ) < p.K - k.val := by
  have : (k.val:ℝ) < p.K := by exact_mod_cast k.2
  have h : (0:ℝ) < p.K - k.val := by linarith
  refine ⟨?_, h⟩
  change |(-1)^(k.val+1) * (p.K - k.val : ℝ)| = _
  rw [abs_mul, abs_of_pos h]
  simp

theorem level_side (p : Plan) (k : Fin p.K) (y) :
    0 < p.level (.inr ⟨k, y⟩) ↔ Even (k.val+1) := by
  have h := (p.level_abs k y).2
  change 0 < (-1)^(k.val+1) * (p.K - k.val : ℝ) ↔ _
  rcases Nat.even_or_odd (k.val+1) with he | ho
  · simp only [he.neg_one_pow, one_mul, he, iff_true]
    exact h
  · simp only [ho.neg_one_pow, Nat.not_even_iff_odd.mpr ho, iff_false]
    linarith

theorem single_low (p : Plan) {κ : ℕ} (c : ℕ → Bool) (j : Fin p.a₀) {x : Fin κ}
    (hx : x ∈ p.sees κ c (.inl j)) : x.val < j.val + 1 := by
  have := (mem_filter.mp hx).2
  have := Bool.toNat_le (c j)
  omega

section
variable {p : Plan} {m : ℕ} (adm : p.Admissible m) {κ : ℕ} (c : ℕ → Bool)
include adm

theorem block_low (k : Fin p.K) (y) {x : Fin κ} (hx : x ∈ p.sees κ c (.inr ⟨k, y⟩)) :
    x.val < p.last (k+1) := by
  by_contra h
  have h1 := (mem_filter.mp hx).2
  rw [groupAt_outside.mpr (by rw [← last_eq adm k.2]; omega)] at h1
  exact h1

omit adm in
theorem block_high (k : Fin p.K) (y) {x : Fin κ} (hx : x.val < p.shift (k+1)) :
    x ∈ p.sees κ c (.inr ⟨k, y⟩) := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [groupAt_shift.mpr hx]
  trivial

/-- The frame of a plan. -/
def frame : Frame (Fin κ) p.Points where
  level := p.level
  sees := p.sees κ c
  level_ne := by
    rintro (j | ⟨k, y⟩)
    · exact ((Nat.cast_nonneg _).trans_lt (p.level_single j)).ne'
    · have h := p.level_abs k y
      exact abs_pos.mp (h.1.symm ▸ h.2)
  nested := by
    rintro (i | ⟨k, y⟩) (j | ⟨k', y'⟩) side near x hx
    · have hi := (Nat.cast_nonneg p.K).trans_lt (p.level_single i)
      have hj := (Nat.cast_nonneg p.K).trans_lt (p.level_single j)
      rw [abs_of_pos hi, abs_of_pos hj] at near
      have near : (p.K + p.a₀ - i.val : ℝ) < p.K + p.a₀ - j.val := near
      have hij : j.val < i.val := by
        have : (j.val:ℝ) < i.val := by linarith
        exact_mod_cast this
      have := p.single_low c j hx
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    · have hi := p.level_single i
      rw [abs_of_pos ((Nat.cast_nonneg p.K).trans_lt hi), (p.level_abs k' y').1] at near
      have : (0:ℝ) ≤ k'.val := Nat.cast_nonneg _
      linarith
    · have hj := (Nat.cast_nonneg p.K).trans_lt (p.level_single j)
      have he := (p.level_side k y).mp (side.mpr hj)
      have hx := p.single_low c j hx
      obtain ⟨d, hd⟩ := he
      obtain ⟨d, rfl⟩ : ∃ e, d = e+1 := ⟨d-1, by omega⟩
      have h1 := last_le_shift adm (i := 0) d (by have := k.2; omega)
      have h0 : p.last 0 = p.a₀ := rfl
      refine block_high c k y ?_
      rw [show k.val+1 = 0 + 2*(d+1) by omega]
      have := j.2
      omega
    · rw [(p.level_abs k y).1, (p.level_abs k' y').1] at near
      have hk : k'.val < k.val := by
        have : (k'.val:ℝ) < k.val := by linarith
        exact_mod_cast this
      rw [p.level_side, p.level_side] at side
      obtain ⟨d, hd⟩ : ∃ d, k.val = k'.val + 2*(d+1) := by
        refine ⟨(k.val - k'.val)/2 - 1, ?_⟩
        simp only [Nat.even_iff] at side
        omega
      have h1 := last_le_shift adm (i := k'.val+1) d (by have := k.2; omega)
      refine block_high c k y ((block_low adm c k' y' hx).trans_le ?_)
      rw [hd, show k'.val + 2*(d+1) + 1 = k'.val + 1 + 2*(d+1) by omega]
      exact h1

omit adm in
/-- Which further points have the same level. -/
theorem level_unit (k : Fin p.K) (y) (x : p.Points) :
    p.level x = p.level (.inr ⟨k, y⟩) ↔ ∃ y', x = .inr ⟨k, y'⟩ := by
  constructor
  · intro h
    rcases x with j | ⟨k', y'⟩
    · have h1 := p.level_single j
      have h2 := p.level_abs k y
      have h3 := le_abs_self (p.level (.inr ⟨k, y⟩))
      have : (0:ℝ) ≤ k.val := Nat.cast_nonneg _
      rw [h] at h1
      linarith
    · have h' := congrArg abs h
      rw [(p.level_abs k y).1, (p.level_abs k' y').1] at h'
      have : (k'.val:ℝ) = k.val := by linarith
      obtain rfl : k' = k := Fin.ext (by exact_mod_cast this)
      exact ⟨y', rfl⟩
  · rintro ⟨y', rfl⟩
    rfl

/-- The frame of a plan belongs to the plan. -/
theorem frame_isFrame (hκ : m ≤ κ) : p.IsFrame c (frame adm c (κ := κ)) := by
  refine ⟨fun j => ⟨rfl, fun x => ?_⟩, fun k => ⟨fun x => rfl, ?_⟩⟩
  · exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
  · have hl := last_eq adm k.2
    have hm := (adm.2.1 (k+1) (by omega) k.2).2.2.2.1
    refine ⟨fun x => groupAt _ _ _ _ x, fun x => groupAt_shift, fun x => ?_,
      groupAt_sizes (by omega), ?_, ?_, ?_⟩
    · rw [hl]
      exact groupAt_outside
    · intro y y' h
      simpa using h
    · intro y x
      refine (level_unit k y x).trans ?_
      simp only [Set.mem_range]
      exact exists_congr fun _ => eq_comm
    · intro x y
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

end
end Plan
end CliqueTopology
