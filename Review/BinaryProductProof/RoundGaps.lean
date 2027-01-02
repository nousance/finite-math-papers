module

public import Review.BinaryProductProof.RoundDirectSix
public import Review.BinaryProductProof.RoundDirectSeven
public import Review.BinaryProductProof.RoundMatveev
public import Review.BinaryProductProof.SpanningMajority

@[expose] public section

/-! # The first gap with a strict majority, for long sides

Sides up to `10^20` need no hypothesis beyond the tables. Longer sides use Matveev's bound. -/

namespace SignProjection.Round

open Spanning Spanning.Tables

/-! ## The rounded value and the list of exceptions -/

theorem rounded_spec (x : ℝ) :
    x < rounded x ∧ (rounded x = 0 ∨ ¬ x < (rounded x - 1 : ℕ)) := by
  rw [rounded]
  rcases le_or_gt (⌊x⌋+1) 0 with neg | pos
  · have z : (⌊x⌋+1).toNat = 0 := Int.toNat_eq_zero.mpr neg
    rw [z]
    refine ⟨?_, Or.inl rfl⟩
    have : ⌊x⌋ < 0 := by omega
    simpa using Int.floor_lt.mp this
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, ⌊x⌋ = k := ⟨⌊x⌋.toNat, by omega⟩
    have z : (⌊x⌋+1).toNat = k+1 := by omega
    rw [z]
    refine ⟨?_, Or.inr ?_⟩
    · have := Int.lt_floor_add_one x
      rw [hk] at this
      push_cast at this ⊢
      exact this
    · rw [Nat.add_sub_cancel, not_lt]
      have := Int.floor_le x
      rw [hk] at this
      exact_mod_cast this

theorem rounded_nonneg {x : ℝ} (h : 0 ≤ x) : (rounded x : ℤ) = ⌊x⌋ + 1 := by
  rw [rounded]
  have := Int.floor_nonneg.mpr h
  omega

/-- The listed gap is not the rounded value. -/
def differs (test : ℕ → ℕ → Bool) (l : List (ℕ × ℕ × ℕ)) (m : ℕ) : Bool :=
  match lookup l m with
  | none => true
  | some v => !(test m v && (Nat.beq v 0 || !test m (v-1)))

theorem count_of {l : List (ℕ × ℕ × ℕ)} {test : ℕ → ℕ → Bool} {x : ℕ → ℝ} {N c : ℕ}
    (spec : ∀ m g : ℕ, x m < (g : ℝ) ↔ test m g = true)
    (far : ∀ m, N ≤ m → lookup l m = none)
    (hd : ∀ m < N, differs test l m = true)
    (hc : ((Finset.range N).filter fun m => (lookup l m).isSome = true).card = c) :
    {m | (lookup l m).getD (rounded (x m)) ≠ rounded (x m)}.ncard = c := by
  have e : {m | (lookup l m).getD (rounded (x m)) ≠ rounded (x m)} =
      ↑((Finset.range N).filter fun m => (lookup l m).isSome = true) := by
    ext m
    rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h
      cases e : lookup l m with
      | none => rw [e] at h; exact absurd rfl h
      | some v =>
        refine ⟨?_, rfl⟩
        by_contra no
        rw [far m (not_lt.mp no)] at e
        cases e
    · rintro ⟨lt, hs⟩
      obtain ⟨v, e⟩ := Option.isSome_iff_exists.mp hs
      have d := hd m lt
      rw [differs, e] at d
      rw [e, Option.getD_some]
      intro eq
      obtain ⟨s1, s2⟩ := rounded_spec (x m)
      rw [← eq] at s1 s2
      have t1 : test m v = true := (spec m v).mp s1
      have t2 : (Nat.beq v 0 || !test m (v-1)) = true := by
        rcases s2 with rfl | s2
        · rfl
        · rw [spec m (v-1)] at s2
          simp [s2]
      simp [t1, t2] at d
  rw [e, Set.ncard_coe_finset]
  exact hc

theorem spec6 (m g : ℕ) : crossing 85 84 10 3 24 17 m < g ↔ before 85 84 10 3 24 17 m g = true :=
  crossing_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m g

theorem spec7 (m g : ℕ) : crossing 33 32 5 1 16 11 m < g ↔ before 33 32 5 1 16 11 m g = true :=
  crossing_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m g

theorem far5 (m : ℕ) (h : 394 ≤ m) : lookup exceptions5 m = none :=
  lookup_none (by simp only [exceptions5, List.all_cons, List.all_nil, Nat.blt_eq, Bool.and_true,
    Bool.and_eq_true]; omega)

theorem far6 (m : ℕ) (h : 163 ≤ m) : lookup exceptions6 m = none :=
  lookup_none (by simp only [exceptions6, List.all_cons, List.all_nil, Nat.blt_eq, Bool.and_true,
    Bool.and_eq_true]; omega)

/-- Rank six: 134 exceptional sides, the rule from side 394 on, and side 393. -/
theorem exceptions_six :
    {m | (lookup exceptions5 m).getD (rounded (crossing 85 84 10 3 24 17 m)) ≠
      rounded (crossing 85 84 10 3 24 17 m)}.ncard = 134 ∧
    (∀ m, 394 ≤ m → (((lookup exceptions5 m).getD (rounded (crossing 85 84 10 3 24 17 m)) : ℕ) : ℤ) =
      ⌊crossing 85 84 10 3 24 17 m⌋ + 1) ∧
    rounded (crossing 85 84 10 3 24 17 393) = 10 ∧
    (lookup exceptions5 393).getD (rounded (crossing 85 84 10 3 24 17 393)) = 11 := by
  refine ⟨count_of spec6 far5 (by decide +kernel) (by decide +kernel), fun m hm => ?_, ?_, ?_⟩
  · rw [far5 m hm, Option.getD_none]
    refine rounded_nonneg (not_lt.mp fun neg => ?_)
    have := (spec6 m 0).mp (by simpa using neg)
    rw [nb6 (by omega)] at this
    exact Bool.false_ne_true this
  · exact rounded_eq ((spec6 393 10).mpr (by decide +kernel))
      (Or.inr fun h => absurd ((spec6 393 9).mp h) (by decide +kernel))
  · rw [show lookup exceptions5 393 = some 11 by decide +kernel, Option.getD_some]

/-- Rank seven: 60 exceptional sides, the rule from side 163 on, and side 162. -/
theorem exceptions_seven :
    {m | (lookup exceptions6 m).getD (rounded (crossing 33 32 5 1 16 11 m)) ≠
      rounded (crossing 33 32 5 1 16 11 m)}.ncard = 60 ∧
    (∀ m, 163 ≤ m → (((lookup exceptions6 m).getD (rounded (crossing 33 32 5 1 16 11 m)) : ℕ) : ℤ) =
      ⌊crossing 33 32 5 1 16 11 m⌋ + 1) ∧
    rounded (crossing 33 32 5 1 16 11 162) = 10 ∧
    (lookup exceptions6 162).getD (rounded (crossing 33 32 5 1 16 11 162)) = 9 := by
  refine ⟨count_of spec7 far6 (by decide +kernel) (by decide +kernel), fun m hm => ?_, ?_, ?_⟩
  · rw [far6 m hm, Option.getD_none]
    refine rounded_nonneg (not_lt.mp fun neg => ?_)
    have := (spec7 m 0).mp (by simpa using neg)
    rw [nb7 (by omega)] at this
    exact Bool.false_ne_true this
  · exact rounded_eq ((spec7 162 10).mpr (by decide +kernel))
      (Or.inr fun h => absurd ((spec7 162 9).mp h) (by decide +kernel))
  · rw [show lookup exceptions6 162 = some 9 by decide +kernel, Option.getD_some]

/-! ## Both signs next to the crossing -/

theorem decided6 {m : ℕ} (h1 : 407 ≤ m) (h2 : m ≤ 10^20) :
    Decided matrix5 (before 85 84 10 3 24 17) m := by
  rcases lt_or_ge m 4007 with lt | ge
  · exact directSix h1 lt
  · exact signs6 (by omega) (by norm_num) (fun g _ => sep6 h2 g)
      fun g hg _ => small6 (by omega) hg

theorem decided7 {m : ℕ} (h1 : 208 ≤ m) (h2 : m ≤ 10^20) :
    Decided matrix6 (before 33 32 5 1 16 11) m := by
  rcases lt_or_ge m 2008 with lt | ge
  · exact directSeven h1 lt
  · exact signs7 (by omega) (fun g _ => sep7 h2 g) fun g hg _ => small7 hg

theorem exp_le_one (m : ℕ) : Real.exp (-(m/128 : ℝ)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem decided6_tail (hM : Matveev (10/3) (84/85) (24/17) (3*5*4)) {m : ℕ} (h : 10^20 ≤ m) :
    Decided matrix5 (before 85 84 10 3 24 17) m :=
  signs6 (le_trans (by norm_num) h) (exp_le_one m) (fun _ hg => sep6_tail hM h hg)
    fun _ _ hg => small6_tail h hg

theorem decided7_tail (hM : Matveev 5 (32/33) (16/11) (2*4*3)) {m : ℕ} (h : 10^20 ≤ m) :
    Decided matrix6 (before 33 32 5 1 16 11) m :=
  signs7 (le_trans (by norm_num) h) (fun _ hg => sep7_tail hM h hg) fun _ _ hg => small7_tail h hg

/-! ## The gaps -/

theorem long6 (h5 : ∀ i j, basics 5 i j = entry table5 i j) {m : ℕ} (h1 : 407 ≤ m)
    (w : Decided matrix5 (before 85 84 10 3 24 17) m) (g : ℕ) :
    (1/2 < share 6 m g ↔ (lookup exceptions5 m).getD (rounded (crossing 85 84 10 3 24 17 m)) ≤ g) ∧
      share 6 m g ≠ 1/2 := by
  rw [far5 m (by omega), Option.getD_none]
  exact exact_of_signs6 h5 (by omega) w g

theorem long7 (h6 : ∀ i j, basics 6 i j = entry table6 i j) {m : ℕ} (h1 : 208 ≤ m)
    (w : Decided matrix6 (before 33 32 5 1 16 11) m) (g : ℕ) :
    (1/2 < share 7 m g ↔ (lookup exceptions6 m).getD (rounded (crossing 33 32 5 1 16 11 m)) ≤ g) ∧
      share 7 m g ≠ 1/2 := by
  rw [far6 m (by omega), Option.getD_none]
  exact exact_of_signs7 h6 (by omega) w g

/-- Rank six, sides 7 to `10^20`. -/
theorem gaps6 (h5 : ∀ i j, basics 5 i j = entry table5 i j) {m : ℕ} (hm : 7 ≤ m)
    (hm' : m ≤ 10^20) (g : ℕ) :
    (1/2 < share 6 m g ↔ (lookup exceptions5 m).getD (rounded (crossing 85 84 10 3 24 17 m)) ≤ g) ∧
      share 6 m g ≠ 1/2 := by
  rcases lt_or_ge m 407 with lt | ge
  · exact exact5 h5 hm lt g
  · exact long6 h5 ge (decided6 ge hm') g

/-- Rank seven, sides 8 to `10^20`. -/
theorem gaps7 (h6 : ∀ i j, basics 6 i j = entry table6 i j) {m : ℕ} (hm : 8 ≤ m)
    (hm' : m ≤ 10^20) (g : ℕ) :
    (1/2 < share 7 m g ↔ (lookup exceptions6 m).getD (rounded (crossing 33 32 5 1 16 11 m)) ≤ g) ∧
      share 7 m g ≠ 1/2 := by
  rcases lt_or_ge m 208 with lt | ge
  · exact exact6 h6 hm lt g
  · exact long7 h6 ge (decided7 ge hm') g

/-- Rank six, every side, from Matveev's bound. -/
theorem gaps6_all (h5 : ∀ i j, basics 5 i j = entry table5 i j)
    (hM : Matveev (10/3) (84/85) (24/17) (3*5*4)) {m : ℕ} (hm : 7 ≤ m) (g : ℕ) :
    (1/2 < share 6 m g ↔ (lookup exceptions5 m).getD (rounded (crossing 85 84 10 3 24 17 m)) ≤ g) ∧
      share 6 m g ≠ 1/2 := by
  rcases le_or_gt m (10^20) with le | gt
  · exact gaps6 h5 hm le g
  · exact long6 h5 (le_trans (by norm_num) gt.le) (decided6_tail hM gt.le) g

/-- Rank seven, every side, from Matveev's bound. -/
theorem gaps7_all (h6 : ∀ i j, basics 6 i j = entry table6 i j)
    (hM : Matveev 5 (32/33) (16/11) (2*4*3)) {m : ℕ} (hm : 8 ≤ m) (g : ℕ) :
    (1/2 < share 7 m g ↔ (lookup exceptions6 m).getD (rounded (crossing 33 32 5 1 16 11 m)) ≤ g) ∧
      share 7 m g ≠ 1/2 := by
  rcases le_or_gt m (10^20) with le | gt
  · exact gaps7 h6 hm le g
  · exact long7 h6 (le_trans (by norm_num) gt.le) (decided7_tail hM gt.le) g

end SignProjection.Round
