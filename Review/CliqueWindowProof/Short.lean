module

public import Review.CliqueWindowProof.Fits
public import Review.CliqueWindowProof.Table
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

/-! # One level of points in a window -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical

namespace Windows

/-- The core points before the window and those in the mask `a`. -/
def masked (κ j w a : ℕ) : Finset (Fin κ) :=
  univ.filter fun c => c.val < j ∨ (c.val < j+w ∧ a.testBit (c.val-j) = true)

theorem pop_card (w a : ℕ) : #{i ∈ range w | a.testBit i = true} = pop w a := by
  induction w generalizing a with
  | zero => rfl
  | succ w ih =>
    rw [range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.succ_pos w), filter_insert, pop,
      ← ih (a/2)]
    have e : #{i ∈ Ico (0+1) (w+1) | a.testBit i = true} = #{i ∈ range w | (a/2).testBit i = true} := by
      symm
      refine card_bij (fun i _ => i+1) ?_ ?_ ?_
      · intro i hi
        obtain ⟨h1, h2⟩ := mem_filter.mp hi
        refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by have := mem_range.mp h1; omega⟩, ?_⟩
        rw [Nat.testBit_succ]
        exact h2
      · intro i _ i' _ h
        omega
      · intro i hi
        obtain ⟨h1, h2⟩ := mem_filter.mp hi
        have h1 := mem_Ico.mp h1
        obtain ⟨i, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
        rw [Nat.testBit_succ] at h2
        exact ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), h2⟩, rfl⟩
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · have : a.testBit 0 = false := by simp [Nat.testBit_zero, h]
      rw [this, h, ← e]
      simp
    · have : a.testBit 0 = true := by simp [Nat.testBit_zero, h]
      rw [this, h, ← e]
      simp only [ite_true]
      rw [card_insert_of_notMem (by simp), add_comm]

theorem masked_card {κ j w a : ℕ} (h : j + w ≤ κ) : #(masked κ j w a) = j + pop w a := by
  have e : #(masked κ j w a) = #(range j) + #{i ∈ range w | a.testBit i = true} := by
    rw [← card_disjSum]
    symm
    refine card_bij (fun x hx => ⟨Sum.elim id (fun i => j+i) x, ?_⟩) ?_ ?_ ?_
    · rcases x with i | i
      · have := mem_range.mp (inl_mem_disjSum.mp hx)
        change i < κ
        omega
      · have := mem_range.mp (mem_filter.mp (inr_mem_disjSum.mp hx)).1
        change j+i < κ
        omega
    · rintro (i | i) hx
      · exact mem_filter.mpr ⟨mem_univ _, .inl (mem_range.mp (inl_mem_disjSum.mp hx))⟩
      · obtain ⟨h1, h2⟩ := mem_filter.mp (inr_mem_disjSum.mp hx)
        refine mem_filter.mpr ⟨mem_univ _, .inr ⟨?_, ?_⟩⟩
        · have := mem_range.mp h1
          change j+i < j+w
          omega
        · change a.testBit (j+i-j) = true
          rw [Nat.add_sub_cancel_left]
          exact h2
    · rintro (i | i) hx (i' | i') hx' h <;> have h := Fin.ext_iff.mp h <;>
        simp only [Sum.elim_inl, Sum.elim_inr, id] at h
      · rw [h]
      · have := mem_range.mp (inl_mem_disjSum.mp hx)
        omega
      · have := mem_range.mp (inl_mem_disjSum.mp hx')
        omega
      · rw [show i = i' by omega]
    · intro c hc
      rcases (mem_filter.mp hc).2 with h1 | ⟨h1, h2⟩
      · exact ⟨.inl c.val, inl_mem_disjSum.mpr (mem_range.mpr h1), rfl⟩
      · by_cases h3 : c.val < j
        · exact ⟨.inl c.val, inl_mem_disjSum.mpr (mem_range.mpr h3), rfl⟩
        · refine ⟨.inr (c.val-j), inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_range.mpr (by omega), h2⟩),
            Fin.ext ?_⟩
          change j + (c.val - j) = c.val
          omega
  rw [e, card_range, pop_card]

theorem masked_inter {κ j w a b : ℕ} : masked κ j w a ∩ masked κ j w b = masked κ j w (a &&& b) := by
  ext c
  simp only [masked, mem_inter, mem_filter, mem_univ, true_and, Nat.testBit_and, Bool.and_eq_true]
  tauto

/-- The function `total` is the sum over all sets of points. -/
theorem total_sum {κ j w s : ℕ} (h : j + w ≤ κ) (M : Fin s → ℕ) (l : List (Fin s)) (hl : l.Nodup) :
    ∀ a, ∑ S ∈ l.toFinset.powerset,
      2^#(univ.filter fun c => c ∈ masked κ j w a ∧ ∀ x ∈ S, c ∈ masked κ j w (M x)) =
        2^j * total w (l.map M) a := by
  induction l with
  | nil =>
    intro a
    simp only [List.toFinset_nil, powerset_empty, sum_singleton, notMem_empty, IsEmpty.forall_iff,
      implies_true, and_true, List.map_nil, total]
    rw [← pow_add, ← masked_card h (a := a)]
    congr 2
    ext c
    simp
  | cons x l ih =>
    intro a
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hl
    have h1 : x ∉ l.toFinset := by simpa using h1
    have e : (x :: l).toFinset = insert x l.toFinset := by
      ext z
      simp
    rw [e, sum_powerset_insert h1, List.map_cons, total, mul_add, ← ih h2 a, ← ih h2 (a &&& M x)]
    congr 1
    refine sum_congr rfl fun S _ => ?_
    congr 2
    ext c
    simp only [mem_filter, mem_univ, true_and, forall_mem_insert, ← masked_inter, mem_inter]
    tauto

theorem full_mask {κ j w : ℕ} (c : Fin κ) : c ∈ masked κ j w (2^w-1) ↔ c.val < j+w := by
  simp only [masked, mem_filter, mem_univ, true_and, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

/-- One level of points with given masks. -/
theorem level_fits {κ j w v s : ℕ} (h : j + w ≤ κ) {l : List ℕ} (hl : level w v s l = true) :
    Fits κ j w v s := by
  simp only [level, Bool.and_eq_true, Nat.beq_eq] at hl
  obtain ⟨rfl, hv⟩ := hl
  let M : Fin l.length → ℕ := fun x => l[x]
  let G : Frame (Fin κ) (Fin l.length) :=
    { level := fun _ => 1
      sees := fun x => masked κ j w (M x)
      level_ne := fun _ => one_ne_zero
      nested := fun _ _ _ h => absurd h (lt_irrefl _) }
  refine ⟨G, fun _ => one_pos, fun x c hc => ?_, fun x c hc => ?_, ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _, .inl hc⟩
  · rcases (mem_filter.mp hc).2 with h | ⟨h, -⟩ <;> omega
  · rw [G.meeting_one fun _ _ => rfl, Frame.part]
    have key := total_sum h M (List.finRange l.length) (List.nodup_finRange _) (2^w-1)
    rw [show (List.finRange l.length).map M = l from List.map_getElem_finRange l, hv,
      show (List.finRange l.length).toFinset = univ by ext; simp, mul_add,
      ← add_sum_erase _ _ (empty_mem_powerset _)] at key
    have e0 : 2^#(univ.filter fun c : Fin κ => c ∈ masked κ j w (2^w-1) ∧
        ∀ x ∈ (∅ : Finset (Fin l.length)), c ∈ masked κ j w (M x)) = 2^j*2^w := by
      rw [← pow_add]
      congr 1
      simp only [full_mask, notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
      rw [Fin.card_filter_val_lt]
      exact min_eq_right h
    rw [e0, add_comm] at key
    rw [← Nat.add_right_cancel key]
    have e : (univ : Finset (Fin l.length)).powerset.filter (·.Nonempty) = univ.powerset.erase ∅ := by
      ext S
      rw [mem_filter, mem_erase, ← ne_empty_iff_nonempty, and_comm]
    rw [e]
    refine sum_congr rfl fun S hS => ?_
    congr 2
    ext c
    rw [Frame.mem_common]
    simp only [mem_filter, mem_univ, true_and, full_mask]
    constructor
    · intro hc
      refine ⟨?_, hc⟩
      obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp (mem_erase.mp hS).1
      rcases (mem_filter.mp (hc x hx)).2 with h | ⟨h, -⟩ <;> omega
    · exact fun hc => hc.2

theorem pop_ones {w : ℕ} : ∀ {v : ℕ}, v < 2^w → pop w v = ones v := by
  induction w with
  | zero =>
    intro v h
    obtain rfl : v = 0 := by simpa using h
    rw [ones_zero, pop]
  | succ w ih =>
    intro v h
    rw [pow_succ] at h
    rw [pop, ih (by omega), ← ones_step]

theorem full_fits {κ j w s : ℕ} {skip : List ℕ} {rows : List (ℕ × List ℕ)}
    (h : full w s skip rows = true) (hκ : j + w ≤ κ) {v : ℕ} (hv : v < 2^w) (many : s < ones v)
    (hs : v ∉ skip) : Fits κ j w v s := by
  have h := List.all_eq_true.mp h v (List.mem_range.mpr hv)
  simp only [Bool.or_eq_true, Nat.ble_eq, List.contains_iff_mem, hs, or_false, pop_ones hv,
    Nat.not_le.mpr many, false_or] at h
  split at h
  · cases h
  · exact level_fits hκ h

/-! ## The lemma on windows -/

theorem cap_step (w : ℕ) (hw : 1 ≤ w) : cap (w+9) = 4 + cap w := by
  obtain ⟨w, rfl⟩ : ∃ k, w = k+1 := ⟨w-1, by omega⟩
  rfl

theorem cap_succ (w : ℕ) : cap w ≤ cap (w+1) := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases Nat.lt_or_ge w 10 with h | h
    · interval_cases w <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, w = k+9 := ⟨w-9, by omega⟩
      rw [show k+9+1 = k+1+9 by omega, cap_step k (by omega), cap_step (k+1) (by omega)]
      have := ih k (by omega)
      omega

theorem cap_mono : Monotone cap := monotone_nat_of_le_succ cap_succ

/-- Up to width 9. At width 9 only the value 507 needs five points. -/
theorem short {w : ℕ} : ∀ {κ j v ν : ℕ}, w ≤ 9 → j + w ≤ κ → v < 2^w → ν ≤ ones v →
    (if w = 9 ∧ v ≠ 507 then 4 else cap w) ≤ ν → Fits κ j w v ν := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro κ j v ν hw hκ hv h1 h2
    rcases Nat.lt_or_eq_of_le h1 with h1 | rfl
    · -- split off the lowest one
      have split (h3 : cap (w-1) + 1 ≤ ν) : Fits κ j w v ν := by
        have h0 : v ≠ 0 := by
          rintro rfl
          rw [ones_zero] at h1
          omega
        obtain ⟨i, e1, e2⟩ := lowest h0
        have hi : i < w := by
          by_contra hlt
          have := Nat.pow_le_pow_right two_pos (Nat.le_of_not_lt hlt)
          omega
        obtain ⟨ν, rfl⟩ : ∃ k, ν = k+1 := ⟨ν-1, by omega⟩
        refine Fits.split hκ hi e1 (ih (w-(i+1)) (by omega) (by omega) (by omega) ?_ (by omega) ?_)
        · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel (by omega)]
          exact hv
        · rw [ite_eq_right (by omega)]
          have := cap_mono (show w-(i+1) ≤ w-1 by omega)
          omega
      have hc : w ≤ 9 ∧ ones v ≤ w := ⟨hw, ones_le hv⟩
      by_cases h7 : v = 507
      · subst h7
        have : w = 9 := by
          by_contra h
          have := Nat.pow_le_pow_right two_pos (show w ≤ 8 by omega)
          omega
        subst this
        exact split (by rw [ite_eq_right (by omega)] at h2; exact h2)
      · obtain ⟨-, hc⟩ := hc
        interval_cases w
        · omega
        · exact absurd h2 (by simp [cap]; omega)
        · exact absurd h2 (by simp [cap]; omega)
        all_goals
          simp only [Nat.reduceEqDiff, false_and, ite_false, true_and, h7, not_false_eq_true,
            ite_true, ne_eq, cap] at h2
          rcases Nat.lt_or_eq_of_le h2 with h3 | h3
          · exact split (by simp only [cap, Nat.reduceSub]; omega)
          · subst h3
            first
            | exact full_fits full3 hκ hv h1 (by simp)
            | exact full_fits full4 hκ hv h1 (by simp)
            | exact full_fits full5 hκ hv h1 (by simp)
            | exact full_fits full6 hκ hv h1 (by simp)
            | exact full_fits full7 hκ hv h1 (by simp)
            | exact full_fits full8 hκ hv h1 (by simp)
            | exact full_fits full9 hκ hv h1 (by simpa using h7)
    · exact Fits.singles hκ hv

/-- Width 10, for the two values that need it. -/
theorem ten {κ j v ν : ℕ} (hκ : j + 10 ≤ κ) (hv : v = 507 ∨ v = 1019) (h1 : 4 ≤ ν) (h2 : ν ≤ ones v) :
    Fits κ j 10 v ν := by
  rcases Nat.lt_or_eq_of_le h1 with h1 | rfl
  · obtain ⟨ν, rfl⟩ : ∃ k, ν = k+1 := ⟨ν-1, by omega⟩
    have h4 : 4 ≤ ν := by omega
    rcases hv with rfl | rfl
    · refine Fits.split hκ (i := 0) (by omega) (by decide) (short (by omega) (by omega) (by decide) ?_ ?_)
      · have : ones 507 = ones (507/2^(0+1)) + 1 := by decide +kernel
        omega
      · exact h4
    · refine Fits.split hκ (i := 0) (by omega) (by decide) (short (by omega) (by omega) (by decide) ?_ ?_)
      · have : ones 1019 = ones (1019/2^(0+1)) + 1 := by decide +kernel
        omega
      · exact h4
  · obtain ⟨h3, h4⟩ := full10
    have h4 := List.all_eq_true.mp h4
    have : v ∈ rows10.map Prod.fst := by rw [h3]; simpa using hv
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp this
    exact level_fits hκ (h4 r hr)

/-- The first part of the lemma on windows. -/
theorem window {w : ℕ} : ∀ {κ j v ν : ℕ}, j + w ≤ κ → v < 2^w → min (cap w) (ones v) ≤ ν →
    ν ≤ ones v → Fits κ j w v ν := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro κ j v ν hκ hv h1 h2
    rcases Nat.lt_or_ge (cap w) (ones v) with few | few
    swap
    · rw [min_eq_right few] at h1
      rw [le_antisymm h2 h1]
      exact Fits.singles hκ hv
    rw [min_eq_left few.le] at h1
    rcases Nat.lt_or_ge w 10 with small | large
    · refine short (by omega) hκ hv h2 ?_
      split
      · rename_i h
        rw [h.1] at h1
        exact (show 4 ≤ cap 9 by decide).trans h1
      · exact h1
    -- the low part has `d` digits and costs at most four points
    have step (d : ℕ) (hd : 9 ≤ d) (hdw : d ≤ w)
        (low : ∀ a, min 4 (ones (v%2^d)) ≤ a → a ≤ ones (v%2^d) → Fits κ j d (v%2^d) a) :
        Fits κ j w v ν := by
      have e : v%2^d + 2^d*(v/2^d) = v := Nat.mod_add_div _ _
      have ho := ones_add d (v%2^d) (v/2^d) (Nat.mod_lt _ (Nat.two_pow_pos d))
      rw [e] at ho
      have c1 := cap_step (w-9) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at c1
      have c2 := cap_mono (show w-d ≤ w-9 by omega)
      obtain ⟨a, b, rfl, a1, a2, b1, b2⟩ : ∃ a b, ν = a+b ∧ min 4 (ones (v%2^d)) ≤ a ∧
          a ≤ ones (v%2^d) ∧ min (cap (w-d)) (ones (v/2^d)) ≤ b ∧ b ≤ ones (v/2^d) := by
        generalize ones (v%2^d) = x at *
        generalize ones (v/2^d) = y at *
        rcases Nat.lt_or_ge ν (min 4 x + y) with h | h
        · exact ⟨min 4 x, ν - min 4 x, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨ν - y, y, by omega, by omega, by omega, by omega, by omega⟩
      have h3 := (low a a1 a2).append (ih (w-d) (by omega) (κ := κ) (j := j+d) (by omega) (by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel hdw]
        exact hv) b1 b2)
      rw [e, Nat.add_sub_cancel' hdw] at h3
      exact h3
    by_cases h7 : v%2^9 = 507
    · have hten : v%2^10 = 507 ∨ v%2^10 = 1019 := by omega
      refine step 10 (by omega) large fun a a1 a2 => ten (by omega) hten ?_ a2
      have : 4 ≤ ones (v%2^10) := by
        rcases hten with h | h <;> rw [h] <;> decide +kernel
      omega
    · refine step 9 le_rfl (by omega) fun a a1 a2 => ?_
      have hlt : v%2^9 < 2^9 := Nat.mod_lt _ (Nat.two_pow_pos 9)
      rcases Nat.lt_or_ge a 4 with h | h
      · rw [show a = ones (v%2^9) by omega]
        exact Fits.singles (by omega) hlt
      · exact short le_rfl (by omega) hlt a2 (by rw [ite_eq_left ⟨rfl, h7⟩]; exact h)

end Windows
end CliqueTopology
