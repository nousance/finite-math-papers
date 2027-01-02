module

public import Review.BinaryProductProof.GrowDigits
public import Review.BinaryProductProof.GrowLedger

@[expose] public section

/-! # The numbers `L_a` at rank six -/

noncomputable section
namespace SignProjection.Grow.Six

open Finset Spanning
open scoped Classical

/-! ## All representatives -/

theorem allOk_get {i : ℕ} {l : List Rep} (h : allOk i l = true) (n : ℕ) (hn : n < l.length) :
    l[n].mask = maskOf (i+n) ∧ l[n].ok = true := by
  induction l generalizing i n with
  | nil => exact absurd hn (by simp)
  | cons r l ih =>
    rw [allOk, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    cases n with
    | zero => exact ⟨h.1, h.2.1⟩
    | succ n =>
      have := ih h.2.2 n (by simpa using hn)
      rwa [show i.succ+n = i+(n+1) by omega] at this

/-- Representative `n`. -/
def R (n : ℕ) : Rep := reps.getD n ⟨0, 0, [], [], [], [], [], []⟩

theorem R_eq {n : ℕ} (hn : n < 1547) : R n = reps[n]'(reps_length ▸ hn) := by
  rw [R, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (reps_length ▸ hn)]; rfl

/-- The set of representative `n`. -/
def D (n : ℕ) : Finset (Space 6) := pts (maskOf n)

theorem mask_eq {n : ℕ} (hn : n < 1547) : (R n).mask = maskOf n := by
  rw [R_eq hn, (allOk_get reps_ok n _).1, zero_add]

theorem sound {n : ℕ} (hn : n < 1547) : ∃ b k, Sound (R n) b k := by
  refine sound_of_ok (fun z hz => ?_) (by rw [R_eq hn]; exact (allOk_get reps_ok n _).2)
  rw [mask_eq hn, maskOf, land_bit, Bool.and_eq_true, full_bit, decide_eq_true_eq] at hz
  exact hz.2

theorem D_zero : D 0 = ∅ := by
  have : maskOf 0 = 0 := by decide +kernel
  rw [D, this, pts_zero]

theorem closed_zero : cl (∅ : Finset (Space 6)) = ∅ := by
  obtain ⟨b, k, S⟩ := sound (n := 0) (by norm_num)
  have := S.closed_eq
  rwa [mask_eq (by norm_num), show pts (maskOf 0) = ∅ from D_zero] at this

/-! ## The recurrence -/

/-- The recorded number `L_a` of representative `n`. -/
def ℓ (n a : ℕ) : ℕ := (R n).row.getD a 0

/-- The sum over the pairs of a representative and a point that lead to `m`. -/
def inflow (m a : ℕ) : ℕ := ∑ n ∈ range 1547, ((R n).moves.map fun v => if target v = m then ℓ n a else 0).sum

theorem sum_le_length (l : List ℕ) (F : ℕ → ℕ) (B : ℕ) (h : ∀ v ∈ l, F v ≤ B) : (l.map F).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    calc _ ≤ B + l.length * B := Nat.add_le_add h1 h2
      _ = (l.length+1) * B := by ring

theorem all_balanced : ∃ t : Bank, (∀ n < 1547, balance t n (R n) = true) ∧
    ∀ m < 2048, look 11 m t = ∑ n ∈ range 1547, sent (R n) m := by
  obtain ⟨t, -, h1, h2⟩ := gather_spec reps (blank_spec 11).1
  have led := ledger
  rw [h1] at led
  refine ⟨t, fun n hn => ?_, fun m hm => ?_⟩
  · have := balanced_get led n (reps_length ▸ hn)
    rwa [zero_add, ← R_eq hn] at this
  · rw [h2 m hm, (blank_spec 11).2, zero_add, list_sum _ _ ⟨0, 0, [], [], [], [], [], []⟩, reps_length]; rfl

theorem plain {n : ℕ} (hn : n < 1547) : (R n).row.length ≤ 33 ∧ (∀ a, ℓ n a < 2^40) ∧ (R n).moves.length ≤ 32 := by
  obtain ⟨t, h, -⟩ := all_balanced
  have h := h n hn
  simp only [balance, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.2.2.2.1, bounded_get h.2.2.1, h.2.2.2.2⟩

theorem pack_sum (s : ℕ) (row : List ℕ) (N : ℕ) (hN : row.length ≤ N) (l : List ℕ) (m : ℕ) :
    (l.map fun v => if target v = m then pack s row else 0).sum =
      ∑ a ∈ range N, (l.map fun v => if target v = m then row.getD a 0 else 0).sum * (2^s)^a := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    rw [ih]
    congr 1
    split_ifs
    · exact pack_eq s row N hN
    · simp

theorem recursion {m : ℕ} (hm : m < 1547) : ℓ m 0 = (if m = 0 then 1 else 0) ∧
    ∀ a, (a+1) * ℓ m (a+1) + a * ℓ m a = (32 - (R m).moves.length) * ℓ m a + inflow m a := by
  obtain ⟨t, h, look_eq⟩ := all_balanced
  have big : ∀ a, inflow m a < 2^60 := by
    intro a
    have : inflow m a ≤ ∑ _n ∈ range 1547, 32 * 2^40 := by
      refine sum_le_sum fun n hn => ?_
      have hn := mem_range.mp hn
      obtain ⟨-, h1, h2⟩ := plain hn
      refine (sum_le_length _ _ (2^40) fun v _ => ?_).trans (Nat.mul_le_mul_right _ h2)
      split_ifs
      · exact (h1 a).le
      · exact Nat.zero_le _
    refine this.trans_lt ?_
    rw [sum_const, card_range, smul_eq_mul]; norm_num
  have none : ∀ a, 33 ≤ a → inflow m a = 0 := by
    intro a ha
    refine sum_eq_zero fun n hn => ?_
    have z : ℓ n a = 0 := by
      rw [ℓ, List.getD_eq_getElem?_getD, List.getElem?_eq_none ((plain (mem_range.mp hn)).1.trans ha)]; rfl
    rw [z]; simp
  have digits : look 11 m t = ∑ a ∈ range 34, inflow m a * (2^64)^a := by
    rw [look_eq m (by omega)]
    simp only [inflow, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    exact pack_sum 64 (R n).row 34 (by have := (plain (mem_range.mp hn)).1; omega) (R n).moves m
  obtain ⟨h1, -, -, -, h5⟩ := balance_digits (h m hm) big none digits
  exact ⟨h1, h5⟩

theorem spread (c : ℕ) (F : ℕ → ℚ) (N : ℕ) (l : List ℕ) (hl : ∀ v ∈ l, target v < N) :
    (c : ℚ) * (l.map fun v => F (target v)).sum = ∑ m ∈ range N, (((l.map fun v => if target v = m then c else 0).sum : ℕ) : ℚ) * F m := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.forall_mem_cons] at hl
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, sum_add_distrib]
    rw [← ih hl.2, mul_add]
    congr 1
    rw [sum_eq_single (target v)]
    · rw [ite_eq_left rfl]
    · intro m _ ne; rw [ite_eq_right ne.symm]; simp
    · exact fun h => (h (mem_range.mpr hl.1)).elim

/-- The sum of an invariant weight over the completions of all sets of `a` points. -/
theorem total_eq (a : ℕ) {w : Finset (Space 6) → ℚ} (hw : Invariant w) :
    total 6 a w = ∑ n ∈ range 1547, (ℓ n a : ℚ) * w (D n) := by
  induction a generalizing w with
  | zero =>
    rw [total, powersetCard_zero, sum_singleton, closed_zero, sum_eq_single 0]
    · rw [(recursion (by norm_num)).1, D_zero]; simp
    · intro n hn ne
      rw [(recursion (mem_range.mp hn)).1, ite_eq_right ne]; simp
    · exact fun h => (h (mem_range.mpr (by norm_num))).elim
  | succ a ih =>
    have h := total_succ (r := 6) a w
    rw [ih (hw.step a)] at h
    have term : ∀ n ∈ range 1547, (ℓ n a : ℚ) * step a w (D n) = ((32 - (R n).moves.length : ℕ) - a : ℚ) * ℓ n a * w (D n) +
        ∑ m ∈ range 1547, ((((R n).moves.map fun v => if target v = m then ℓ n a else 0).sum : ℕ) : ℚ) * w (D m) := by
      intro n hn
      have hn := mem_range.mp hn
      obtain ⟨b, k, S⟩ := sound hn
      obtain ⟨h1, h2⟩ := S.moves_sum hw
      have c := S.moves_length
      rw [mask_eq hn] at h2 c
      rw [step, show D n = pts (maskOf n) from rfl, h2, mul_add, spread _ (fun m => w (pts (maskOf m))) 1547 _ h1,
        show #(pts (maskOf n)) = 32 - (R n).moves.length by omega]
      congr 1
      ring
    rw [sum_congr rfl term, sum_add_distrib, sum_comm] at h
    have pos : ((a+1 : ℕ) : ℚ) ≠ 0 := by positivity
    refine mul_left_cancel₀ pos (h.trans ?_)
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have rec' := (recursion (mem_range.mp hm)).2 a
    have rec'' : ((a+1 : ℕ) : ℚ) * ℓ m (a+1) + a * ℓ m a = (32 - (R m).moves.length : ℕ) * ℓ m a + inflow m a := by
      exact_mod_cast rec'
    have e : ∑ n ∈ range 1547, ((((R n).moves.map fun v => if target v = m then ℓ n a else 0).sum : ℕ) : ℚ) * w (D m) =
        inflow m a * w (D m) := by
      rw [inflow, Nat.cast_sum, sum_mul]
    rw [e]
    linear_combination -(w (D m)) * rec''

end SignProjection.Grow.Six
