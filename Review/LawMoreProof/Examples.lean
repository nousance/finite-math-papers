module

public import Review.LawMoreProof.Blocks

@[expose] public section

/-! The two letters `1, -1`, the two letters `0, 1` and the three letters `-1, 0, 1`. -/

noncomputable section
namespace FiniteMath.LawExamples
open Finset Filter Matrix
open scoped Classical Topology

variable {k : ℕ}

def sign (b : Bool) : ℂ := if b then 1 else -1

def two (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

def agree (p : ℝ) (k : ℕ) : ℝ := p ^ (k + 1) + (1 - p) ^ (k + 1)

def factor (p : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-((k + 1 : ℝ) ^ 2 * (p - p ^ (k + 1) / agree p k) ^ 2) / (2 * p * (1 - p)))

def bit (b : Bool) : ℂ := if b then 0 else 1

def trit : Fin 3 → ℂ := ![-1, 0, 1]

def three (a : ℝ) : Fin 3 → ℝ := ![(1 - a) / 2, a, (1 - a) / 2]

def base (a : ℝ) (k : ℕ) : ℝ := a ^ (k + 1) + (1 / 2) ^ k * (1 - a) ^ (k + 1)

theorem one_ne_neg : (1 : ℂ) ≠ -1 := by norm_num [Complex.ext_iff]

theorem sign_injective : Function.Injective sign := by
  intro x y h
  cases x <;> cases y <;> simp_all [sign, one_ne_neg, one_ne_neg.symm]

theorem bit_injective : Function.Injective bit := by
  intro x y h
  cases x <;> cases y <;> simp_all [bit]

theorem trit_injective : Function.Injective trit := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [trit] at h ⊢ <;> norm_num [Complex.ext_iff] at h

variable {p a : ℝ}

theorem two_pos (hp : 0 < p) (hp' : p < 1) (b : Bool) : 0 < two p b := by
  cases b <;> simp [two] <;> linarith

theorem two_sum (p : ℝ) : ∑ b, two p b = 1 := by simp [two]

theorem two_ne (h : p ≠ 1 / 2) : ∃ x y, two p x ≠ two p y :=
  ⟨true, false, fun e => h (by simp only [two, ite_true, Bool.false_eq_true, ite_false] at e; linarith)⟩

theorem two_coll (p : ℝ) (k : ℕ) : coll (two p) k = agree p k := by simp [coll, two, agree]

theorem sign_zmass (w : Bool → ℝ) : zmass sign w = 0 := by simp [zmass, sign]

theorem bit_zmass (a : ℝ) : zmass bit (two a) = a := by simp [zmass, bit, two]

theorem agree_pos (hp : 0 < p) (hp' : p < 1) (k : ℕ) : 0 < agree p k := by
  have : 0 < 1 - p := sub_pos.2 hp'
  unfold agree
  positivity

theorem mass_sign (p : ℝ) (y : ℂ) : mass sign (two p) y = (if 1 = y then p else 0) + if -1 = y then 1 - p else 0 := by
  simp [mass, sign, two]

theorem mass_bit (a : ℝ) (y : ℂ) : mass bit (two a) y = (if 0 = y then a else 0) + if 1 = y then 1 - a else 0 := by
  simp [mass, bit, two]

theorem mass_trit (a : ℝ) (y : ℂ) : mass trit (three a) y =
    (if -1 = y then (1 - a) / 2 else 0) + (if 0 = y then a else 0) + if 1 = y then (1 - a) / 2 else 0 := by
  rw [mass, Fin.sum_univ_three]
  rfl

theorem one_mem {ι : Type} [Fintype ι] (a : ι → ℂ) (w : ι → ℝ) : (1 : ℂ) ∈ symmetries a w :=
  ⟨one_ne_zero, fun y => by rw [one_mul]⟩

theorem sign_symmetries (hp : 0 < p) (h : p ≠ 1 / 2) : symmetries sign (two p) = {1} := by
  ext t
  rw [Set.mem_singleton_iff]
  refine ⟨fun ⟨_, ht⟩ => ?_, fun h => h ▸ one_mem _ _⟩
  have h1 := ht 1
  rw [mul_one, mass_sign, mass_sign, ite_eq_left rfl, ite_eq_right one_ne_neg.symm, add_zero] at h1
  by_contra hne
  rw [ite_eq_right (Ne.symm hne), zero_add] at h1
  split_ifs at h1
  · exact h (by linarith)
  · exact hp.ne h1

theorem bit_symmetries (ha' : a < 1) : symmetries bit (two a) = {1} := by
  ext t
  rw [Set.mem_singleton_iff]
  refine ⟨fun ⟨h0, ht⟩ => ?_, fun h => h ▸ one_mem _ _⟩
  have h1 := ht 1
  rw [mul_one, mass_bit, mass_bit, ite_eq_right zero_ne_one, ite_eq_left rfl, zero_add,
    ite_eq_right (Ne.symm h0), zero_add] at h1
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at h1
  linarith

theorem trit_symmetries (ha' : a < 1) : symmetries trit (three a) = {1, -1} := by
  ext t
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, ht⟩
    have h1 := ht 1
    rw [mul_one, mass_trit, mass_trit, ite_eq_right one_ne_neg.symm, ite_eq_right zero_ne_one, ite_eq_left rfl,
      ite_eq_right (Ne.symm h0)] at h1
    by_contra! hne
    rw [ite_eq_right (Ne.symm hne.1), ite_eq_right (Ne.symm hne.2)] at h1
    linarith
  · rintro (h | h)
    · exact h ▸ one_mem _ _
    · subst h
      refine ⟨neg_ne_zero.2 one_ne_zero, fun y => ?_⟩
      rw [mass_trit, mass_trit, neg_one_mul]
      have e1 : (-1 = -y) ↔ 1 = y := neg_inj
      have e2 : (0 = -y) ↔ 0 = y := by rw [zero_eq_neg, eq_comm]
      have e3 : (1 = -y) ↔ -1 = y := by rw [eq_neg_iff_add_eq_zero, neg_eq_iff_add_eq_zero]
      simp only [e1, e2, e3]
      ring

theorem count_one {ι : Type} [Fintype ι] {l : ι → ℂ} {w : ι → ℝ} (hl : Function.Injective l) (hw : ∀ x, 0 < w x)
    (h : symmetries l w = {1}) : JSS.Multiplicity.symmetryCount w l = 1 := by
  rw [JSS.Multiplicity.symmetryCount, ← symmetries_eq hl hw, h, Set.ncard_singleton]

/-! ## Unequal signs -/

theorem sign_asymptotics (hp : 0 < p) (hp' : p < 1) (h : p ≠ 1 / 2) (hk : 0 < k) :
    Tendsto (fun n : ℕ => prob (n := n) sign (two p) (atLeast k) /
      ((n.choose (k + 1) : ℝ) * agree p k ^ n)) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ => prob (n := n) sign (two p) (exactly k) /
      ((n.choose (k + 1) : ℝ) * agree p k ^ n)) atTop (𝓝 2) := by
  have hl := leading_prop (k := k) sign_injective (two_pos hp hp') (two_sum p) (two_ne h) hk
    (by rw [sign_zmass, zero_pow hk.ne', two_coll]; exact agree_pos hp hp' k)
  rw [count_one sign_injective (two_pos hp hp') (sign_symmetries hp h), two_coll] at hl
  have key {f : ℕ → ℝ} (h : Tendsto (fun n : ℕ => f n / (2 * ((1 : ℕ) : ℝ) ^ k * (n.choose (k + 1) : ℝ) *
      agree p k ^ n)) atTop (𝓝 1)) :
      Tendsto (fun n : ℕ => f n / ((n.choose (k + 1) : ℝ) * agree p k ^ n)) atTop (𝓝 2) := by
    have h2 := h.const_mul 2
    rw [mul_one] at h2
    refine h2.congr fun n => ?_
    rw [Nat.cast_one, one_pow, mul_one, mul_assoc, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ two_ne_zero]
  exact ⟨key hl.1, key hl.2⟩

theorem factor_range (hp : 0 < p) (hp' : p < 1) (h : p ≠ 1 / 2) (hk : 0 < k) :
    0 < factor p k ∧ factor p k < 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 ?_⟩
  have hq : 0 < 1 - p := sub_pos.2 hp'
  have hA := agree_pos hp hp' k
  have hne : p - p ^ (k + 1) / agree p k ≠ 0 := by
    intro h0
    have h1 : p * agree p k = p ^ (k + 1) := by
      rw [sub_eq_zero, eq_div_iff hA.ne'] at h0
      exact h0
    have h2 : (1 - p) ^ k = p ^ k := by
      have h3 : p * (1 - p) * (1 - p) ^ k = p * (1 - p) * p ^ k := by
        unfold agree at h1
        rw [pow_succ, pow_succ] at h1
        linear_combination h1
      exact mul_left_cancel₀ (by positivity) h3
    exact h (by linarith [(pow_left_inj₀ hq.le hp.le hk.ne').1 h2])
  have : 0 < (k + 1 : ℝ) ^ 2 * (p - p ^ (k + 1) / agree p k) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (neg_neg_of_pos this) (by positivity)

theorem factor_example : factor (1 / 4) 1 = Real.exp (-(24 / 100)) := by
  unfold factor agree
  norm_num

/-! ## Zero against coincidence -/

theorem bit_bases (ha : 0 < a) (ha' : a < 1) (hk : 0 < k) :
    (agree a k < a ^ k ↔ 1 / 2 < a) ∧ (a ^ k < agree a k ↔ a < 1 / 2) := by
  have hq : 0 < 1 - a := sub_pos.2 ha'
  have e : a ^ k - agree a k = (1 - a) * (a ^ k - (1 - a) ^ k) := by unfold agree; ring
  have h1 : (1 - a) ^ k < a ^ k ↔ 1 - a < a := pow_lt_pow_iff_left₀ hq.le ha.le hk.ne'
  have h2 : a ^ k < (1 - a) ^ k ↔ a < 1 - a := pow_lt_pow_iff_left₀ ha.le hq.le hk.ne'
  constructor
  · rw [← sub_pos, e, mul_pos_iff_of_pos_left hq, sub_pos, h1]
    constructor <;> intro <;> linarith
  · rw [← sub_pos, ← neg_sub (a ^ k), e, ← mul_neg, neg_sub, mul_pos_iff_of_pos_left hq, sub_pos, h2]
    constructor <;> intro <;> linarith

theorem three_pos (ha : 0 < a) (ha' : a < 1) (x : Fin 3) : 0 < three a x := by
  fin_cases x <;> simp [three] <;> linarith

theorem three_sum (a : ℝ) : ∑ x, three a x = 1 := by
  rw [Fin.sum_univ_three]
  simp only [three, Matrix.cons_val]
  ring

theorem base_eq (a : ℝ) (k : ℕ) : base a k = ∑ x, three a x ^ (k + 1) := by
  rw [Fin.sum_univ_three]
  simp only [three, Matrix.cons_val, base]
  rw [div_pow (1 - a), one_div, inv_pow, pow_succ 2 k]
  field_simp
  ring

theorem trit_zmass (a : ℝ) : zmass trit (three a) = a := by
  have h : zmass trit (three a) = mass trit (three a) 0 := rfl
  rw [h, mass_trit]
  norm_num

theorem trit_bases (ha : 0 < a) (ha' : a < 1) (hk : 0 < k) :
    (base a k < a ^ k ↔ 1 / 3 < a) ∧ (a ^ k < base a k ↔ a < 1 / 3) := by
  have hq : 0 < 1 - a := sub_pos.2 ha'
  have hq' : 0 < (1 - a) / 2 := by positivity
  have e : a ^ k - base a k = (1 - a) * (a ^ k - ((1 - a) / 2) ^ k) := by
    unfold base
    rw [div_eq_mul_one_div (1 - a) 2, mul_pow]
    ring
  have h1 : ((1 - a) / 2) ^ k < a ^ k ↔ (1 - a) / 2 < a := pow_lt_pow_iff_left₀ hq'.le ha.le hk.ne'
  have h2 : a ^ k < ((1 - a) / 2) ^ k ↔ a < (1 - a) / 2 := pow_lt_pow_iff_left₀ ha.le hq'.le hk.ne'
  constructor
  · rw [← sub_pos, e, mul_pos_iff_of_pos_left hq, sub_pos, h1]
    constructor <;> intro <;> linarith
  · rw [← sub_pos, ← neg_sub (a ^ k), e, ← mul_neg, neg_sub, mul_pos_iff_of_pos_left hq, sub_pos, h2]
    constructor <;> intro <;> linarith

theorem three_ne (h : a ≠ 1 / 3) : ∃ x y, three a x ≠ three a y :=
  ⟨0, 1, fun e => h (by simp only [three, Matrix.cons_val] at e; linarith)⟩

theorem trit_count (ha : 0 < a) (ha' : a < 1) : JSS.Multiplicity.symmetryCount (three a) trit = 2 := by
  rw [JSS.Multiplicity.symmetryCount, ← symmetries_eq trit_injective (three_pos ha ha'), trit_symmetries ha',
    Set.ncard_pair one_ne_neg]

theorem sign_patterns (ha' : a < 1) (k : ℕ) :
    symmetries trit (three a) = {1, -1} ∧
      Set.ncard {g : Fin k → ℂ | ∀ i, g i ∈ symmetries trit (three a)} = 2 ^ k := by
  refine ⟨trit_symmetries ha', ?_⟩
  rw [trit_symmetries ha']
  have h : {g : Fin k → ℂ | ∀ i, g i ∈ ({1, -1} : Set ℂ)} =
      (Fintype.piFinset fun _ : Fin k => ({1, -1} : Finset ℂ) : Set (Fin k → ℂ)) := by
    ext g
    simp
  rw [h, Set.ncard_coe_finset, Fintype.card_piFinset]
  simp [card_pair one_ne_neg]

end FiniteMath.LawExamples
