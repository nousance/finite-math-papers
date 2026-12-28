module

public import Review.MarginGoodProof.Tests
public import Review.MarginGoodProof.OddRing
public import Review.MarginGoodProof.Climb

@[expose] public section

/-! # One matrix of coefficients at different precisions -/

noncomputable section
namespace MarginGood
open Finset MarginCost
open scoped Classical

variable {m r : ℕ}

/-- The array obtained by reducing every column at its own precision. -/
def arr (t : Fin r → ℕ) (V : Fin m → Fin r → OddQ) (i : Fin m) : Grp t := fun l => red (t l) (V i l)

/-- The equations survive every reduction. -/
lemma arr_constant {n : ℕ} (t : Fin r → ℕ) (V : Fin m → Fin r → OddQ) (X : Fin m → Fin n → Bool)
    (h : ∀ l, ∃ q, ∀ j, ∑ i, (if X i j then V i l else 0) = q) :
    ∃ d : Grp t, ∀ j, ∑ i, (if X i j then arr t V i else 0) = d := by
  choose q hq using h
  refine ⟨fun l => red (t l) (q l), fun j => ?_⟩
  funext l
  rw [Finset.sum_apply, ← hq l j, map_sum]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp [arr]

lemma red_parity {t : ℕ} (ht : 0 < t) (x : OddQ) (u : ℕ) (hu : u < 2) :
    (red t x).val % 2 = u ↔ par x = (u : ZMod 2) := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  have h1 : par x = ((red t x).val : ZMod 2) := by
    change ZMod.castHom (by norm_num : 2 ∣ 2 ^ 1) (ZMod 2) (red 1 x) = _
    rw [← red_cast (s := 1) (t := t) ht x]
    have e : red t x = ((red t x).val : ZMod (2 ^ t)) := (ZMod.natCast_zmod_val _).symm
    conv_lhs => rw [e]
    rw [map_natCast, map_natCast]
  rw [h1, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu]

/-- One term of a phase, at two precisions. -/
lemma lift_phase {s t : ℕ} (h : s ≤ t) (x : OddQ) (z : ℕ) :
    ZMod.toAddCircle (red t x * ((2 ^ (t - s) * z : ℕ) : ZMod (2 ^ t))) =
      ZMod.toAddCircle (red s x * (z : ZMod (2 ^ s))) := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  have : NeZero (2 ^ s) := ⟨by positivity⟩
  have e : red t x = ((red t x).val : ZMod (2 ^ t)) := (ZMod.natCast_zmod_val _).symm
  have e' : red s x = ((red t x).val : ZMod (2 ^ s)) := by
    rw [← red_cast h x]
    conv_lhs => rw [e]
    rw [map_natCast]
  rw [e, e', ← Nat.cast_mul, ← Nat.cast_mul, ZMod.toAddCircle_natCast, ZMod.toAddCircle_natCast]
  congr 1
  generalize (red t x).val = y
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  push_cast
  rw [pow_add]
  field_simp

/-- A lower precision has fewer characters. -/
lemma lift_char {s t : Fin r → ℕ} (h : ∀ l, s l ≤ t l) (V : Fin m → Fin r → OddQ) (z : Grp s) (i : Fin m) :
    pairing (arr t V i) (fun l => ((2 ^ (t l - s l) * (z l).val : ℕ) : ZMod (2 ^ t l))) = pairing (arr s V i) z := by
  unfold pairing arr
  apply sum_congr rfl
  intro l _
  have : NeZero (2 ^ s l) := ⟨by positivity⟩
  rw [lift_phase (h l), ZMod.natCast_zmod_val]

lemma separated_mono {s t : Fin r → ℕ} (h : ∀ l, s l ≤ t l) (V : Fin m → Fin r → OddQ) {I : Finset (Fin m)}
    {S : ℝ} (sep : Separated I S (arr t V)) : Separated I S (arr s V) := by
  intro z hz u
  have := sep (fun l => ((2 ^ (t l - s l) * (z l).val : ℕ) : ZMod (2 ^ t l))) (by
    intro h0
    apply hz
    funext l
    have : NeZero (2 ^ s l) := ⟨by positivity⟩
    have h1 := congrFun h0 l
    simp only [Pi.zero_apply] at h1
    rw [ZMod.natCast_eq_zero_iff] at h1
    have e : 2 ^ t l = 2 ^ (t l - s l) * 2 ^ s l := by rw [← pow_add, Nat.sub_add_cancel (h l)]
    rw [e] at h1
    have h2 := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
    have h3 := Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt _)
    rw [← ZMod.natCast_zmod_val (z l), h3]; simp) u
  simpa only [lift_char h] using this

/-- The first precision separates when both parities occur often. -/
lemma initial_separated {L W : ℕ} (hL : 0 < L) (I : Finset (Fin m)) (V : Fin m → Fin r → OddQ)
    (both : ∀ z : Fin r → ZMod 2, z ≠ 0 → ∀ u : ZMod 2, W ≤ #{i ∈ I | ∑ l, par (V i l) * z l = u}) :
    Separated I (W / (4 * 4 ^ L)) (arr (fun _ => L) V) := by
  apply separated_of_parity (t := fun _ => L) (fun _ => le_rfl)
  rintro w ⟨l₀, hl₀⟩
  let z : Fin r → ZMod 2 := fun l => if w l then 1 else 0
  have hz : z ≠ 0 := fun h => by have := congrFun h l₀; simp [z, hl₀] at this
  have key : ∀ i, ((parity w (arr (fun _ => L) V i) : ℕ) : ZMod 2) = ∑ l, par (V i l) * z l := by
    intro i
    unfold parity
    push_cast
    apply sum_congr rfl
    intro l _
    simp only [z]
    split_ifs
    · rw [mul_one]
      exact ((red_parity hL (V i l) _ (Nat.mod_lt _ two_pos)).1 rfl ▸ (ZMod.natCast_mod _ 2)).symm
    · simp
  constructor
  · refine (both z hz 0).trans (card_le_card fun i hi => ?_)
    obtain ⟨h1, h2⟩ := mem_filter.1 hi
    refine mem_filter.2 ⟨h1, ?_⟩
    rw [← key, ZMod.natCast_eq_zero_iff] at h2
    omega
  · refine (both z hz 1).trans (card_le_card fun i hi => ?_)
    obtain ⟨h1, h2⟩ := mem_filter.1 hi
    refine mem_filter.2 ⟨h1, ?_⟩
    rw [← key] at h2
    have : ((parity w (arr (fun _ => L) V i) : ℕ) : ZMod 2) = ((1 : ℕ) : ZMod 2) := by rw [h2]; simp
    rw [ZMod.natCast_eq_natCast_iff'] at this
    exact this

/-- A rejected increase gives a test at the final precision. -/
theorem rejected {L : ℕ} (hL : 0 < L) {t : Fin r → ℕ} (ht : ∀ l, L ≤ t l) (V : Fin m → Fin r → OddQ)
    {I : Finset (Fin m)} {S : ℝ} (sep : Separated I S (arr t V)) (j : Fin r)
    (rej : ¬ Separated I S (arr (tried L t j) V)) :
    ∃ a : Grp t, (∀ l, (a l).val % 2 = if l = j then 1 else 0) ∧
      ∃ u : T, ∑ i ∈ I, ‖u + pairing (arr t V i) a‖ ^ 2 < 4 * S := by
  unfold Separated at rej
  push Not at rej
  obtain ⟨z, hz, u, hu⟩ := rej
  have NZ : ∀ s, NeZero (2 ^ s) := fun s => ⟨by positivity⟩
  have tj : tried L t j j = t j + 1 := by simp [tried]
  -- the j-th component is odd
  have odd : (z j).val % 2 = 1 := by
    by_contra he
    have he : (z j).val % 2 = 0 := by omega
    let s : Fin r → ℕ := fun i => if i < j then t i else if i = j then t j else L
    have st : ∀ l, s l ≤ t l := by
      intro l; simp only [s]; split_ifs with h h'
      · exact le_rfl
      · rw [h']
      · exact ht l
    have ss : ∀ l, s l ≤ tried L t j l := by
      intro l; simp only [s, tried]; split_ifs <;> omega
    let y : Grp s := fun l => ((if l = j then (z l).val / 2 else (z l).val : ℕ) : ZMod (2 ^ s l))
    have yv : ∀ l, (y l).val = if l = j then (z l).val / 2 else (z l).val := by
      intro l
      have lt := (z l).val_lt
      apply ZMod.val_natCast_of_lt
      by_cases h : l = j
      · subst h
        simp only [ite_true, s, lt_irrefl, ite_false]
        have e : 2 ^ tried L t l l = 2 ^ t l * 2 := by rw [tj, pow_succ]
        have lt' : (z l).val < 2 ^ t l * 2 := lt.trans_eq e
        omega
      · have : s l = tried L t j l := by simp [s, tried, h]
        rw [ite_eq_right h, this]; exact lt
    have up : (fun l => ((2 ^ (tried L t j l - s l) * (y l).val : ℕ) : ZMod (2 ^ tried L t j l))) = z := by
      funext l
      rw [yv]
      by_cases h : l = j
      · subst h
        have : tried L t l l - s l = 1 := by simp [tried, s]
        rw [ite_eq_left rfl, this, pow_one, show 2 * ((z l).val / 2) = (z l).val by omega, ZMod.natCast_zmod_val]
      · have : tried L t j l - s l = 0 := by simp [tried, s, h]
        rw [ite_eq_right h, this, pow_zero, one_mul, ZMod.natCast_zmod_val]
    have y0 : y ≠ 0 := by
      intro h0
      apply hz
      rw [← up, h0]; funext l; simp
    have := separated_mono st V sep y y0 u
    simp only [← lift_char ss V y, up] at this
    linarith
  -- doubling
  let a : Grp t := fun l => ((if l < j then 2 * (z l).val else if l = j then (z l).val else
    2 ^ (t l - L) * (2 * (z l).val) : ℕ) : ZMod (2 ^ t l))
  refine ⟨a, ?_, 2 • u, ?_⟩
  · intro l
    have tl : 0 < t l := hL.trans_le (ht l)
    simp only [a]
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 tl.ne')]
    rcases lt_trichotomy l j with h | h | h
    · simp [h, h.ne]
    · subst h; simp [odd]
    · simp only [not_lt.2 h.le, h.ne', ite_false]
      rw [mul_left_comm]; omega
  · have dbl : ∀ i, 2 • u + pairing (arr t V i) a = 2 • (pairing (arr (tried L t j) V i) z + u) := by
      intro i
      rw [smul_add, add_comm]
      congr 1
      unfold pairing
      rw [smul_sum]
      apply sum_congr rfl
      intro l _
      rw [← map_nsmul, nsmul_eq_mul, mul_left_comm]
      have e : ((2 : ℕ) : ZMod (2 ^ tried L t j l)) * z l = ((2 * (z l).val : ℕ) : ZMod _) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [e]
      simp only [arr, a]
      rcases lt_trichotomy l j with h | h | h
      · have : tried L t j l = t l := by simp [tried, h]
        simp only [h, ite_true]
        have := lift_phase (s := tried L t j l) (t := t l) this.le (V i l) (2 * (z l).val)
        have d : t l - tried L t j l = 0 := by omega
        rw [← this, d, pow_zero, one_mul]
      · subst h
        simp only [lt_irrefl, ite_true, ite_false]
        have := lift_phase (s := t l) (t := tried L t l l) (by rw [tj]; omega) (V i l) (z l).val
        have d : tried L t l l - t l = 1 := by omega
        rw [← this, d, pow_one]
      · have : tried L t j l = L := by simp [tried, not_lt.2 h.le, h.ne']
        simp only [not_lt.2 h.le, h.ne', ite_false]
        have := lift_phase (s := tried L t j l) (t := t l) (this.le.trans (ht l)) (V i l) (2 * (z l).val)
        have d : t l - tried L t j l = t l - L := by omega
        rw [← this, d]
    calc _ = ∑ i ∈ I, ‖2 • (pairing (arr (tried L t j) V i) z + u)‖ ^ 2 := sum_congr rfl fun i _ => by rw [dbl]
      _ ≤ ∑ i ∈ I, 4 * ‖pairing (arr (tried L t j) V i) z + u‖ ^ 2 := by
          apply sum_le_sum
          intro i _
          have := norm_nsmul_le (n := 2) (a := pairing (arr (tried L t j) V i) z + u)
          push_cast at this
          calc _ ≤ (2 * ‖pairing (arr (tried L t j) V i) z + u‖) ^ 2 := by gcongr
            _ = _ := by ring
      _ = 4 * ∑ i ∈ I, ‖pairing (arr (tried L t j) V i) z + u‖ ^ 2 := by rw [mul_sum]
      _ < _ := by linarith

end MarginGood
