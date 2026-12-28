module

public import Review.CubeSectionThresholdProof.CircuitKit

@[expose] public section

/-! # Sums of integers in two's complement

Numbers are sequences of binary digits `ℕ → Bool`, the least significant first; `val n a` is the value
of the first `n` digits. Two numbers are added modulo `2^n` with carry-lookahead: the carry into
position `i` is one exactly when at some lower position `p` both digits are one and at every
position between `p` and `i` at least one is one. A block of `L` digits in two's complement is
extended by its last digit (sign extension), and then a sum of `t` blocks equals a block `u` exactly
when the first `L'` digits of the sums agree, for `L' ≥ L + t + 1`. All these digits have circuits
of bounded depth and polynomial size. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionThresholds.Thr

open Finset
open scoped Classical

/-- The value of the first `n` digits of `a`, the least significant first. -/
def val (n : ℕ) (a : ℕ → Bool) : ℕ := ∑ i ∈ range n, (a i).toNat * 2 ^ i

theorem val_succ (n : ℕ) (a : ℕ → Bool) : val (n + 1) a = val n a + (a n).toNat * 2 ^ n := by
  simp [val, sum_range_succ]

theorem val_lt (n : ℕ) (a : ℕ → Bool) : val n a < 2 ^ n := by
  induction n with
  | zero => simp [val]
  | succ n ih =>
    rw [val_succ, pow_succ]
    cases a n <;> simp <;> omega

theorem val_false (n : ℕ) : val n (fun _ => false) = 0 := by simp [val]

theorem val_eq_iff (n : ℕ) (a b : ℕ → Bool) : val n a = val n b ↔ ∀ i ∈ range n, a i = b i := by
  induction n with
  | zero => simp [val]
  | succ n ih =>
    rw [val_succ, val_succ]
    have ha := val_lt n a
    have hb := val_lt n b
    constructor
    · intro h
      have key : a n = b n := by
        cases hx : a n <;> cases hy : b n <;> simp only [hx, hy, Bool.toNat_true, Bool.toNat_false,
          zero_mul, one_mul, add_zero] at h <;> first | rfl | (exfalso; omega)
      rw [key] at h
      have h' := ih.mp (Nat.add_right_cancel h)
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_range.mp hi) with hi | rfl
      · exact h' i (mem_range.mpr hi)
      · exact key
    · intro h
      rw [ih.mpr fun i hi => h i (by simp at hi ⊢; omega), h n (by simp)]

/-- The carry into position `i` of the sum of `a` and `b`. -/
def carry (a b : ℕ → Bool) (i : ℕ) : Bool :=
  decide (∃ p ∈ range i, a p = true ∧ b p = true ∧ ∀ q ∈ Ioo p i, a q = true ∨ b q = true)

/-- The digits of the sum of `a` and `b`. -/
def addBits (a b : ℕ → Bool) (i : ℕ) : Bool := xor (xor (a i) (b i)) (carry a b i)

theorem carry_zero (a b : ℕ → Bool) : carry a b 0 = false := by simp [carry]

theorem carry_succ (a b : ℕ → Bool) (i : ℕ) :
    carry a b (i + 1) = ((a i && b i) || ((a i || b i) && carry a b i)) := by
  rw [Bool.eq_iff_iff]
  simp only [carry, decide_eq_true_eq, mem_range, mem_Ioo, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨p, hp, hap, hbp, hq⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
    · exact Or.inr ⟨hq i ⟨hp, by omega⟩, p, hp, hap, hbp, fun q hq' => hq q ⟨hq'.1, by omega⟩⟩
    · exact Or.inl ⟨hap, hbp⟩
  · rintro (⟨ha, hb⟩ | ⟨hab, p, hp, hap, hbp, hq⟩)
    · refine ⟨i, by omega, ha, hb, fun q hq => ?_⟩
      obtain ⟨h1, h2⟩ := hq
      exact absurd h2 (by omega)
    · refine ⟨p, by omega, hap, hbp, fun q hq' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq'.2 with h | rfl
      · exact hq q ⟨hq'.1, h⟩
      · exact hab

theorem val_add (a b : ℕ → Bool) (n : ℕ) :
    val n a + val n b = val n (addBits a b) + 2 ^ n * (carry a b n).toNat := by
  induction n with
  | zero => simp [val, carry_zero]
  | succ n ih =>
    rw [val_succ, val_succ, val_succ, carry_succ, pow_succ]
    have e : (a n).toNat + (b n).toNat + (carry a b n).toNat =
        (addBits a b n).toNat + 2 * ((a n && b n) || ((a n || b n) && carry a b n)).toNat := by
      unfold addBits
      cases a n <;> cases b n <;> cases carry a b n <;> rfl
    have e2 := congrArg (· * 2 ^ n) e
    nlinarith [e2, ih]

theorem val_addBits (a b : ℕ → Bool) (n : ℕ) :
    val n (addBits a b) = (val n a + val n b) % 2 ^ n := by
  rw [val_add a b n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (val_lt _ _)]

/-- The digits of the sum of a list of numbers. -/
def sumBits : List (ℕ → Bool) → ℕ → Bool
  | [] => fun _ => false
  | a :: l => addBits a (sumBits l)

theorem val_sumBits (n : ℕ) (l : List (ℕ → Bool)) :
    val n (sumBits l) = (l.map (val n)).sum % 2 ^ n := by
  induction l with
  | nil => simp [sumBits, val_false]
  | cons a l ih => rw [sumBits, val_addBits, ih, List.map_cons, List.sum_cons, Nat.add_mod_mod]

/-- The digits of `d`, extended by its last digit (sign extension). -/
def ext {L : ℕ} (d : Fin L → Bool) (i : ℕ) : Bool :=
  if h : i < L then d ⟨i, h⟩ else if h' : 0 < L then d ⟨L - 1, by omega⟩ else false

theorem val_ext_self {M : ℕ} (d : Fin (M + 1) → Bool) :
    (val (M + 1) (ext d) : ℤ) = twos d + (d (Fin.last M)).toNat * 2 ^ (M + 1) := by
  have hext : ∀ i : Fin M, ext d i = d (Fin.castSucc i) := fun i => by
    have := i.2
    simp [ext, show (i : ℕ) < M + 1 by omega]
    rfl
  have hlast : ext d M = d (Fin.last M) := by simp [ext, Fin.last]
  rw [val_succ]
  have hA : (val M (ext d) : ℤ) =
      ∑ i : Fin M, (if d (Fin.castSucc i) then (2:ℤ) ^ (i : ℕ) else 0) := by
    rw [val, ← Fin.sum_univ_eq_sum_range]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [hext i]
    cases d (Fin.castSucc i) <;> simp
  have hT : twos d = ∑ i : Fin M, (if d (Fin.castSucc i) then (2:ℤ) ^ (i : ℕ) else 0) +
      (if d (Fin.last M) then -(2:ℤ) ^ M else 0) := by
    rw [twos, Fin.sum_univ_castSucc]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      have := i.2
      simp [show (i : ℕ) ≠ M by omega]
    · simp
  push_cast
  rw [hA, hT, hlast]
  cases d (Fin.last M)
  · simp
  · simp
    ring

/-- The value of the first `L'` digits of the extension of a block of `L ≤ L'` digits. -/
theorem val_ext {L : ℕ} (hL : 1 ≤ L) (d : Fin L → Bool) {L' : ℕ} (hL' : L ≤ L') :
    (val L' (ext d) : ℤ) = twos d + (ext d (L - 1)).toNat * 2 ^ L' := by
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  induction L', hL' using Nat.le_induction with
  | base =>
    rw [val_ext_self]
    simp [ext, Fin.last]
  | succ n hn ih =>
    rw [val_succ]
    push_cast
    rw [ih]
    simp only [Nat.add_sub_cancel]
    have : ext d n = ext d M := by simp [ext, show ¬ n < M + 1 by omega]
    rw [this, pow_succ]
    ring

theorem twos_abs_le {L : ℕ} (hL : 1 ≤ L) (d : Fin L → Bool) : |twos d| ≤ 2 ^ L := by
  have h := val_ext hL d (le_refl L)
  have h1 : (val L (ext d) : ℤ) < 2 ^ L := by exact_mod_cast val_lt L (ext d)
  have h2 : (0:ℤ) ≤ val L (ext d) := by positivity
  have h3 : ((ext d (L-1)).toNat : ℤ) ≤ 1 := by exact_mod_cast Bool.toNat_le _
  have h4 : (0:ℤ) ≤ (ext d (L-1)).toNat := by positivity
  have h5 : (0:ℤ) < 2 ^ L := by positivity
  rw [abs_le]
  constructor <;> nlinarith

theorem twos_eq_zero {L : ℕ} (hL : 1 ≤ L) (d : Fin L → Bool) : twos d = 0 ↔ ∀ i, d i = false := by
  constructor
  · intro h0 i
    have h := val_ext hL d (le_refl L)
    rw [h0, zero_add] at h
    have hlt : (val L (ext d) : ℤ) < 2 ^ L := by exact_mod_cast val_lt L (ext d)
    have ht : (ext d (L-1)).toNat = 0 := by
      by_contra hne
      have h1 : (ext d (L-1)).toNat = 1 := by have := Bool.toNat_le (ext d (L-1)); omega
      rw [h1] at h
      push_cast at h
      linarith
    rw [ht] at h
    have hv : val L (ext d) = val L (fun _ => false) := by
      rw [val_false]
      exact_mod_cast (by simpa using h : (val L (ext d) : ℤ) = 0)
    have := (val_eq_iff L (ext d) (fun _ => false)).mp hv i (by simp)
    simpa [ext] using this
  · intro h
    simp [twos, h]

theorem ext_zero {L : ℕ} : ext (fun _ : Fin L => false) = fun _ => false := by
  funext i
  simp [ext]

theorem twos_zero {L : ℕ} : twos (fun _ : Fin L => false) = 0 := by simp [twos]

theorem val_sum_modEq {L : ℕ} (hL : 1 ≤ L) {L' : ℕ} (hL' : L ≤ L') (l : List (Fin L → Bool)) :
    (((l.map ext).map (val L')).sum : ℤ) ≡ (l.map twos).sum [ZMOD 2 ^ L'] := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.cast_add]
    refine Int.ModEq.add ?_ ih
    rw [val_ext hL d hL']
    exact (Int.modEq_iff_dvd.mpr ⟨-((ext d (L - 1)).toNat : ℤ), by ring⟩)

theorem sum_abs_le {L : ℕ} (hL : 1 ≤ L) (l : List (Fin L → Bool)) :
    |(l.map twos).sum| ≤ l.length * 2 ^ L := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    calc |twos d + (l.map twos).sum| ≤ |twos d| + |(l.map twos).sum| := abs_add_le _ _
      _ ≤ 2 ^ L + l.length * 2 ^ L := add_le_add (twos_abs_le hL d) ih
      _ = (l.length + 1) * 2 ^ L := by ring

/-- A sum of blocks equals a block `u` exactly when the first `L'` digits agree. -/
theorem sum_eq_iff {L : ℕ} (hL : 1 ≤ L) (l : List (Fin L → Bool)) (u : Fin L → Bool) {L' : ℕ}
    (hL' : L + l.length + 1 ≤ L') :
    (l.map twos).sum = twos u ↔ ∀ i ∈ range L', sumBits (l.map ext) i = ext u i := by
  rw [← val_eq_iff, val_sumBits]
  have hLL : L ≤ L' := by omega
  have hS := val_sum_modEq hL hLL l
  have hV := val_ext hL u hLL
  set S := ((l.map ext).map (val L')).sum
  set T := (l.map twos).sum
  have hVlt : (val L' (ext u) : ℤ) < 2 ^ L' := by exact_mod_cast val_lt L' (ext u)
  have hV0 : (0:ℤ) ≤ val L' (ext u) := by positivity
  have hVu : (val L' (ext u) : ℤ) ≡ twos u [ZMOD 2 ^ L'] :=
    Int.modEq_iff_dvd.mpr ⟨-((ext u (L - 1)).toNat : ℤ), by rw [hV]; ring⟩
  have hcast : ((S % 2 ^ L' : ℕ) : ℤ) = (S : ℤ) % 2 ^ L' := by push_cast; rfl
  constructor
  · intro hT
    have : (S : ℤ) % 2 ^ L' = (val L' (ext u) : ℤ) := by
      have h1 : (S : ℤ) ≡ val L' (ext u) [ZMOD 2 ^ L'] := hS.trans (hT ▸ hVu.symm)
      rw [h1]
      exact Int.emod_eq_of_lt hV0 hVlt
    exact_mod_cast hcast.trans this
  · intro hE
    have h1 : (S : ℤ) % 2 ^ L' = (val L' (ext u) : ℤ) := by rw [← hcast]; exact_mod_cast hE
    have h2 : T ≡ twos u [ZMOD 2 ^ L'] := by
      have h3 : (S : ℤ) ≡ val L' (ext u) [ZMOD 2 ^ L'] := by
        unfold Int.ModEq
        rw [h1, Int.emod_eq_of_lt hV0 hVlt]
      exact hS.symm.trans (h3.trans hVu)
    have hdvd : (2:ℤ) ^ L' ∣ twos u - T := Int.modEq_iff_dvd.mp h2
    have hb1 := sum_abs_le hL l
    have hb2 := twos_abs_le hL u
    have hlen : ((l.length : ℤ) + 1) * 2 ^ L < 2 ^ L' := by
      have h4 : ((l.length + 1 : ℕ) : ℤ) < 2 ^ (l.length + 1) := by
        exact_mod_cast Nat.lt_two_pow_self
      have h5 : (2:ℤ) ^ (L + l.length + 1) ≤ 2 ^ L' := pow_le_pow_right₀ (by norm_num) hL'
      have h6 : (2:ℤ) ^ (L + l.length + 1) = 2 ^ (l.length + 1) * 2 ^ L := by ring
      push_cast at h4
      have h7 : (0:ℤ) < 2 ^ L := by positivity
      nlinarith
    have habs : |twos u - T| < 2 ^ L' := by
      calc |twos u - T| ≤ |twos u| + |T| := abs_sub _ _
        _ ≤ 2 ^ L + l.length * 2 ^ L := add_le_add hb2 hb1
        _ = ((l.length : ℤ) + 1) * 2 ^ L := by ring
        _ < 2 ^ L' := hlen
    have := Int.eq_zero_of_abs_lt_dvd hdvd habs
    linarith

/-! ## Circuits for the digits -/

variable {ι : Type} {N : ℕ}

theorem decides_carry (hN : 2 ≤ N) {h e c L' : ℕ} (hL' : L' ≤ N ^ c) {A B : (ι → Bool) → ℕ → Bool}
    (hA : ∀ p < L', Decides N h e (fun z => A z p = true))
    (hB : ∀ p < L', Decides N h e (fun z => B z p = true)) {i : ℕ} (hi : i < L') :
    Decides N (h + 5) (e + 2 * c + 8) (fun z => carry (A z) (B z) i = true) := by
  have hN1 : 1 ≤ N := by omega
  have hq : ∀ p ∈ range i, Decides N (h + 2) (e + c + 3)
      (fun z => ∀ q ∈ Ioo p i, A z q = true ∨ B z q = true) := by
    intro p hp
    have hi' : i < L' := hi
    have := decides_all hN (c := c) (Ioo p i) (by rw [Nat.card_Ioo]; omega)
      (P := fun q z => A z q = true ∨ B z q = true) fun q hq => by
        have hq' : q < L' := by simp at hq; omega
        exact (hA q hq').or hN (hB q hq')
    exact this.mono hN1 (by omega) (by omega)
  have hpq : ∀ p ∈ range i, Decides N (h + 4) (e + c + 7)
      (fun z => A z p = true ∧ B z p = true ∧ ∀ q ∈ Ioo p i, A z q = true ∨ B z q = true) := by
    intro p hp
    have hp' : p < L' := by simp at hp; omega
    have d1 := ((hB p hp').mono hN1 (by omega : h ≤ h + 2) (by omega : e ≤ e + c + 3)).and hN
      (hq p hp)
    exact ((hA p hp').mono hN1 (by omega : h ≤ h + 3) (by omega : e ≤ e + c + 5)).and hN d1
  have := decides_any hN (c := c) (range i) (by rw [card_range]; omega) hpq
  refine (this.mono hN1 (by omega) (by omega)).congr fun z => by simp [carry]

theorem decides_addBits (hN : 2 ≤ N) {h e c L' : ℕ} (hL' : L' ≤ N ^ c)
    {A B : (ι → Bool) → ℕ → Bool}
    (hA : ∀ p < L', Decides N h e (fun z => A z p = true))
    (hB : ∀ p < L', Decides N h e (fun z => B z p = true)) :
    ∀ i < L', Decides N (h + 8) (e + 2 * c + 17) (fun z => addBits (A z) (B z) i = true) := by
  intro i hi
  have hN1 : 1 ≤ N := by omega
  have hc := decides_carry hN hL' hA hB hi
  let Q : Fin 3 → (ι → Bool) → Bool :=
    ![fun z => A z i, fun z => B z i, fun z => carry (A z) (B z) i]
  have hQ : ∀ j, Decides N (h + 5) (e + 2 * c + 8) (fun z => Q j z = true) := by
    intro j
    fin_cases j
    · exact (hA i hi).mono hN1 (by omega) (by omega)
    · exact (hB i hi).mono hN1 (by omega) (by omega)
    · exact hc
  have := decides_comb hN (n := 3) (by simp) (fun v => xor (xor (v 0) (v 1)) (v 2)) hQ
  exact (this.mono hN1 (by omega) (by omega)).congr fun z => by simp [Q, addBits]

theorem decides_sumBits (hN : 2 ≤ N) {h e c L' : ℕ} (hh : 1 ≤ h) (he : 1 ≤ e) (hL' : L' ≤ N ^ c)
    {τ : Type} (X : τ → (ι → Bool) → ℕ → Bool) (l : List τ)
    (hX : ∀ t ∈ l, ∀ p < L', Decides N h e (fun z => X t z p = true)) :
    ∀ i < L', Decides N (h + 8 * l.length) (e + (2 * c + 17) * l.length)
      (fun z => sumBits (l.map fun t => X t z) i = true) := by
  have hN1 : 1 ≤ N := by omega
  induction l with
  | nil =>
    intro i _
    exact ((decides_false hN1).mono hN1 (by simpa using hh) (by simpa using he)).congr
      fun z => by simp [sumBits]
  | cons t l ih =>
    intro i hi
    have ih' := ih (fun t' ht' => hX t' (List.mem_cons_of_mem _ ht'))
    have hXt : ∀ p < L', Decides N (h + 8 * l.length) (e + (2 * c + 17) * l.length)
        (fun z => X t z p = true) :=
      fun p hp => (hX t List.mem_cons_self p hp).mono hN1 (by omega) (by omega)
    have := decides_addBits hN hL' hXt ih' i hi
    simp only [List.map_cons, sumBits, List.length_cons]
    exact this.mono hN1 (by omega) (le_of_eq (by ring))

/-- Equality of the first `L'` digits of two numbers. -/
theorem decides_bitsEq (hN : 2 ≤ N) {h e c L' : ℕ} (hL' : L' ≤ N ^ c)
    {S U : (ι → Bool) → ℕ → Bool}
    (hS : ∀ p < L', Decides N h e (fun z => S z p = true))
    (hU : ∀ p < L', Decides N h e (fun z => U z p = true)) :
    Decides N (h + 4) (e + c + 8) (fun z => ∀ i ∈ range L', S z i = U z i) := by
  have hi : ∀ i ∈ range L', Decides N (h + 3) (e + 7) (fun z => S z i = U z i) := by
    intro i hi'
    have hi2 : i < L' := by simpa using hi'
    have := decides_comb hN (n := 2) (by simp) (fun v => v 0 == v 1)
      (Q := ![fun z => S z i, fun z => U z i])
      (by intro j; fin_cases j; exacts [hS i hi2, hU i hi2])
    exact this.congr fun z => by simp
  have := decides_all hN _ (by simpa using hL') hi
  exact this.mono (by omega) (by omega) (by omega)

end FiniteMath.Verification.CubeSectionThresholds.Thr
