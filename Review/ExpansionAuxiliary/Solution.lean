module

public import Review.ExpansionEnergy.Solution
public import Review.ExpansionUpper.Solution
public import Review.ExpansionVolume.Solution
public import Review.ExpansionComparison.Solution
public import Review.ExpansionEncoding.Solution
public import Review.ExpansionTriangular.Solution

@[expose] public section

/-!
# Representing a modular normal with few free coordinates

The tests use independent lower triangular digits. Their distribution is
fixed before the matrix or a normal is chosen. The free positions are
chosen from the normal, before sampling these digits.
-/

namespace FiniteMath.Review.ExpansionIndex.Auxiliary

open scoped Pointwise Real
open Finset Matrix
noncomputable section

private theorem compare
    {q Q : ℕ} [NeZero q] [NeZero Q] (hQ : Q = q / Nat.gcd 2 q)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → κ → ℤ) (v : ι → ℤ) (k : ℕ) (hk : 96 ≤ k)
    (hprim : ∃ c : ι → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1)
    (hann : ∀ j, (q : ℤ) ∣ ∑ i, v i * A i j)
    (hsparse : ∀ d : ℕ, d ∣ q → 2 < d → ∀ w : ι → ℤ,
      (∃ c : ι → ℤ, (d : ℤ) ∣ (∑ i, w i * c i) - 1) →
      (∀ j, (d : ℤ) ∣ ∑ i, w i * A i j) →
      ⌈2 * π ^ 2 * ((k : ℝ) ^ 2 * 16)⌉₊ < (univ.filter fun i => ¬ (d : ℤ) ∣ w i).card)
    (r p m : ℝ) (hr : 0 ≤ r) (hp : 1 / 4 ≤ p) (hm : 1 / 4 ≤ m) (hsum : r + p + m = 1)
    (L c : ℝ) (hc : 0 ≤ c) (hcsmall : c ≤ 1 / 4)
    (hclog : c * ((k : ℝ) ^ 2 * 16) ≤ Real.log 2)
    (hlower : (∑ h : ZMod Q,
      Real.exp (-c * (∑ i, ‖ZMod.toAddCircle (h * (v i : ZMod Q))‖ ^ 2))) / (2 * (Q : ℝ)) ≤ L) :
    let P := ∑ w : ι → Fin 3,
      if (q : ℤ) ∣ ∑ i, v i * ![(0 : ℤ), 1, -1] (w i)
      then ∏ i, ![r, p, m] (w i) else 0
    16 / (q : ℝ) < P → 4 * P ≤ L := by
  intro P hP
  let s (h : ZMod Q) := ∑ i, ‖ZMod.toAddCircle (h * (v i : ZMod Q))‖ ^ 2
  let H := univ.filter fun h => s h ≤ 16
  have hH (h : ZMod Q) : h ∈ H ↔ s h ≤ 16 := by simp [H]
  have hball (h : ZMod Q) (hh : h ∈ H) := (hH h).mp hh
  have hdiv : Q ∣ q := by rw [hQ]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right 2 q)
  obtain ⟨hz,hneg⟩ := Energy.energy_ball_zero_mem_neg_eq v H 16 (by norm_num) hH
  have hsmall := Energy.card_subgroup_le_two_of_sparse_exclusion A v q hdiv hprim hann
    H 16 k hball hsparse
  have hvol (hcard : 2 < H.card) :=
    Volume.card_sumset_of_no_large_subgroup H k hz hneg hcard hsmall
  exact Comparison.fourier_comparison hQ s (fun h => sum_nonneg fun _ _ => sq_nonneg _)
    H hH k hk (Energy.energy_le_on_sumset v H 16 hball k) hvol P L c hc hcsmall hclog hP
    (Upper.ternary_upper_envelope hQ v r p m hr hp hm hsum) hlower



variable {m : ℕ}

/-- The probability of an actual column passing the modular test. -/
def atom (r p b : ℝ) (q : ℕ) (v : Fin m → ℤ) : ℝ :=
  ∑ w : Fin m → Fin 3,
    if (q : ℤ) ∣ ∑ i, v i * ![(0 : ℤ), 1, -1] (w i)
    then ∏ i, ![r, p, b] (w i) else 0

/-- The law on the independently sampled strict prefixes. -/
def auxWeight (β : ℝ) (a : (i : Fin m) → Fin i.val → Fin 3) : ℝ :=
  ∏ i, ∏ j, ![1 - β / 2, β / 4, β / 4] (a i j)

/-- Zero outside the strict lower triangle. -/
def digits (a : (i : Fin m) → Fin i.val → Fin 3) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => if h : j < i then ![(0 : ℤ),1,-1] (a i ⟨j.val,h⟩) else 0

/-- The modular triangular equations, with no restriction at a free coordinate. -/
def fits (q : ℕ) (v : Fin m → ℤ) (F : Finset (Fin m))
    (a : (i : Fin m) → Fin i.val → Fin 3) : Prop :=
  ∀ i, i ∉ F → (v i : ZMod q) = ∑ j ∈ Iio i, (digits a i j : ZMod q) * (v j : ZMod q)

private def extend (v : Fin m → ℤ) (i : ℕ) : ℤ := if hi : i < m then v ⟨i,hi⟩ else 0

private lemma extend_at (v : Fin m → ℤ) (i : Fin m) : extend v i.val = v i := by
  simp [extend]

private lemma digit_value (j : Fin 3) : ![(0 : ℤ), 1, -1] j = Encoding.letter j := by
  fin_cases j <;> rfl

private lemma digit_weight (β : ℝ) (j : Fin 3) :
    ![1 - β / 2, β / 4, β / 4] j = Encoding.weight β j := by
  fin_cases j <;> rfl

private lemma auxWeight_eq (β : ℝ) (a : (i : Fin m) → Fin i.val → Fin 3) :
    auxWeight β a = ∏ i, Encoding.wordWeight β (a i) := by
  simp only [auxWeight, digit_weight, Encoding.wordWeight]

theorem digits_bound (a : (i : Fin m) → Fin i.val → Fin 3) (i j : Fin m) :
    |digits a i j| ≤ 1 := by
  simp only [digits, Matrix.of_apply]
  split
  · rw [digit_value]
    unfold Encoding.letter
    split_ifs <;> decide
  · norm_num

theorem aux_law {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) (m : ℕ) :
    (∀ a : (i : Fin m) → Fin i.val → Fin 3, 0 ≤ auxWeight β a) ∧
    ∑ a : (i : Fin m) → Fin i.val → Fin 3, auxWeight β a = 1 := by
  simpa only [auxWeight_eq] using Encoding.triangular_law hβ hβ' m

private lemma fits_iff (v : Fin m → ℤ) (q : ℕ) (F : Finset (Fin m))
    (a : (i : Fin m) → Fin i.val → Fin 3) :
    fits q v F a ↔ ∀ i, i ∉ F →
      Encoding.wordValue (q := q) (fun j => extend v j) (a i) = (extend v i.val : ZMod q) := by
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [← Triangular.sum_earlier i, extend_at]
  symm
  rw [eq_comm]
  simp only [Encoding.wordValue, Triangular.earlier, digits, Matrix.of_apply]
  have h (j : Fin i.val) : (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin m) < i := j.isLt
  have ex (j : Fin i.val) : extend v j.val = v ⟨j.val, lt_trans j.isLt i.isLt⟩ :=
    dite_eq_left (lt_trans j.isLt i.isLt)
  simp only [h, digit_value, ex, dite_true]

/-- From a genuine primitive residue annihilator to a larger ternary atom,
without any comparison or frequency-envelope hypothesis. -/
private theorem amplify {q : ℕ} [NeZero q] {κ : Type*}
    (A : Fin m → κ → ℤ) (v : Fin m → ℤ)
    (hprim : ∃ c : Fin m → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1)
    (hann : ∀ j, (q : ℤ) ∣ ∑ i, v i * A i j)
    (hsparse : ∀ d : ℕ, d ∣ q → 2 < d → ∀ w : Fin m → ℤ,
      (∃ c : Fin m → ℤ, (d : ℤ) ∣ (∑ i, w i * c i) - 1) →
      (∀ j, (d : ℤ) ∣ ∑ i, w i * A i j) →
      ⌈2 * π ^ 2 * ((96 : ℝ) ^ 2 * 16)⌉₊ < (univ.filter fun i => ¬ (d : ℤ) ∣ w i).card)
    {r p b β : ℝ} (hr : 0 ≤ r) (hp : 1 / 4 ≤ p) (hb : 1 / 4 ≤ b)
    (hsum : r + p + b = 1) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 2)
    (hcsmall : 2 * β * π^2 ≤ 1 / 4)
    (hclog : 2 * β * π^2 * ((96 : ℝ) ^ 2 * 16) ≤ Real.log 2)
    (hP : 16 / (q : ℝ) < atom r p b q v) :
    4 * atom r p b q v ≤ Encoding.mass β (q := q) (fun j => extend v j) m 0 := by
  let Q := q / Nat.gcd 2 q
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hfact : q = Nat.gcd 2 q * Q :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right 2 q)).symm
  have : NeZero Q := ⟨fun h => by rw [h, mul_zero] at hfact; omega⟩
  have hd : q ∣ 2 * Q := by
    conv => lhs; rw [hfact]
    exact mul_dvd_mul_right (Nat.gcd_dvd_left 2 q) Q
  have he := Encoding.lower_envelope hβ hβ' (extend v) m hd
  simp only [extend_at] at he
  refine compare (q := q) (Q := Q) rfl A v 96 le_rfl hprim hann ?_ r p b hr hp hb hsum
    _ (2 * β * π^2) (by positivity) hcsmall ?_ he hP
  · simpa using hsparse
  · simpa using hclog

open Classical in
/-- A concrete comparison with the weighted hit event. No choice of
the free positions can depend on the auxiliary sample. -/
theorem choose_positions {q : ℕ} [NeZero q] {κ : Type*}
    (A : Fin m → κ → ℤ) (v : Fin m → ℤ)
    (hprim : ∃ c : Fin m → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1)
    (hann : ∀ j, (q : ℤ) ∣ ∑ i, v i * A i j)
    (hsparse : ∀ d : ℕ, d ∣ q → 2 < d → ∀ w : Fin m → ℤ,
      (∃ c : Fin m → ℤ, (d : ℤ) ∣ (∑ i, w i * c i) - 1) →
      (∀ j, (d : ℤ) ∣ ∑ i, w i * A i j) →
      ⌈2 * π ^ 2 * ((96 : ℝ) ^ 2 * 16)⌉₊ < (univ.filter fun i => ¬ (d : ℤ) ∣ w i).card)
    {r p b β c : ℝ} (hr : 0 ≤ r) (hp : 1 / 4 ≤ p) (hb : 1 / 4 ≤ b)
    (hsum : r + p + b = 1) (hβ : 0 < β) (hβ' : β ≤ 1 / 2)
    (hcsmall : 2 * β * π^2 ≤ 1 / 4)
    (hclog : 2 * β * π^2 * ((96 : ℝ) ^ 2 * 16) ≤ Real.log 2)
    (hP : 16 / (q : ℝ) < atom r p b q v)
    (hbase : Real.exp (-(c * m)) ≤ atom r p b q v) :
    ∃ F : Finset (Fin m), (F.card : ℝ) * (-Real.log (1 - β / 4)) ≤ c * m ∧
      (2 * atom r p b q v) ^ (m - F.card) ≤
        ∑ a : (i : Fin m) → Fin i.val → Fin 3, if fits q v F a then auxWeight β a else 0 := by
  have hcomp := amplify A v hprim hann hsparse hr hp hb hsum hβ.le hβ' hcsmall hclog hP
  let u : ℕ → ZMod q := fun j => extend v j
  let F := Encoding.cuts β u m
  have hb1 : β ≤ 1 := by linarith
  have hpos : 0 ≤ atom r p b q v := (Real.exp_pos _).le.trans hbase
  refine ⟨F, Encoding.free_count hβ.le hb1 u m ?_, ?_⟩
  · exact le_trans (by linarith only [hpos, hbase]) hcomp
  · refine (Encoding.simultaneous_hit hβ hb1 hpos u m hcomp).trans_eq ?_
    unfold Encoding.hit
    apply sum_congr rfl
    intro a _
    simp only [fits_iff, auxWeight_eq, F, u]

/-- Fourier comparison stated only in terms of two explicit product laws,
with the same modulus on both sides. -/
theorem larger_auxiliary_atom {q : ℕ} [NeZero q] {κ : Type*}
    (A : Fin m → κ → ℤ) (v : Fin m → ℤ)
    (hprim : ∃ c : Fin m → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1)
    (hann : ∀ j, (q : ℤ) ∣ ∑ i, v i * A i j)
    (hsparse : ∀ d : ℕ, d ∣ q → 2 < d → ∀ w : Fin m → ℤ,
      (∃ c : Fin m → ℤ, (d : ℤ) ∣ (∑ i, w i * c i) - 1) →
      (∀ j, (d : ℤ) ∣ ∑ i, w i * A i j) →
      ⌈2 * π ^ 2 * ((96 : ℝ) ^ 2 * 16)⌉₊ < (univ.filter fun i => ¬ (d : ℤ) ∣ w i).card)
    {r p b β : ℝ} (hr : 0 ≤ r) (hp : 1 / 4 ≤ p) (hb : 1 / 4 ≤ b)
    (hsum : r + p + b = 1) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 2)
    (hcsmall : 2 * β * π^2 ≤ 1 / 4)
    (hclog : 2 * β * π^2 * ((96 : ℝ) ^ 2 * 16) ≤ Real.log 2)
    (hP : 16 / (q : ℝ) < atom r p b q v) :
    4 * atom r p b q v ≤ atom (1-β/2) (β/4) (β/4) q v := by
  refine (amplify A v hprim hann hsparse hr hp hb hsum hβ hβ' hcsmall hclog hP).trans_eq ?_
  unfold Encoding.mass atom
  refine sum_congr rfl fun a _ => ?_
  have h : Encoding.wordValue (q := q) (fun j => extend v j) a =
      ((∑ i, v i * ![(0 : ℤ), 1, -1] (a i) : ℤ) : ZMod q) := by
    simp only [Encoding.wordValue, digit_value, extend_at, Int.cast_sum, Int.cast_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [h, ZMod.intCast_zmod_eq_zero_iff_dvd, Encoding.wordWeight, digit_weight]

end

#print axioms digits_bound
#print axioms aux_law
#print axioms choose_positions
#print axioms larger_auxiliary_atom

end FiniteMath.Review.ExpansionIndex.Auxiliary
