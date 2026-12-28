module

public import Review.Tikhomirov.Rogozin.Sperner
public import Review.Tikhomirov.Rogozin.CentralBinomial

@[expose] public section

/-!
# Product weights on 0/1 vectors with some fair coordinates

`pmass μ v = ∏ i, μ i (v i)` is the weight of the outcome `v` when the
coordinates are independent and coordinate `i` has weight `μ i`. If the
coordinates in a set `A` are fair (`μ i b = 1/2`) and `|a i| ≥ r > 0` on `A`,
then the sum `bsum a` lies in a given interval `[x, x + r)` with probability at
most `choose #A (#A / 2) / 2 ^ #A` (`pmass_Ico_le`): condition on the
coordinates outside `A` and count with `card_le_choose_of_agree_off`. Covering
`[λ - t, λ + t]` by `⌊2t/r⌋ + 1` such intervals gives `pmass_abs_le`.
-/

namespace Tikhomirov.Rogozin

open Finset

variable {ι : Type*} [Fintype ι]

/-- Weight of the outcome `v` under independent coordinates with weights `μ i`. -/
def pmass (μ : ι → Bool → ℝ) (v : ι → Bool) : ℝ := ∏ i, μ i (v i)

theorem pmass_nonneg {μ : ι → Bool → ℝ} (hμ0 : ∀ i b, 0 ≤ μ i b) (v : ι → Bool) :
    0 ≤ pmass μ v :=
  Finset.prod_nonneg fun i _ => hμ0 i (v i)

/-- The weights `pmass μ` have total mass one when every `μ i` does. -/
theorem sum_pmass [DecidableEq ι] {μ : ι → Bool → ℝ}
    (hμ1 : ∀ i, μ i true + μ i false = 1) : ∑ v, pmass μ v = 1 := by
  have h := Fintype.prod_sum (κ := fun _ : ι => Bool) μ
  unfold pmass
  rw [← h]
  exact Finset.prod_eq_one fun i _ => by rw [Fintype.sum_bool]; exact hμ1 i

/-- `choose k (k / 2) / 2 ^ k`, the largest point probability of a sum of `k`
fair 0/1 variables. -/
noncomputable def halfChoose (k : ℕ) : ℝ := (k.choose (k / 2) : ℝ) / 2 ^ k

theorem halfChoose_nonneg (k : ℕ) : 0 ≤ halfChoose k := by
  unfold halfChoose
  positivity

/-- `(choose k (k / 2) / 2 ^ k)² ≤ 1 / (k + 1)`. -/
theorem halfChoose_sq_le (k : ℕ) : halfChoose k ^ 2 ≤ 1 / ((k : ℝ) + 1) := by
  have h := choose_half_sq_mul_le k
  have h' : ((k.choose (k / 2) : ℕ) : ℝ) ^ 2 * ((k : ℝ) + 1) ≤ (2 ^ k) ^ 2 := by
    have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [← h4]
    exact_mod_cast h
  unfold halfChoose
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- `choose k (k / 2) / 2 ^ k ≤ (1 / s + s / (k + 1)) / 2` for every `s > 0`
(the arithmetic–geometric mean inequality applied to `halfChoose_sq_le`). -/
theorem halfChoose_le (k : ℕ) {s : ℝ} (hs : 0 < s) :
    halfChoose k ≤ (1 / s + s * (1 / ((k : ℝ) + 1))) / 2 := by
  have h2 := halfChoose_sq_le k
  have h3 : 2 * halfChoose k * s ≤ 1 + s * s * (1 / ((k : ℝ) + 1)) := by
    nlinarith [sq_nonneg (1 - s * halfChoose k),
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hs.le hs.le)]
  have h4 : (1 / s + s * (1 / ((k : ℝ) + 1))) * s = 1 + s * s * (1 / ((k : ℝ) + 1)) := by
    rw [add_mul, one_div, inv_mul_cancel₀ hs.ne']
    ring
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have h5 : halfChoose k * 2 * s ≤ (1 / s + s * (1 / ((k : ℝ) + 1))) * s := by
    rw [h4]
    linarith
  exact le_of_mul_le_mul_right h5 hs

/-- **Fair coordinates, one short interval.** Independent coordinates with
weights `μ i`; those in `A` are fair and have `|a i| ≥ r > 0`. Then
`P(x ≤ ∑ a_i b_i < x + r) ≤ choose #A (#A / 2) / 2 ^ #A`. -/
theorem pmass_Ico_le [DecidableEq ι] {μ : ι → Bool → ℝ} (hμ0 : ∀ i b, 0 ≤ μ i b)
    (hμ1 : ∀ i, μ i true + μ i false = 1) {a : ι → ℝ} {r : ℝ} (A : Finset ι)
    (hA : ∀ i ∈ A, ∀ b, μ i b = 1 / 2) (ha : ∀ i ∈ A, r ≤ |a i|) (x : ℝ) :
    ∑ v, pmass μ v * (if x ≤ bsum a v ∧ bsum a v < x + r then 1 else 0)
      ≤ halfChoose #A := by
  -- the part of an outcome outside `A`
  let off : (ι → Bool) → (ι → Bool) := fun v i => if i ∈ A then false else v i
  -- the law of that part
  let H : ι → Bool → ℝ := fun i b => if i ∈ A then (if b then 0 else 1) else μ i b
  have hH0 : ∀ i b, 0 ≤ H i b := by
    intro i b
    show 0 ≤ (if i ∈ A then (if b then (0 : ℝ) else 1) else μ i b)
    split_ifs
    · exact le_refl _
    · exact zero_le_one
    · exact hμ0 i b
  have hH1 : ∀ i, H i true + H i false = 1 := by
    intro i
    show (if i ∈ A then (if true then (0 : ℝ) else 1) else μ i true)
      + (if i ∈ A then (if false then (0 : ℝ) else 1) else μ i false) = 1
    by_cases hi : i ∈ A
    · rw [ite_eq_left hi, ite_eq_left hi]
      simp
    · rw [ite_eq_right hi, ite_eq_right hi]
      exact hμ1 i
  have hfib : ∀ u : ι → Bool,
      ∑ v ∈ univ.filter (fun v => off v = u),
        pmass μ v * (if x ≤ bsum a v ∧ bsum a v < x + r then 1 else 0)
      ≤ halfChoose #A * pmass H u := by
    intro u
    have hw : ∀ v ∈ univ.filter (fun v => off v = u),
        pmass μ v = (1 / 2) ^ #A * pmass H u := by
      intro v hv
      have hvu : off v = u := (Finset.mem_filter.mp hv).2
      have hpt : ∀ i, μ i (v i) = (if i ∈ A then (1 / 2 : ℝ) else 1) * H i (u i) := by
        intro i
        have hui : u i = if i ∈ A then false else v i := by rw [← hvu]
        show μ i (v i) = (if i ∈ A then (1 / 2 : ℝ) else 1)
          * (if i ∈ A then (if u i then (0 : ℝ) else 1) else μ i (u i))
        by_cases hi : i ∈ A
        · rw [ite_eq_left hi] at hui
          rw [ite_eq_left hi, ite_eq_left hi, hui, hA i hi (v i)]
          simp
        · rw [ite_eq_right hi] at hui
          rw [ite_eq_right hi, ite_eq_right hi, hui, one_mul]
      unfold pmass
      rw [Finset.prod_congr rfl (fun i _ => hpt i), Finset.prod_mul_distrib,
        Fintype.prod_ite_mem, Finset.prod_const]
    have hrew : ∑ v ∈ univ.filter (fun v => off v = u),
          pmass μ v * (if x ≤ bsum a v ∧ bsum a v < x + r then 1 else 0)
        = ∑ v ∈ univ.filter (fun v => off v = u),
          ((1 / 2) ^ #A * pmass H u) * (if x ≤ bsum a v ∧ bsum a v < x + r then 1 else 0) :=
      Finset.sum_congr rfl fun v hv => by rw [hw v hv]
    have hcard : #((univ.filter (fun v => off v = u)).filter
        (fun v => x ≤ bsum a v ∧ bsum a v < x + r)) ≤ (#A).choose (#A / 2) := by
      apply card_le_choose_of_agree_off A ha x
      · intro v hv v' hv' i hi
        have h1 : off v = u := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        have h2 : off v' = u := (Finset.mem_filter.mp (Finset.mem_filter.mp hv').1).2
        have h3 : off v i = off v' i := congrFun (h1.trans h2.symm) i
        have h4 : (if i ∈ A then false else v i) = (if i ∈ A then false else v' i) := h3
        rwa [ite_eq_right hi, ite_eq_right hi] at h4
      · intro v hv
        exact (Finset.mem_filter.mp hv).2
    have hc : ((#((univ.filter (fun v => off v = u)).filter
        (fun v => x ≤ bsum a v ∧ bsum a v < x + r)) : ℕ) : ℝ)
        ≤ ((#A).choose (#A / 2) : ℝ) := by exact_mod_cast hcard
    have hP := pmass_nonneg hH0 u
    have h2 : (0 : ℝ) < 2 ^ #A := by positivity
    rw [hrew, ← Finset.mul_sum, Finset.sum_boole]
    unfold halfChoose
    calc (1 / 2 : ℝ) ^ #A * pmass H u * ((#((univ.filter (fun v => off v = u)).filter
            (fun v => x ≤ bsum a v ∧ bsum a v < x + r)) : ℕ) : ℝ)
        = ((#((univ.filter (fun v => off v = u)).filter
            (fun v => x ≤ bsum a v ∧ bsum a v < x + r)) : ℕ) : ℝ) / 2 ^ #A * pmass H u := by
          rw [one_div, inv_pow]
          ring
      _ ≤ ((#A).choose (#A / 2) : ℝ) / 2 ^ #A * pmass H u :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc h2.le) hP
  calc ∑ v, pmass μ v * (if x ≤ bsum a v ∧ bsum a v < x + r then 1 else 0)
      = ∑ u, ∑ v ∈ univ.filter (fun v => off v = u),
          pmass μ v * (if x ≤ bsum a v ∧ bsum a v < x + r then 1 else 0) :=
        (Finset.sum_fiberwise univ off _).symm
    _ ≤ ∑ u, halfChoose #A * pmass H u := Finset.sum_le_sum fun u _ => hfib u
    _ = halfChoose #A := by rw [← Finset.mul_sum, sum_pmass hH1, mul_one]

/-- **Fair coordinates, a ball.** Under the hypotheses of `pmass_Ico_le` and
`r > 0`, `P(|∑ a_i b_i - λ| ≤ t) ≤ (⌊2t/r⌋ + 1) · choose #A (#A / 2) / 2 ^ #A`. -/
theorem pmass_abs_le [DecidableEq ι] {μ : ι → Bool → ℝ} (hμ0 : ∀ i b, 0 ≤ μ i b)
    (hμ1 : ∀ i, μ i true + μ i false = 1) {a : ι → ℝ} {r : ℝ} (A : Finset ι)
    (hA : ∀ i ∈ A, ∀ b, μ i b = 1 / 2) (ha : ∀ i ∈ A, r ≤ |a i|) (hr : 0 < r)
    (t lam : ℝ) :
    ∑ v, pmass μ v * (if |bsum a v - lam| ≤ t then 1 else 0)
      ≤ ((⌊2 * t / r⌋₊ + 1 : ℕ) : ℝ) * halfChoose #A := by
  have hpt : ∀ s : ℝ, (if |s - lam| ≤ t then (1 : ℝ) else 0)
      ≤ ∑ j ∈ range (⌊2 * t / r⌋₊ + 1),
        (if lam - t + j * r ≤ s ∧ s < lam - t + j * r + r then (1 : ℝ) else 0) := by
    intro s
    have hnn : ∀ j ∈ range (⌊2 * t / r⌋₊ + 1), (0 : ℝ)
        ≤ (if lam - t + j * r ≤ s ∧ s < lam - t + j * r + r then (1 : ℝ) else 0) := by
      intro j _
      split_ifs
      · exact zero_le_one
      · exact le_refl _
    by_cases hs : |s - lam| ≤ t
    · rw [ite_eq_left hs]
      obtain ⟨h1, h2⟩ := abs_le.mp hs
      have hy0 : 0 ≤ (s - (lam - t)) / r := div_nonneg (by linarith) hr.le
      have hyle : (s - (lam - t)) / r ≤ 2 * t / r :=
        div_le_div_of_nonneg_right (by linarith) hr.le
      have hjN : ⌊(s - (lam - t)) / r⌋₊ ∈ range (⌊2 * t / r⌋₊ + 1) := by
        rw [Finset.mem_range]
        have := Nat.floor_le_floor hyle
        omega
      have hlo : ((⌊(s - (lam - t)) / r⌋₊ : ℕ) : ℝ) ≤ (s - (lam - t)) / r := Nat.floor_le hy0
      have hhi : (s - (lam - t)) / r < ((⌊(s - (lam - t)) / r⌋₊ : ℕ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hlo' : ((⌊(s - (lam - t)) / r⌋₊ : ℕ) : ℝ) * r ≤ s - (lam - t) :=
        (le_div_iff₀ hr).mp hlo
      have hhi' : s - (lam - t) < (((⌊(s - (lam - t)) / r⌋₊ : ℕ) : ℝ) + 1) * r :=
        (div_lt_iff₀ hr).mp hhi
      have hmem : lam - t + ((⌊(s - (lam - t)) / r⌋₊ : ℕ) : ℝ) * r ≤ s
          ∧ s < lam - t + ((⌊(s - (lam - t)) / r⌋₊ : ℕ) : ℝ) * r + r := by
        constructor <;> linarith
      calc (1 : ℝ) = (if lam - t + ((⌊(s - (lam - t)) / r⌋₊ : ℕ) : ℝ) * r ≤ s
              ∧ s < lam - t + ((⌊(s - (lam - t)) / r⌋₊ : ℕ) : ℝ) * r + r
              then (1 : ℝ) else 0) := (ite_eq_left hmem).symm
        _ ≤ _ := Finset.single_le_sum
            (f := fun j : ℕ =>
              (if lam - t + j * r ≤ s ∧ s < lam - t + j * r + r then (1 : ℝ) else 0))
            hnn hjN
    · rw [ite_eq_right hs]
      exact Finset.sum_nonneg hnn
  calc ∑ v, pmass μ v * (if |bsum a v - lam| ≤ t then 1 else 0)
      ≤ ∑ v, pmass μ v * ∑ j ∈ range (⌊2 * t / r⌋₊ + 1),
          (if lam - t + j * r ≤ bsum a v ∧ bsum a v < lam - t + j * r + r
            then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (hpt (bsum a v)) (pmass_nonneg hμ0 v)
    _ = ∑ v, ∑ j ∈ range (⌊2 * t / r⌋₊ + 1), pmass μ v *
          (if lam - t + j * r ≤ bsum a v ∧ bsum a v < lam - t + j * r + r
            then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
    _ = ∑ j ∈ range (⌊2 * t / r⌋₊ + 1), ∑ v, pmass μ v *
          (if lam - t + j * r ≤ bsum a v ∧ bsum a v < lam - t + j * r + r
            then (1 : ℝ) else 0) := Finset.sum_comm
    _ ≤ ∑ _j ∈ range (⌊2 * t / r⌋₊ + 1), halfChoose #A :=
        Finset.sum_le_sum fun j _ => pmass_Ico_le hμ0 hμ1 A hA ha _
    _ = ((⌊2 * t / r⌋₊ + 1 : ℕ) : ℝ) * halfChoose #A := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Tikhomirov.Rogozin
