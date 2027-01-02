module

public import Review.ExpansionSecondProof.LowRank
public import Review.ExpansionSteps.Solution
public import Review.ExpansionProof.QuotientClearing

@[expose] public section

/-! # Squares of rank n − 1 without short relations -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function Matrix Filter Topology
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight exchange)

variable {m n : ℕ}

/-- The point probabilities of the scalar product with z. -/
def pt (ρ δ : ℝ) (z : Fin m → ℤ) (t : ℤ) : ℝ :=
  mass (weight fun _ : Fin m => entry3 ρ δ) (fun y => dot3 z y = t)

/-- A long relation with a point probability above q. -/
def Heavy (ρ δ : ℝ) (s : ℕ) (q : ℝ) (M : Fin n → Fin m → Fin 3) : Prop :=
  ∃ z : Fin m → ℤ, Rel M z ∧ s < sz z ∧ ∃ t, q < pt ρ δ z t

theorem linear_cast (z : Fin m → ℤ) (y : Fin m → Fin 3) :
    FiniteMath.Verification.ExpansionSteps.linear (fun i => (z i : ℝ)) y = (dot3 z y : ℝ) := by
  unfold FiniteMath.Verification.ExpansionSteps.linear dot3
  push_cast
  refine sum_congr rfl fun i _ => ?_
  congr 1
  generalize y i = a
  fin_cases a <;> simp [FiniteMath.Verification.ExpansionSteps.value, letter3]

theorem atom_cast (ρ δ : ℝ) (z : Fin m → ℤ) (t : ℤ) :
    FiniteMath.Verification.ExpansionSteps.atom ρ δ (fun i => (z i : ℝ)) t = pt ρ δ z t := by
  unfold FiniteMath.Verification.ExpansionSteps.atom pt mass
  refine sum_congr rfl fun y _ => ?_
  have h : FiniteMath.Verification.ExpansionSteps.linear (fun i => (z i : ℝ)) y = (t : ℝ) ↔
      dot3 z y = t := by rw [linear_cast]; exact Int.cast_inj
  by_cases hy : dot3 z y = t
  · exact (ite_eq_left (h.mpr hy)).trans (Eq.symm (ite_eq_left hy))
  · exact (ite_eq_right fun h' => hy (h.mp h')).trans (Eq.symm (ite_eq_right hy))

theorem support_cast (z : Fin m → ℤ) :
    FiniteMath.Verification.ExpansionSteps.support (fun i => (z i : ℝ)) = sz z := by
  unfold FiniteMath.Verification.ExpansionSteps.support sz
  congr 1
  ext i
  rw [mem_filter, mem_filter]
  simp

/-- Display (10.1) for integral relations. -/
theorem heavy_window (T ζ : ℝ) (hζ : 0 < ζ) (hζ' : ζ < 1) : ∃ s : ℕ, ∀ β : ℝ, 1/2 < β → β < 1 →
    ∃ w > 0, ∀ J : ℕ, ∀ᶠ t : ℕ in atTop, ∀ R N : ℕ, R ≤ t+J → t ≤ R+J → N ≤ t+J → t ≤ N+J →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w → (t:ℝ)*δ^2 ≤ T →
        mass (weight fun _ : Fin N => weight fun _ : Fin R => entry3 ρ δ)
          (Heavy ρ δ s (β^t)) ≤ ζ^t := by
  obtain ⟨s, h⟩ := FiniteMath.Verification.ExpansionSteps.long_relations T ζ hζ hζ'
  refine ⟨s, fun β hβ hβ' => ?_⟩
  obtain ⟨w, hw, h⟩ := h β hβ hβ'
  refine ⟨min w (1/2), lt_min hw (by norm_num), fun J => ?_⟩
  filter_upwards [h J] with t h R N hR hR' hN hN' ρ δ hρ hρ' hδ hT
  have hl : Law (entry3 ρ δ) := law3 hρ (by linarith [hρ'.trans (min_le_right _ _)])
    (hδ.trans (min_le_right _ _))
  refine le_trans ?_ (h R N hR hR' hN hN' ρ δ hρ (hρ'.trans (min_le_left _ _)) hT ⊥
    (by rw [finrank_bot]; exact Nat.zero_le _))
  refine (mass_mono (Law.weight fun _ => Law.weight fun _ => hl).nonneg
    (F := fun X => ∃ x : Fin R → ℝ, s < FiniteMath.Verification.ExpansionSteps.support x ∧
      (fun j => FiniteMath.Verification.ExpansionSteps.linear x (X j)) ∈ (⊥ : Submodule ℝ (Fin N → ℝ)) ∧
      ∃ z, β^t < FiniteMath.Verification.ExpansionSteps.atom ρ δ x z) fun X hX => ?_).trans_eq rfl
  obtain ⟨z, h₁, h₂, a, h₃⟩ := hX
  refine ⟨fun i => (z i : ℝ), by rw [support_cast]; exact h₂, ?_, a, by rw [atom_cast]; exact h₃⟩
  rw [Submodule.mem_bot]
  funext j
  rw [linear_cast, h₁ j]; simp

/-! ## Deleting a row -/

/-- The array without row i. -/
def dropRow (i : Fin (m+1)) (M : Fin (m+1) → Fin n → Fin 3) : Fin m → Fin n → Fin 3 :=
  fun a => M (i.succAbove a)

theorem abs_dot3_le (z : Fin m → ℤ) {h : ℤ} (hz : ∀ i, |z i| ≤ h) (y : Fin m → Fin 3) :
    |dot3 z y| ≤ m * h := by
  unfold dot3
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => h) fun i _ => ?_).trans_eq (by simp)
  rw [abs_mul]
  have : |letter3 (y i)| ≤ 1 := by generalize y i = a; fin_cases a <;> simp [letter3]
  calc _ ≤ |z i| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ ≤ h := by rw [mul_one]; exact hz i

/-- Few values force a large point probability. -/
theorem one_le_of_pt {ρ δ : ℝ} (hl : Law (entry3 ρ δ)) (z : Fin m → ℤ) {h : ℕ}
    (hz : ∀ i, |z i| ≤ (h:ℤ)) {q : ℝ} (hq : ∀ t, pt ρ δ z t ≤ q) : 1 ≤ (2*(m*h:ℝ)+1) * q := by
  have hlaw := Law.weight (ι := Fin m) fun _ => hl
  have h₁ : mass (weight fun _ : Fin m => entry3 ρ δ)
      (fun y => ∃ t ∈ Finset.Icc (-(m*h:ℤ)) (m*h), dot3 z y = t) = 1 := by
    rw [← hlaw.sum_one]
    unfold mass
    refine sum_congr rfl fun y _ => ite_eq_left ?_
    refine ⟨_, ?_, rfl⟩
    rw [mem_Icc]
    exact abs_le.mp (abs_dot3_le z hz y)
  have h₂ := mass_exists_mem_le_card hlaw.nonneg (Finset.Icc (-(m*h:ℤ)) (m*h))
    (fun t y => dot3 z y = t) (c := q) fun t _ => hq t
  rw [h₁] at h₂
  refine h₂.trans_eq ?_
  congr 1
  rw [Int.card_Icc]
  have : ((m*h:ℤ) + 1 - -(m*h:ℤ)).toNat = 2*(m*h)+1 := by
    have : (0:ℤ) ≤ m*h := by positivity
    zify; rw [Int.toNat_of_nonneg (by linarith)]; ring
  rw [this]; push_cast; ring

/-- The deleted array has large denominator. -/
def LargeRow (A : Fin m → Fin (m+1) → Fin 3) : Prop :=
  ((rowMat A).map ((↑) : ℤ → ℝ)).rank = m ∧ Real.exp (0.66 * m) ≤ denom3 (rowMat A)

theorem rel_flip_iff {M : Fin n → Fin m → Fin 3} {x : Fin n → ℤ} :
    Rel (flip3 M) x ↔ ∀ j, ∑ i, x i * letter3 (M i j) = 0 := Iff.rfl

/-- The deletion at a coefficient of largest magnitude. -/
theorem deletion {ρ δ : ℝ} (hl : Law (entry3 ρ δ)) {s : ℕ} {β : ℝ}
    (hnum : (2*(((m+1:ℕ):ℝ)*Real.exp (0.66*m))+1) * β^(m+1) < 1)
    (hβ : 0 < β) {M : Fin (m+1) → Fin (m+1) → Fin 3} (hrk : rk M = m)
    (hs : ∀ z, z ≠ 0 → Rel (flip3 M) z → s < sz z)
    (hH : ¬ Heavy ρ δ s (β^(m+1)) (flip3 M)) :
    ∃ i, LargeRow (dropRow i M) ∧ ∀ z, Rel (dropRow i M) z → Rel M z := by
  obtain ⟨x, hx, hxr⟩ := rk_lt_iff.mp (show rk (flip3 M) < m+1 by rw [rk_flip]; omega)
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => |x i|) ⟨0, mem_univ _⟩
  have hxi : x i ≠ 0 := by
    intro h0
    refine hx (funext fun k => ?_)
    have := hi k (mem_univ k)
    rw [h0, abs_zero] at this
    exact abs_nonpos_iff.mp this
  -- the relation among the rows, applied to any vector
  have hcomb (z : Fin (m+1) → ℤ) : ∑ k, x k * dot3 z (M k) = 0 := by
    unfold dot3
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    have := rel_flip_iff.mp hxr j
    calc _ = z j * ∑ k, x k * letter3 (M k j) := by
          rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [this, mul_zero]
  have hcomb' (z : Fin (m+1) → ℤ) :
      x i * dot3 z (M i) = -∑ a, x (i.succAbove a) * dot3 z (dropRow i M a) := by
    have := hcomb z
    rw [Fin.sum_univ_succAbove _ i] at this
    change x i * dot3 z (M i) + ∑ a, x (i.succAbove a) * dot3 z (dropRow i M a) = 0 at this
    linear_combination this
  have hker (z : Fin (m+1) → ℤ) (hz : Rel (dropRow i M) z) : Rel M z := by
    intro k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨a, rfl⟩
    · have := hcomb' z
      rw [sum_eq_zero fun a _ => by rw [hz a, mul_zero], neg_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hxi
    · exact hz a
  -- rank of the deleted array
  have hrank : ((rowMat (dropRow i M)).map ((↑) : ℤ → ℝ)).rank = m := by
    refine le_antisymm ((rank_le_card_height _).trans_eq (by simp)) ?_
    let P : Matrix (Fin (m+1)) (Fin m) ℝ := of fun k a =>
      if k = i then -(x (i.succAbove a) : ℝ) / x i else if k = i.succAbove a then 1 else 0
    have hP : (rowMat M).map (Int.castRingHom ℝ) = P * (rowMat (dropRow i M)).map ((↑) : ℤ → ℝ) := by
      ext k j
      rw [Matrix.mul_apply]
      rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨a, rfl⟩
      · have h₁ := rel_flip_iff.mp hxr j
        rw [Fin.sum_univ_succAbove _ k] at h₁
        have h₂ := congrArg ((↑) : ℤ → ℝ) h₁
        push_cast at h₂
        have h₃ : (x k : ℝ) ≠ 0 := by exact_mod_cast hxi
        simp only [P, of_apply, ite_true, map_apply, rowMat, dropRow, eq_intCast]
        have h₄ : ∑ a, -(x (k.succAbove a) : ℝ) / x k * (letter3 (M (k.succAbove a) j) : ℝ) =
            -(∑ a, (x (k.succAbove a) : ℝ) * (letter3 (M (k.succAbove a) j) : ℝ)) / x k := by
          rw [neg_div, sum_div, ← sum_neg_distrib]
          exact sum_congr rfl fun a _ => by ring
        rw [h₄, eq_div_iff h₃]
        linear_combination h₂
      · simp only [P, of_apply, map_apply, rowMat, dropRow, eq_intCast,
          ite_eq_right (Fin.succAbove_ne i a), Fin.succAbove_right_inj]
        simp
    calc m = rk M := hrk.symm
      _ = _ := by unfold rk; rw [hP]
      _ ≤ _ := rank_mul_le_right _ _
  refine ⟨i, ⟨hrank, ?_⟩, hker⟩
  -- the denominator
  obtain ⟨h₀, hh₀, hc₀⟩ := (full_of_rank hrank).exists_clears
  have hmem : denom3 (rowMat (dropRow i M)) ∈ {h : ℕ | 0 < h ∧ ∀ a : Fin m,
      ∃ u : Fin (m+1) → ℤ, rowMat (dropRow i M) *ᵥ u = Pi.single a (h : ℤ)} :=
    Nat.sInf_mem ⟨h₀, hh₀, hc₀⟩
  generalize denom3 (rowMat (dropRow i M)) = h at hmem ⊢
  obtain ⟨hh, hu⟩ := hmem
  choose u hu using hu
  have hval (a : Fin m) : x i * dot3 (u a) (M i) = -(x (i.succAbove a) * h) := by
    rw [hcomb']
    congr 1
    have h₁ (b : Fin m) : dot3 (u a) (dropRow i M b) = if b = a then (h:ℤ) else 0 := by
      rw [← rowMat_mulVec, hu a, Pi.single_apply]
    simp only [h₁]
    simp
  let w : Fin (m+1) → ℤ := i.insertNth (h:ℤ) fun a => -dot3 (u a) (M i)
  have hw (k) : x i * w k = h * x k := by
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨a, rfl⟩
    · simp only [w, Fin.insertNth_apply_same]; ring
    · simp only [w, Fin.insertNth_apply_succAbove]
      linear_combination -hval a
  have hh' : (h:ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  have hwrel : Rel (flip3 M) w := by
    intro j
    have h₁ : x i * dot3 w (flip3 M j) = h * dot3 x (flip3 M j) := by
      unfold dot3
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, hw]; ring
    rw [hxr j, mul_zero] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left hxi
  have hw₀ : w ≠ 0 := by
    intro h0
    have := hw i
    rw [h0, Pi.zero_apply, mul_zero] at this
    exact mul_ne_zero hh' hxi this.symm
  have hwb (k) : |w k| ≤ (h:ℤ) := by
    have h₁ : |x i| * |w k| = h * |x k| := by
      rw [← abs_mul, hw, abs_mul, Nat.abs_cast]
    have h₂ := hi k (mem_univ k)
    have h₃ : 0 < |x i| := abs_pos.mpr hxi
    refine le_of_mul_le_mul_left (a := |x i|) ?_ h₃
    rw [h₁, mul_comm |x i|]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  have hq : ∀ t, pt ρ δ w t ≤ β^(m+1) := by
    by_contra! hcon
    exact hH ⟨w, hwrel, hs w hw₀ hwrel, hcon⟩
  have h₁ := one_le_of_pt hl w hwb hq
  by_contra hlt
  rw [not_le] at hlt
  refine absurd h₁ (not_le.mpr (lt_of_le_of_lt ?_ hnum))
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : ((m+1:ℕ):ℝ) * h ≤ ((m+1:ℕ):ℝ) * Real.exp (0.66*m) :=
    mul_le_mul_of_nonneg_left hlt.le (by positivity)
  linarith

/-- The deleted row must satisfy the kept relation. -/
theorem mass_last_row {ρ δ : ℝ} (hl : Law (entry3 ρ δ)) {q : ℝ} (hq : 0 ≤ q) (i : Fin (m+1)) :
    mass (weight fun _ : Fin (m+1) => weight fun _ : Fin (m+1) => entry3 ρ δ)
      (fun M => LargeRow (dropRow i M) ∧ ∃ h : ∃ z, z ≠ 0 ∧ Rel (dropRow i M) z ∧
        ∀ t, pt ρ δ z t ≤ q, dot3 h.choose (M i) = 0) ≤
    q * prob3 m (m+1) ρ δ (fun X => ((mat3 X).map ((↑) : ℤ → ℝ)).rank = m ∧
        Real.exp (0.66 * m) ≤ denom3 (mat3 X)) := by
  have hrow := Law.weight (ι := Fin (m+1)) fun _ => hl
  have hdrop (M : Fin (m+1) → Fin (m+1) → Fin 3) (y : Fin (m+1) → Fin 3) :
      dropRow i (update M i y) = dropRow i M := by
    funext a; exact update_of_ne (Fin.succAbove_ne i a) _ _
  have h := mass_fresh (fun _ : Fin (m+1) => hrow) i (fun M => LargeRow (dropRow i M))
    (fun M y => ∃ h : ∃ z, z ≠ 0 ∧ Rel (dropRow i M) z ∧ ∀ t, pt ρ δ z t ≤ q,
      dot3 h.choose y = 0)
    (fun M y => by rw [hdrop]) (fun M y => by rw [hdrop]) (c := q) fun M _ => by
      by_cases hex : ∃ z, z ≠ 0 ∧ Rel (dropRow i M) z ∧ ∀ t, pt ρ δ z t ≤ q
      · exact (mass_mono hrow.nonneg fun y hy => hy.choose_spec).trans (hex.choose_spec.2.2 0)
      · refine le_trans (le_of_eq ?_) hq
        exact sum_eq_zero fun y _ => ite_eq_right fun hy => hex hy.choose
  refine h.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) hq)
  have h₁ := mass_drop hrow i (LargeRow (m := m))
  refine h₁.trans ?_
  rw [← mass_flip3]
  rfl

theorem num_height : ∀ᶠ m : ℕ in atTop,
    (2*(((m+1:ℕ):ℝ)*Real.exp (0.66*m))+1) * (0.51:ℝ)^(m+1) < 1 := by
  filter_upwards [eventually_poly_le 4 1 (show (0:ℝ) < 0.005 by norm_num)] with m hm
  have h₁ : (0.51:ℝ) ≤ Real.exp (-0.67) := by
    have h₂ : (0.51:ℝ) = Real.exp (-Real.log 2) * 1.02 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have h₃ : (1.02:ℝ) ≤ Real.exp 0.02 := by linarith [Real.add_one_le_exp (0.02:ℝ)]
    calc (0.51:ℝ) ≤ Real.exp (-Real.log 2) * Real.exp 0.02 := by
          rw [h₂]; exact mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le
      _ = Real.exp (-Real.log 2 + 0.02) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [log_two_gt])
  have h₄ : (0.51:ℝ)^m ≤ Real.exp (-0.67 * m) := by
    rw [mul_comm, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) h₁ m
  have h₅ : 1 ≤ Real.exp (0.66 * m) := Real.one_le_exp (by positivity)
  have h₆ : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have h₇ : 2*(((m+1:ℕ):ℝ)*Real.exp (0.66*m))+1 ≤ Real.exp (0.665 * m) := by
    calc _ ≤ 4 * ((m:ℝ)+1)^1 * Real.exp (0.66*m) := by push_cast; nlinarith
      _ ≤ Real.exp (0.005 * m) * Real.exp (0.66*m) :=
          mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ Real.exp (0.665 * m) * (Real.exp (-0.67 * m) * 0.51) := by
        rw [pow_succ]
        exact mul_le_mul h₇ (mul_le_mul_of_nonneg_right h₄ (by norm_num)) (by positivity)
          (Real.exp_pos _).le
    _ = Real.exp (-0.005 * m) * 0.51 := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 1 * 0.51 := mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (by nlinarith)) (by norm_num)
    _ < 1 := by norm_num

/-- Rank n − 1 without short relations. -/
theorem long_square (T : ℝ) {c : ℝ} (hc : Real.exp (-cost) / 2 < c) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∃ w > 0, ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
      (n:ℝ) * δ^2 ≤ T →
      mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ)
        (fun M => rk M + 1 = n ∧ (∀ z, z ≠ 0 → Rel M z → s < sz z) ∧
          ∀ z, z ≠ 0 → Rel (flip3 M) z → s < sz z) ≤ c ^ n := by
  obtain ⟨η, hη, hη', hηc⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 0.1 ∧
      1/2 * Real.exp η * Real.exp (-(cost - η)) < c := by
    have hr : 0 < Real.log (c / (Real.exp (-cost) / 2)) :=
      Real.log_pos ((one_lt_div (by positivity)).mpr hc)
    set r := Real.log (c / (Real.exp (-cost) / 2)) with hr'
    refine ⟨min (r/3) 0.1, lt_min (by linarith) (by norm_num), min_le_right _ _, ?_⟩
    have h₁ := min_le_left (r/3) (0.1:ℝ)
    have h₂ : 1/2 * Real.exp (min (r/3) 0.1) * Real.exp (-(cost - min (r/3) 0.1)) =
        Real.exp (-cost) / 2 * Real.exp (2 * min (r/3) 0.1) := by
      rw [show -(cost - min (r/3) 0.1) = -cost + min (r/3) 0.1 by ring, Real.exp_add, two_mul,
        Real.exp_add]; ring
    rw [h₂]
    have h₃ : c = Real.exp (-cost) / 2 * Real.exp r := by
      rw [hr', Real.exp_log (div_pos (lt_trans (by positivity) hc) (by positivity))]
      field_simp
    rw [h₃]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by positivity)
  set β := 1/2 * Real.exp η with hβdef
  have hβ : 1/2 < β := by
    have := Real.add_one_lt_exp hη.ne'
    rw [hβdef]; linarith
  have hβ' : β < 1 := by
    have h₁ : Real.exp η ≤ Real.exp (0.69) := Real.exp_le_exp.mpr (by linarith)
    have h₂ : Real.exp (0.69) < 2 := by
      rw [← Real.lt_log_iff_exp_lt (by norm_num)]; exact log_two_gt
    rw [hβdef]; linarith
  have hc8 : 1/8 < c := by
    have := Real.add_one_le_exp (-cost)
    linarith [cost_lt]
  obtain ⟨s₀, hs⟩ := heavy_window T (1/8) (by norm_num) (by norm_num)
  refine ⟨s₀, fun s hss => ?_⟩
  obtain ⟨w₁, hw₁, h₁⟩ := hs 0.51 (by norm_num) (by norm_num)
  obtain ⟨w₂, hw₂, h₂⟩ := hs β hβ hβ'
  obtain ⟨w₃, hw₃, h₃⟩ := denominator_window hη
  refine ⟨min (min w₁ w₂) (min w₃ (1/2)), lt_min (lt_min hw₁ hw₂) (lt_min hw₃ (by norm_num)), ?_⟩
  have h₃' : ∀ᶠ n : ℕ in atTop, _ := (tendsto_sub_atTop_nat 1).eventually (h₃.and num_height)
  filter_upwards [h₁ 1, h₂ 1, h₃', eventually_ge_atTop 1,
    eventually_absorb 2 1 0 (a := 1/8) (by norm_num) hc8,
    eventually_absorb 2 1 1 (a := β * Real.exp (-(cost - η))) (by positivity) hηc]
    with n h₁ h₂ h₃ hn a₁ a₂ ρ δ hρ hρ' hδ hT
  simp only [le_min_iff] at hρ' hδ
  obtain ⟨⟨r₁, r₂⟩, r₃, r₄⟩ := hρ'
  obtain ⟨⟨d₁, d₂⟩, d₃, d₄⟩ := hδ
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  rw [Nat.add_sub_cancel] at h₃ a₂
  obtain ⟨h₃, h₄⟩ := h₃
  have hl : Law (entry3 ρ δ) := law3 hρ (by linarith) d₄
  have hrow := Law.weight (ι := Fin (m+1)) fun _ => hl
  have hlaw := Law.weight (ι := Fin (m+1)) fun _ => hrow
  have g₁ : mass (weight fun _ : Fin (m+1) => weight fun _ : Fin (m+1) => entry3 ρ δ)
      (fun M => Heavy ρ δ s₀ (0.51^(m+1)) (flip3 M)) ≤ (1/8)^(m+1) := by
    rw [mass_flip3 (m := m+1) (n := m+1) (entry3 ρ δ) (Heavy ρ δ s₀ (0.51^(m+1)))]
    exact h₁ (m+1) (m+1) (by omega) (by omega) (by omega) (by omega) ρ δ hρ r₁ d₁ hT
  have g₂ (i : Fin (m+1)) : mass (weight fun _ : Fin (m+1) => weight fun _ : Fin (m+1) => entry3 ρ δ)
      (fun M => Heavy ρ δ s₀ (β^(m+1)) (dropRow i M)) ≤ (1/8)^(m+1) := by
    refine (mass_drop hrow i (Heavy ρ δ s₀ (β^(m+1)))).trans_le ?_
    exact h₂ (m+1) m (by omega) (by omega) (by omega) (by omega) ρ δ hρ r₂ d₂ hT
  have g₃ (i : Fin (m+1)) := (mass_last_row hl (q := β^(m+1)) (by positivity) i).trans
    (mul_le_mul_of_nonneg_left (h₃ ρ δ hρ r₃ d₃) (by positivity))
  let Last (i : Fin (m+1)) (M : Fin (m+1) → Fin (m+1) → Fin 3) : Prop :=
    LargeRow (dropRow i M) ∧ ∃ h : ∃ z, z ≠ 0 ∧ Rel (dropRow i M) z ∧
        ∀ t, pt ρ δ z t ≤ β^(m+1), dot3 h.choose (M i) = 0
  refine (mass_mono hlaw.nonneg (F := fun M => Heavy ρ δ s₀ (0.51^(m+1)) (flip3 M) ∨
    ∃ i ∈ (univ : Finset (Fin (m+1))), Heavy ρ δ s₀ (β^(m+1)) (dropRow i M) ∨ Last i M)
    fun M hM => ?_).trans ((mass_or_le hlaw.nonneg _ _).trans ((add_le_add g₁
      (mass_exists_mem_le_card hlaw.nonneg univ _ (c := (1/8)^(m+1) +
        β^(m+1) * Real.exp (-((cost - η) * m))) fun i _ =>
        (mass_or_le hlaw.nonneg _ _).trans (add_le_add (g₂ i) (g₃ i)))).trans ?_))
  · obtain ⟨hrk, hM₁, hM₂⟩ := hM
    by_cases hH : Heavy ρ δ s₀ (0.51^(m+1)) (flip3 M)
    · exact Or.inl hH
    obtain ⟨i, hi, hker⟩ := deletion hl h₄ (by norm_num) (by omega)
      (fun z hz hr => hss.trans_lt (hM₂ z hz hr)) hH
    refine Or.inr ⟨i, mem_univ _, ?_⟩
    by_cases hH' : Heavy ρ δ s₀ (β^(m+1)) (dropRow i M)
    · exact Or.inl hH'
    obtain ⟨z, hz, hr⟩ := rk_lt_iff.mp (show rk M < m+1 by omega)
    have hr' : Rel (dropRow i M) z := fun a => hr _
    have hex : ∃ z, z ≠ 0 ∧ Rel (dropRow i M) z ∧ ∀ t, pt ρ δ z t ≤ β^(m+1) := by
      refine ⟨z, hz, hr', ?_⟩
      by_contra! hcon
      exact hH' ⟨z, hr', hss.trans_lt (hM₁ z hz hr), hcon⟩
    exact Or.inr ⟨hi, hex, hker _ hex.choose_spec.2.1 i⟩
  · rw [card_univ, Fintype.card_fin]
    have e₁ : β^(m+1) * Real.exp (-((cost - η) * m)) = β * (β * Real.exp (-(cost - η)))^m := by
      have e₀ : Real.exp (-((cost - η) * m)) = Real.exp (-(cost - η))^m := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [e₀, mul_pow, pow_succ]; ring
    rw [e₁]
    have e₂ : 0 ≤ (β * Real.exp (-(cost - η)))^m := by positivity
    have e₃ : (0:ℝ) ≤ (1/8)^(m+1) := by positivity
    rw [Nat.sub_zero, pow_one] at a₁
    rw [pow_one] at a₂
    have e₄ : β * (β * Real.exp (-(cost - η)))^m ≤ (β * Real.exp (-(cost - η)))^m := by nlinarith
    have e₅ : (0:ℝ) ≤ ((m+1:ℕ):ℝ) := Nat.cast_nonneg _
    have e₆ := mul_le_mul_of_nonneg_left e₄ e₅
    nlinarith

end FiniteMath.SecondTerm
end
