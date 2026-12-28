module

public import FiniteMath.ChangingBlocks.Bound
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option linter.unusedSectionVars false
@[expose] public section

/-! # A large moment has equal exponents throughout some block -/

noncomputable section
open Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]

/-- Sum of the squares of the exponents. -/
def squares (a : ι → ℕ) : ℕ := ∑ i, a i ^ 2

/-- Exponents at most those of g. -/
def box (g : ι → ℕ) : Finset (ι → ℕ) := Fintype.piFinset fun i => range (g i + 1)

theorem mem_box {g a : ι → ℕ} : a ∈ box g ↔ ∀ i, a i ≤ g i := by
  simp [box, Fintype.mem_piFinset]

/-- If no value occurs b times, the box has at least F(m, b) elements. -/
theorem bound_le_prod {b : ℕ} (hb : 2 ≤ b) (g : ι → ℕ) : ∀ (m : ℕ) (T : Finset ι), T.card = m →
    (∀ t, (T.filter fun i => g i = t).card < b) → bound m b ≤ ∏ i ∈ T, (g i + 1) := by
  intro m
  induction m with
  | zero =>
    intro T hT _
    rw [bound_small hb (by omega)]
    exact Finset.prod_pos fun i _ => Nat.succ_pos _
  | succ m ih =>
    intro T hT few
    obtain ⟨i, hi, top⟩ := T.exists_max_image g (Finset.card_pos.mp (by omega))
    have size : m + 1 ≤ (b-1) * (range (g i + 1)).card := by
      rw [← hT]
      refine Finset.card_le_mul_card_image_of_maps_to (f := g) (fun j hj => ?_) (b-1)
        fun t _ => ?_
      · simpa [Nat.lt_succ_iff] using top j hj
      · have := few t; omega
    rw [card_range] at size
    have : m/(b-1) ≤ g i := by
      refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
      rw [Nat.mul_comm, Nat.succ_eq_add_one]; omega
    rw [bound_succ m hb, ← Finset.mul_prod_erase T (fun i => g i + 1) hi, Nat.mul_comm]
    refine Nat.mul_le_mul (by omega) (ih _ (by rw [Finset.card_erase_of_mem hi, hT]; omega) fun t => ?_)
    refine lt_of_le_of_lt (Finset.card_le_card ?_) (few t)
    exact Finset.filter_subset_filter _ (Finset.erase_subset _ _)

/-- Distance of a+d from g, squared, summed over the slots. -/
def off (g a d : ι → ℕ) : ℕ := ∑ i, ((a i : ℤ) + d i - g i).natAbs ^ 2

theorem off_comm (g a d : ι → ℕ) : off g a d = off g d a := by
  unfold off
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm (a i : ℤ)]

theorem off_square (g a d : ι → ℕ) :
    2 * ∑ i, (a i + d i) * g i + off g a d = squares (a+d) + squares g := by
  unfold off squares
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  zify
  rw [sq_abs, Pi.add_apply]
  push_cast
  ring

/-- In each row the entries off the reflected diagonal are small. -/
theorem row {g a : ι → ℕ} (ha : a ∈ box g) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (hρ : ρ * ((∑ i, g i : ℕ) : ℝ) ≤ 1/8) :
    ∑ d ∈ box g, (if d = g - a then 0 else ρ ^ off g a d) ≤ 1/3 := by
  rw [mem_box] at ha
  have hle : ∀ d : ι → ℕ, ρ ^ off g a d = ∏ i, ρ ^ (((a i : ℤ) + d i - g i).natAbs ^ 2) :=
    fun d => (Finset.prod_pow_eq_pow_sum _ _ _).symm
  have small : ρ ≤ 1 ∨ ∑ i, g i = 0 := by
    by_cases h : ∑ i, g i = 0
    · exact Or.inr h
    · left
      have : (1:ℝ) ≤ ((∑ i, g i : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      nlinarith
  have memd : g - a ∈ box g := mem_box.mpr fun i => Nat.sub_le _ _
  have diag : ρ ^ off g a (g - a) = 1 := by
    have : off g a (g-a) = 0 := Finset.sum_eq_zero fun i _ => by
      have := ha i
      simp only [Pi.sub_apply]
      rw [show (a i : ℤ) + ((g i - a i : ℕ) : ℤ) - g i = 0 by omega]; simp
    rw [this, pow_zero]
  have all : ∑ d ∈ box g, ρ ^ off g a d ≤ 4/3 := by
    simp only [hle]
    unfold box
    rw [← Finset.prod_univ_sum (fun i => range (g i + 1))
      (fun i d => ρ ^ (((a i : ℤ) + (d : ℕ) - g i).natAbs ^ 2))]
    have one : ∀ i, ∑ d ∈ range (g i + 1), ρ ^ (((a i : ℤ) + (d : ℕ) - g i).natAbs ^ 2)
        ≤ ρ * g i + 1 := by
      intro i
      have hm : g i - a i ∈ range (g i + 1) := by simp
      rw [← Finset.add_sum_erase _ _ hm]
      have e0 : ((a i : ℤ) + ((g i - a i : ℕ) : ℤ) - g i).natAbs = 0 := by have := ha i; omega
      rw [e0]
      have := Finset.sum_le_card_nsmul ((range (g i + 1)).erase (g i - a i))
        (fun d => ρ ^ (((a i : ℤ) + (d : ℕ) - g i).natAbs ^ 2)) ρ (by
          intro d hd
          obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hd
          rcases small with h1 | h1
          · refine (pow_le_pow_of_le_one h0 h1 (m := 1) ?_).trans (pow_one ρ).le
            refine Nat.one_le_pow _ _ (Int.natAbs_pos.mpr ?_)
            have := ha i; omega
          · have := (Finset.sum_eq_zero_iff.mp h1) i (mem_univ i)
            simp at hd; omega)
      rw [Finset.card_erase_of_mem hm, card_range, Nat.add_sub_cancel, nsmul_eq_mul] at this
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero]
      linarith
    calc _ ≤ ∏ i, Real.exp (ρ * g i) := Finset.prod_le_prod₀
            (fun i _ => Finset.sum_nonneg fun _ _ => pow_nonneg h0 _)
            fun i _ => (one i).trans (Real.add_one_le_exp _)
      _ = Real.exp (ρ * ((∑ i, g i : ℕ) : ℝ)) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]; push_cast; rfl
      _ ≤ Real.exp (1/8) := Real.exp_le_exp.mpr hρ
      _ ≤ 4/3 := by
          have h1 := Real.one_sub_le_exp_neg (1/8)
          have h2 : Real.exp (1/8) * Real.exp (-(1/8)) = 1 := by rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos (1/8)]
  rw [← Finset.add_sum_erase _ _ memd] at all ⊢
  rw [ite_eq_left rfl, zero_add, Finset.sum_congr rfl fun d hd => ite_eq_right (Finset.mem_erase.mp hd).1]
  rw [diag] at all
  linarith

/-- A symmetric array with small rows is dominated by the diagonal. -/
theorem schur {α : Type*} (s : Finset α) (w : α → ℝ) (E : α → α → ℝ)
    (sym : ∀ a ∈ s, ∀ d ∈ s, E a d = E d a) (pos : ∀ a d, 0 ≤ E a d) {c : ℝ}
    (rows : ∀ a ∈ s, ∑ d ∈ s, E a d ≤ c) :
    ∑ a ∈ s, ∑ d ∈ s, |w a| * |w d| * E a d ≤ c * ∑ a ∈ s, w a ^ 2 := by
  have key : ∑ a ∈ s, ∑ d ∈ s, w a ^ 2 * E a d ≤ c * ∑ a ∈ s, w a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← Finset.mul_sum, mul_comm c]
    exact mul_le_mul_of_nonneg_left (rows a ha) (sq_nonneg _)
  have flip : ∑ a ∈ s, ∑ d ∈ s, w d ^ 2 * E a d = ∑ a ∈ s, ∑ d ∈ s, w a ^ 2 * E a d := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun d hd => by rw [sym d hd a ha]
  have : ∑ a ∈ s, ∑ d ∈ s, |w a| * |w d| * E a d ≤
      ∑ a ∈ s, ∑ d ∈ s, (w a ^ 2 * E a d + w d ^ 2 * E a d) / 2 := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d _ => ?_
    have := pos a d
    rw [← sq_abs (w a), ← sq_abs (w d)]
    nlinarith [mul_nonneg this (sq_nonneg (|w a| - |w d|))]
  refine this.trans ?_
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [flip]
  linarith

/-- The larger half of the box under the reflection a ↦ g - a. -/
theorem half (g : ι → ℕ) : ∃ H ⊆ box g, (∀ a ∈ H, g - a ∉ H) ∧
    ∏ i, (g i + 1) ≤ 2 * H.card + 1 := by
  obtain ⟨e, he⟩ := exists_injective_nat (ι → ℕ)
  have back : ∀ a ∈ box g, g - (g - a) = a := fun a ha => funext fun i => by
    have := mem_box.mp ha i
    simp only [Pi.sub_apply]; omega
  have mem : ∀ a, g - a ∈ box g := fun a => mem_box.mpr fun i => Nat.sub_le _ _
  refine ⟨(box g).filter fun a => e a < e (g - a), Finset.filter_subset _ _, fun a ha hb => ?_, ?_⟩
  · obtain ⟨ha, h1⟩ := Finset.mem_filter.mp ha
    have h2 := (Finset.mem_filter.mp hb).2
    rw [back a ha] at h2
    omega
  · have hc : (box g).card = ∏ i, (g i + 1) := by simp [box, Fintype.card_piFinset]
    rw [← hc]
    have h1 := Finset.card_filter_add_card_filter_not (s := box g) (fun a => e a < e (g - a))
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (box g).filter fun a => ¬ e a < e (g - a)) (fun a => e (g - a) < e a)
    have h3 : (((box g).filter fun a => ¬ e a < e (g - a)).filter fun a => e (g - a) < e a).card ≤
        ((box g).filter fun a => e a < e (g - a)).card := by
      refine Finset.card_le_card_of_injOn (fun a => g - a) (fun a ha => ?_) fun a ha c hc h => ?_
      · simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq] at ha ⊢
        exact ⟨mem a, by rw [back a ha.1.1]; exact ha.2⟩
      · simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq] at ha hc
        rw [← back a ha.1.1, ← back c hc.1.1]
        exact congrArg (g - ·) h
    have h4 : (((box g).filter fun a => ¬ e a < e (g - a)).filter
        fun a => ¬ e (g - a) < e a).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha c hc => ?_
      simp only [Finset.mem_filter] at ha hc
      have e1 := he (le_antisymm (not_lt.mp ha.2) (not_lt.mp ha.1.2))
      have e2 := he (le_antisymm (not_lt.mp hc.2) (not_lt.mp hc.1.2))
      funext i
      have a1 := congrFun e1 i
      have a2 := congrFun e2 i
      have a3 := mem_box.mp ha.1.1 i
      have a4 := mem_box.mp hc.1.1 i
      simp only [Pi.sub_apply] at a1 a2
      omega
    omega

/-- If the weighted moment is largest at g and few squares have positive value, the box
of g is small. -/
theorem box_small {g : ι → ℕ} {M : (ι → ℕ) → ℝ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (big : 8 * ((∑ i, g i : ℕ) : ℝ) ≤ R) (hg : M g ≠ 0)
    (top : ∀ a, (∀ i, a i ≤ 2 * g i) → R ^ squares a * θ ^ (∑ i, a i) * |M a| ≤
      R ^ squares g * θ ^ (∑ i, g i) * |M g|)
    {h : ℕ} (e : Fin h → (ι → ℕ) → ℝ)
    (rank : ∀ v : (ι → ℕ) → ℝ, (∀ k, ∑ a ∈ box g, v a * e k a = 0) →
      ∑ a ∈ box g, ∑ d ∈ box g, v a * v d * M (a+d) ≤ 0) :
    ∏ i, (g i + 1) ≤ 2 * h + 1 := by
  obtain ⟨H, sub, anti, size⟩ := half g
  by_contra no
  have hH : h < H.card := by omega
  have back : ∀ a ∈ box g, g - (g - a) = a := fun a ha => funext fun i => by
    have := mem_box.mp ha i
    simp only [Pi.sub_apply]; omega
  have mem : ∀ a, g - a ∈ box g := fun a => mem_box.mpr fun i => Nat.sub_le _ _
  obtain ⟨s, hs, hsM⟩ : ∃ s : ℝ, s * s = 1 ∧ s * M g = |M g| := by
    rcases lt_or_gt_of_ne hg with h | h
    · exact ⟨-1, by norm_num, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, by norm_num, by rw [abs_of_pos h]; ring⟩
  -- the scaling
  set t : (ι → ℕ) → ℝ := fun a => R ^ (2 * ∑ i, a i * g i) * θ ^ (∑ i, a i) with ht
  have tpos : ∀ a, 0 < t a := fun a => by positivity
  set K : ℝ := R ^ (2 * squares g) * θ ^ (∑ i, g i) * |M g| with hK
  have Kpos : 0 < K := by have := abs_pos.mpr hg; positivity
  have R1 : 0 ≤ R⁻¹ := by positivity
  -- symmetric extensions of functions on the half
  let W : (H → ℝ) →ₗ[ℝ] ((ι → ℕ) → ℝ) :=
    { toFun := fun y a => (if m : a ∈ H then y ⟨a, m⟩ else 0) +
        s * (if m : g - a ∈ H then y ⟨g - a, m⟩ else 0)
      map_add' := fun y z => by
        funext a; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c y => by
        funext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  let T : (H → ℝ) →ₗ[ℝ] (Fin h → ℝ) :=
    { toFun := fun y k => ∑ a ∈ box g, t a * W y a * e k a
      map_add' := fun y z => by
        funext k
        simp only [map_add, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      map_smul' := fun c y => by
        funext k
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring }
  obtain ⟨y, hy, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) (by simpa using hH))
  have neg := rank (fun a => t a * W y a) fun k => congrFun (LinearMap.mem_ker.mp hy) k
  set w := W y with hw
  have refl : ∀ a ∈ box g, w (g - a) = s * w a := by
    intro a ha
    simp only [hw, W, LinearMap.coe_mk, AddHom.coe_mk, back a ha]
    rw [mul_add, ← mul_assoc, hs, one_mul, add_comm]
  have wpos : 0 < ∑ a ∈ box g, w a ^ 2 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp y0
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a.1, sub a.2, ?_⟩
    have : w a.1 = y a := by
      simp only [hw, W, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dite_eq_left a.2, dite_eq_right (anti a.1 a.2)]
      simp
    rw [this]
    exact sq_pos_of_ne_zero ha
  -- entries of the scaled matrix
  have entry : ∀ a ∈ box g, ∀ d ∈ box g, t a * t d * |M (a+d)| ≤ K * R⁻¹ ^ off g a d := by
    intro a ha d hd
    have h1 := top (a+d) fun i => by
      have := mem_box.mp ha i
      have := mem_box.mp hd i
      simp only [Pi.add_apply]; omega
    have h2 := off_square g a d
    have h3 : t a * t d = R ^ (2 * ∑ i, (a i + d i) * g i) * θ ^ (∑ i, (a+d) i) := by
      simp only [ht, Pi.add_apply, Finset.sum_add_distrib, add_mul, mul_add, pow_add]
      ring
    have h4 : t a * t d * R ^ off g a d =
        R ^ squares (a+d) * θ ^ (∑ i, (a+d) i) * R ^ squares g := by
      rw [h3, mul_right_comm, ← pow_add, h2, pow_add]; ring
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc t a * t d * |M (a+d)| * R ^ off g a d
        = (R ^ squares (a+d) * θ ^ (∑ i, (a+d) i) * |M (a+d)|) * R ^ squares g := by
          rw [mul_right_comm, h4]; ring
      _ ≤ (R ^ squares g * θ ^ (∑ i, g i) * |M g|) * R ^ squares g :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = K := by rw [hK, two_mul, pow_add]; ring
  have diag : ∀ a ∈ box g, t a * t (g - a) * M (a + (g - a)) * (w a * w (g - a)) = K * w a ^ 2 := by
    intro a ha
    have h1 : a + (g - a) = g := funext fun i => by
      have := mem_box.mp ha i
      simp only [Pi.add_apply, Pi.sub_apply]; omega
    have h2 : t a * t (g - a) = R ^ (2 * squares g) * θ ^ (∑ i, g i) := by
      simp only [ht]
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add, ← Finset.sum_add_distrib, ← mul_add,
        ← Finset.sum_add_distrib]
      have h3 : ∀ i, a i + (g - a) i = g i := fun i => congrFun h1 i
      simp only [← add_mul, h3]
      simp only [squares, sq]
    rw [h1, h2, refl a ha, hK, ← hsM]
    ring
  -- lower bound
  let E : (ι → ℕ) → (ι → ℕ) → ℝ := fun a d => if d = g - a then 0 else R⁻¹ ^ off g a d
  have lower : ∀ a ∈ box g, K * w a ^ 2 - K * ∑ d ∈ box g, |w a| * |w d| * E a d ≤
      ∑ d ∈ box g, (t a * w a) * (t d * w d) * M (a+d) := by
    intro a ha
    rw [← Finset.add_sum_erase _ _ (mem a), ← Finset.add_sum_erase _ _ (mem a),
      ← diag a ha]
    simp only [E, ite_true, mul_zero, zero_add]
    rw [Finset.mul_sum]
    have : -∑ d ∈ (box g).erase (g - a),
        K * (|w a| * |w d| * if d = g - a then 0 else R⁻¹ ^ off g a d) ≤
        ∑ d ∈ (box g).erase (g - a), (t a * w a) * (t d * w d) * M (a+d) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨ne, hd⟩ := Finset.mem_erase.mp hd
      rw [ite_eq_right ne]
      have h1 := entry a ha d hd
      refine neg_le_of_abs_le ?_
      have : |(t a * w a) * (t d * w d) * M (a+d)| =
          (t a * t d * |M (a+d)|) * (|w a| * |w d|) := by
        rw [abs_mul, abs_mul, abs_mul (t a), abs_mul (t d), abs_of_pos (tpos a),
          abs_of_pos (tpos d)]; ring
      rw [this]
      calc _ ≤ K * R⁻¹ ^ off g a d * (|w a| * |w d|) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    linarith
  have rows := schur (box g) w E (fun a ha d hd => by
      simp only [E, off_comm g a d]
      have : d = g - a ↔ a = g - d :=
        ⟨fun h => by rw [h, back a ha], fun h => by rw [h, back d hd]⟩
      simp only [this])
    (fun a d => by simp only [E]; split_ifs <;> positivity) (c := 1/3) fun a ha =>
      row ha R1 (by rw [inv_mul_le_iff₀ hR]; linarith)
  have := Finset.sum_le_sum lower
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  nlinarith

/-- Under the bound on h some value occurs b times among the exponents. -/
theorem tie {g : ι → ℕ} {M : (ι → ℕ) → ℝ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (big : 8 * ((∑ i, g i : ℕ) : ℝ) ≤ R) (hg : M g ≠ 0)
    (top : ∀ a, (∀ i, a i ≤ 2 * g i) → R ^ squares a * θ ^ (∑ i, a i) * |M a| ≤
      R ^ squares g * θ ^ (∑ i, g i) * |M g|)
    {h : ℕ} (e : Fin h → (ι → ℕ) → ℝ)
    (rank : ∀ v : (ι → ℕ) → ℝ, (∀ k, ∑ a ∈ box g, v a * e k a = 0) →
      ∑ a ∈ box g, ∑ d ∈ box g, v a * v d * M (a+d) ≤ 0)
    {b : ℕ} (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) (hh : 2 * h < bound (Fintype.card ι) b) :
    ∃ B : Finset ι, B.card = b ∧ ∃ t, ∀ i ∈ B, g i = t := by
  by_contra no
  have few : ∀ t, (univ.filter fun i => g i = t).card < b := by
    intro t
    by_contra h
    obtain ⟨B, hB, c⟩ := Finset.exists_subset_card_eq (not_lt.mp h)
    exact no ⟨B, c, t, fun i hi => (Finset.mem_filter.mp (hB hi)).2⟩
  have h1 := bound_le_prod hb g _ univ rfl few
  have h2 := box_small hR hθ big hg top e rank
  have h3 := (bound_parts _ _ hb hm).2.2
  rw [card_univ] at h1
  omega

end ChangingBlocks
