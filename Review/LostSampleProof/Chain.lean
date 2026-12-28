module

public import Review.LostSampleProof.Signs
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Signed sums over sets cut out by thresholds in several coordinates
-/

noncomputable section
open Finset
open scoped Classical
namespace LostSample

variable {N : ℕ} {C : Type*} [Fintype C]

/-- A threshold for values is a threshold for ranks. -/
theorem rank_threshold (f : Fin N → ℕ) (θ : ℕ) :
    ∃ k ≤ N, ∀ i, θ ≤ f i ↔ k ≤ ((Tuple.sort f).symm i).val := by
  refine ⟨(univ.filter fun i => (f ∘ Tuple.sort f) i < θ).card, (Finset.card_le_univ _).trans (by simp),
    fun i => ?_⟩
  have := Tuple.lt_card_lt_iff_apply_lt_of_monotone (f := f ∘ Tuple.sort f) (a := θ)
    (j := (Tuple.sort f).symm i) (Tuple.monotone_sort f)
  rw [← not_lt, ← not_lt, this]
  simp

/-- The set given by thresholds for ranks rounded to multiples of u. -/
def cut (r : C → Equiv.Perm (Fin N)) (u : ℕ) (q : C → ℕ) (i : Fin N) : ℝ :=
  if ∀ c, q c ≤ (r c i).val / u then 1 else 0

/-- Rounding to longer blocks changes the set only inside few blocks. -/
theorem cut_change (r : C → Equiv.Perm (Fin N)) {u : ℕ} (hu : 0 < u) (q : C → ℕ) :
    ∑ i, (cut r u q i - cut r (4*u) (fun c => q c / 4) i)^2 ≤ Fintype.card C * (4*u : ℕ) := by
  have pt (i : Fin N) : (cut r u q i - cut r (4*u) (fun c => q c / 4) i)^2 ≤
      ∑ c, if (r c i).val / (4*u) = q c / 4 then (1:ℝ) else 0 := by
    have dd (c) : (r c i).val / (4*u) = (r c i).val / u / 4 := by rw [Nat.div_div_eq_div_mul, mul_comm]
    by_cases h1 : ∀ c, q c ≤ (r c i).val / u
    · have h2 : ∀ c, q c / 4 ≤ (r c i).val / (4*u) := fun c => by
        rw [dd]; exact Nat.div_le_div_right (h1 c)
      simp [cut, h1, h2]
    · by_cases h2 : ∀ c, q c / 4 ≤ (r c i).val / (4*u)
      · push Not at h1
        obtain ⟨c, hc⟩ := h1
        have e : (r c i).val / (4*u) = q c / 4 :=
          le_antisymm (by rw [dd]; exact Nat.div_le_div_right hc.le) (h2 c)
        have s := Finset.single_le_sum (f := fun c => if (r c i).val / (4*u) = q c / 4 then (1:ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ c)
        simp only [e, ite_true] at s
        have b : (cut r u q i - cut r (4*u) (fun c => q c / 4) i)^2 ≤ 1 := by
          unfold cut
          split_ifs <;> norm_num
        exact b.trans s
      · simp [cut, h1, h2]
  refine (Finset.sum_le_sum fun i _ => pt i).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ ((4*u : ℕ):ℝ) fun c _ => ?_).trans (by simp)
  rw [Finset.sum_boole]
  have : (univ.filter fun i => (r c i).val / (4*u) = q c / 4).card ≤ (4*u) := by
    have inj : Set.InjOn (fun i => (r c i).val) (univ.filter fun i =>
        (r c i).val / (4*u) = q c / 4 : Finset (Fin N)) := fun i _ j _ h =>
      (r c).injective (Fin.ext h)
    rw [← Finset.card_image_of_injOn inj]
    refine (Finset.card_le_card (t := Finset.Ico (q c / 4 * (4*u)) (q c / 4 * (4*u) + 4*u)) ?_).trans
      (by simp)
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have h := (Finset.mem_filter.mp hi).2
    have h1 := Nat.div_add_mod (r c i).val (4*u)
    have h2 := Nat.mod_lt (r c i).val (by omega : 0 < 4*u)
    rw [h] at h1
    rw [mul_comm (q c / 4)]
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  exact_mod_cast this

/-- The indicator of a set given by thresholds. -/
def above (f : Fin N → C → ℕ) (θ : C → ℕ) (i : Fin N) : ℝ := if ∀ c, θ c ≤ f i c then 1 else 0

theorem abs_signed_add (e : Fin N → Bool) (v w : Fin N → ℝ) :
    |signed e w| ≤ |signed e v| + |signed e (fun i => w i - v i)| := by
  have : signed e w = signed e v + signed e (fun i => w i - v i) := by
    simp only [signed, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  exact abs_add_le _ _

/-- Signed sums over the sets are at most a sum over levels. -/
theorem levels (f : Fin N → C → ℕ) {M : ℕ} (hM : N ≤ 4^M) (e : Fin N → Bool) (θ : C → ℕ) :
    |signed e (above f θ)| ≤ (⨆ _ : Unit, |signed e (fun _ => 1)|) + ∑ l ∈ range M,
      ⨆ q : C → Fin (4^(l+1)+1), |signed e (fun i =>
        cut (fun c => (Tuple.sort fun i => f i c).symm) (4^(M-(l+1))) (fun c => q c) i -
        cut (fun c => (Tuple.sort fun i => f i c).symm) (4^(M-l)) (fun c => (q c).val / 4) i)| := by
  set r : C → Equiv.Perm (Fin N) := fun c => (Tuple.sort fun i => f i c).symm with hr
  choose k hk hkr using fun c => rank_threshold (fun i => f i c) (θ c)
  have step : ∀ l ≤ M, |signed e (cut r (4^(M-l)) fun c => k c / 4^(M-l))| ≤
      (⨆ _ : Unit, |signed e (fun _ => 1)|) + ∑ l ∈ range l,
      ⨆ q : C → Fin (4^(l+1)+1), |signed e (fun i =>
        cut r (4^(M-(l+1))) (fun c => q c) i -
        cut r (4^(M-l)) (fun c => (q c).val / 4) i)| := by
    intro l
    induction l with
    | zero =>
      intro _
      rw [Finset.range_zero, Finset.sum_empty, add_zero, Nat.sub_zero, ciSup_const]
      by_cases h : ∀ c, k c / 4^M = 0
      · have : cut r (4^M) (fun c => k c / 4^M) = fun _ => 1 := by
          funext i
          simp [cut, h]
        rw [this]
      · have : cut r (4^M) (fun c => k c / 4^M) = fun _ => 0 := by
          funext i
          push Not at h
          obtain ⟨c, hc⟩ := h
          refine ite_eq_right fun H => hc ?_
          have := H c
          rw [Nat.div_eq_of_lt ((r c i).2.trans_le hM)] at this
          exact Nat.le_zero.mp this
        rw [this]
        simp [signed]
    | succ l ih =>
      intro hl
      have ih := ih (by omega)
      rw [Finset.sum_range_succ, ← add_assoc]
      refine (abs_signed_add e (cut r (4^(M-l)) fun c => k c / 4^(M-l)) _).trans (add_le_add ih ?_)
      have p : 4^(M-l) = 4^(M-(l+1)) * 4 := by rw [← pow_succ]; congr 1; omega
      have lt (c) : k c / 4^(M-(l+1)) < 4^(l+1)+1 := by
        refine Nat.lt_succ_of_le (Nat.div_le_of_le_mul ?_)
        rw [← pow_add]
        refine ((hk c).trans hM).trans (le_of_eq ?_)
        congr 1
        omega
      have := le_ciSup (f := fun q : C → Fin (4^(l+1)+1) => |signed e (fun i =>
        cut r (4^(M-(l+1))) (fun c => q c) i -
        cut r (4^(M-l)) (fun c => (q c).val / 4) i)|) (Set.finite_range _).bddAbove
        (fun c => ⟨k c / 4^(M-(l+1)), lt c⟩)
      refine le_trans (le_of_eq ?_) this
      have d : (fun c => k c / 4^(M-l)) = fun c => k c / 4^(M-(l+1)) / 4 := by
        funext c
        rw [p, Nat.div_div_eq_div_mul]
      rw [d]
  have last := step M le_rfl
  have e1 : cut r (4^(M-M)) (fun c => k c / 4^(M-M)) = above f θ := by
    funext i
    simp only [cut, above, Nat.sub_self, pow_zero, Nat.div_one, hkr, hr]
  rwa [e1] at last

theorem four_le_exp : (4:ℝ) ≤ Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]
  nlinarith

theorem two_sums (M : ℕ) : ∑ l ∈ range M, ((2*l+8:ℕ):ℝ) * (1/2)^l ≤ 20 := by
  have h : ∀ M : ℕ, ∑ l ∈ range M, ((2*l+8:ℕ):ℝ) * (1/2)^l = 20 - (4*M+20) * (1/2)^M := by
    intro M
    induction M with
    | zero => norm_num
    | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
  rw [h]
  have : (0:ℝ) ≤ (4*M+20) * (1/2)^M := by positivity
  linarith

/-- The mean over signs of the largest signed sum over a finite set of thresholds. -/
theorem chain [Nonempty C] (f : Fin N → C → ℕ) (hN : 1 ≤ N) {Θ : Type*} [Fintype Θ] [Nonempty Θ]
    (θ : Θ → C → ℕ) :
    mean (fun e => ⨆ t, |signed e (above f (θ t))|) ≤ 46 * Fintype.card C * √N := by
  obtain ⟨M, hM, hM'⟩ : ∃ M, N ≤ 4^M ∧ 4^M ≤ 4*N := by
    have ex : ∃ M, N ≤ 4^M := ⟨N, (Nat.lt_pow_self (by norm_num)).le⟩
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find ex) with h | h
    · rw [h]; omega
    · have := Nat.find_min ex (Nat.sub_lt h one_pos)
      obtain ⟨j, hj⟩ : ∃ j, Nat.find ex = j+1 := ⟨Nat.find ex - 1, by omega⟩
      rw [hj, Nat.add_sub_cancel] at this
      rw [hj, pow_succ]
      omega
  have a1 : (1:ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
  set a : ℝ := (Fintype.card C : ℝ) with ha
  have root : (2:ℝ)^M ≤ 2 * √N := by
    have : (2:ℝ)^M = √((4:ℝ)^M) := by
      rw [show (4:ℝ)^M = (2^M)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
    rw [this, show (2:ℝ) * √N = √(4*N) by
      rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hM')
  refine (mean_mono fun e => ciSup_le fun t => levels f hM e (θ t)).trans ?_
  rw [mean_add, mean_sum]
  have zero : mean (fun e : Fin N → Bool => ⨆ _ : Unit, |signed e (fun _ => 1)|) ≤ 3 * 2^M := by
    refine (largest_sum (V := Unit) (fun _ _ => (1:ℝ)) (s := 4^M) (κ := 1) (a := 1/2^M)
      (fun _ => by simpa using (by exact_mod_cast hM : (N:ℝ) ≤ 4^M)) (by positivity) (by
        have := Real.add_one_le_exp 1; simp; linarith)).trans ?_
    have : (4:ℝ)^M = 2^M * 2^M := by rw [← mul_pow]; norm_num
    rw [this]
    field_simp
    norm_num
  have level (l) (hl : l ∈ range M) : mean (fun e : Fin N → Bool => ⨆ q : C → Fin (4^(l+1)+1), |signed e (fun i =>
        cut (fun c => (Tuple.sort fun i => f i c).symm) (4^(M-(l+1))) (fun c => q c) i -
        cut (fun c => (Tuple.sort fun i => f i c).symm) (4^(M-l)) (fun c => (q c).val / 4) i)|) ≤
      a * 2^M * (((2*l+8:ℕ):ℝ) * (1/2)^l) := by
    have hl := Finset.mem_range.mp hl
    have p : 4^(M-l) = 4 * 4^(M-(l+1)) := by rw [← pow_succ']; congr 1; omega
    refine (largest_sum (s := a * 4^(M-l)) (κ := 2*(l+3)*a) (a := 1/2^(M-l)) _ (fun q => ?_)
      (by positivity) ?_).trans ?_
    · have := cut_change (fun c => (Tuple.sort fun i => f i c).symm) (u := 4^(M-(l+1)))
        (by positivity) (fun c => (q c).val)
      have pr : (4:ℝ)^(M-l) = 4 * 4^(M-(l+1)) := by exact_mod_cast p
      rw [p, pr]
      refine this.trans (le_of_eq ?_)
      push_cast
      ring
    · have e1 : Real.exp (2*(l+3)*a) = Real.exp 2 ^ ((l+3) * Fintype.card C) := by
        rw [← Real.exp_natCast_mul, ha]
        congr 1
        push_cast
        ring
      rw [e1]
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) four_le_exp _)
      have h1 : 4^(l+1)+1 ≤ 4^(l+2) := by
        rw [pow_succ 4 (l+1)]
        have := Nat.one_le_pow (l+1) 4 (by norm_num)
        omega
      have h2 : Fintype.card (C → Fin (4^(l+1)+1)) ≤ 4^((l+2) * Fintype.card C) := by
        rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
        exact Nat.pow_le_pow_left h1 _
      have h3 : 2 * 4^((l+2) * Fintype.card C) ≤ 4^((l+3) * Fintype.card C) := by
        have c1 := Fintype.card_pos (α := C)
        calc _ ≤ 4^((l+2) * Fintype.card C) * 4 := by omega
          _ = 4^((l+2) * Fintype.card C + 1) := (pow_succ _ _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      exact_mod_cast (Nat.mul_le_mul_left 2 h2).trans h3
    · have e4 : (4:ℝ)^(M-l) = 2^(M-l) * 2^(M-l) := by rw [← mul_pow]; norm_num
      have e2 : (2:ℝ)^M * (1/2)^l = 2^(M-l) := by
        have : (2:ℝ)^M = 2^(M-l) * 2^l := by rw [← pow_add]; congr 1; omega
        rw [this, mul_assoc, ← mul_pow]
        norm_num
      have e3 : a * 2^M * (((2*l+8:ℕ):ℝ) * (1/2)^l) = a * (2*l+8) * 2^(M-l) := by
        rw [← e2]; push_cast; ring
      rw [e3, e4]
      have t : (0:ℝ) < 2^(M-l) := by positivity
      have : (2*(l+3)*a + 1) / (1/2^(M-l)) + 1/2^(M-l) * (a * (2^(M-l) * 2^(M-l))) / 2 =
          (2*(l+3)*a + 1 + a/2) * 2^(M-l) := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) t.le
  refine (add_le_add zero (Finset.sum_le_sum level)).trans ?_
  rw [← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (two_sums M) (by positivity : 0 ≤ a * 2^M)
  have h2 : (0:ℝ) < 2^M := by positivity
  have h3 : 3 * (2:ℝ)^M ≤ 3 * a * 2^M := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left root (by positivity : 0 ≤ 23*a)
  linarith

end LostSample
