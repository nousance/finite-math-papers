module

public import Review.BlocksErrorProof.Gap
public import Review.BlocksErrorProof.Tie
public import Mathlib.Data.Nat.Choose.Multinomial

set_option linter.unusedSectionVars false
@[expose] public section

/-! # A block of equal exponents is read from a pooled report -/

noncomputable section
open MeasureTheory Finset
open scoped Classical Nat
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι] {μ ν : Measure (ι → ℝ)}

/-- Slot probabilities with every slot of B replaced by the total of B. -/
def spread (B : Finset ι) (p : ι → ℝ) (i : ι) : ℝ := if i ∈ B then ∑ k ∈ B, p k else p i

theorem push_merge (B : Finset ι) (p : ι → ℝ) (i : ι) : push B p (merge B i) = spread B p i := by
  unfold spread
  split_ifs with h
  · unfold push merge
    rw [ite_eq_left h]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k; by_cases hk : k ∈ B <;> simp [hk]
  · rw [merge_some h, push_some h]

/-- The probability of a pooled report is a multiple of one product. -/
theorem pooled_event (B : Finset ι) {n : ℕ} (x : Fin n → ι) (p : ι → ℝ) :
    ∑ y : Fin n → ι with pooled B n x y, ∏ j, p (y j) =
      (LostLabels.size id fun j => merge B (x j)) * mon (count x) (spread B p) := by
  have h := push_chance B (fun j => merge B (x j)) p
  simp only [pooled_alike] at h
  rw [← h, ← prod_count]
  unfold LostLabels.chance LostLabels.size
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun z hz => ?_
  have h2 := (alike_id _ _).mp (Finset.mem_filter.mp hz).2
  rw [LostLabels.prod_count z]
  simp only [← h2]
  rw [← LostLabels.prod_count]
  exact Finset.prod_congr rfl fun j _ => push_merge B p (x j)

theorem spread_continuous (B : Finset ι) : Continuous (spread B) := by
  unfold spread
  refine continuous_pi fun i => ?_
  split_ifs <;> fun_prop

theorem read_event (B : Finset ι) {n : ℕ} (x : Fin n → ι) :
    |gap μ ν fun p => mon (count x) (spread B p)| ≤ distance pooled B n μ ν := by
  have hE : readable pooled B (univ.filter fun y : Fin n → ι => pooled B n x y) := by
    intro y z h
    simp only [Finset.mem_filter, mem_univ, true_and]
    exact ⟨fun a i hi => (a i hi).trans (h i hi), fun a i hi => (a i hi).trans (h i hi).symm⟩
  have h1 := le_distance (μ := μ) (ν := ν) hE
  have h2 : eventChance μ (univ.filter fun y : Fin n → ι => pooled B n x y) -
      eventChance ν (univ.filter fun y : Fin n → ι => pooled B n x y) =
      (LostLabels.size id fun j => merge B (x j)) *
        gap μ ν fun p => mon (count x) (spread B p) := by
    unfold eventChance
    rw [← gap_mul]
    simp only [pooled_event]
    rfl
  rw [h2, abs_mul, Nat.abs_cast] at h1
  have h3 : (1:ℝ) ≤ (LostLabels.size id fun j => merge B (x j) : ℕ) := by
    exact_mod_cast LostLabels.size_pos _ _
  exact (le_mul_of_one_le_left (abs_nonneg _) h3).trans h1

/-! ## Equal splits -/

theorem factorial_pow (t : ℕ) : ∀ a : ℕ, t ! * t ^ a ≤ a ! * t ^ t := by
  intro a
  rcases le_total t a with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    have := Nat.factorial_mul_pow_sub_le_factorial h
    rw [Nat.add_sub_cancel_left] at this
    calc t ! * t ^ (t+c) = (t ! * t ^ c) * t ^ t := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ this
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    have : (a+c)! ≤ a ! * (a+c)^c := by
      have := Nat.factorial_mul_pow_le_factorial (m := a) (n := c)
      clear this h
      induction c with
      | zero => simp
      | succ c ih =>
        rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
        calc (a+c+1) * (a+c)! ≤ (a+c+1) * (a ! * (a+c)^c) := Nat.mul_le_mul_left _ ih
          _ ≤ (a+c+1) * (a ! * (a+c+1)^c) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
          _ = _ := by ring
    calc (a+c)! * (a+c)^a ≤ a ! * (a+c)^c * (a+c)^a := Nat.mul_le_mul_right _ this
      _ = _ := by rw [pow_add]; ring

/-- The equal split has the largest multinomial coefficient. -/
theorem multinomial_equal (B : Finset ι) (t : ℕ) (a : ι → ℕ) (ha : ∑ i ∈ B, a i = B.card * t) :
    Nat.multinomial B a ≤ Nat.multinomial B fun _ => t := by
  have h1 := Nat.multinomial_spec B a
  have h2 := Nat.multinomial_spec B fun _ => t
  rw [Finset.sum_const, smul_eq_mul, ← ha, ← h1] at h2
  have h3 : ∏ _i ∈ B, t ! ≤ ∏ i ∈ B, (a i)! := by
    rcases Nat.eq_zero_or_pos t with rfl | pos
    · exact Finset.prod_le_prod fun i _ => by simpa using Nat.succ_le_of_lt (Nat.factorial_pos (a i))
    · have := Finset.prod_le_prod (s := B) fun i _ => factorial_pow t (a i)
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finset.prod_pow_eq_pow_sum, Finset.sum_const, smul_eq_mul, ha] at this
      exact Nat.le_of_mul_le_mul_right this (by positivity)
  have pos : 0 < ∏ i ∈ B, (a i)! := Finset.prod_pos fun i _ => Nat.factorial_pos _
  refine Nat.le_of_mul_le_mul_left ?_ pos
  rw [← h2]
  exact Nat.mul_le_mul_right _ h3

/-- Sum of a geometric series on both sides of t. -/
theorem two_sided {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (t n : ℕ) :
    ∑ d ∈ range (t + (n+1)), ρ ^ (((d : ℤ) - t).natAbs ^ 2) ≤ 1 + 2 * (ρ / (1-ρ)) := by
  have geo : ∀ n, ∑ j ∈ range n, ρ ^ (j+1) ≤ ρ / (1-ρ) := by
    intro n
    rw [le_div_iff₀ (by linarith)]
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have e : ∀ n, (∑ j ∈ range n, ρ ^ (j+1)) * (1-ρ) = ρ - ρ^(n+1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
      rw [e]; linarith [pow_nonneg h0 (n+2)]
  have le : ∀ j : ℕ, ρ ^ ((j+1) ^ 2) ≤ ρ ^ (j+1) := fun j =>
    pow_le_pow_of_le_one h0 h1.le (Nat.le_self_pow (by norm_num) _)
  rw [Finset.sum_range_add, Finset.sum_range_succ', ← Finset.sum_range_reflect]
  have a : ∑ j ∈ range t, ρ ^ ((((t - 1 - j : ℕ) : ℤ) - t).natAbs ^ 2) ≤ ρ / (1-ρ) := by
    refine (Finset.sum_le_sum fun j hj => ?_).trans (geo t)
    have : (((t - 1 - j : ℕ) : ℤ) - t).natAbs = j+1 := by
      have := Finset.mem_range.mp hj; omega
    rw [this]; exact le j
  have c : ∑ j ∈ range n, ρ ^ ((((t + (j+1) : ℕ) : ℤ) - t).natAbs ^ 2) ≤ ρ / (1-ρ) := by
    refine (Finset.sum_le_sum fun j _ => ?_).trans (geo n)
    have : (((t + (j+1) : ℕ) : ℤ) - t).natAbs = j+1 := by omega
    rw [this]; exact le j
  have e : (((t + 0 : ℕ) : ℤ) - t).natAbs = 0 := by omega
  rw [e]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero]
  linarith

/-- A maximal weighted moment with equal exponents throughout B shows in the pooled report. -/
theorem read_tie (hμ : isLaw μ) (hν : isLaw ν) {B : Finset ι} {g : ι → ℕ} {t l : ℕ}
    (hB : ∀ i ∈ B, g i = t) (hl : ∑ i, g i = l) {R θ : ℝ} (hθ : 0 < θ) (hR : 8 * (l:ℝ) + 1 ≤ R)
    (top : ∀ a, ∑ i, a i = l → R ^ squares a * θ ^ (∑ i, a i) * |moment μ ν a| ≤
      R ^ squares g * θ ^ (∑ i, g i) * |moment μ ν g|) :
    2 / 3 * |moment μ ν g| ≤ distance pooled B l μ ν := by
  obtain ⟨x, hx⟩ := exists_count l g hl
  refine le_trans ?_ (read_event B x)
  rw [hx]
  have Rpos : 0 < R := lt_of_lt_of_le (by positivity) hR
  set ρ := R⁻¹ with hρ
  have ρ0 : 0 < ρ := inv_pos.mpr Rpos
  -- the exponents of the split a of the pooled total
  let ext : (ι → ℕ) → ι → ℕ := fun a i => if i ∈ B then a i else g i
  set k := B.card * t with hk
  have sumB : ∑ i ∈ B, g i = k := by rw [Finset.sum_congr rfl hB, Finset.sum_const, smul_eq_mul]
  have expand : ∀ p, mon g (spread B p) =
      ∑ a ∈ piAntidiag B k, (Nat.multinomial B a : ℝ) * mon (ext a) p := by
    intro p
    have split : ∀ f : ι → ℝ, ∏ i, f i = (∏ i ∈ B, f i) * ∏ i ∈ Bᶜ, f i :=
      fun f => (Finset.prod_mul_prod_compl B f).symm
    have h1 : mon g (spread B p) = (∑ i ∈ B, p i) ^ k * ∏ i ∈ Bᶜ, p i ^ g i := by
      unfold mon
      rw [split]
      congr 1
      · rw [← sumB, ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_congr rfl fun i hi => by rw [spread, ite_eq_left hi]
      · exact Finset.prod_congr rfl fun i hi => by
          rw [spread, ite_eq_right (Finset.mem_compl.mp hi)]
    rw [h1, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold mon
    rw [split, mul_assoc]
    congr 2
    · exact Finset.prod_congr rfl fun i hi => by simp only [ext, ite_eq_left hi]
    · exact Finset.prod_congr rfl fun i hi => by
        simp only [ext, ite_eq_right (Finset.mem_compl.mp hi)]
  let a0 : ι → ℕ := fun i => if i ∈ B then t else 0
  have ext0 : ext a0 = g := funext fun i => by
    by_cases hi : i ∈ B
    · simp only [ext, a0, ite_eq_left hi, hB i hi]
    · simp only [ext, ite_eq_right hi]
  have a0mem : a0 ∈ piAntidiag B k := by
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun i hi => by by_contra h; exact hi (ite_eq_right h)⟩
    rw [Finset.sum_congr rfl fun i hi => (ite_eq_left hi : a0 i = t), Finset.sum_const, smul_eq_mul]
  have m0 : Nat.multinomial B a0 = Nat.multinomial B fun _ => t :=
    Nat.multinomial_congr fun i hi => ite_eq_left hi
  have value : gap μ ν (fun p => mon g (spread B p)) =
      ∑ a ∈ piAntidiag B k, (Nat.multinomial B a : ℝ) * moment μ ν (ext a) := by
    simp only [expand]
    refine (gap_sum hμ hν (piAntidiag B k)
      (f := fun a p => (Nat.multinomial B a : ℝ) * mon (ext a) p)
      fun a => continuous_const.mul (mon_continuous _)).trans ?_
    exact Finset.sum_congr rfl fun a _ => gap_mul _ _
  -- the sizes of the other terms
  let away : (ι → ℕ) → ℝ := fun a => ∏ i ∈ B, ρ ^ (((a i : ℤ) - t).natAbs ^ 2)
  have small : ∀ a ∈ piAntidiag B k, |moment μ ν (ext a)| ≤ away a * |moment μ ν g| := by
    intro a ha
    have ha := (Finset.mem_piAntidiag.mp ha).1
    have sums : ∀ f : ι → ℕ, ∑ i, f i = ∑ i ∈ B, f i + ∑ i ∈ Bᶜ, f i :=
      fun f => (Finset.sum_add_sum_compl B f).symm
    have out : ∀ F : ℕ → ℕ, ∑ i ∈ Bᶜ, F (ext a i) = ∑ i ∈ Bᶜ, F (g i) := fun F =>
      Finset.sum_congr rfl fun i hi => by simp only [ext, ite_eq_right (Finset.mem_compl.mp hi)]
    have ins : ∀ F : ℕ → ℕ, ∑ i ∈ B, F (ext a i) = ∑ i ∈ B, F (a i) := fun F =>
      Finset.sum_congr rfl fun i hi => by simp only [ext, ite_eq_left hi]
    have deg : ∑ i, ext a i = l := by
      have i1 := ins id
      have i2 := out id
      simp only [id] at i1 i2
      rw [sums, i1, i2, ha, ← hl, sums g, sumB]
    have sq : squares (ext a) = squares g + ∑ i ∈ B, ((a i : ℤ) - t).natAbs ^ 2 := by
      unfold squares
      rw [sums, sums (fun i => g i ^ 2), ins (· ^ 2), out (· ^ 2)]
      have : ∑ i ∈ B, a i ^ 2 = ∑ i ∈ B, g i ^ 2 + ∑ i ∈ B, ((a i : ℤ) - t).natAbs ^ 2 := by
        rw [Finset.sum_congr rfl fun i hi => show g i ^ 2 = t ^ 2 by rw [hB i hi],
          Finset.sum_const, smul_eq_mul]
        zify at ha ⊢
        simp only [sq_abs, sub_sq]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.sum_mul,
          ← Finset.mul_sum, ha, hk, nsmul_eq_mul]
        push_cast; ring
      omega
    have h := top (ext a) deg
    rw [deg, hl, sq, pow_add] at h
    have h2 : R ^ (∑ i ∈ B, ((a i : ℤ) - t).natAbs ^ 2) * |moment μ ν (ext a)| ≤ |moment μ ν g| := by
      refine le_of_mul_le_mul_left (a := R ^ squares g * θ ^ l) ?_ (by positivity)
      calc _ = _ := by ring
        _ ≤ _ := h
    have h3 : away a = (R ^ (∑ i ∈ B, ((a i : ℤ) - t).natAbs ^ 2))⁻¹ := by
      simp only [away, hρ]
      rw [Finset.prod_pow_eq_pow_sum, inv_pow]
    rw [h3, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    exact h2
  have away0 : away a0 = 1 := Finset.prod_eq_one fun i hi => by simp [a0, hi]
  have total : ∑ a ∈ piAntidiag B k, away a ≤ 4/3 := by
    rcases Nat.eq_zero_or_pos t with h0 | tpos
    · have : piAntidiag B k = {a0} := by
        ext a
        rw [Finset.mem_singleton]
        refine ⟨fun h => ?_, fun h => h ▸ a0mem⟩
        obtain ⟨h1, h2⟩ := Finset.mem_piAntidiag.mp h
        rw [hk, h0, mul_zero] at h1
        funext i
        by_cases hi : i ∈ B
        · simp only [a0, ite_eq_left hi, h0]
          exact (Finset.sum_eq_zero_iff.mp h1) i hi
        · simp only [a0, ite_eq_right hi]
          by_contra h; exact hi (h2 i h)
      rw [this, Finset.sum_singleton, away0]; norm_num
    · have tk : 0 < B.card → t ≤ k := fun h => Nat.le_mul_of_pos_left t h
      have sub : piAntidiag B k ⊆ Fintype.piFinset fun i => if i ∈ B then range (k+1) else {0} := by
        intro a ha
        obtain ⟨h1, h2⟩ := Finset.mem_piAntidiag.mp ha
        rw [Fintype.mem_piFinset]
        intro i
        split_ifs with hi
        · rw [Finset.mem_range, Nat.lt_succ_iff, ← h1]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        · rw [Finset.mem_singleton]; by_contra h; exact hi (h2 i h)
      refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun a _ _ =>
        Finset.prod_nonneg fun i _ => by positivity).trans ?_
      have h1 : ∀ a : ι → ℕ, away a =
          ∏ i, if i ∈ B then ρ ^ (((a i : ℤ) - t).natAbs ^ 2) else 1 := fun a => by
        simp only [away, Finset.prod_ite_mem, Finset.univ_inter]
      simp only [h1]
      rw [← Finset.prod_univ_sum (fun i => if i ∈ B then range (k+1) else {0})
        (fun i d => if i ∈ B then ρ ^ (((d : ℕ) - t : ℤ).natAbs ^ 2) else 1)]
      have lR : 8 * (l:ℝ) ≤ R - 1 := by linarith
      have cardl : B.card ≤ l := by
        rw [← hl]
        calc B.card ≤ B.card * t := Nat.le_mul_of_pos_right _ tpos
          _ = ∑ i ∈ B, g i := sumB.symm
          _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rcases Nat.eq_zero_or_pos B.card with z | cpos
      · rw [Finset.card_eq_zero.mp z]; simp; norm_num
      have lpos : (0:ℝ) < l := by exact_mod_cast lt_of_lt_of_le cpos cardl
      have ρ1 : ρ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have ratio : ρ / (1-ρ) = 1 / (R-1) := by
        rw [hρ]; field_simp
      have one : ∀ i, (∑ d ∈ if i ∈ B then range (k+1) else {0},
          if i ∈ B then ρ ^ (((d : ℕ) - t : ℤ).natAbs ^ 2) else 1) ≤
          Real.exp (if i ∈ B then 1 / (4 * l) else 0) := by
        intro i
        split_ifs with hi
        · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (tk cpos)
          have := two_sided ρ0.le ρ1 t c
          rw [show t + (c+1) = k+1 by omega, ratio] at this
          refine this.trans (le_trans ?_ (Real.add_one_le_exp _))
          have : 1 / (R-1) ≤ 1 / (8 * l) := one_div_le_one_div_of_le (by positivity) lR
          have e : (1:ℝ) / (4 * l) = 2 * (1 / (8 * l)) := by field_simp; norm_num
          rw [e]; linarith
        · simp
      calc _ ≤ ∏ i, Real.exp (if i ∈ B then 1 / (4 * l) else 0) := Finset.prod_le_prod₀
              (fun i _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) fun i _ => one i
        _ = Real.exp (B.card * (1 / (4 * l))) := by
            rw [← Real.exp_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
              nsmul_eq_mul]
        _ ≤ Real.exp (1/4) := by
            refine Real.exp_le_exp.mpr ?_
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (B.card : ℝ) ≤ l := by exact_mod_cast cardl
            linarith
        _ ≤ 4/3 := by
            have h1 := Real.one_sub_le_exp_neg (1/4)
            have h2 : Real.exp (1/4) * Real.exp (-(1/4)) = 1 := by rw [← Real.exp_add]; simp
            nlinarith [Real.exp_pos (1/4)]
  -- the main term wins
  rw [value, ← Finset.add_sum_erase _ _ a0mem, ext0]
  rw [← Finset.add_sum_erase _ _ a0mem, away0] at total
  set N : ℝ := (Nat.multinomial B a0 : ℝ) with hN
  have N1 : 1 ≤ N := by
    rw [hN]; exact_mod_cast Nat.multinomial_pos (s := B) (f := a0)
  have rest : |∑ a ∈ (piAntidiag B k).erase a0, (Nat.multinomial B a : ℝ) * moment μ ν (ext a)| ≤
      N * |moment μ ν g| * (1/3) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ a ∈ (piAntidiag B k).erase a0, N * |moment μ ν g| * away a := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha := Finset.mem_of_mem_erase ha
          rw [abs_mul, Nat.abs_cast, mul_assoc, mul_comm |moment μ ν g|]
          refine mul_le_mul ?_ (small a ha) (abs_nonneg _) (by positivity)
          rw [hN, m0]
          exact_mod_cast multinomial_equal B t a (Finset.mem_piAntidiag.mp ha).1
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h1 := abs_sub_abs_le_abs_sub (N * moment μ ν g)
    (-∑ a ∈ (piAntidiag B k).erase a0, (Nat.multinomial B a : ℝ) * moment μ ν (ext a))
  rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ N)] at h1
  have := abs_nonneg (moment μ ν g)
  nlinarith

end ChangingBlocks
