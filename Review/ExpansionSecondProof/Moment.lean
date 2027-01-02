module

public import Review.ExpansionSecondProof.Lazy
public import Review.ExpansionSecondProof.Laws
public import Review.ExpansionSecondProof.Asym
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-! # Tuples of frequencies and their joint average -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight)

variable {q : ℕ} [NeZero q]

/-- The common bound for the modulus of one factor, at the doubled frequency. -/
def fm (t : ZMod q) : ℝ := Real.sqrt (1 - 0.98 * sn t)

theorem fm_nonneg (t : ZMod q) : 0 ≤ fm t := Real.sqrt_nonneg _

theorem fm_sq (t : ZMod q) : fm t ^ 2 = 1 - 0.98 * sn t :=
  Real.sq_sqrt (by linarith [sn_le_one t])

theorem fm_le_one (t : ZMod q) : fm t ≤ 1 := by
  unfold fm
  exact Real.sqrt_le_one.mpr (by linarith [sn_nonneg t])

theorem fm_pow_le (t : ZMod q) (k : ℕ) : fm t ^ k ≤ Real.exp (-(0.49 * k * sn t)) := by
  have h : fm t ≤ Real.exp (-(0.49 * sn t)) := by
    apply le_of_sq_le_sq _ (Real.exp_pos _).le
    rw [fm_sq, ← Real.exp_natCast_mul]
    have := Real.add_one_le_exp (((2:ℕ):ℝ) * -(0.49 * sn t))
    push_cast at this ⊢
    linarith
  calc fm t ^ k ≤ Real.exp (-(0.49 * sn t)) ^ k := pow_le_pow_left₀ (fm_nonneg t) h k
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- The joint average over a uniform residue. -/
def joint {k : ℕ} (g : Fin k → ZMod q) : ℝ := (∑ x : ZMod q, ∏ j, fm (x * g j)) / q

theorem joint_nonneg {k : ℕ} (g : Fin k → ZMod q) : 0 ≤ joint g :=
  div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun _ _ => fm_nonneg _) (Nat.cast_nonneg q)

/-! ## Independent sets of frequencies -/

/-- A word with letters 0, 1, −1 supported on S. -/
def Small {k : ℕ} (S : Finset (Fin k)) (y : Fin k → Fin 5) : Prop :=
  (∀ j, y j = 0 ∨ y j = 1 ∨ y j = 2) ∧ ∀ j ∉ S, y j = 0

/-- No nontrivial signed relation between the frequencies in S. -/
def Dis {k : ℕ} (g : Fin k → ZMod q) (S : Finset (Fin k)) : Prop :=
  ∀ y, Small S y → test g y = 0 → y = 0

theorem dis_empty {k : ℕ} (g : Fin k → ZMod q) : Dis g ∅ :=
  fun y hy _ => funext fun j => hy.2 j (notMem_empty j)

/-- A largest independent set. -/
theorem exists_dis {k : ℕ} (g : Fin k → ZMod q) :
    ∃ S, Dis g S ∧ ∀ T, Dis g T → T.card ≤ S.card := by
  have h : (univ.filter fun S => Dis g S).Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, dis_empty g⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image _ Finset.card h
  exact ⟨S, (mem_filter.mp hS).2, fun T hT => hmax T (mem_filter.mpr ⟨mem_univ _, hT⟩)⟩

def flip : Fin 5 → Fin 5 := ![0, 2, 1, 4, 3]

theorem val_flip (a : Fin 5) : val (flip a) = -val a := by fin_cases a <;> simp [val, flip]

/-- Every frequency is a signed sum of those in a largest independent set. -/
theorem exists_word {k : ℕ} {g : Fin k → ZMod q} {S : Finset (Fin k)} (hS : Dis g S)
    (hmax : ∀ T, Dis g T → T.card ≤ S.card) (j : Fin k) :
    ∃ z, (∀ i ∉ S, z i = 0) ∧ g j = test g z := by
  by_cases hj : j ∈ S
  · refine ⟨fun i => if i = j then 1 else 0, fun i hi => ite_eq_right fun (h : i = j) => hi (h ▸ hj), ?_⟩
    unfold test
    rw [sum_eq_single j (fun i _ hi => by simp [hi, val]) (by simp)]
    simp [val]
  · have hnot : ¬ Dis g (insert j S) := fun h => by
      have := hmax _ h
      rw [card_insert_of_notMem hj] at this
      omega
    unfold Dis at hnot
    push Not at hnot
    obtain ⟨y, ⟨hy, hy'⟩, hty, hy0⟩ := hnot
    have hyj : y j ≠ 0 := by
      intro h
      apply hy0
      refine hS y ⟨hy, fun i hi => ?_⟩ hty
      by_cases hij : i = j
      · rw [hij, h]
      · exact hy' i (by simp [hij, hi])
    have hsplit : g j * (val (y j) : ZMod q) + ∑ i ∈ univ.erase j, g i * (val (y i) : ZMod q) = 0 := by
      rw [add_sum_erase _ (fun i => g i * (val (y i) : ZMod q)) (mem_univ j)]; exact hty
    have hoff : ∀ i, i ∉ S → i ≠ j → y i = 0 := fun i hi hij => hy' i (by simp [hij, hi])
    rcases (hy j).resolve_left hyj with h1 | h1
    · refine ⟨fun i => if i = j then 0 else flip (y i), fun i hi => ?_, ?_⟩
      · by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ite_false, hoff i hi hij]; rfl
      · unfold test
        rw [← add_sum_erase _ _ (mem_univ j)]
        rw [h1] at hsplit
        have h₁ : ∑ i ∈ univ.erase j, g i * (val (if i = j then 0 else flip (y i)) : ZMod q) =
            -∑ i ∈ univ.erase j, g i * (val (y i) : ZMod q) := by
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun i hi => ?_
          rw [ite_eq_right (ne_of_mem_erase hi), val_flip]
          push_cast; ring
        rw [h₁]
        simp only [ite_true]
        have h₂ : ((val 0 : ℤ) : ZMod q) = 0 := by simp [val]
        have h₃ : ((val 1 : ℤ) : ZMod q) = 1 := by simp [val]
        rw [h₂]; rw [h₃] at hsplit
        linear_combination hsplit
    · refine ⟨fun i => if i = j then 0 else y i, fun i hi => ?_, ?_⟩
      · by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ite_false, hoff i hi hij]
      · unfold test
        rw [← add_sum_erase _ _ (mem_univ j)]
        rw [h1] at hsplit
        have h₁ : ∑ i ∈ univ.erase j, g i * (val (if i = j then 0 else y i) : ZMod q) =
            ∑ i ∈ univ.erase j, g i * (val (y i) : ZMod q) := by
          refine sum_congr rfl fun i hi => ?_
          rw [ite_eq_right (ne_of_mem_erase hi)]
        rw [h₁]
        simp only [ite_true]
        have h₂ : ((val 0 : ℤ) : ZMod q) = 0 := by simp [val]
        have h₃ : ((val 2 : ℤ) : ZMod q) = -1 := by simp [val]
        rw [h₂]; rw [h₃] at hsplit
        linear_combination -hsplit

/-- The chosen independent set of a tuple. -/
def core {k : ℕ} (g : Fin k → ZMod q) : Finset (Fin k) := (exists_dis g).choose

theorem core_dis {k : ℕ} (g : Fin k → ZMod q) : Dis g (core g) := (exists_dis g).choose_spec.1

/-- The number of tuples with a given core. -/
theorem card_core_le {k : ℕ} (S : Finset (Fin k)) :
    (univ.filter fun g : Fin k → ZMod q => core g = S).card ≤ (5^k)^k * q ^ S.card := by
  have hz (g : Fin k → ZMod q) : ∃ Z : Fin k → Fin k → Fin 5, core g = S →
      (∀ j, ∀ i ∉ S, Z j i = 0) ∧ ∀ j, g j = test g (Z j) := by
    by_cases h : core g = S
    · have h₁ := (exists_dis g).choose_spec
      change Dis g (core g) ∧ ∀ T, Dis g T → T.card ≤ (core g).card at h₁
      rw [h] at h₁
      choose Z hZ hZ' using exists_word h₁.1 h₁.2
      exact ⟨Z, fun _ => ⟨hZ, hZ'⟩⟩
    · exact ⟨fun _ _ => 0, fun h' => absurd h' h⟩
  choose Z hZ using hz
  calc _ ≤ (univ : Finset ((Fin k → Fin k → Fin 5) × (S → ZMod q))).card := by
        refine card_le_card_of_injOn (fun g => (Z g, fun i => g i)) (fun _ _ => mem_univ _) ?_
        intro g hg g' hg' he
        obtain ⟨h₁, h₂⟩ := hZ g (mem_filter.mp hg).2
        obtain ⟨h₁', h₂'⟩ := hZ g' (mem_filter.mp hg').2
        have e₁ : Z g = Z g' := congrArg Prod.fst he
        have e₂ := congrArg Prod.snd he
        funext j
        rw [h₂ j, h₂' j, ← e₁]
        unfold test
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ S
        · have : g i = g' i := congrFun e₂ ⟨i, hi⟩
          rw [this]
        · rw [h₁ j i hi]; simp [val]
    _ = _ := by
        rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, ZMod.card, Fintype.card_coe]

theorem log_051 : (0.51 : ℝ) ≤ Real.exp (-0.673) := by
  have h₁ : (0.51 : ℝ) = Real.exp (-Real.log 2) * 1.02 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have h₂ : (1.02 : ℝ) ≤ Real.exp 0.02 := by
    have := Real.add_one_le_exp (0.02 : ℝ); norm_num at this ⊢; linarith
  rw [h₁]
  calc Real.exp (-Real.log 2) * 1.02 ≤ Real.exp (-Real.log 2) * Real.exp 0.02 :=
        mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le
    _ = Real.exp (-Real.log 2 + 0.02) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by
        have := Real.log_two_gt_d9; norm_num at this ⊢; linarith)

/-- Independent frequencies give decay by the size of the core. -/
theorem joint_le_core {k : ℕ} (g : Fin k → ZMod q) {S : Finset (Fin k)} (hS : Dis g S) :
    joint g ≤ Real.exp (-(0.3365 * S.card)) := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  have hL := lazyProb_eq (0.98 : ℝ) (fun j : S => g j)
  have hP : lazyProb (0.98 : ℝ) (fun j : S => g j) ≤ 0.51 ^ S.card := by
    unfold lazyProb
    rw [← sum_ite_eq_mass]
    have hzero : ∀ y : S → Fin 5, y ≠ 0 →
        (if test (fun j : S => g j) y = 0 then weight (fun _ : S => lazy 0.98) y else 0) = 0 := by
      intro y hy
      by_cases ht : test (fun j : S => g j) y = 0
      swap
      · exact ite_eq_right ht
      rw [ite_eq_left ht]
      by_contra hw
      have hlet (j : S) : y j = 0 ∨ y j = 1 ∨ y j = 2 := by
        by_contra hc
        apply hw
        apply prod_eq_zero (mem_univ j)
        generalize y j = a at hc
        revert hc
        fin_cases a <;> simp [lazy]
      apply hy
      have h₁ := hS (fun j => if h : j ∈ S then y ⟨j, h⟩ else 0) ⟨fun j => ?_, fun j hj => ?_⟩ ?_
      · funext j
        have := congrFun h₁ j
        simpa using this
      · dsimp only
        split
        · exact hlet _
        · exact Or.inl rfl
      · exact dite_eq_right hj
      · unfold test at ht ⊢
        rw [← ht, ← sum_subset (subset_univ S) fun j _ hj => by dsimp only; rw [dite_eq_right hj]; simp [val]]
        rw [← sum_coe_sort S]
        refine sum_congr rfl fun j _ => ?_
        dsimp only
        rw [dite_eq_left j.2]
    have h0 : test (fun j : S => g j) 0 = 0 := by simp [test, val]
    refine ((sum_eq_single 0 (fun y _ hy => hzero y hy) fun h => absurd (mem_univ _) h).trans
      (ite_eq_left h0)).trans_le ?_
    unfold weight
    apply le_of_eq
    simp only [Pi.zero_apply, prod_const, card_univ, Fintype.card_coe]
    congr 1
    norm_num [lazy]
  have hCS : (∑ x : ZMod q, ∏ j, fm (x * g j)) ^ 2 ≤
      q * ∑ x : ZMod q, ∏ j : S, (1 - 0.98 * sn (x * g j)) := by
    have h₁ := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod q)) (fun _ => (1:ℝ))
      (fun x => ∏ j, fm (x * g j))
    simp only [one_mul, one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h₁
    refine h₁.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) hq₀.le)
    have h₂ : ∏ j, fm (x * g j) ≤ ∏ j ∈ S, fm (x * g j) := by
      rw [← prod_mul_prod_compl S]
      exact mul_le_of_le_one_right (prod_nonneg fun _ _ => fm_nonneg _)
        (prod_le_one₀ (fun _ _ => fm_nonneg _) fun _ _ => fm_le_one _)
    calc (∏ j, fm (x * g j)) ^ 2 ≤ (∏ j ∈ S, fm (x * g j)) ^ 2 :=
          pow_le_pow_left₀ (prod_nonneg fun _ _ => fm_nonneg _) h₂ 2
      _ = ∏ j ∈ S, (1 - 0.98 * sn (x * g j)) := by
          rw [← prod_pow]; exact prod_congr rfl fun j _ => fm_sq _
      _ = _ := (prod_coe_sort S fun j => 1 - 0.98 * sn (x * g j)).symm
  rw [← hL] at hCS
  calc joint g ^ 2 = (∑ x : ZMod q, ∏ j, fm (x * g j)) ^ 2 / (q:ℝ)^2 := by
        unfold joint; rw [div_pow]
    _ ≤ (q * (q * lazyProb (0.98 : ℝ) (fun j : S => g j))) / (q:ℝ)^2 :=
        div_le_div_of_nonneg_right hCS (by positivity)
    _ = lazyProb (0.98 : ℝ) (fun j : S => g j) := by field_simp
    _ ≤ 0.51 ^ S.card := hP
    _ ≤ Real.exp (-0.673) ^ S.card := pow_le_pow_left₀ (by norm_num) log_051 _
    _ = Real.exp (-(0.3365 * S.card)) ^ 2 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; push_cast; ring

/-! ## Frequencies of large order -/

theorem sn_scale' (d n : ℕ) [NeZero n] [NeZero (d * n)] (k : ℤ) :
    sn (((d : ℤ) * k : ℤ) : ZMod (d * n)) = sn ((k : ℤ) : ZMod n) := by
  unfold sn
  congr 3
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  have h : ((d * n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (d * n)
  push_cast at h ⊢
  have hd : (d : ℂ) ≠ 0 := left_ne_zero_of_mul h
  have hQ : (n : ℂ) ≠ 0 := right_ne_zero_of_mul h
  congr 1
  field_simp

/-- The average of one power over a uniform residue. -/
theorem power_average_le (g : ZMod q) {k : ℕ} (hk : 0 < k) :
    ∑ x : ZMod q, fm (x * g) ^ k ≤ q * (1 / addOrderOf g + 2 / Real.sqrt (0.49 * k)) := by
  -- the residue x*g runs over the multiples of q/n, with n the order
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  set n := addOrderOf g with hn
  have hn₀ : 0 < n := addOrderOf_pos g
  have : NeZero n := ⟨hn₀.ne'⟩
  have hdq : n ∣ q := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨d, hd⟩ := hdq
  have hd₀ : d ≠ 0 := by rintro rfl; exact NeZero.ne q (by rw [hd, mul_zero])
  have : NeZero d := ⟨hd₀⟩
  -- g = d a with a a unit modulo n
  obtain ⟨a, ha⟩ : d ∣ g.val := by
    have h₁ : q ∣ n * g.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      have := addOrderOf_nsmul_eq_zero g
      rwa [nsmul_eq_mul] at this
    exact Nat.dvd_of_mul_dvd_mul_left hn₀ ((dvd_of_eq hd.symm).trans h₁)
  have hga : g = ((d * a : ℕ) : ZMod q) := by rw [← ha, ZMod.natCast_zmod_val]
  have hcop : Nat.Coprime a n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set e := Nat.gcd a n
    have he₀ : 0 < e := Nat.gcd_pos_of_pos_right _ hn₀
    obtain ⟨a', ha'⟩ : e ∣ a := Nat.gcd_dvd_left _ _
    obtain ⟨n', hn'⟩ : e ∣ n := Nat.gcd_dvd_right _ _
    have h₁ : n' • g = 0 := by
      rw [hga, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      refine ⟨a', ?_⟩
      rw [hd]
      calc n' * (d * a) = n' * (d * (e * a')) := by rw [← ha']
        _ = (e * n') * d * a' := by ring
        _ = _ := by rw [← hn']
    have h₂ : n ∣ n' := addOrderOf_dvd_of_nsmul_eq_zero h₁
    have hn'₀ : 0 < n' := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hn'; omega)
    have h₃ := Nat.le_of_dvd hn'₀ h₂
    have h₄ : e * n' ≤ 1 * n' := by rw [← hn', one_mul]; exact h₃
    have := Nat.le_of_mul_le_mul_right h₄ hn'₀
    omega
  -- evaluate the factor modulo n
  have hval (x : ZMod q) : sn (x * g) = sn (((x.val : ℕ) : ZMod n) * (a : ZMod n)) := by
    have hqe : q = d * n := by rw [hd, mul_comm]
    have h₁ : x * g = ((((d : ℤ) * ((x.val * a : ℕ) : ℤ) : ℤ)) : ZMod q) := by
      conv_lhs => rw [hga, ← ZMod.natCast_zmod_val x]
      push_cast; ring
    have key : ∀ (Q : ℕ) [NeZero Q], Q = d * n → ∀ z : ℤ,
        sn (((d : ℤ) * z : ℤ) : ZMod Q) = sn ((z : ℤ) : ZMod n) := by
      rintro Q hQ rfl z
      exact sn_scale' d n z
    rw [h₁, key q hqe]
    congr 1
    push_cast; rfl
  -- each residue modulo n is hit d times
  have hfib (y : ZMod n) : (univ.filter fun x : ZMod q => ((x.val : ℕ) : ZMod n) = y).card ≤ d := by
    calc _ ≤ (range d).card := by
          refine card_le_card_of_injOn (fun x => x.val / n) ?_ ?_
          · intro x _
            rw [mem_coe, mem_range]
            apply Nat.div_lt_of_lt_mul
            rw [← hd]; exact ZMod.val_lt x
          · intro x hx x' hx' he
            have hx := (mem_filter.mp hx).2
            have hx' := (mem_filter.mp hx').2
            have hmod : x.val % n = x'.val % n := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (hx.trans hx'.symm)
            apply ZMod.val_injective q
            dsimp only at he
            rw [← Nat.div_add_mod x.val n, ← Nat.div_add_mod x'.val n, he, hmod]
      _ = d := card_range d
  have hunit : IsUnit (a : ZMod n) := (ZMod.isUnit_iff_coprime a n).mpr hcop
  have hc : (0:ℝ) < 0.49 * k := by positivity
  let F : ZMod n → ℝ := fun y => Real.exp (-(0.49 * k * sn (y * (a : ZMod n))))
  calc ∑ x : ZMod q, fm (x * g) ^ k ≤ ∑ x : ZMod q, F ((x.val : ℕ) : ZMod n) :=
        sum_le_sum fun x _ => by
          refine (fm_pow_le _ k).trans_eq ?_
          rw [hval x]
    _ = ∑ y : ZMod n, ∑ x ∈ univ.filter (fun x : ZMod q => ((x.val : ℕ) : ZMod n) = y),
          F ((x.val : ℕ) : ZMod n) := (sum_fiberwise _ _ _).symm
    _ ≤ ∑ y : ZMod n, d * F y := by
        refine sum_le_sum fun y _ => ?_
        rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib y) (Real.exp_pos _).le
    _ = d * ∑ y : ZMod n, Real.exp (-(0.49 * k * sn y)) := by
        rw [← mul_sum]
        congr 1
        exact Equiv.sum_comp (Units.mulRight hunit.unit) (fun y => Real.exp (-(0.49 * k * sn y)))
    _ ≤ d * (1 + 2 * n / Real.sqrt (0.49 * k)) :=
        mul_le_mul_of_nonneg_left (theta_le hc) (Nat.cast_nonneg d)
    _ = _ := by
        have h₁ : (q : ℝ) = n * d := by exact_mod_cast hd
        have h₂ : (n : ℝ) ≠ 0 := by exact_mod_cast hn₀.ne'
        rw [h₁]
        field_simp

/-- The bound for tuples whose frequencies have large orders. -/
theorem joint_le_order {k K : ℕ} (hk : 0 < k) (hK : 0 < K) (g : Fin k → ZMod q)
    (hg : ∀ j, K ≤ addOrderOf (g j)) : joint g ≤ 1 / K + 2 / Real.sqrt (0.49 * k) := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  unfold joint
  rw [div_le_iff₀ hq₀]
  have hamgm (x : ZMod q) : ∏ j, fm (x * g j) ≤ ∑ j, 1 / (k:ℝ) * fm (x * g j) ^ k := by
    have h := Real.geom_mean_le_arith_mean_weighted (univ : Finset (Fin k)) (fun _ => 1 / (k:ℝ))
      (fun j => fm (x * g j) ^ k) (fun _ _ => by positivity) (by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
      (fun j _ => pow_nonneg (fm_nonneg _) k)
    refine le_trans (le_of_eq ?_) h
    refine prod_congr rfl fun j _ => ?_
    rw [one_div, Real.pow_rpow_inv_natCast (fm_nonneg _) hk.ne']
  calc ∑ x : ZMod q, ∏ j, fm (x * g j) ≤ ∑ x : ZMod q, ∑ j, 1 / (k:ℝ) * fm (x * g j) ^ k :=
        sum_le_sum fun x _ => hamgm x
    _ = ∑ j, 1 / (k:ℝ) * ∑ x : ZMod q, fm (x * g j) ^ k := by
        rw [sum_comm]; exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
    _ ≤ ∑ _j : Fin k, 1 / (k:ℝ) * (q * (1 / K + 2 / Real.sqrt (0.49 * k))) := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (power_average_le (g j) hk).trans (mul_le_mul_of_nonneg_left ?_ hq₀.le)
        have : 1 / (addOrderOf (g j) : ℝ) ≤ 1 / K :=
          one_div_le_one_div_of_le (by exact_mod_cast hK) (by exact_mod_cast hg j)
        linarith
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

end FiniteMath.SecondTerm
end
