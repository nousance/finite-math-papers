module

public import Review.MarginGoodProof.Array

@[expose] public section

/-! # The first precision

Both parities on a set of rows separate all characters. When the group is small
compared with the products, orthogonality shows that the array is good. -/

noncomputable section
namespace MarginGood
open Finset MeasureTheory MarginCost
open scoped Real Classical

variable {M r : ℕ} {t : Fin r → ℕ}

lemma pairing_nsmul (k : ℕ) (v z : Grp t) : pairing v (k • z) = k • pairing v z := by
  simp only [pairing, Pi.smul_apply, smul_sum]
  apply sum_congr rfl
  intro l _
  rw [← map_nsmul]
  congr 1
  simp only [nsmul_eq_mul]; ring

lemma killed_max (z : Grp t) {L : ℕ} (hL : ∀ l, t l ≤ L) : (2 ^ L : ℕ) • z = 0 := by
  funext l
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hL l)
  rw [Pi.smul_apply, hd, pow_add, mul_comm, mul_smul, nsmul_eq_mul]
  simp

/-- An element of order two in a cyclic group of dyadic order. -/
lemma order_two {s : ℕ} (x : ZMod (2 ^ s)) (hx : (2 : ℕ) • x = 0) :
    x = 0 ∨ (0 < s ∧ x = ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s))) := by
  have : NeZero (2 ^ s) := ⟨by positivity⟩
  have h : ((2 * x.val : ℕ) : ZMod (2 ^ s)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact hx
  rw [ZMod.natCast_eq_zero_iff] at h
  have lt := x.val_lt
  cases s with
  | zero =>
    left
    have h1 : (2 : ℕ) ^ 0 = 1 := rfl
    rw [← ZMod.natCast_zmod_val x, show x.val = 0 by omega]; simp
  | succ s =>
    obtain ⟨q, hq⟩ := h
    have : q < 2 := by
      by_contra hc
      push Not at hc
      have : 2 ^ (s + 1) * 2 ≤ 2 ^ (s + 1) * q := Nat.mul_le_mul_left _ hc
      omega
    interval_cases q
    · left
      rw [← ZMod.natCast_zmod_val x, show x.val = 0 by omega]; simp
    · right
      refine ⟨by omega, ?_⟩
      rw [← ZMod.natCast_zmod_val x]
      congr 1
      have h2 : 2 * x.val = 2 * 2 ^ s := hq.trans (by ring)
      rw [Nat.add_sub_cancel]
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2

/-- Doubling a nonzero character ends at one of order two. -/
lemma last_double (z : Grp t) (hz : z ≠ 0) {L : ℕ} (hL : ∀ l, t l ≤ L) :
    ∃ k, k < L ∧ ∃ w : Fin r → Bool, (∃ l, w l = true) ∧ (∀ l, w l = true → 0 < t l) ∧
      ∀ l, ((2 ^ k : ℕ) • z) l = if w l then ((2 ^ (t l - 1) : ℕ) : ZMod (2 ^ t l)) else 0 := by
  have ex : ∃ k, (2 ^ k : ℕ) • z = 0 := ⟨L, killed_max z hL⟩
  set m := Nat.find ex with hm
  have h1 : (2 ^ m : ℕ) • z = 0 := Nat.find_spec ex
  have m0 : m ≠ 0 := by
    intro h; rw [h] at h1; simp at h1; exact hz h1
  have h2 : (2 ^ (m - 1) : ℕ) • z ≠ 0 := Nat.find_min ex (by omega)
  have mL : m ≤ L := Nat.find_le (killed_max z hL)
  have h3 : (2 : ℕ) • ((2 ^ (m - 1) : ℕ) • z) = 0 := by
    rw [smul_smul, ← pow_succ', show m - 1 + 1 = m by omega]; exact h1
  have each : ∀ l, _ := fun l => order_two (((2 ^ (m - 1) : ℕ) • z) l) (congrFun h3 l)
  refine ⟨m - 1, by omega, fun l => decide (((2 ^ (m - 1) : ℕ) • z) l ≠ 0), ?_, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    apply h2; funext l
    simpa using hc l
  · intro l hl
    rcases each l with h | h
    · simp only [ne_eq, decide_eq_true_eq] at hl; exact absurd h hl
    · exact h.1
  · intro l
    rcases each l with h | h
    · simp only [h]; simp
    · by_cases h0 : ((2 ^ (m - 1) : ℕ) • z) l = 0
      · simp only [h0]; simp
      · simp only [h0, ne_eq, not_false_eq_true, decide_true, ite_true]; exact h.2

/-- The parity seen by a character of order two. -/
def parity (w : Fin r → Bool) (v : Grp t) : ℕ := ∑ l, if w l then (v l).val else 0

lemma half_period {s : ℕ} (hs : 0 < s) (x : ZMod (2 ^ s)) :
    ZMod.toAddCircle (x * ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s))) = ((x.val / 2 : ℝ) : T) := by
  have : NeZero (2 ^ s) := ⟨by positivity⟩
  have e : x * ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)) = ((x.val * 2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [e, ZMod.toAddCircle_natCast]
  congr 1
  obtain ⟨d, rfl⟩ : ∃ d, s = d + 1 := ⟨s - 1, by omega⟩
  generalize x.val = m
  push_cast
  rw [pow_succ]
  field_simp

lemma pairing_order_two (v : Grp t) (w : Fin r → Bool) (hw : ∀ l, w l = true → 0 < t l) (z : Grp t)
    (hz : ∀ l, z l = if w l then ((2 ^ (t l - 1) : ℕ) : ZMod (2 ^ t l)) else 0) :
    pairing v z = ((parity w v / 2 : ℝ) : T) := by
  unfold pairing parity
  push_cast
  rw [sum_div]
  have : ((∑ l, ((if w l then ((v l).val : ℝ) else 0) / 2) : ℝ) : T) =
      ∑ l, (((if w l then ((v l).val : ℝ) else 0) / 2 : ℝ) : T) :=
    map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _
  rw [this]
  apply sum_congr rfl
  intro l _
  rw [hz l]
  by_cases h : w l
  · simp only [h, ite_true]; exact half_period (hw l h) (v l)
  · simp [h]

lemma parity_norm (a b : ℕ) (ha : a % 2 = 1) (hb : b % 2 = 0) :
    ‖((a / 2 : ℝ) : T) - ((b / 2 : ℝ) : T)‖ = 1 / 2 := by
  have e : ((a / 2 : ℝ) : T) - ((b / 2 : ℝ) : T) = ((1 / 2 : ℝ) : T) := by
    rw [← AddCircle.coe_sub, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨((a / 2 : ℕ) : ℤ) - ((b / 2 : ℕ) : ℤ), ?_⟩
    have h1 : (a : ℝ) = 2 * (a / 2 : ℕ) + 1 := by exact_mod_cast (by omega : a = 2 * (a / 2) + 1)
    have h2 : (b : ℝ) = 2 * (b / 2 : ℕ) := by exact_mod_cast (by omega : b = 2 * (b / 2))
    rw [h1, h2, zsmul_eq_mul, mul_one, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; ring
  rw [e, UnitAddCircle.norm_eq]
  norm_num [round_eq, abs_of_pos]

/-- Both parities of every nonzero word separate the characters. -/
theorem separated_of_parity {L W : ℕ} (hL : ∀ l, t l ≤ L) (I : Finset (Fin M)) (v : Fin M → Grp t)
    (both : ∀ w : Fin r → Bool, (∃ l, w l = true) →
      W ≤ #{i ∈ I | parity w (v i) % 2 = 0} ∧ W ≤ #{i ∈ I | parity w (v i) % 2 = 1}) :
    Separated I (W / (4 * 4 ^ L)) v := by
  intro z hz u
  obtain ⟨k, kL, w, w1, w2, w3⟩ := last_double z hz hL
  have P : ∀ i, (2 ^ k : ℕ) • pairing (v i) z = ((parity w (v i) / 2 : ℝ) : T) := by
    intro i; rw [← pairing_nsmul]; exact pairing_order_two (v i) w w2 _ w3
  -- rows of different parity are far apart
  have far : ∀ i j, parity w (v i) % 2 = 1 → parity w (v j) % 2 = 0 →
      1 / 2 ^ L ≤ ‖pairing (v i) z + u‖ + ‖pairing (v j) z + u‖ := by
    intro i j hi hj
    have h1 := parity_norm _ _ hi hj
    rw [← P, ← P, ← smul_sub] at h1
    have h2 : ‖(2 ^ k : ℕ) • (pairing (v i) z - pairing (v j) z)‖ ≤
        2 ^ k * ‖pairing (v i) z - pairing (v j) z‖ := by
      refine (norm_nsmul_le).trans ?_
      push_cast; rfl
    have h3 : ‖pairing (v i) z - pairing (v j) z‖ ≤
        ‖pairing (v i) z + u‖ + ‖pairing (v j) z + u‖ := by
      have e : pairing (v i) z - pairing (v j) z = (pairing (v i) z + u) - (pairing (v j) z + u) := by abel
      rw [e]; exact norm_sub_le _ _
    rw [h1] at h2
    have h4 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
    refine le_trans ?_ h3
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ (k + 1) * ‖pairing (v i) z - pairing (v j) z‖ := by
      rw [pow_succ]; linarith
    calc (1 : ℝ) ≤ _ := this
      _ ≤ 2 ^ L * ‖pairing (v i) z - pairing (v j) z‖ := by gcongr
      _ = _ := mul_comm _ _
  have large : ∀ J ⊆ I, W ≤ #J → (∀ i ∈ J, 1 / 2 ^ L / 2 ≤ ‖pairing (v i) z + u‖) →
      (W / (4 * 4 ^ L) : ℝ) ≤ ∑ i ∈ I, ‖pairing (v i) z + u‖ ^ 2 := by
    intro J hJ cJ h
    calc (W / (4 * 4 ^ L) : ℝ) ≤ #J * (1 / 2 ^ L / 2 : ℝ) ^ 2 := by
          have : (1 / 2 ^ L / 2 : ℝ) ^ 2 = 1 / (4 * 4 ^ L) := by
            rw [div_pow, div_pow, ← pow_mul, mul_comm L 2, pow_mul]; norm_num; field_simp
          rw [this, mul_one_div]
          gcongr
      _ = ∑ _i ∈ J, (1 / 2 ^ L / 2 : ℝ) ^ 2 := by simp
      _ ≤ ∑ i ∈ J, ‖pairing (v i) z + u‖ ^ 2 := sum_le_sum fun i hi => by
          have := h i hi; gcongr
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hJ fun _ _ _ => sq_nonneg _
  obtain ⟨b0, b1⟩ := both w w1
  by_cases h : ∃ i ∈ I, parity w (v i) % 2 = 1 ∧ ‖pairing (v i) z + u‖ < 1 / 2 ^ L / 2
  · obtain ⟨i, -, hi, small⟩ := h
    apply large _ (filter_subset _ _) b0
    intro j hj
    have := far i j hi (mem_filter.1 hj).2
    linarith
  · push Not at h
    apply large _ (filter_subset _ _) b1
    intro i hi
    exact h i (mem_filter.1 hi).1 (mem_filter.1 hi).2

/-! ## Goodness from orthogonality -/

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_eq_one {x : T} (h : e x = 1) : x = 0 := by
  apply AddCircle.injective_toCircle one_ne_zero
  rw [AddCircle.toCircle_zero]
  exact Subtype.ext h

lemma e_neg (x : T) : e (-x) = (e x)⁻¹ := by simp [e, AddCircle.toCircle_neg]

lemma e_sum {ι : Type*} (s : Finset ι) (f : ι → T) : e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [e_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, e_add, ih]

/-- Orthogonality of the characters of the group. -/
lemma sum_characters (v : Grp t) :
    ∑ z : Grp t, e (pairing v z) = if v = 0 then (Fintype.card (Grp t) : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp [pairing, e_zero]
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h
  set z₀ : Grp t := Pi.single l 1 with hz
  have val : pairing v z₀ = ZMod.toAddCircle (v l) := by
    unfold pairing
    rw [sum_eq_single l]
    · simp [hz]
    · intro j _ hj; simp [hz, Pi.single_eq_of_ne hj]
    · simp
  have ne : e (pairing v z₀) ≠ 1 := by
    intro h1
    have := e_eq_one h1
    rw [val, ZMod.toAddCircle_eq_zero] at this
    exact hl this
  have shift : ∑ z : Grp t, e (pairing v z) = e (pairing v z₀) * ∑ z : Grp t, e (pairing v z) := by
    refine (Equiv.sum_comp (Equiv.addRight z₀) (fun z => e (pairing v z))).symm.trans ?_
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    have : pairing v (z + z₀) = pairing v z + pairing v z₀ := by
      simp [pairing, mul_add, sum_add_distrib]
    simp only [Equiv.coe_addRight, this, e_add, mul_comm]
  have : (1 - e (pairing v z₀)) * ∑ z : Grp t, e (pairing v z) = 0 := by linear_combination shift
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ne.symm)

/-- The probability that a column of independent bits misses an event. -/
def miss (p : ℝ) (E : (Fin M → Bool) → Prop) : ℝ :=
  ∑ c : Fin M → Bool, if E c then 0 else ∏ i, (if c i then p else 1 - p)

lemma pairing_pick (v : Fin M → Grp t) (c : Fin M → Bool) (z : Grp t) :
    pairing (pick v c) z = ∑ i, if c i then pairing (v i) z else 0 := by
  unfold pick
  have : ∀ s : Finset (Fin M), pairing (∑ i ∈ s, if c i then v i else 0) z =
      ∑ i ∈ s, if c i then pairing (v i) z else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [pairing]
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, pairing_add_left, ih]
      congr 1
      cases c a <;> simp [pairing]
  exact this univ

/-- Without the event the transform is an average over all characters. -/
lemma transform_characters (p : ℝ) (v : Fin M → Grp t) (ω : Grp t) (y : Fin M → T) :
    (Fintype.card (Grp t) : ℂ) * transform (law p (fun _ => True) v ω) y =
      ∑ z : Grp t, e (-pairing ω z) *
        ∏ i, (((1 - p : ℝ) : ℂ) + (p : ℂ) * e (y i + pairing (v i) z)) := by
  have rhs : ∀ z : Grp t, e (-pairing ω z) *
      ∏ i, (((1 - p : ℝ) : ℂ) + (p : ℂ) * e (y i + pairing (v i) z)) =
      ∑ c : Fin M → Bool, ((∏ i, (if c i then p else 1 - p) : ℝ) : ℂ) *
        (∏ i, (if c i then e (y i) else 1)) * e (pairing (pick v c - ω) z) := by
    intro z
    rw [← transform_bits p (fun i => y i + pairing (v i) z)]
    unfold transform
    rw [mul_sum]
    apply sum_congr rfl
    intro c _
    have h1 : pairing (pick v c - ω) z = (∑ i, if c i then pairing (v i) z else 0) + -pairing ω z := by
      have : pairing (pick v c) z = pairing (pick v c - ω) z + pairing ω z := by
        rw [← pairing_add_left, sub_add_cancel]
      rw [← pairing_pick, this]; abel
    have h2 : ∏ i, (if c i then e (y i + pairing (v i) z) else 1) =
        (∏ i, (if c i then e (y i) else 1)) * e (∑ i, if c i then pairing (v i) z else 0) := by
      rw [e_sum, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      cases c i <;> simp [e_add, e_zero]
    rw [h1, h2, e_add]; ring
  simp_rw [rhs]
  rw [sum_comm]
  unfold transform
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  rw [← mul_sum, sum_characters]
  unfold law
  by_cases h : pick v c = ω
  · simp [h]; ring
  · simp [h, sub_eq_zero]

lemma bits_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (c : Fin M → Bool) :
    0 ≤ ∏ i, (if c i then p else 1 - p) :=
  prod_nonneg fun i _ => by split_ifs <;> linarith

/-- Dropping the event costs at most its complementary probability. -/
lemma transform_drop {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (E : (Fin M → Bool) → Prop)
    (v : Fin M → Grp t) (ω : Grp t) (y : Fin M → T) :
    ‖transform (law p E v ω) y‖ ≤ ‖transform (law p (fun _ => True) v ω) y‖ + miss p E := by
  have d : transform (law p E v ω) y = transform (law p (fun _ => True) v ω) y -
      transform (law p (fun c => ¬ E c) v ω) y := by
    unfold transform
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro c _
    unfold law
    by_cases h : E c <;> by_cases h' : pick v c = ω <;> simp [h, h']
  rw [d]
  refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  unfold transform miss
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
  have b := bits_nonneg hp hp1 c
  have u : ‖∏ i, (if c i then e (y i) else 1)‖ = 1 := by
    rw [norm_prod]
    apply prod_eq_one
    intro i _
    cases c i <;> simp [e_norm]
  rw [norm_mul, u, mul_one, Complex.norm_real, Real.norm_eq_abs]
  unfold law
  by_cases h : E c <;> by_cases h' : pick v c = ω <;> simp [h, h', abs_of_nonneg b, b]

/-- Separation gives goodness when the group is small. -/
theorem good_of_separated {p b' S : ℝ} (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b')
    {I : Finset (Fin M)} {v : Fin M → Grp t} (sep : Separated I S v)
    (big : -Real.log b' * 4 < 8 * (p * (1 - p)) * S) (E : (Fin M → Bool) → Prop) :
    Good p E (Fintype.card (Grp t) * b' + Fintype.card (Grp t) * miss p E) v := by
  intro y ω
  set g : ℝ := (Fintype.card (Grp t) : ℝ) with hg
  have g0 : 0 ≤ g := Nat.cast_nonneg _
  obtain ⟨z₀, hz⟩ : ∃ z₀ : Grp t, ∀ z, z ≠ z₀ → ∏ i, K p (y i + pairing (v i) z) ≤ b' := by
    by_cases h : ∃ z, b' < ∏ i, K p (y i + pairing (v i) z)
    · obtain ⟨z₀, h0⟩ := h
      refine ⟨z₀, fun z hne => not_lt.1 fun h => ?_⟩
      refine one_large (S := S) hp hp1 hb (fun i => pairing (v i) z) (fun i => pairing (v i) z₀) ?_ big
        y 0 0 (by simpa using h) (by simpa using h0)
      intro s
      refine (sep (z - z₀) (sub_ne_zero.2 hne) s).trans ?_
      simp only [pairing_sub]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    · push Not at h
      exact ⟨0, fun z _ => h z⟩
  refine ⟨z₀, ?_⟩
  have main : g * ‖transform (law p (fun _ => True) v ω) y‖ ≤
      ∏ i, K p (y i + pairing (v i) z₀) + g * b' := by
    have e1 : g * ‖transform (law p (fun _ => True) v ω) y‖ =
        ‖(Fintype.card (Grp t) : ℂ) * transform (law p (fun _ => True) v ω) y‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [e1, transform_characters]
    calc _ ≤ ∑ z : Grp t, ∏ i, K p (y i + pairing (v i) z) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
          rw [norm_mul, e_norm, one_mul, norm_prod]
          rfl
      _ ≤ ∑ z : Grp t, ((if z = z₀ then ∏ i, K p (y i + pairing (v i) z₀) else 0) + b') := by
          apply sum_le_sum
          intro z _
          split_ifs with h
          · subst h; linarith
          · have := hz z h; linarith
      _ = _ := by rw [sum_add_distrib]; simp [hg]
  have := mul_le_mul_of_nonneg_left (transform_drop hp.le hp1.le E v ω y) g0
  linarith

end MarginGood
