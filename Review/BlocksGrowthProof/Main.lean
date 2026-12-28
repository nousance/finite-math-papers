module

public import Review.BlocksErrorProof.Main
public import FiniteMath.ChangingBlocks.Pairs

set_option linter.unusedSectionVars false
@[expose] public section

/-! # A lower bound for the constants in long groups -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]

/-! ## Relative frequencies -/

/-- Probability of an event for one type. -/
def pointChance {n : ℕ} (p : ι → ℝ) (E : Finset (Fin n → ι)) : ℝ := ∑ x ∈ E, ∏ j, p (x j)

theorem sum_sequences {p : ι → ℝ} (hp : p ∈ simplex ι) (n : ℕ) :
    ∑ x : Fin n → ι, ∏ j, p (x j) = 1 := by
  have := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset ι)) (fun _ i => p i)
  rw [Fintype.piFinset_univ] at this
  rw [← this, hp.2, Finset.prod_const_one]

theorem count_cons {n : ℕ} (i : ι) (x : Fin n → ι) (k : ι) :
    count (Fin.cons i x : Fin (n+1) → ι) k = (if i = k then 1 else 0) + count x k := by
  unfold count
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- The variance of a count. -/
theorem variance {p : ι → ℝ} (hp : p ∈ simplex ι) (k : ι) (n : ℕ) :
    ∑ x : Fin n → ι, (∏ j, p (x j)) * ((count x k : ℝ) - n * p k) ^ 2 = n * (p k - p k ^ 2) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n+1) => ι).sum_comp, Fintype.sum_prod_type_right]
    have ind : ∀ c : ℝ, ∑ i, p i * ((if i = k then (1:ℝ) else 0) - p k) * c = 0 := by
      intro c
      rw [← Finset.sum_mul]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2]
      simp
    have sq2 : ∑ i, p i * ((if i = k then (1:ℝ) else 0) - p k) ^ 2 = p k - p k ^ 2 := by
      have : ∀ i, p i * ((if i = k then (1:ℝ) else 0) - p k) ^ 2 =
          (if i = k then p i * (1 - 2 * p k) else 0) + p i * p k ^ 2 := by
        intro i; split_ifs <;> ring
      simp only [this]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp.2]
      simp; ring
    have each : ∀ x : Fin n → ι, ∑ i, (∏ j, p ((Fin.consEquiv fun _ : Fin (n+1) => ι) (i, x) j)) *
        ((count ((Fin.consEquiv fun _ : Fin (n+1) => ι) (i, x)) k : ℝ) - (n+1 : ℕ) * p k) ^ 2 =
        (∏ j, p (x j)) * (p k - p k ^ 2) + (∏ j, p (x j)) * ((count x k : ℝ) - n * p k) ^ 2 := by
      intro x
      set b := (count x k : ℝ) - n * p k with hb
      set P := ∏ j, p (x j) with hP
      have term : ∀ i, (∏ j, p ((Fin.consEquiv fun _ : Fin (n+1) => ι) (i, x) j)) *
          ((count ((Fin.consEquiv fun _ : Fin (n+1) => ι) (i, x)) k : ℝ) - (n+1 : ℕ) * p k) ^ 2 =
          P * (p i * ((if i = k then (1:ℝ) else 0) - p k) ^ 2) +
            p i * ((if i = k then (1:ℝ) else 0) - p k) * (2 * b * P) + p i * (P * b ^ 2) := by
        intro i
        have h1 : (Fin.consEquiv fun _ : Fin (n+1) => ι) (i, x) = Fin.cons i x := rfl
        rw [h1, count_cons, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← hP]
        have : (((if i = k then 1 else 0) + count x k : ℕ) : ℝ) - (n+1 : ℕ) * p k =
            ((if i = k then (1:ℝ) else 0) - p k) + b := by
          rw [hb]; push_cast; ring
        rw [this]; ring
      simp only [term]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sq2, ind,
        ← Finset.sum_mul, hp.2]
      ring
    simp only [each]
    rw [Finset.sum_add_distrib, ih, ← Finset.sum_mul, sum_sequences hp]
    push_cast; ring

/-- Squared distance of the relative frequencies from a type. -/
def miss {n : ℕ} (x : Fin n → ι) (p : ι → ℝ) : ℝ := ∑ k, ((count x k : ℝ) / n - p k) ^ 2

theorem mean_miss {p : ι → ℝ} (hp : p ∈ simplex ι) {n : ℕ} (hn : 0 < n) :
    ∑ x : Fin n → ι, (∏ j, p (x j)) * miss x p ≤ 1 / n := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have e : ∑ x : Fin n → ι, (∏ j, p (x j)) * miss x p = ∑ k, (p k - p k ^ 2) / n := by
    unfold miss
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := variance hp k n
    have h2 : ∀ x : Fin n → ι, (∏ j, p (x j)) * ((count x k : ℝ) / n - p k) ^ 2 =
        (∏ j, p (x j)) * ((count x k : ℝ) - n * p k) ^ 2 * (1 / (n:ℝ) ^ 2) := by
      intro x; field_simp
    simp only [h2]
    rw [← Finset.sum_mul, this]; field_simp
  rw [e, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ n0.le
  rw [Finset.sum_sub_distrib, hp.2]
  linarith [Finset.sum_nonneg fun k (_ : k ∈ univ) => sq_nonneg (p k)]

/-- Far relative frequencies are unlikely. -/
theorem far {p : ι → ℝ} (hp : p ∈ simplex ι) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (E : Finset (Fin n → ι)) (hE : ∀ x ∈ E, t ≤ miss x p) : pointChance p E ≤ 1 / (n * t) := by
  have P0 : ∀ x : Fin n → ι, 0 ≤ ∏ j, p (x j) := fun x => Finset.prod_nonneg fun j _ => hp.1 _
  have h1 : t * pointChance p E ≤ 1 / n := by
    refine le_trans ?_ (mean_miss hp hn)
    unfold pointChance
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ E) fun x _ _ => mul_nonneg (P0 x)
        (Finset.sum_nonneg fun k _ => sq_nonneg _))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hE x hx) (P0 x)
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ n0] at h1
  linarith

/-! ## Equal weights -/

/-- The mixture of finitely many types with equal weights. -/
theorem equal_mixture {h : ℕ} (h0 : 0 < h) {p : Fin h → ι → ℝ} (hp : ∀ j, p j ∈ simplex ι) :
    ∃ μ : Measure (ι → ℝ), isLaw μ ∧ atMost h μ ∧
      ∀ F : (ι → ℝ) → ℝ, ∫ q, F q ∂μ = (1 / h) * ∑ j, F (p j) := by
  have h1 : (0:ℝ) < h := by exact_mod_cast h0
  refine ⟨∑ j, ENNReal.ofReal (1 / h) • Measure.dirac (p j), ⟨⟨?_⟩, ?_⟩,
    ⟨univ.image p, Finset.card_image_le.trans (by simp), ?_⟩, fun F => ?_⟩
  · simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel h1.ne', ENNReal.ofReal_one]
  · refine ae_finsetSum_measure_iff.mpr fun j _ => Measure.ae_smul_measure ?_ _
    exact (ae_dirac_iff (p := (· ∈ simplex ι))
      LostLabels.simplex_compact.isClosed.measurableSet).mpr (hp j)
  · refine ae_finsetSum_measure_iff.mpr fun j _ => Measure.ae_smul_measure ?_ _
    exact (ae_dirac_iff (p := (· ∈ univ.image p)) (Finset.measurableSet _)).mpr
      (Finset.mem_image_of_mem _ (mem_univ j))
  · rw [integral_finsetSum_measure fun j _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem pointChance_bounds {p : ι → ℝ} (hp : p ∈ simplex ι) {n : ℕ} (E : Finset (Fin n → ι)) :
    0 ≤ pointChance p E ∧ pointChance p E ≤ 1 := by
  have P0 : ∀ x : Fin n → ι, 0 ≤ ∏ j, p (x j) := fun x => Finset.prod_nonneg fun j _ => hp.1 _
  refine ⟨Finset.sum_nonneg fun x _ => P0 x, ?_⟩
  rw [← sum_sequences hp n]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) fun x _ _ => P0 x

/-- A union of reports gets equal sums from lists with equal reports. -/
theorem event_of_chances {R : Kind ι} {B : Finset ι} {n N : ℕ} (hR : R = lost ∨ R = pooled)
    {p q : Fin N → ι → ℝ} (same : ∀ x : Fin n → ι, ∑ i, chance R B x (p i) = ∑ i, chance R B x (q i))
    {E : Finset (Fin n → ι)} (hE : readable R B E) :
    ∑ i, pointChance (p i) E = ∑ i, pointChance (q i) E := by
  have refl : ∀ x : Fin n → ι, R B n x x := by
    rcases hR with rfl | rfl
    · exact fun x => ⟨1, fun _ _ => rfl, fun _ => rfl⟩
    · exact fun x i _ => rfl
  have sym : ∀ x y : Fin n → ι, R B n x y → R B n y x := by
    rcases hR with rfl | rfl
    · rintro x y ⟨σ, out, h⟩
      exact ⟨σ.symm, symm_fixes out, fun i => by rw [← h (σ.symm i), σ.apply_symm_apply]⟩
    · exact fun x y h i hi => (h i hi).symm
  have tr : ∀ x y z : Fin n → ι, R B n x y → R B n y z → R B n x z := by
    rcases hR with rfl | rfl
    · rintro x y z ⟨σ, o, h⟩ ⟨τ, o', h'⟩
      exact ⟨τ.trans σ, fun i hi => by rw [Equiv.trans_apply, o' i hi, o i hi],
        fun i => by rw [Equiv.trans_apply, h, h']⟩
    · exact fun x y z h h' i hi => (h i hi).trans (h' i hi)
  let size : (Fin n → ι) → ℕ := fun x => (univ.filter fun y => R B n x y).card
  have size_eq : ∀ x y, R B n x y → size x = size y := fun x y h => by
    simp only [size]; congr 1; ext z
    simp only [Finset.mem_filter, mem_univ, true_and]
    exact ⟨tr y x z (sym x y h), tr x y z h⟩
  have pos : ∀ x, (size x : ℝ) ≠ 0 := fun x => by
    have : 0 < size x := Finset.card_pos.mpr ⟨x, by simp [refl x]⟩
    exact_mod_cast this.ne'
  have key : ∀ r : ι → ℝ, pointChance r E = ∑ x ∈ E, (size x : ℝ)⁻¹ * chance R B x r := by
    intro r
    have : ∀ x ∈ E, (size x : ℝ)⁻¹ * chance R B x r =
        ∑ y ∈ E, if R B n x y then (size y : ℝ)⁻¹ * ∏ j, r (y j) else 0 := by
      intro x hx
      unfold chance
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun y hy => by rw [size_eq x y (Finset.mem_filter.mp hy).2]
      ext y
      simp only [Finset.mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨(hE x y h).mp hx, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (E.filter fun x => R B n x y).card = size y := by
      simp only [size]; congr 1; ext z
      simp only [Finset.mem_filter, mem_univ, true_and]
      exact ⟨fun h => sym _ _ h.2, fun h => ⟨(hE y z h).mp hy, sym _ _ h⟩⟩
    rw [this, mul_inv_cancel_left₀ (pos y)]
  simp only [key]
  rw [Finset.sum_comm, Finset.sum_comm (s := univ)]
  exact Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, ← Finset.mul_sum, same x]

/-- For long groups every valid constant is nearly at least 2h/(F-2h). -/
theorem constant_floor (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (h : ℕ) (h0 : 1 ≤ h)
    (hh : 2 * h < bound (Fintype.card ι) b) (R : Kind ι) (hR : R = lost ∨ R = pooled)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ C : ℝ,
      (∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ → atMost h ν →
        labelled n μ ν ≤ C * worst R b n μ ν) →
      2 * h / ((bound (Fintype.card ι) b : ℝ) - 2 * h) - ε ≤ C := by
  have pair := invisible_pair (ι := ι) b hb hm.le
  obtain ⟨t, ht⟩ := (bound_parts _ b hb hm.le).2.2
  obtain ⟨M, hM⟩ : ∃ M, M = bound (Fintype.card ι) b / 2 := ⟨_, rfl⟩
  rw [← hM] at pair
  obtain ⟨p, q, hp, hq, _, _, ne, same⟩ := pair
  have hMt : M = t := by omega
  have hhM : h < M := by omega
  have hF : (bound (Fintype.card ι) b : ℝ) = 2 * M := by rw [ht, hMt]; push_cast; ring
  let u : Fin h → Fin M := Fin.castLE hhM.le
  obtain ⟨μ, hμ, aμ, iμ⟩ := equal_mixture h0 (p := fun j => p (u j)) fun j => hp _
  obtain ⟨ν, hν, aν, iν⟩ := equal_mixture h0 (p := fun j => q (u j)) fun j => hq _
  have h1 : (0:ℝ) < h := by exact_mod_cast h0
  have hM1 : (0:ℝ) < M - h := by rw [sub_pos]; exact_mod_cast hhM
  have ev : ∀ (n : ℕ) (E : Finset (Fin n → ι)), eventChance μ E - eventChance ν E =
      (1 / h) * ∑ j, (pointChance (p (u j)) E - pointChance (q (u j)) E) := by
    intro n E
    unfold eventChance
    rw [iμ, iν, ← mul_sub, ← Finset.sum_sub_distrib]
    rfl
  -- incomplete reports
  have upper : ∀ n, worst R b n μ ν ≤ (M - h) / h := by
    intro n
    refine Real.iSup_le (fun B => distance_le (by positivity) fun E hE => ?_) (by positivity)
    have eq := event_of_chances (n := n) hR (p := p) (q := q) (B := B.1) (fun x => by
      rcases hR with rfl | rfl
      · exact (same B.1 B.2 n x).1
      · exact (same B.1 B.2 n x).2) hE
    have zero : ∑ i, (pointChance (p i) E - pointChance (q i) E) = 0 := by
      rw [Finset.sum_sub_distrib, eq, sub_self]
    have split := Finset.sum_add_sum_compl (univ.image u)
      fun i => pointChance (p i) E - pointChance (q i) E
    rw [Finset.sum_image fun _ _ _ _ h => Fin.castLE_injective hhM.le h, zero] at split
    rw [ev, eq_neg_of_add_eq_zero_left split, abs_mul, abs_neg, abs_of_pos (by positivity)]
    have small : |∑ i ∈ (univ.image u)ᶜ, (pointChance (p i) E - pointChance (q i) E)| ≤ M - h := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_
      · have a := pointChance_bounds (hp i) E
        have c := pointChance_bounds (hq i) E
        rw [abs_le]; constructor <;> linarith [a.1, a.2, c.1, c.2]
      · rw [Finset.card_compl, Finset.card_image_of_injective _ (Fin.castLE_injective hhM.le),
          card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hhM.le]
    calc _ ≤ 1 / (h:ℝ) * (M - h) := mul_le_mul_of_nonneg_left small (by positivity)
      _ = _ := by ring
  -- the types are apart
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i j, δ ≤ ∑ k, (p i k - q j k) ^ 2 := by
    have pos : ∀ z : Fin M × Fin M, 0 < ∑ k, (p z.1 k - q z.2 k) ^ 2 := by
      intro z
      obtain ⟨k, hk⟩ := Function.ne_iff.mp (ne z.1 z.2)
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨k, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hk)⟩
    have : Nonempty (Fin M × Fin M) := ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩
    obtain ⟨z, hz⟩ := Finite.exists_min fun z : Fin M × Fin M => ∑ k, (p z.1 k - q z.2 k) ^ 2
    exact ⟨_, pos z, fun i j => hz (i, j)⟩
  have lower : ∀ n : ℕ, 0 < n → 1 - 2 * (1 / (n * (δ/4))) ≤ labelled n μ ν := by
    intro n hn
    let E : Finset (Fin n → ι) := univ.filter fun x => ∃ i, miss x (p i) < δ/4
    have rE : readable kept ∅ E := fun x y hxy => by
      have : count x = count y := funext hxy
      have m : ∀ z, z ∈ E ↔ ∃ i, miss z (p i) < δ/4 := fun z =>
        ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨mem_univ _, h⟩⟩
      rw [m, m]
      unfold miss
      rw [this]
    refine le_trans ?_ ((le_abs_self _).trans (le_distance rE))
    rw [ev]
    have each : ∀ j, 1 - 2 * (1 / (n * (δ/4))) ≤
        pointChance (p (u j)) E - pointChance (q (u j)) E := by
      intro j
      have a := far (hq (u j)) hn (t := δ/4) (by positivity) E fun x hx => by
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
        have h2 : ∑ k, (p i k - q (u j) k) ^ 2 ≤ 2 * miss x (p i) + 2 * miss x (q (u j)) := by
          unfold miss
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k _ => ?_
          nlinarith [sq_nonneg (((count x k : ℝ) / n - p i k) + ((count x k : ℝ) / n - q (u j) k))]
        have := hδ i (u j)
        linarith
      have c := far (hp (u j)) hn (t := δ/4) (by positivity) Eᶜ fun x hx => by
        by_contra lt
        exact (Finset.mem_compl.mp hx) (Finset.mem_filter.mpr ⟨mem_univ _, u j, not_le.mp lt⟩)
      have d : pointChance (p (u j)) E + pointChance (p (u j)) Eᶜ = 1 := by
        unfold pointChance
        rw [Finset.sum_add_sum_compl, sum_sequences (hp _)]
      linarith
    have := Finset.card_nsmul_le_sum univ _ _ fun j _ => each j
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [one_div_mul_eq_div, le_div_iff₀ h1]
    linarith
  -- conclusion
  set K : ℝ := h / (M - h) with hK
  have K0 : 0 < K := by positivity
  have goalK : 2 * h / ((bound (Fintype.card ι) b : ℝ) - 2 * h) = K := by
    rw [hF, hK, ← mul_sub, mul_div_mul_left _ _ two_ne_zero]
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max (8/δ) (8 * K / (δ * ε))))
  refine ⟨N, fun n hn C hC => ?_⟩
  have nN : (N:ℝ) ≤ n := by exact_mod_cast hn
  have n1 : 1 < (n:ℝ) := lt_of_le_of_lt (le_max_left _ _) (hN.trans_le nN)
  have n2 : 8/δ < (n:ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (hN.trans_le nN)
  have n3 : 8 * K / (δ * ε) < (n:ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (hN.trans_le nN)
  have npos : 0 < n := by
    have : (0:ℝ) < n := by linarith
    exact_mod_cast this
  have lab := lower n npos
  have e8 : 2 * (1 / (n * (δ/4))) = 8 / (n * δ) := by field_simp; norm_num
  rw [e8] at lab
  have small : 8 / (n * δ) < 1 := by
    rw [div_lt_one (by positivity)]; rwa [div_lt_iff₀ δ0] at n2
  have smallK : K * (8 / (n * δ)) ≤ ε := by
    rw [div_lt_iff₀ (by positivity)] at n3
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have use := hC μ ν hμ hν aμ aν
  have w0 := worst_nonneg (μ := μ) (ν := ν) R b n
  have w1 := upper n
  have Cpos : 0 < C := by
    by_contra no
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp no) w0
    linarith
  have h2 : 1 - 8 / (n * δ) ≤ C * ((M - h) / h) :=
    lab.trans (use.trans (mul_le_mul_of_nonneg_left w1 Cpos.le))
  have h3 : K * (1 - 8 / (n * δ)) ≤ C := by
    have := mul_le_mul_of_nonneg_left h2 K0.le
    have e : K * (C * ((M - h) / h)) = C := by rw [hK]; field_simp
    rwa [e] at this
  rw [goalK]
  nlinarith

end ChangingBlocks
