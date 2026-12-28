module

public import Review.BlocksThreeProof.Main

set_option linter.unusedSectionVars false
@[expose] public section

/-! # One type and one trial: the exact factor -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks
namespace One

variable {ι : Type*} [Fintype ι]

/-- Some t of the elements have at least their share of the sum. -/
theorem share (v : ι → ℝ) {t : ℕ} : ∀ (k : ℕ) (P : Finset ι), P.card = k → (∀ i ∈ P, 0 ≤ v i) → t ≤ k →
    ∃ S ⊆ P, S.card = t ∧ t * ∑ i ∈ P, v i ≤ k * ∑ i ∈ S, v i := by
  intro k
  induction k with
  | zero =>
    intro P hP _ ht
    exact ⟨P, Subset.rfl, by omega, by rw [Nat.le_zero.mp ht]⟩
  | succ k ih =>
    intro P hP v0 ht
    by_cases e : t = k+1
    · exact ⟨P, Subset.rfl, by omega, by rw [e]⟩
    · obtain ⟨i, hi, low⟩ := P.exists_min_image v (card_pos.mp (by omega))
      obtain ⟨S, hS, c, h⟩ := ih (P.erase i) (by rw [card_erase_of_mem hi]; omega)
        (fun j hj => v0 j (mem_of_mem_erase hj)) (by omega)
      refine ⟨S, hS.trans (erase_subset _ _), c, ?_⟩
      have a := add_sum_erase P v hi
      have m : (k:ℝ) * v i ≤ ∑ j ∈ P.erase i, v j := by
        have := card_nsmul_le_sum (P.erase i) v (v i) fun j hj => low j (mem_of_mem_erase hj)
        rwa [card_erase_of_mem hi, hP, nsmul_eq_mul, Nat.add_sub_cancel] at this
      rcases Nat.eq_zero_or_pos k with rfl | kp
      · obtain rfl : t = 0 := by omega
        obtain rfl := card_eq_zero.mp c
        simp
      · have k0 : (0:ℝ) < k := by exact_mod_cast kp
        have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
        refine le_of_mul_le_mul_left ?_ k0
        have h1 := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ k+1 by positivity)
        have h2 := mul_le_mul_of_nonneg_left m t0
        push_cast
        rw [← a]
        nlinarith

variable {μ ν : Measure (ι → ℝ)}

/-- Difference of the mean probabilities of slot i. -/
def dif (μ ν : Measure (ι → ℝ)) (i : ι) : ℝ := gap μ ν fun p => p i

theorem moment_one (x : Fin 1 → ι) : moment μ ν (count x) = dif μ ν (x 0) := by
  rw [← seq_moment]
  unfold dif
  congr 1
  funext p
  simp

theorem sum_one (F : (Fin 1 → ι) → ℝ) : ∑ x, F x = ∑ i, F fun _ => i :=
  (Equiv.sum_comp (Equiv.funUnique (Fin 1) ι).symm F).symm.trans rfl

theorem dif_zero (hμ : isLaw μ) (hν : isLaw ν) : ∑ i, dif μ ν i = 0 := by
  rw [← sum_moment hμ hν 1, sum_one]
  exact sum_congr rfl fun i _ => (moment_one fun _ => i).symm

theorem labelled_one (hμ : isLaw μ) (hν : isLaw ν) : 2 * labelled 1 μ ν = ∑ i, |dif μ ν i| := by
  rw [labelled_total hμ hν]
  unfold total
  rw [sum_one]
  exact sum_congr rfl fun i _ => by rw [moment_one]

def code (B : Finset ι) (x : Fin 1 → ι) : Option ι := if x 0 ∈ B then none else some (x 0)

theorem count_one (x : Fin 1 → ι) (i : ι) : count x i = if x 0 = i then 1 else 0 := by
  unfold count
  rw [card_filter, Fin.sum_univ_one]

theorem code_pooled (B : Finset ι) (x y : Fin 1 → ι) : pooled B 1 x y ↔ code B x = code B y := by
  unfold pooled code
  simp only [count_one]
  by_cases hx : x 0 ∈ B <;> by_cases hy : y 0 ∈ B
  · simp only [hx, hy, ite_true, iff_true]
    intro i hi
    have nx : ¬ x 0 = i := fun e => hi (e ▸ hx)
    have ny : ¬ y 0 = i := fun e => hi (e ▸ hy)
    simp [nx, ny]
  · simp only [hx, hy, ite_true, ite_false, reduceCtorEq, iff_false, not_forall]
    have ne : ¬ x 0 = y 0 := fun e => hy (e ▸ hx)
    exact ⟨y 0, hy, by simp [ne]⟩
  · simp only [hx, hy, ite_true, ite_false, reduceCtorEq, iff_false, not_forall]
    have ne : ¬ y 0 = x 0 := fun e => hx (e ▸ hy)
    exact ⟨x 0, hx, by simp [ne]⟩
  · simp only [hx, hy, ite_false, Option.some.injEq]
    constructor
    · intro h
      have := h (x 0) hx
      by_contra ne
      simp [Ne.symm ne] at this
    · intro e i _
      rw [e]

theorem lost_pooled_one (B : Finset ι) (x y : Fin 1 → ι) : lost B 1 x y ↔ pooled B 1 x y := by
  refine ⟨pooled_of_lost, fun h => ?_⟩
  have h := (code_pooled B x y).mp h
  unfold code at h
  by_cases hx : x 0 ∈ B <;> by_cases hy : y 0 ∈ B <;> simp only [hx, hy, ite_true, ite_false, reduceCtorEq] at h
  · refine ⟨Equiv.swap (x 0) (y 0), fun i hi =>
      Equiv.swap_apply_of_ne_of_ne (fun e => hi (e ▸ hx)) fun e => hi (e ▸ hy), fun i => ?_⟩
    rw [count_one, count_one]
    refine if_congr ?_ rfl rfl
    rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, eq_comm]
  · have e : x = y := funext fun j => by rw [Subsingleton.elim j 0]; exact Option.some.inj h
    exact e ▸ ⟨1, fun _ _ => rfl, fun _ => rfl⟩

theorem distance_one (hμ : isLaw μ) (hν : isLaw ν) {R : Kind ι} (hR : R = lost ∨ R = pooled)
    (B : Finset ι) : distance R B 1 μ ν =
      max (∑ i ∈ Bᶜ, max (dif μ ν i) 0) (∑ i ∈ Bᶜ, max (-dif μ ν i) 0) := by
  have c : ∀ x y, R B 1 x y ↔ code B x = code B y := by
    rcases hR with rfl | rfl
    · exact fun x y => (lost_pooled_one B x y).trans (code_pooled B x y)
    · exact code_pooled B
  have e := distance_code hμ hν (code B) c
  have val (o : Option ι) (inst : DecidablePred fun x => code B x = o) :
      ∑ x ∈ @Finset.filter _ (fun x => code B x = o) inst univ, moment μ ν (count x) =
      ∑ i, if (if i ∈ B then none else some i) = o then dif μ ν i else 0 := by
    rw [sum_filter, sum_one]
    exact sum_congr rfl fun i _ => by rw [moment_one]; exact if_congr Iff.rfl rfl rfl
  rw [Fintype.sum_option, val] at e
  simp only [val] at e
  have v1 : ∑ i, (if (if i ∈ B then none else some i) = none then dif μ ν i else 0) = -∑ i ∈ Bᶜ, dif μ ν i := by
    have a : ∑ i, (if (if i ∈ B then none else some i) = none then dif μ ν i else 0) = ∑ i ∈ B, dif μ ν i := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext i; by_cases h : i ∈ B <;> simp [h]
    have c := sum_add_sum_compl B (dif μ ν)
    have z := dif_zero hμ hν
    rw [a]; linarith
  have v2 (k : ι) : ∑ i, (if (if i ∈ B then none else some i) = some k then dif μ ν i else 0) =
      if k ∈ B then 0 else dif μ ν k := by
    rw [sum_eq_single k]
    · by_cases h : k ∈ B <;> simp [h]
    · intro i _ ik
      by_cases h : i ∈ B <;> simp [h, ik]
    · simp
  rw [v1] at e
  simp only [v2] at e
  have v3 : ∑ k, |if k ∈ B then 0 else dif μ ν k| = ∑ k ∈ Bᶜ, |dif μ ν k| := by
    rw [← sum_add_sum_compl B, sum_eq_zero fun k hk => by rw [ite_eq_left hk, abs_zero], zero_add]
    exact sum_congr rfl fun k hk => by rw [ite_eq_right (mem_compl.mp hk)]
  rw [v3, abs_neg] at e
  set P := ∑ i ∈ Bᶜ, max (dif μ ν i) 0
  set N := ∑ i ∈ Bᶜ, max (-dif μ ν i) 0
  have a1 : ∑ i ∈ Bᶜ, dif μ ν i = P - N := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total 0 (dif μ ν i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have a2 : ∑ i ∈ Bᶜ, |dif μ ν i| = P + N := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total 0 (dif μ ν i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  rw [a1, a2] at e
  rcases le_total N P with h | h
  · rw [max_eq_left h]; rw [abs_of_nonneg (by linarith)] at e; linarith
  · rw [max_eq_right h]; rw [abs_of_nonpos (by linarith)] at e; linarith

/-- The factor max(1, ⌊m/2⌋/(m-b)). -/
def factor (m b : ℕ) : ℝ := max 1 (((m/2 : ℕ):ℝ) / ((m-b : ℕ):ℝ))

theorem one_side {b : ℕ} (hm : b < Fintype.card ι) (v : ι → ℝ)
    (P : Finset ι) (hP : P.card ≤ Fintype.card ι / 2) (v0 : ∀ i, 0 ≤ v i) (out : ∀ i ∉ P, v i = 0) :
    ∃ B : Finset ι, B.card = b ∧ ∑ i, v i ≤ factor (Fintype.card ι) b * ∑ i ∈ Bᶜ, v i := by
  set m := Fintype.card ι
  have d0 : (0:ℝ) < ((m-b : ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hm
  have tot : ∑ i, v i = ∑ i ∈ P, v i := (sum_subset (subset_univ P) fun i _ h => out i h).symm
  obtain ⟨S, hS, cS, h⟩ : ∃ S : Finset ι, S ⊆ P ∧ S.card ≤ m-b ∧
      ∑ i ∈ P, v i ≤ factor m b * ∑ i ∈ S, v i := by
    by_cases k : P.card ≤ m-b
    · exact ⟨P, Subset.rfl, k, le_mul_of_one_le_left (sum_nonneg fun i _ => v0 i) (le_max_left _ _)⟩
    · obtain ⟨S, hS, c, h⟩ := share v (t := m-b) P.card P rfl (fun i _ => v0 i) (by omega)
      refine ⟨S, hS, c.le, ?_⟩
      have s0 : 0 ≤ ∑ i ∈ S, v i := sum_nonneg fun i _ => v0 i
      calc ∑ i ∈ P, v i ≤ (P.card : ℝ) / ((m-b : ℕ):ℝ) * ∑ i ∈ S, v i := by
            rw [div_mul_eq_mul_div, le_div_iff₀ d0]; linarith
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) s0
            exact div_le_div_of_nonneg_right (by exact_mod_cast hP) d0.le
  obtain ⟨T, ST, _, cT⟩ := exists_subsuperset_card_eq (subset_univ S) cS
    (show m-b ≤ (univ : Finset ι).card by rw [card_univ]; exact Nat.sub_le _ _)
  refine ⟨Tᶜ, by rw [card_compl, cT]; change m - (m-b) = b; omega, ?_⟩
  rw [compl_compl, tot]
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ST fun i _ _ => v0 i) ?_)
  exact zero_le_one.trans (le_max_left _ _)

theorem one_upper {b : ℕ} (hm : b < Fintype.card ι) {R : Kind ι} (hR : R = lost ∨ R = pooled)
    (hμ : isLaw μ) (hν : isLaw ν) :
    labelled 1 μ ν ≤ factor (Fintype.card ι) b * worst R b 1 μ ν := by
  set v := dif μ ν with hv
  have z := dif_zero hμ hν
  have l := labelled_one hμ hν
  rw [← hv] at z l
  have e1 : ∑ i, max (v i) 0 = labelled 1 μ ν := by
    have : ∑ i, 2 * max (v i) 0 = ∑ i, (|v i| + v i) := sum_congr rfl fun i _ => by
      rcases le_total 0 (v i) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    rw [← mul_sum, sum_add_distrib, z] at this
    linarith
  have e2 : ∑ i, max (-v i) 0 = labelled 1 μ ν := by
    have : ∑ i, 2 * max (-v i) 0 = ∑ i, (|v i| - v i) := sum_congr rfl fun i _ => by
      rcases le_total 0 (v i) with h | h
      · rw [max_eq_right (by linarith), abs_of_nonneg h]; ring
      · rw [max_eq_left (by linarith), abs_of_nonpos h]; ring
    rw [← mul_sum, sum_sub_distrib, z] at this
    linarith
  have f0 : 0 ≤ factor (Fintype.card ι) b := zero_le_one.trans (le_max_left _ _)
  let P : Finset ι := univ.filter fun i => 0 < v i
  let N : Finset ι := univ.filter fun i => v i < 0
  have PN : P.card + N.card ≤ Fintype.card ι := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun i a c => by
      have := (mem_filter.mp a).2; have := (mem_filter.mp c).2; linarith)]
    exact card_le_univ _
  have two : P.card ≤ Fintype.card ι / 2 ∨ N.card ≤ Fintype.card ι / 2 := by omega
  rcases two with h | h
  · obtain ⟨B, hB, k⟩ := one_side hm (fun i => max (v i) 0) P h (fun i => le_max_right _ _)
      fun i hi => max_eq_right (not_lt.mp fun a => hi (mem_filter.mpr ⟨mem_univ _, a⟩))
    rw [e1] at k
    refine k.trans (mul_le_mul_of_nonneg_left ?_ f0)
    refine le_trans ?_ (distance_le_worst R hB 1)
    rw [distance_one hμ hν hR]
    exact le_max_left _ _
  · obtain ⟨B, hB, k⟩ := one_side hm (fun i => max (-v i) 0) N h (fun i => le_max_right _ _)
      fun i hi => max_eq_right (by
        have := not_lt.mp fun a : v i < 0 => hi (mem_filter.mpr ⟨mem_univ _, a⟩)
        linarith)
    rw [e2] at k
    refine k.trans (mul_le_mul_of_nonneg_left ?_ f0)
    refine le_trans ?_ (distance_le_worst R hB 1)
    rw [distance_one hμ hν hR]
    exact le_max_right _ _

/-- The uniform type on a nonempty set of slots. -/
def flat (P : Finset ι) (i : ι) : ℝ := if i ∈ P then (P.card : ℝ)⁻¹ else 0

theorem flat_mem {P : Finset ι} (h : P.Nonempty) : flat P ∈ simplex ι := by
  have : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr h
  refine ⟨fun i => ?_, ?_⟩
  · unfold flat; split_ifs <;> positivity
  · simp only [flat, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ this.ne'

theorem dirac_isLaw {q : ι → ℝ} (hq : q ∈ simplex ι) : isLaw (Measure.dirac q) :=
  ⟨inferInstance, (ae_dirac_iff (p := (· ∈ simplex ι))
    LostLabels.simplex_compact.isClosed.measurableSet).mpr hq⟩

theorem dirac_one (q : ι → ℝ) : atMost 1 (Measure.dirac q) :=
  ⟨{q}, by simp, (ae_dirac_iff (p := (· ∈ ({q} : Finset (ι → ℝ)))) (measurableSet_singleton q |>.congr (by ext; simp))).mpr (by simp)⟩

theorem one_example {b : ℕ} (hb : 2 ≤ b) (hm : b < Fintype.card ι) {R : Kind ι}
    (hR : R = lost ∨ R = pooled) : ∃ μ ν : Measure (ι → ℝ), isLaw μ ∧ isLaw ν ∧ atMost 1 μ ∧ atMost 1 ν ∧
      labelled 1 μ ν = 1 ∧ factor (Fintype.card ι) b * worst R b 1 μ ν ≤ 1 := by
  set m := Fintype.card ι with hmm
  set k := m/2 with hk
  have k1 : 1 ≤ k := by omega
  obtain ⟨P, _, cP⟩ := exists_subset_card_eq (show k ≤ (univ : Finset ι).card by rw [card_univ]; omega)
  obtain ⟨N, sN, cN⟩ := exists_subset_card_eq (show k ≤ Pᶜ.card by rw [card_compl, cP]; omega)
  have nP : P.Nonempty := card_pos.mp (by omega)
  have nN : N.Nonempty := card_pos.mp (by omega)
  have dis : ∀ i ∈ P, i ∉ N := fun i hi h => mem_compl.mp (sN h) hi
  have lμ := dirac_isLaw (flat_mem nP)
  have lν := dirac_isLaw (flat_mem nN)
  have k0 : (0:ℝ) < k := by exact_mod_cast k1
  have d0 : (0:ℝ) < ((m-b : ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hm
  have dv (i : ι) : dif (Measure.dirac (flat P)) (Measure.dirac (flat N)) i = flat P i - flat N i := by
    unfold dif gap
    rw [integral_dirac, integral_dirac]
  have p1 (i : ι) : max (flat P i - flat N i) 0 = flat P i := by
    unfold flat
    by_cases h : i ∈ P
    · rw [ite_eq_left h, ite_eq_right (dis i h), sub_zero]; exact max_eq_left (by positivity)
    · rw [ite_eq_right h]
      refine max_eq_right ?_
      split_ifs <;> simp
  have p2 (i : ι) : max (-(flat P i - flat N i)) 0 = flat N i := by
    unfold flat
    by_cases h : i ∈ N
    · rw [ite_eq_left h, ite_eq_right (fun a => dis i a h)]; simp
    · rw [ite_eq_right h]
      refine max_eq_right ?_
      split_ifs <;> simp
  refine ⟨_, _, lμ, lν, dirac_one _, dirac_one _, ?_, ?_⟩
  · have l := labelled_one lμ lν
    have a (i : ι) : |flat P i - flat N i| = flat P i + flat N i := by
      have q1 := p1 i
      have q2 := p2 i
      rcases le_total 0 (flat P i - flat N i) with h | h
      · rw [max_eq_left h] at q1; rw [max_eq_right (by linarith)] at q2; rw [abs_of_nonneg h]; linarith
      · rw [max_eq_right h] at q1; rw [max_eq_left (by linarith)] at q2; rw [abs_of_nonpos h]; linarith
    simp only [dv, a, sum_add_distrib, (flat_mem nP).2, (flat_mem nN).2] at l
    linarith
  · have low (Q : Finset ι) (cQ : Q.card = k) (nQ : Q.Nonempty) (T : Finset ι) (cT : T.card = m-b) :
        factor m b * ∑ i ∈ T, flat Q i ≤ 1 := by
      have s1 : ∑ i ∈ T, flat Q i ≤ 1 := by
        rw [← (flat_mem nQ).2]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (flat_mem nQ).1 i
      have s2 : ∑ i ∈ T, flat Q i ≤ ((m-b : ℕ):ℝ) / k := by
        have := sum_le_card_nsmul T (flat Q) (k:ℝ)⁻¹ fun i _ => by
          unfold flat; rw [cQ]; split_ifs
          · exact le_rfl
          · positivity
        rwa [cT, nsmul_eq_mul, ← div_eq_mul_inv] at this
      unfold factor
      rcases max_cases (1:ℝ) (((m/2 : ℕ):ℝ) / ((m-b : ℕ):ℝ)) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h, one_mul]; exact s1
      · rw [h, ← hk]
        calc (k:ℝ) / ((m-b : ℕ):ℝ) * ∑ i ∈ T, flat Q i ≤ (k:ℝ) / ((m-b : ℕ):ℝ) * (((m-b : ℕ):ℝ) / k) :=
              mul_le_mul_of_nonneg_left s2 (by positivity)
          _ = 1 := by field_simp
    have f1 : 1 ≤ factor m b := le_max_left _ _
    have f0 : 0 < factor m b := lt_of_lt_of_le one_pos f1
    rw [← le_div_iff₀' f0]
    refine Real.iSup_le (fun B => ?_) (by positivity)
    rw [distance_one lμ lν hR]
    simp only [dv, p1, p2]
    have cB : (B.1ᶜ).card = m-b := by rw [card_compl, B.2]
    refine max_le ?_ ?_ <;> rw [le_div_iff₀' f0]
    · exact low P cP nP _ cB
    · exact low N cN nN _ cB

theorem one_trial (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (R : Kind ι) (hR : R = lost ∨ R = pooled)
    (C : ℝ) : (∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost 1 μ → atMost 1 ν →
      labelled 1 μ ν ≤ C * worst R b 1 μ ν) ↔ factor (Fintype.card ι) b ≤ C := by
  constructor
  · intro h
    obtain ⟨μ, ν, hμ, hν, aμ, aν, l, w⟩ := one_example hb hm hR
    have h := h μ ν hμ hν aμ aν
    rw [l] at h
    have w0 := worst_nonneg (μ := μ) (ν := ν) R b 1
    have wp : 0 < worst R b 1 μ ν := by
      refine lt_of_le_of_ne w0 fun e => ?_
      rw [← e, mul_zero] at h
      norm_num at h
    exact le_of_mul_le_mul_right (w.trans h) wp
  · intro hC μ ν hμ hν _ _
    exact (one_upper hm hR hμ hν).trans (mul_le_mul_of_nonneg_right hC (worst_nonneg _ _ _))

end One
end ChangingBlocks
