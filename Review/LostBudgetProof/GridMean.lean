module

public import Review.LostBudgetProof.Grid
public import Review.LostBudgetProof.Two

@[expose] public section

/-!
# The number of candidate types and their distance from the true ones, on average
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostBudget
open LostSample LostTypes LostRisk LostStable LostMove LostFit

variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}
  {S : Finset (Types G)} {L J : ℕ} [MeasurableSingletonClass (Types G)] {μ : Measure (Types G)}
  [IsProbabilityMeasure μ]

theorem level_sum (J : ℕ) : ∑ l : Fin (J+1), (4:ℝ)^(l:ℕ) * Real.exp (-(3*((l:ℕ):ℝ))) ≤ 4 := by
  calc _ ≤ ∑ l : Fin (J+1), (3/4:ℝ)^(l:ℕ) := Finset.sum_le_sum fun l _ =>
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
          (Real.exp_pos _).le).trans (six_eight l)
    _ = ∑ l ∈ range (J+1), (3/4:ℝ)^l := Fin.sum_univ_eq_sum_range (fun l => (3/4:ℝ)^l) _
    _ ≤ 1/(1-3/4) := geometric (by norm_num) (by norm_num) _
    _ = 4 := by norm_num

/-- Exponential moment of the number of groups with observed proportions far from their type. -/
theorem bad_exp (hL : 1 ≤ L) (hμ : ∀ᵐ x ∂μ, x ∈ S) :
    expect μ S (len L J) (fun ω => Real.exp (bad hL ω)) ≤ Real.exp (24 * Fintype.card ι) := by
  let f (p : Grid J) (x : {s // s ∈ S} × Quotient (reportSetoid G (len L J p))) : ℝ :=
    Real.exp (if 3*(p.1:ℕ)*acc J p.1 < typeDist G (seen G (len_pos hL J p) x.2) x.1.1 then 1 else 0)
  have e : (fun ω : Draw S (len L J) => Real.exp (bad hL ω)) = fun ω => ∏ p, f p (ω p) := by
    funext ω
    rw [bad, Real.exp_sum]
    rfl
  rw [e, expect_prod]
  have one (p : Grid J) : ∑ x, joint μ S (len L J p) x * f p x ≤
      Real.exp (6 * Fintype.card ι * Real.exp (-(3*((p.1:ℕ):ℝ)))) := by
    have a0 := acc_pos J p.1
    have r := root_len (L := L) (J := J) (l := p.1) hL (by omega)
    set u := Real.exp (-(3*((p.1:ℕ):ℝ))) with hu
    have u0 : 0 < u := Real.exp_pos _
    have pt (x) : f p x ≤ 1 + 2 * u * Real.exp (√((len L J p : ℕ):ℝ) *
        typeDist G (seen G (len_pos hL J p) x.2) x.1.1) := by
      simp only [f]
      split_ifs with h
      · have h1 : 3*((p.1:ℕ):ℝ) ≤ √((len L J p : ℕ):ℝ) * typeDist G (seen G (len_pos hL J p) x.2) x.1.1 := by
          have h2 := mul_le_mul_of_nonneg_left h.le (Real.sqrt_nonneg ((len L J p : ℕ):ℝ))
          have h3 := mul_le_mul_of_nonneg_left r (by positivity : (0:ℝ) ≤ 3*((p.1:ℕ):ℝ))
          linarith
        have h4 : 1 ≤ u * Real.exp (√((len L J p : ℕ):ℝ) * typeDist G (seen G (len_pos hL J p) x.2) x.1.1) := by
          rw [hu, ← Real.exp_add]
          exact Real.one_le_exp (by linarith)
        have h5 := Real.exp_one_lt_d9
        linarith
      · rw [Real.exp_zero]
        exact le_add_of_nonneg_right (by positivity)
    calc _ ≤ ∑ x, (joint μ S (len L J p) x * 1 + 2 * u * (joint μ S (len L J p) x *
          Real.exp (√((len L J p : ℕ):ℝ) * typeDist G (seen G (len_pos hL J p) x.2) x.1.1))) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have := mul_le_mul_of_nonneg_left (pt x) (joint_nonneg μ S (len L J p) x)
          linarith
      _ ≤ 1 + 2 * u * (Fintype.card ι * 3) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [mul_one]
          rw [joint_total (len_pos hL J p) hμ]
          have := mul_le_mul_of_nonneg_left (joint_le hμ (F := fun x => Real.exp (√((len L J p : ℕ):ℝ) *
            typeDist G (seen G (len_pos hL J p) x.2) x.1.1)) fun s => seen_exp (len_pos hL J p) s.1)
            (by positivity : 0 ≤ 2*u)
          linarith
      _ ≤ _ := by
          have := Real.add_one_le_exp (6 * Fintype.card ι * u)
          linarith
  refine (Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun x _ =>
    mul_nonneg (joint_nonneg _ _ _ _) (Real.exp_pos _).le) fun p _ => one p).trans ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e2 (l : Fin (J+1)) : ((4^(l:ℕ) : ℕ):ℝ) * (6 * Fintype.card ι * Real.exp (-(3*((l:ℕ):ℝ)))) =
      6 * Fintype.card ι * ((4:ℝ)^(l:ℕ) * Real.exp (-(3*((l:ℕ):ℝ)))) := by push_cast; ring
  simp only [e2]
  rw [← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left (level_sum J) (by positivity : (0:ℝ) ≤ 6 * Fintype.card ι)
  linarith

omit [IsProbabilityMeasure μ] [MeasurableSingletonClass (Types G)] in
theorem levelG_card (l : Fin (J+1)) : (levelG J l).card = 4^(l:ℕ) := by
  rw [levelG, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro a b h
  simpa using h

theorem levelG_mem {l l' : Fin (J+1)} {i : Grid J} (h : i ∈ levelG J l) (h' : i ∈ levelG J l') : l = l' := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨b, _, e⟩ := Finset.mem_image.mp h'
  exact (congrArg Sigma.fst e).symm

theorem absentG_mean (hL : 1 ≤ L) (hμ : ∀ᵐ x ∂μ, x ∈ S) (y : {s // s ∈ S}) (A : Finset (Grid J)) :
    expect μ S (len L J) (absentG A y) = (1 - μ.real {y.1})^A.card := by
  have h := expect_prod (μ := μ) (S := S) (l := len L J) fun p x => if p ∈ A then 1 - mark y x else 1
  have e : (fun ω : Draw S (len L J) => ∏ p, if p ∈ A then 1 - mark y (ω p) else 1) = absentG A y := by
    funext ω
    rw [Finset.prod_ite_mem, Finset.univ_inter]; rfl
  rw [e] at h
  rw [h, ← Finset.prod_const]
  have e2 (p : Grid J) : ∑ x, joint μ S (len L J p) x * (if p ∈ A then 1 - mark y x else 1) =
      if p ∈ A then 1 - μ.real {y.1} else 1 := by
    split_ifs
    · simp only [mul_sub, mul_one, Finset.sum_sub_distrib, joint_total (len_pos hL J p) hμ,
        joint_first (len_pos hL J p)]
    · simp only [mul_one, joint_total (len_pos hL J p) hμ]
  simp only [e2]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

theorem missedG_mean (hL : 1 ≤ L) (hμ : ∀ᵐ x ∂μ, x ∈ S) (y : {s // s ∈ S}) :
    μ.real {y.1} * expect μ S (len L J) (missedG hL y) ≤ (73 + 192*(Fintype.card ι + 1)) * (1/2^J) := by
  set q := μ.real {y.1} with hq
  have q0 : 0 ≤ q := measureReal_nonneg
  have q1 : q ≤ 1 := measureReal_le_one
  have m0 : (0:ℝ) ≤ Fintype.card ι + 1 := by positivity
  have ε0 : (0:ℝ) < 1/2^J := by positivity
  unfold missedG
  rw [expect_add, expect_sum, mul_add, Finset.mul_sum]
  have last : q * expect μ S (len L J) (absentG (levelG J (Fin.last J)) y) ≤ 1/2^J := by
    rw [absentG_mean hL hμ y, levelG_card]
    refine (absent q0 q1 (Nat.one_le_pow _ _ (by norm_num))).trans ?_
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have term (l : Fin (J+1)) : q * expect μ S (len L J) (fun ω => absentG (beforeG J l) y ω * (3*(l:ℕ)*acc J l) +
      ∑ i ∈ levelG J l, absentG (beforeG J l) y ω * (mark y (ω i) * gap hL ω i)) ≤
        (1/2^J) * (12*(((l:ℕ):ℝ)*(2/3)^(l:ℕ)) + 64*(Fintype.card ι + 1)*(2/3)^(l:ℕ)) := by
    have σ0 := acc_pos J l
    have single (i : Grid J) (hi : i ∈ levelG J l) :
        expect μ S (len L J) (fun ω => absentG (beforeG J l) y ω * (mark y (ω i) * gap hL ω i)) ≤
          (1-q)^(beforeG J l).card * (q * ((Fintype.card ι + 1) * acc J l)) := by
      have ni : i ∉ beforeG J l := by
        unfold beforeG
        split_ifs with h0
        · simp
        · intro h
          have := congrArg Fin.val (levelG_mem hi h)
          simp only at this
          omega
      have a := expect_none (μ := μ) (len_pos hL J) hμ (beforeG J l) y ni
        fun x => mark y x * typeDist G (seen G (len_pos hL J i) x.2) x.1.1
      change expect μ S (len L J) (fun ω => absentG (beforeG J l) y ω * (mark y (ω i) * gap hL ω i)) = _ at a
      rw [a]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
      rw [joint_sum, Finset.sum_eq_single y]
      · refine mul_le_mul_of_nonneg_left ?_ q0
        simp only [mark, ite_true, one_mul]
        refine (seen_mean (len_pos hL J i) y.1).trans (mul_le_mul_of_nonneg_left ?_ m0)
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
        have r := root_len (L := L) (J := J) (l := l) hL (by omega)
        have n0 : (0:ℝ) < √((len L J ⟨l, k⟩ : ℕ):ℝ) :=
          Real.sqrt_pos.mpr (by exact_mod_cast len_pos hL J ⟨l, k⟩)
        rw [div_le_iff₀ n0, mul_comm]
        exact r
      · intro s _ hs
        simp [mark, hs]
      · simp
    have E : expect μ S (len L J) (fun ω => absentG (beforeG J l) y ω * (3*(l:ℕ)*acc J l) +
        ∑ i ∈ levelG J l, absentG (beforeG J l) y ω * (mark y (ω i) * gap hL ω i)) ≤
          (1-q)^(beforeG J l).card * (3*(l:ℕ)*acc J l) +
            4^(l:ℕ) * ((1-q)^(beforeG J l).card * (q * ((Fintype.card ι + 1) * acc J l))) := by
      rw [expect_add, expect_sum]
      refine add_le_add (le_of_eq ?_) ((Finset.sum_le_sum single).trans (le_of_eq ?_))
      · have : (fun ω : Draw S (len L J) => absentG (beforeG J l) y ω * (3*(l:ℕ)*acc J l)) =
            fun ω => (3*(l:ℕ)*acc J l) * absentG (beforeG J l) y ω := funext fun _ => mul_comm _ _
        rw [this, expect_mul, absentG_mean hL hμ y, mul_comm]
      · rw [Finset.sum_const, levelG_card, nsmul_eq_mul]; push_cast; ring
    refine (mul_le_mul_of_nonneg_left E q0).trans ?_
    set N := (beforeG J l).card with hN
    have split : q * ((1-q)^N * (3*(l:ℕ)*acc J l) + 4^(l:ℕ) * ((1-q)^N * (q * ((Fintype.card ι + 1) * acc J l)))) =
        (q*(1-q)^N) * (3*(l:ℕ)*acc J l) + (q^2*(1-q)^N) * (4^(l:ℕ) * ((Fintype.card ι + 1) * acc J l)) := by ring
    rw [split]
    by_cases h0 : (l:ℕ) = 0
    · have N0 : N = 0 := by rw [hN]; unfold beforeG; simp [h0]
      rw [N0, h0, acc]
      have : q^2 ≤ 1 := pow_le_one₀ q0 q1
      have k := mul_le_mul_of_nonneg_right this (mul_nonneg m0 ε0.le)
      have k2 := mul_nonneg m0 ε0.le
      simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, mul_zero, zero_add]
      linarith
    · obtain ⟨j, hj⟩ : ∃ j, (l:ℕ) = j+1 := ⟨l-1, by omega⟩
      have N1 : N = 4^j := by
        rw [hN]; unfold beforeG
        rw [dite_eq_right h0, levelG_card]
        congr 1; simp only; omega
      have n1 : 1 ≤ N := by rw [N1]; exact Nat.one_le_pow _ _ (by norm_num)
      have b1 := absent q0 q1 n1
      have b2 := absent_sq q0 q1 n1
      have half : (1/2:ℝ)^(l:ℕ) ≤ (2/3)^(l:ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have up : (1/2^J) * (12*(((l:ℕ):ℝ)*(1/2)^(l:ℕ)) + 64*(Fintype.card ι + 1)*(1/2)^(l:ℕ)) ≤
          (1/2^J) * (12*(((l:ℕ):ℝ)*(2/3)^(l:ℕ)) + 64*(Fintype.card ι + 1)*(2/3)^(l:ℕ)) := by gcongr
      refine le_trans ?_ up
      refine (add_le_add (mul_le_mul_of_nonneg_right b1 (by positivity))
        (mul_le_mul_of_nonneg_right b2 (by positivity))).trans (le_of_eq ?_)
      have four : (4:ℝ)^j = 2^j * 2^j := by rw [← mul_pow]; norm_num
      rw [N1, hj, acc]
      push_cast
      rw [div_pow, one_pow, pow_succ 4, pow_succ 2, four]
      field_simp
      ring
  refine (add_le_add (Finset.sum_le_sum fun l _ => term l) last).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have s1 : ∑ l : Fin (J+1), ((l:ℕ):ℝ)*(2/3)^(l:ℕ) ≤ 6 := by
    rw [Fin.sum_univ_eq_sum_range (fun l => (l:ℝ)*(2/3)^l) (J+1)]; exact weighted _
  have s2 : ∑ l : Fin (J+1), (2/3:ℝ)^(l:ℕ) ≤ 3 := by
    rw [Fin.sum_univ_eq_sum_range (fun l => (2/3:ℝ)^l) (J+1)]
    refine (geometric (by norm_num) (by norm_num) _).trans (by norm_num)
  have k1 := mul_le_mul_of_nonneg_left s2 (by positivity : (0:ℝ) ≤ 64*(Fintype.card ι + 1))
  have := mul_le_mul_of_nonneg_left (by linarith : 12*(∑ l : Fin (J+1), ((l:ℕ):ℝ)*(2/3)^(l:ℕ)) +
    64*(Fintype.card ι + 1)*(∑ l : Fin (J+1), (2/3:ℝ)^(l:ℕ)) ≤ 12*6 + 64*(Fintype.card ι + 1)*3) ε0.le
  linarith

omit [MeasurableSingletonClass (Types G)] in
/-- The number of selected levels. -/
theorem selected_card (P : Finset (Types G)) (J : ℕ) :
    ∑ l : Fin (J+1), (if Selected P J l then (1:ℝ) else 0) ≤ (P.card:ℝ)^2 := by
  rw [Finset.sum_boole]
  have : (univ.filter fun l : Fin (J+1) => Selected P J l).card ≤ (P ×ˢ P).card := by
    rcases (univ.filter fun l : Fin (J+1) => Selected P J l).eq_empty_or_nonempty with z | ⟨l₀, h₀⟩
    · rw [z]; simp
    have ne : Nonempty (Types G) := by
      obtain ⟨x, _⟩ := (Finset.mem_filter.mp h₀).2
      exact ⟨x⟩
    choose! x hx y hy hd using fun (l : Fin (J+1)) (h : l ∈ univ.filter fun l : Fin (J+1) => Selected P J l) =>
      (Finset.mem_filter.mp h).2
    refine Finset.card_le_card_of_injOn (fun l => (x l, y l)) (fun l hl => by
      simpa using ⟨hx l hl, hy l hl⟩) ?_
    have key {l l' : Fin (J+1)} (h : l ∈ univ.filter fun l : Fin (J+1) => Selected P J l)
        (h' : l' ∈ univ.filter fun l : Fin (J+1) => Selected P J l) (e : (x l, y l) = (x l', y l')) :
        l' ≤ l := by
      by_contra k
      have a := (hd l h).2
      have b := (hd l' h').1
      rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2] at a
      have c : 2 * acc J l ≤ acc J l' := by
        rw [acc, acc, ← mul_div_assoc, ← pow_succ']
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by
          have := Fin.lt_def.mp (not_le.mp k); omega)) (by positivity)
      linarith
    exact fun l hl l' hl' e => le_antisymm (key (by exact_mod_cast hl') (by exact_mod_cast hl) e.symm)
      (key (by exact_mod_cast hl) (by exact_mod_cast hl') e)
  rw [Finset.card_product, ← sq] at this
  exact_mod_cast this

/-- The mean number of selected levels. -/
theorem selected_mean (hL : 1 ≤ L) (hμ : ∀ᵐ x ∂μ, x ∈ S) {h : ℕ} (cS : S.card ≤ h)
    (P : (∀ p : Grid J, Quotient (reportSetoid G (len L J p))) → Finset (Types G))
    (least : ∀ d P', Covers hL d P' → (P d).card ≤ P'.card) :
    ∑ l : Fin (J+1), expect μ S (len L J) (fun ω => if Selected (P fun p => (ω p).2) J l then 1 else 0) ≤
      2*h^2 + 4*Real.exp (24 * Fintype.card ι) := by
  rw [← expect_sum]
  have pt (ω : Draw S (len L J)) : ∑ l : Fin (J+1), (if Selected (P fun p => (ω p).2) J l then (1:ℝ) else 0) ≤
      2*h^2 + 4*Real.exp (bad hL ω) := by
    have a := selected_card (P fun p => (ω p).2) J
    have b := least_card hL ω (least _)
    have B0 : 0 ≤ bad hL ω := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have c : (S.card:ℝ) ≤ h := by exact_mod_cast cS
    have d := Real.quadratic_le_exp_of_nonneg B0
    have e := pow_le_pow_left₀ (Nat.cast_nonneg _) (b.trans (add_le_add c le_rfl)) 2
    nlinarith [sq_nonneg ((h:ℝ) - bad hL ω)]
  refine (expect_mono pt).trans ?_
  rw [expect_add, expect_const (len_pos hL J) hμ, expect_mul]
  have := bad_exp (J := J) hL hμ
  linarith

end LostBudget
