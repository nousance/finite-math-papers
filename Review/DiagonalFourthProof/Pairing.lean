module

public import Review.DiagonalFourthProof.Codes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # The pairing of the positions

The sum of the entries of a matrix over the pairs of a random pairing: its mean and its deviations. -/

set_option autoImplicit false

noncomputable section
namespace DiagonalFourth
open Finset

variable {α : Type} [DecidableEq α]

/-- The sum of A over the pairs of a numbering. -/
def paired (A : α → α → ℝ) {I : Finset α} {k : ℕ} (e : Fin k × Bool ≃ {l // l ∈ I}) : ℝ := ∑ j, A (e (j, true)) (e (j, false))

lemma paired_swap {A : α → α → ℝ} {μ : ℝ} (hA : ∀ l l', |A l l'| ≤ μ) {I : Finset α} {k : ℕ} (e : Fin k × Bool ≃ {l // l ∈ I})
    (i i' : {l // l ∈ I}) : |paired A (e.trans (Equiv.swap i i')) - paired A e| ≤ 4 * μ := by
  have μ0 : 0 ≤ μ := (abs_nonneg _).trans (hA i i)
  let u : Fin k × Bool → ℝ := fun p => if e p = i ∨ e p = i' then 1 else 0
  have u0 : ∀ p, 0 ≤ u p := by intro p; simp only [u]; split_ifs <;> norm_num
  have pt : ∀ j, |A (e.trans (Equiv.swap i i') (j, true)) (e.trans (Equiv.swap i i') (j, false)) - A (e (j, true)) (e (j, false))| ≤
      2 * μ * (u (j, true) + u (j, false)) := by
    intro j
    by_cases h : u (j, true) = 0 ∧ u (j, false) = 0
    · have fix : ∀ p, u p = 0 → Equiv.swap i i' (e p) = e p := by
        intro p hp
        simp only [u] at hp
        split_ifs at hp with c
        · norm_num at hp
        · push Not at c; exact Equiv.swap_apply_of_ne_of_ne c.1 c.2
      rw [Equiv.trans_apply, Equiv.trans_apply, fix _ h.1, fix _ h.2, h.1, h.2]; simp
    · have one : 1 ≤ u (j, true) + u (j, false) := by
        by_contra c
        have a1 : ∀ p, u p = 0 ∨ u p = 1 := by intro p; simp only [u]; split_ifs <;> simp
        have := u0 (j, true); have := u0 (j, false)
        apply h
        rcases a1 (j, true) with b | b <;> rcases a1 (j, false) with b' | b' <;> first | exact ⟨b, b'⟩ | (exfalso; apply c; linarith)
      refine (abs_sub _ _).trans ?_
      have := hA (e.trans (Equiv.swap i i') (j, true)) (e.trans (Equiv.swap i i') (j, false))
      have := hA (e (j, true)) (e (j, false))
      nlinarith
  have tot : ∑ p, u p ≤ 2 := by
    rw [← Equiv.sum_comp e.symm]
    simp only [u, Equiv.apply_symm_apply]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : (univ.filter fun x : {l // l ∈ I} => x = i ∨ x = i') ⊆ {i, i'} := by intro x; simp
    exact_mod_cast (card_le_card this).trans card_le_two
  unfold paired
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => pt j).trans ?_)
  rw [← mul_sum]
  have : ∑ j, (u (j, true) + u (j, false)) = ∑ p, u p := by
    rw [Fintype.sum_prod_type]; exact sum_congr rfl fun j _ => by rw [Fintype.sum_bool]
  rw [this]
  nlinarith

/-- Two distinct positions can be moved to any two distinct positions. -/
lemma move {β : Type} [DecidableEq β] {p q p' q' : β} (h : p ≠ q) (h' : p' ≠ q') : ∃ τ : Equiv.Perm β, τ p = p' ∧ τ q = q' := by
  refine ⟨Equiv.swap (Equiv.swap p p' q) q' * Equiv.swap p p', ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    apply Equiv.swap_apply_of_ne_of_ne _ h'
    intro e
    have := congrArg (Equiv.swap p p') e
    rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at this
    exact h this
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- The mean over the numberings. T bounds the sums of A over I x I and over the diagonal. -/
lemma paired_mean {A : α → α → ℝ} {I : Finset α} {k : ℕ} (hI : #I = 2 * k) {T : ℝ}
    (h1 : 0 ≤ ∑ l ∈ I, ∑ l' ∈ I, A l l') (h2 : ∑ l ∈ I, ∑ l' ∈ I, A l l' ≤ 2 * k * T)
    (h3 : 0 ≤ ∑ l ∈ I, A l l) (h4 : ∑ l ∈ I, A l l ≤ 2 * k * T) :
    |avg (fun e : Fin k × Bool ≃ {l // l ∈ I} => paired A e)| ≤ max T 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : ∀ e : Fin 0 × Bool ≃ {l // l ∈ I}, paired A e = 0 := by intro e; simp [paired]
    simp [this, avg]
  have k0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let E := Fin k × Bool ≃ {l // l ∈ I}
  have neE : Nonempty E := Fintype.card_eq.1 (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe, hI, mul_comm])
  have M0 : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  set v : Fin k × Bool → Fin k × Bool → ℝ := fun p q => ∑ e : E, A (e p) (e q) with hv
  let j0 : Fin k := ⟨0, hk⟩
  set V := v (j0, true) (j0, false) with hV
  have same : ∀ p q, p ≠ q → v p q = V := by
    intro p q pq
    obtain ⟨τ, t1, t2⟩ := move (show ((j0, true) : Fin k × Bool) ≠ (j0, false) by simp) pq
    rw [hV, hv]; simp only
    rw [← Equiv.sum_comp (Equiv.equivCongr τ (Equiv.refl {l // l ∈ I}))]
    apply sum_congr rfl; intro e _
    have ap : ∀ x, (Equiv.equivCongr τ (Equiv.refl {l // l ∈ I}) e) x = e (τ.symm x) := fun x => rfl
    rw [ap, ap, ← t1, ← t2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have full : ∀ e : E, ∑ p, ∑ q, A (e p) (e q) = ∑ l ∈ I, ∑ l' ∈ I, A l l' := by
    intro e
    rw [Equiv.sum_comp e fun x => ∑ q, A x (e q), ← sum_coe_sort I]
    exact sum_congr rfl fun x _ => by rw [Equiv.sum_comp e fun y => A x y, ← sum_coe_sort I]
  have diag : ∀ e : E, ∑ p, A (e p) (e p) = ∑ l ∈ I, A l l := by
    intro e; rw [Equiv.sum_comp e fun x => A x x, ← sum_coe_sort I]
  have cp : (Fintype.card (Fin k × Bool) : ℝ) = 2 * k := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
  have eq : (2 * (k : ℝ)) * (2 * k - 1) * V = Fintype.card E * (∑ l ∈ I, ∑ l' ∈ I, A l l' - ∑ l ∈ I, A l l) := by
    have s1 : ∑ p, ∑ q, v p q = Fintype.card E * ∑ l ∈ I, ∑ l' ∈ I, A l l' := by
      rw [hv]; simp only
      rw [sum_congr rfl fun p _ => sum_comm, sum_comm, sum_congr rfl fun e _ => full e, sum_const, card_univ, nsmul_eq_mul]
    have s2 : ∑ p, v p p = Fintype.card E * ∑ l ∈ I, A l l := by
      rw [hv]; simp only
      rw [sum_comm, sum_congr rfl fun e _ => diag e, sum_const, card_univ, nsmul_eq_mul]
    have s3 : ∑ p, ∑ q, v p q = ∑ p, v p p + (2 * (k : ℝ)) * (2 * k - 1) * V := by
      have : ∀ p, ∑ q, v p q = v p p + (2 * k - 1) * V := by
        intro p
        rw [← add_sum_erase _ _ (mem_univ p), sum_congr rfl fun q hq => same p q (ne_of_mem_erase hq).symm, sum_const,
          card_erase_of_mem (mem_univ p), nsmul_eq_mul, Nat.cast_sub (by rw [card_univ]; exact Fintype.card_pos_iff.2 ⟨p⟩), card_univ, cp]
        simp
      rw [sum_congr rfl fun p _ => this p, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, cp]; ring
    rw [mul_sub (Fintype.card E : ℝ), ← s1, ← s2, s3]; ring
  have av : avg (fun e : E => paired A e) = k * V / Fintype.card E := by
    unfold avg paired
    rw [sum_comm]
    congr 1
    have : ∀ j, ∑ e : E, A (e (j, true)) (e (j, false)) = V := fun j => same _ _ (by simp)
    rw [sum_congr rfl fun j _ => this j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have T0 : 0 ≤ T := by
    by_contra c
    push Not at c
    have : 2 * (k : ℝ) * T < 0 := by nlinarith
    linarith
  rw [max_eq_left T0]
  change |avg (fun e : E => paired A e)| ≤ T
  rw [av, abs_div, abs_of_pos M0, div_le_iff₀ M0]
  have b : |∑ l ∈ I, ∑ l' ∈ I, A l l' - ∑ l ∈ I, A l l| ≤ 2 * k * T := by rw [abs_le]; constructor <;> linarith
  have := congrArg abs eq
  rw [abs_mul, abs_mul (Fintype.card E : ℝ), abs_of_pos M0, abs_of_pos (show 0 < 2 * (k : ℝ) * (2 * k - 1) by nlinarith)] at this
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < k by linarith)]
  have h5 := mul_le_mul_of_nonneg_left b M0.le
  rw [← this] at h5
  have h6 := mul_nonneg (abs_nonneg V) (show 0 ≤ (k : ℝ) - 1 by linarith)
  have h7 : (2 * (k : ℝ)) * ((2 * k - 1) * |V|) ≤ (2 * k) * (Fintype.card E * T) := by linarith
  have h8 := le_of_mul_le_mul_left h7 (by linarith)
  nlinarith

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Deviations of the pairing sums of a family of sets. -/
theorem pairing_tail {A : α → α → ℝ} {μ : ℝ} (μ0 : 0 < μ) (hA : ∀ l l', |A l l'| ≤ μ) (I : X → Finset α) (k : X → ℕ)
    (hI : ∀ a, #(I a) = 2 * k a) {R : ℝ} (R0 : 0 < R) (hR : ∑ a, 2 * (k a : ℝ) ≤ R) {u : ℝ} (u0 : 0 ≤ u) :
    (#{e : ∀ a, (Fin (k a) × Bool ≃ {l // l ∈ I a}) | Real.sqrt (128 * μ ^ 2 * R * u) < |∑ a, (paired A (e a) - avg (paired A (I := I a) (k := k a)))|} : ℝ) ≤
      2 * Real.exp (-u) * Fintype.card (∀ a, (Fin (k a) × Bool ≃ {l // l ∈ I a})) := by
  set y := Real.sqrt (128 * μ ^ 2 * R * u) with hy
  have y2 : y ^ 2 = 128 * μ ^ 2 * R * u := Real.sq_sqrt (by positivity)
  have y0 : 0 ≤ y := Real.sqrt_nonneg _
  let E : X → Type := fun a => Fin (k a) × Bool ≃ {l // l ∈ I a}
  have neE : ∀ a, Nonempty (E a) := fun a =>
    Fintype.card_eq.1 (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe, hI, mul_comm])
  have mgf : ∀ t : ℝ, ∑ e : ∀ a, E a, Real.exp (t * ∑ a, (paired A (e a) - avg (paired A (I := I a) (k := k a)))) ≤
      Fintype.card (∀ a, E a) * Real.exp (32 * μ ^ 2 * t ^ 2 * R) := by
    intro t
    have each : ∀ a, ∑ e : E a, Real.exp (t * (paired A e - avg (paired A (I := I a) (k := k a)))) ≤
        Fintype.card (E a) * Real.exp (32 * μ ^ 2 * t ^ 2 * (2 * k a)) := by
      intro a
      have h := shuffle (Classical.choice (neE a)) (fun e => t * paired A e) (c := |t| * (4 * μ)) (by positivity) (by
        intro e i j
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (paired_swap hA e i j) (abs_nonneg _))
      have av : avg (fun e : E a => t * paired A e) = t * avg (paired A (I := I a) (k := k a)) := by
        unfold avg; rw [← mul_sum]; ring
      rw [av] at h
      simp only [← mul_sub] at h
      refine h.trans (le_of_eq ?_)
      congr 2
      rw [Fintype.card_coe, hI, mul_pow, sq_abs]; push_cast; ring
    have pr : ∑ e : ∀ a, E a, Real.exp (t * ∑ a, (paired A (e a) - avg (paired A (I := I a) (k := k a)))) =
        ∏ a, ∑ e : E a, Real.exp (t * (paired A e - avg (paired A (I := I a) (k := k a)))) := by
      rw [prod_univ_sum, Fintype.piFinset_univ]
      exact sum_congr rfl fun e _ => by rw [mul_sum, Real.exp_sum]
    rw [pr]
    refine (prod_le_prod₀ (fun a _ => sum_nonneg fun e _ => (Real.exp_pos _).le) fun a _ => each a).trans ?_
    rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, Fintype.card_pi]
    push_cast
    gcongr
  have one : ∀ s : ℝ, |s| = 1 → (#{e : ∀ a, E a | y < s * ∑ a, (paired A (e a) - avg (paired A (I := I a) (k := k a)))} : ℝ) ≤
      Real.exp (-u) * Fintype.card (∀ a, E a) := by
    intro s hs
    set t := y / (64 * μ ^ 2 * R) with ht
    have t0 : 0 ≤ t := by positivity
    have ss : s ^ 2 = 1 := by rw [← sq_abs, hs]; norm_num
    have h := mgf (t * s)
    have P := Real.exp_pos (t * y)
    apply le_of_mul_le_mul_right _ P
    calc _ = ∑ e ∈ univ.filter (fun e : ∀ a, E a => y < s * ∑ a, (paired A (e a) - avg (paired A (I := I a) (k := k a)))), Real.exp (t * y) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ univ.filter (fun e : ∀ a, E a => y < s * ∑ a, (paired A (e a) - avg (paired A (I := I a) (k := k a)))),
          Real.exp (t * s * ∑ a, (paired A (e a) - avg (paired A (I := I a) (k := k a)))) := by
          apply sum_le_sum; intro e he
          apply Real.exp_le_exp.2
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mem_filter.1 he).2.le t0
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le
      _ ≤ _ := h
      _ = _ := by
          have : Real.exp (32 * μ ^ 2 * (t * s) ^ 2 * R) = Real.exp (-u) * Real.exp (t * y) := by
            rw [← Real.exp_add]; congr 1
            rw [mul_pow, ss, ht, mul_one]
            have : u = y ^ 2 / (128 * μ ^ 2 * R) := by rw [y2]; field_simp
            rw [this]; field_simp; ring
          rw [this]; ring
  have p := one 1 (by norm_num)
  have q := one (-1) (by norm_num)
  have sub : univ.filter (fun e : ∀ a, E a => y < |∑ a, (paired A (e a) - avg (paired A (I := I a) (k := k a)))|) ⊆
      univ.filter (fun e : ∀ a, E a => y < 1 * ∑ a, (paired A (e a) - avg (paired A (I := I a) (k := k a)))) ∪
      univ.filter (fun e : ∀ a, E a => y < -1 * ∑ a, (paired A (e a) - avg (paired A (I := I a) (k := k a)))) := by
    intro e he
    rw [mem_union, mem_filter, mem_filter, one_mul, neg_one_mul]
    rcases lt_abs.1 (mem_filter.1 he).2 with c | c
    · exact Or.inl ⟨mem_univ _, c⟩
    · exact Or.inr ⟨mem_univ _, c⟩
  have := (Nat.cast_le (α := ℝ)).2 ((card_le_card sub).trans (card_union_le _ _))
  push_cast at this
  change (#(univ.filter (fun e : ∀ a, E a => y < |∑ a, (paired A (e a) - avg (paired A (I := I a) (k := k a)))|)) : ℝ) ≤ _
  linarith

end DiagonalFourth
