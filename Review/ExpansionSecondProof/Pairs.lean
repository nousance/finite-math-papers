module

public import Review.ExpansionSecondProof.Metric
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! # Common zero coordinates of two independent relations at many primes -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open ZMod (stdAddChar)
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight)

variable {m N : ℕ}

theorem red_eq_zero_iff {Q p : ℕ} [NeZero Q] (hd : p ∣ Q) (x : Fin N → ZMod Q) (i : Fin N) :
    red hd x i = 0 ↔ p ∣ (x i).val := by
  unfold red
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

theorem sn_scale (d Q : ℕ) [NeZero Q] [NeZero (d * Q)] (k : ℤ) :
    sn (((d : ℤ) * k : ℤ) : ZMod (d * Q)) = sn ((k : ℤ) : ZMod Q) := by
  unfold sn
  congr 3
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  have h : ((d * Q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (d * Q)
  push_cast at h ⊢
  have hd : (d : ℂ) ≠ 0 := left_ne_zero_of_mul h
  have hQ : (Q : ℂ) ≠ 0 := right_ne_zero_of_mul h
  congr 1
  field_simp

/-- A nonzero vector of residues is, up to a scale, a primitive vector at a divisor. -/
theorem exists_primitive {Q : ℕ} [hQ₀ : NeZero Q] (z : Fin N → ZMod Q) (hz : z ≠ 0) :
    ∃ Q', ∃ _ : NeZero Q', Q' ∣ Q ∧ 1 < Q' ∧ ∃ w : Fin N → ZMod Q', PrimV w ∧
      (∀ i, sn (2 * w i) = sn (2 * z i)) ∧ ∀ y, test z y = 0 → test w y = 0 := by
  let d := Nat.gcd Q (univ.gcd fun i => (z i).val)
  have hdQ : d ∣ Q := Nat.gcd_dvd_left _ _
  have hdz (i : Fin N) : d ∣ (z i).val := (Nat.gcd_dvd_right _ _).trans (gcd_dvd (mem_univ i))
  have hgcd (e : ℕ) (h : e ∣ Q) (h' : ∀ i, e ∣ (z i).val) : e ∣ d :=
    Nat.dvd_gcd h (dvd_gcd fun i _ => h' i)
  clear_value d
  obtain ⟨Q', hQ'⟩ := hdQ
  have hd₀ : d ≠ 0 := by
    intro h
    exact NeZero.ne Q (hQ'.trans (by rw [h, zero_mul]))
  have hQ'₀ : Q' ≠ 0 := by
    intro h
    exact NeZero.ne Q (hQ'.trans (by rw [h, mul_zero]))
  have hne : NeZero Q' := ⟨hQ'₀⟩
  choose k hk using hdz
  have hzk (i : Fin N) : z i = ((d * k i : ℕ) : ZMod Q) := by
    rw [← hk i, ZMod.natCast_zmod_val]
  refine ⟨Q', hne, ⟨d, by rw [hQ', mul_comm]⟩, ?_, fun i => (k i : ZMod Q'), ?_, ?_, ?_⟩
  · rcases Nat.lt_or_ge 1 Q' with h | h
    · exact h
    · exfalso
      have h1 : Q' = 1 := by omega
      rw [h1, mul_one] at hQ'
      apply hz
      funext i
      rw [hzk, ← hQ', Nat.cast_mul, ZMod.natCast_self, zero_mul]; rfl
  · intro p hp hpQ' h0
    have hpk (i : Fin N) : p ∣ k i := by
      have := congrFun h0 i
      unfold red at this
      rw [map_natCast] at this
      exact (ZMod.natCast_eq_zero_iff _ _).mp this
    have h₁ : d * p ∣ d := by
      refine hgcd _ ?_ fun i => ?_
      · exact (Nat.mul_dvd_mul_left d hpQ').trans (dvd_of_eq hQ'.symm)
      · rw [hk i]
        exact Nat.mul_dvd_mul_left d (hpk i)
    have h₂ := Nat.le_of_dvd (Nat.pos_of_ne_zero hd₀) h₁
    have := hp.two_le
    nlinarith [Nat.pos_of_ne_zero hd₀]
  · intro i
    subst hQ'
    rw [hzk]
    have := sn_scale d Q' (2 * k i)
    push_cast at this ⊢
    rw [← this]
    congr 1
    ring
  · intro y hy
    subst hQ'
    have h₁ : (((d * Q' : ℕ) : ℤ)) ∣ d * ∑ i, (k i : ℤ) * val (y i) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [← hy]
      unfold test
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hzk i]
      push_cast
      ring
    push_cast at h₁
    have h₂ := Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hd₀) h₁
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h₂
    rw [← h₂]
    unfold test
    push_cast
    rfl

/-- Two vectors independent modulo each prime divisor of Q. -/
def Indep {Q : ℕ} (x y : Fin N → ZMod Q) : Prop :=
  ∀ (p : ℕ) (_ : p.Prime) (hd : p ∣ Q) (a b : ZMod p),
    (∀ i, a * red hd x i + b * red hd y i = 0) → a = 0 ∧ b = 0

/-- The number of common zeros, summed over the primes. -/
def zeros {Q : ℕ} (x y : Fin N → ZMod Q) : ℕ :=
  ∑ p ∈ Q.primeFactors, (univ.filter fun i => p ∣ (x i).val ∧ p ∣ (y i).val).card

/-- Every nontrivial combination is far from the integers after doubling. -/
def Far {Q : ℕ} [NeZero Q] (c : ℝ) (x y : Fin N → ZMod Q) : Prop :=
  ∀ h g : ZMod Q, (h ≠ 0 ∨ g ≠ 0) → c ≤ ∑ i, sn (2 * (h * x i + g * y i))

theorem zero_of_primes {Q : ℕ} [NeZero Q] (hQ : Squarefree Q) (h : ZMod Q)
    (hp : ∀ (p : ℕ) (_ : p.Prime) (hd : p ∣ Q), ZMod.castHom hd (ZMod p) h = 0) : h = 0 := by
  have h₁ : Q ∣ h.val := by
    refine (dvd_of_eq (Nat.prod_primeFactors_of_squarefree hQ).symm).trans ?_
    apply Finset.prod_primes_dvd
    · exact fun p hp => (Nat.prime_of_mem_primeFactors hp).prime
    · intro p hpQ
      have := hp p (Nat.prime_of_mem_primeFactors hpQ) (Nat.dvd_of_mem_primeFactors hpQ)
      rwa [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at this
  have h₂ := (ZMod.natCast_eq_zero_iff h.val Q).mpr h₁
  rwa [ZMod.natCast_zmod_val] at h₂

theorem far_of_not_near {D X : ℕ} {τ : ℝ} {B : Fin m → Fin N → Fin 5} (hB : ¬ Near D X τ B)
    {Q : ℕ} [NeZero Q] (hQ : Modest D X Q) {x y : Fin N → ZMod Q} (hxy : Indep x y)
    (hx : ∀ i, test x (B i) = 0) (hy : ∀ i, test y (B i) = 0) : Far (τ * m) x y := by
  intro h g hhg
  by_contra! hlt
  let z : Fin N → ZMod Q := fun i => h * x i + g * y i
  have hz : z ≠ 0 := by
    intro hz
    have key : ∀ (p : ℕ) (_ : p.Prime) (hd : p ∣ Q),
        ZMod.castHom hd (ZMod p) h = 0 ∧ ZMod.castHom hd (ZMod p) g = 0 := by
      intro p hp hd
      refine hxy p hp hd _ _ fun i => ?_
      have := congrArg (ZMod.castHom hd (ZMod p)) (congrFun hz i)
      simpa only [z, map_add, map_mul, Pi.zero_apply, map_zero, red] using this
    rcases hhg with h' | h'
    · exact h' (zero_of_primes hQ.sqf h fun p hp hd => (key p hp hd).1)
    · exact h' (zero_of_primes hQ.sqf g fun p hp hd => (key p hp hd).2)
  obtain ⟨Q', h₀, hd, h1, w, hw, hsn, htest⟩ := exists_primitive z hz
  refine hB ⟨Q', ⟨hQ.sqf.squarefree_of_dvd hd, h1, (Nat.le_of_dvd (NeZero.pos Q) hd).trans hQ.le,
    fun p hp hpd => hQ.primes p hp (hpd.trans hd)⟩, w, hw, fun i => ?_, h₀, ?_⟩
  · apply htest
    have : test z (B i) = h * test x (B i) + g * test y (B i) := by
      simp only [test, z, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [this, hx, hy, mul_zero, mul_zero, add_zero]
  · simp only [hsn]
    exact hlt

/-- The probability that one row passes a far pair of tests. -/
theorem mass_pair_le {l : Fin N → Fin 5 → ℝ} (hl' : ∀ j, Law (l j)) {a c : ℝ} (ha : 0 ≤ a)
    (hl : ∀ j, Mild a (l j)) {Q : ℕ} [NeZero Q] (x y : Fin N → ZMod Q) (h : Far c x y) :
    mass (weight l) (fun v => test x v = 0 ∧ test y v = 0) ≤
      (1 + (Q : ℝ)^2 * Real.exp (-(a * c))) / (Q : ℝ)^2 := by
  have hQ₀ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hinv : (Q : ℂ)^2 * (mass (weight l) (fun v => test x v = 0 ∧ test y v = 0) : ℂ) =
      ∑ z : ZMod Q × ZMod Q, ∏ i, phi (l i) (z.1 * x i + z.2 * y i) := by
    have h₁ (z : ZMod Q × ZMod Q) : ∏ i, phi (l i) (z.1 * x i + z.2 * y i) =
        ∑ v : Fin N → Fin 5, (weight l v : ℂ) *
          (stdAddChar (z.1 * test x v) * stdAddChar (z.2 * test y v)) := by
      have := trans_word l (fun i => z.1 * x i + z.2 * y i) 1
      simp only [one_mul] at this
      rw [← this]
      refine sum_congr rfl fun v _ => ?_
      rw [← AddChar.map_add_eq_mul]
      congr 2
      simp only [test, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    simp only [h₁]
    rw [sum_comm]
    have h₂ (v : Fin N → Fin 5) : ∑ z : ZMod Q × ZMod Q, (weight l v : ℂ) *
        (stdAddChar (z.1 * test x v) * stdAddChar (z.2 * test y v)) =
        (Q : ℂ)^2 * ((if test x v = 0 ∧ test y v = 0 then weight l v else 0 : ℝ) : ℂ) := by
      rw [← mul_sum, Fintype.sum_prod_type]
      simp only [← mul_sum]
      rw [← sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar Q),
        AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar Q), ZMod.card]
      by_cases hx : test x v = 0 <;> by_cases hy : test y v = 0 <;> simp [hx, hy] <;> ring
    simp only [h₂, ← mul_sum, mass, Complex.ofReal_sum]
    congr!
  have hn := congrArg (fun z : ℂ => ‖z‖) hinv
  simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at hn
  rw [abs_of_nonneg (mass_nonneg (Law.weight hl').nonneg _)] at hn
  rw [le_div_iff₀' (by positivity), hn]
  refine (norm_sum_le _ _).trans ?_
  rw [← add_sum_erase _ _ (mem_univ ((0, 0) : ZMod Q × ZMod Q))]
  apply add_le_add
  · rw [norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    refine (hl i Q _).trans ?_
    simp
  · refine (sum_le_card_nsmul _ _ (Real.exp (-(a * c))) fun z hz => ?_).trans ?_
    · have hz : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
        by_contra! hc
        exact (mem_erase.mp hz).1 (Prod.ext hc.1 hc.2)
      rw [norm_prod]
      refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hl i Q _).trans ?_
      rw [← Real.exp_sum, sum_neg_distrib, ← mul_sum]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (h _ _ hz) ha))
    · rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have : ((univ : Finset (ZMod Q × ZMod Q)).erase (0,0)).card ≤ Q ^ 2 := by
        refine (card_erase_le).trans ?_
        rw [card_univ, Fintype.card_prod, ZMod.card, sq]
      exact_mod_cast this

/-! ## Weighted count of pairs -/

theorem card_multiples_le {Q d : ℕ} [NeZero Q] (hd : d ∣ Q) :
    (univ.filter fun a : ZMod Q => d ∣ a.val).card ≤ Q / d := by
  have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos Q)
  calc _ ≤ (range (Q/d)).card := by
        refine card_le_card_of_injOn (fun a => a.val / d) ?_ ?_
        · intro a _
          rw [mem_coe, mem_range]
          exact Nat.div_lt_div_of_lt_of_dvd hd (ZMod.val_lt a)
        · intro a ha b hb he
          have ha := (mem_filter.mp ha).2
          have hb := (mem_filter.mp hb).2
          apply ZMod.val_injective Q
          rw [← Nat.div_mul_cancel ha, ← Nat.div_mul_cancel hb]
          exact congrArg (· * d) he
    _ = _ := card_range _

theorem sum_pair_weights_le {Q : ℕ} [NeZero Q] (hQ : Squarefree Q) {c : ℝ} (hc : 0 ≤ c) :
    ∑ z : ZMod Q × ZMod Q, ∏ p ∈ Q.primeFactors,
      (1 + if p ∣ z.1.val ∧ p ∣ z.2.val then c else 0) ≤
      (Q : ℝ)^2 * ∏ p ∈ Q.primeFactors, (1 + c / (p : ℝ)^2) := by
  have hQ₀ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  simp only [prod_one_add]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun T hT => ?_
  have hT := mem_powerset.mp hT
  let d := ∏ p ∈ T, p
  have hdQ : d ∣ Q := (prod_dvd_prod_of_subset _ _ _ hT).trans (Nat.prod_primeFactors_dvd Q)
  have hprime : ∀ p ∈ T, Prime p := fun p hp => (Nat.prime_of_mem_primeFactors (hT hp)).prime
  have h₁ (z : ZMod Q × ZMod Q) : ∏ p ∈ T, (if p ∣ z.1.val ∧ p ∣ z.2.val then c else 0) ≤
      if d ∣ z.1.val ∧ d ∣ z.2.val then c ^ T.card else 0 := by
    by_cases h : ∀ p ∈ T, p ∣ z.1.val ∧ p ∣ z.2.val
    · rw [prod_congr rfl fun p hp => ite_eq_left (h p hp), prod_const, ite_eq_left]
      exact ⟨prod_primes_dvd _ hprime fun p hp => (h p hp).1,
        prod_primes_dvd _ hprime fun p hp => (h p hp).2⟩
    · push Not at h
      obtain ⟨p, hp, h⟩ := h
      rw [prod_eq_zero hp (ite_eq_right fun hh => h hh.1 hh.2)]
      split <;> positivity
  refine (sum_le_sum fun z _ => h₁ z).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, prod_div_distrib, prod_const]
  have h₂ : (univ.filter fun z : ZMod Q × ZMod Q => d ∣ z.1.val ∧ d ∣ z.2.val).card ≤
      (Q/d) * (Q/d) := by
    rw [← univ_product_univ, filter_product (fun a : ZMod Q => d ∣ a.val)
      (fun a : ZMod Q => d ∣ a.val), card_product]
    exact Nat.mul_le_mul (card_multiples_le hdQ) (card_multiples_le hdQ)
  have hd₀ : (0 : ℝ) < d := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hdQ (NeZero.pos Q)
  have h₃ : ((Q/d : ℕ) : ℝ) = Q / d := Nat.cast_div hdQ hd₀.ne'
  have h₄ : ∏ p ∈ T, (p : ℝ)^2 = (d : ℝ)^2 := by
    rw [prod_pow]; push_cast [d]; rfl
  rw [h₄]
  calc _ ≤ ((Q/d * (Q/d) : ℕ) : ℝ) * c ^ T.card :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) (by positivity)
    _ = _ := by push_cast [h₃]; field_simp

theorem sum_inv_sq_le {D : ℕ} (hD : 0 < D) (S : Finset ℕ) (hS : ∀ p ∈ S, D < p) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ)^2 ≤ (1 : ℝ) / (D : ℝ) := by
  have key : ∀ n, ∑ p ∈ (range n).filter (D < ·), (1 : ℝ) / (p : ℝ)^2 ≤
      (1 : ℝ) / (D : ℝ) - (1 : ℝ) / ((max D (n-1) : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [range_add_one, filter_insert]
      split
      next h =>
        rw [sum_insert (by simp)]
        have e₁ : max D (n - 1) = n - 1 := by omega
        have e₂ : max D (n + 1 - 1) = n := by omega
        rw [e₁] at ih
        rw [e₂]
        have hn : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
        have e₃ : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [e₃] at ih
        have h₅ : 1 / (n : ℝ)^2 ≤ 1 / ((n : ℝ) - 1) - 1 / n := by
          rw [div_sub_div _ _ (by linarith) (by linarith),
            div_le_div_iff₀ (by positivity) (by nlinarith)]
          nlinarith
        linarith
      next h =>
        have e₁ : max D (n - 1) = D := by omega
        have e₂ : max D (n + 1 - 1) = D := by omega
        rw [e₁] at ih
        rwa [e₂]
  have h₁ : S ⊆ (range (S.sup id + 1)).filter (D < ·) := by
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hp)), hS p hp⟩
  refine (sum_le_sum_of_subset_of_nonneg h₁ fun _ _ _ => by positivity).trans ((key _).trans ?_)
  have : (0 : ℝ) ≤ (1 : ℝ) / ((max D (S.sup id + 1 - 1) : ℕ) : ℝ) := by positivity
  linarith

theorem sum_zeros_le {D X Q : ℕ} [NeZero Q] (hD : 0 < D) (hQ : Modest D X Q) {F : ℝ}
    (hF : 0 ≤ F) :
    ∑ z : Fin N → ZMod Q × ZMod Q, Real.exp (F * zeros (fun i => (z i).1) (fun i => (z i).2)) ≤
      ((Q : ℝ)^2 * Real.exp (Real.exp F / D)) ^ N := by
  have h₁ (z : Fin N → ZMod Q × ZMod Q) :
      Real.exp (F * zeros (fun i => (z i).1) (fun i => (z i).2)) =
        ∏ i, ∏ p ∈ Q.primeFactors,
          (1 + if p ∣ (z i).1.val ∧ p ∣ (z i).2.val then Real.exp F - 1 else 0) := by
    have (i : Fin N) (p : ℕ) :
        (1 + if p ∣ (z i).1.val ∧ p ∣ (z i).2.val then Real.exp F - 1 else 0) =
          Real.exp (F * if p ∣ (z i).1.val ∧ p ∣ (z i).2.val then 1 else 0) := by
      split <;> simp
    simp only [this, ← Real.exp_sum, ← mul_sum]
    congr 2
    unfold zeros
    rw [sum_comm]
    push_cast [card_filter]
    rfl
  simp only [h₁]
  have h₂ := Fintype.prod_sum (fun (_ : Fin N) (z : ZMod Q × ZMod Q) => ∏ p ∈ Q.primeFactors,
    (1 + if p ∣ z.1.val ∧ p ∣ z.2.val then Real.exp F - 1 else 0))
  rw [prod_const, card_univ, Fintype.card_fin] at h₂
  rw [← h₂]
  have hc : 0 ≤ Real.exp F - 1 := by linarith [Real.one_le_exp hF]
  apply pow_le_pow_left₀
  · refine sum_nonneg fun z _ => prod_nonneg fun p _ => ?_
    split <;> linarith
  · refine (sum_pair_weights_le hQ.sqf hc).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∏ p ∈ Q.primeFactors, (1 + (Real.exp F - 1) / (p : ℝ)^2)
        ≤ ∏ p ∈ Q.primeFactors, Real.exp (Real.exp F * (1 / (p : ℝ)^2)) := by
          refine prod_le_prod₀ (fun p _ => by positivity) fun p _ => ?_
          have h₃ : (Real.exp F - 1) / (p : ℝ)^2 ≤ Real.exp F * (1 / (p : ℝ)^2) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith [Real.add_one_le_exp (Real.exp F * (1 / (p : ℝ)^2))]
      _ = Real.exp (Real.exp F * ∑ p ∈ Q.primeFactors, 1 / (p : ℝ)^2) := by
          rw [← Real.exp_sum, mul_sum]
      _ ≤ _ := by
          rw [div_eq_mul_one_div (Real.exp F)]
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact sum_inv_sq_le hD _ fun p hp =>
            hQ.primes p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

/-- Two independent relations at a modest order with at least K common zeros. -/
def ManyZeros (D X : ℕ) (K : ℝ) (B : Fin m → Fin N → Fin 5) : Prop :=
  ∃ Q, Modest D X Q ∧ ∃ x y : Fin N → ZMod Q, Indep x y ∧ (∀ i, test x (B i) = 0) ∧
    (∀ i, test y (B i) = 0) ∧ K ≤ zeros x y

/-- The estimate (pairs-est). -/
theorem mass_manyZeros {l : Fin (m+1) → Fin 5 → ℝ} (hl : ∀ j, Law (l j)) {a : ℝ} (ha : 0 ≤ a)
    (hm : ∀ j, Mild a (l j)) {D X : ℕ} (hD : 0 < D) {τ F K : ℝ} (hF : 0 ≤ F) :
    mass (weight fun _ : Fin m => weight l) (fun B => ManyZeros D X K B ∧ ¬ Near D X τ B) ≤
      X ^ 3 * Real.exp (-(F * K) + (m+1) * (Real.exp F / D) +
        m * (X ^ 2 * Real.exp (-(a * (τ * m))))) := by
  have hlaw := Law.weight (ι := Fin m) (fun _ : Fin m => Law.weight hl)
  set ε := Real.exp (-(a * (τ * m)))
  let Ev (Q : ℕ) (B : Fin m → Fin (m+1) → Fin 5) : Prop :=
    ∃ _ : NeZero Q, Modest D X Q ∧ ∃ z : Fin (m+1) → ZMod Q × ZMod Q,
      (Far (τ * m) (fun i => (z i).1) (fun i => (z i).2) ∧
        K ≤ zeros (fun i => (z i).1) (fun i => (z i).2)) ∧
      ∀ i, test (fun i => (z i).1) (B i) = 0 ∧ test (fun i => (z i).2) (B i) = 0
  refine (mass_mono hlaw.nonneg (F := fun B => ∃ Q ∈ Icc 1 X, Ev Q B) ?_).trans ?_
  · rintro B ⟨⟨Q, hQ, x, y, hxy, hx, hy, hK⟩, hB⟩
    have hQ1 := hQ.one_lt
    have h₀ : NeZero Q := ⟨by omega⟩
    exact ⟨Q, mem_Icc.mpr ⟨hQ1.le, hQ.le⟩, h₀, hQ, fun i => (x i, y i),
      ⟨far_of_not_near hB hQ hxy hx hy, hK⟩, fun i => ⟨hx i, hy i⟩⟩
  refine (mass_exists_mem_le_card hlaw.nonneg _ _ (c := X ^ 2 * Real.exp (-(F * K) +
    (m+1) * (Real.exp F / D) + m * (X ^ 2 * ε))) ?_).trans (le_of_eq ?_)
  · intro Q hQ
    obtain ⟨hQ1, hQX⟩ := mem_Icc.mp hQ
    have h₀ : NeZero Q := ⟨by omega⟩
    have hQ₀ : (0 : ℝ) < Q := by exact_mod_cast hQ1
    by_cases hmod : Modest D X Q
    swap
    · refine le_trans (le_of_eq ?_) (by positivity)
      exact sum_eq_zero fun B _ => ite_eq_right fun ⟨_, h, _⟩ => hmod h
    let C := univ.filter fun z : Fin (m+1) → ZMod Q × ZMod Q =>
      Far (τ * m) (fun i => (z i).1) (fun i => (z i).2) ∧
        K ≤ zeros (fun i => (z i).1) (fun i => (z i).2)
    let row : ℝ := (1 + (Q : ℝ)^2 * ε) / (Q : ℝ)^2
    have hrow : 0 ≤ row := by positivity
    have h₁ : mass (weight fun _ : Fin m => weight l) (Ev Q) ≤ C.card * row ^ m := by
      refine (mass_mono hlaw.nonneg (F := fun B => ∃ z ∈ C, ∀ i,
        test (fun i => (z i).1) (B i) = 0 ∧ test (fun i => (z i).2) (B i) = 0) ?_).trans
        (mass_exists_mem_le_card hlaw.nonneg C _ fun z hz => ?_)
      · rintro B ⟨_, _, z, hz, h⟩
        exact ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩, h⟩
      · have := mass_forall (fun _ : Fin m => weight l)
          (fun _ y => test (fun i => (z i).1) y = 0 ∧ test (fun i => (z i).2) y = 0)
        rw [this, prod_const, card_univ, Fintype.card_fin]
        exact pow_le_pow_left₀ (mass_nonneg (Law.weight hl).nonneg _)
          (mass_pair_le hl ha hm _ _ (mem_filter.mp hz).2.1) m
    have h₂ : (C.card : ℝ) ≤ Real.exp (-(F * K)) *
        ((Q : ℝ)^2 * Real.exp (Real.exp F / D)) ^ (m+1) := by
      calc (C.card : ℝ) = ∑ z ∈ C, (1 : ℝ) := by simp
        _ ≤ ∑ z ∈ C, Real.exp (-(F * K)) *
              Real.exp (F * zeros (fun i => (z i).1) (fun i => (z i).2)) := by
          refine sum_le_sum fun z hz => ?_
          rw [← Real.exp_add, Real.one_le_exp_iff]
          have := mul_le_mul_of_nonneg_left (mem_filter.mp hz).2.2 hF
          linarith
        _ ≤ ∑ z : Fin (m+1) → ZMod Q × ZMod Q, Real.exp (-(F * K)) *
              Real.exp (F * zeros (fun i => (z i).1) (fun i => (z i).2)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_zeros_le hD hmod hF) (Real.exp_pos _).le
    refine h₁.trans ((mul_le_mul_of_nonneg_right h₂ (pow_nonneg hrow m)).trans ?_)
    have e : ((Q : ℝ)^2 * Real.exp (Real.exp F / D)) ^ (m+1) * row ^ m =
        (Q : ℝ)^2 * Real.exp (Real.exp F / D) ^ (m+1) * (1 + (Q : ℝ)^2 * ε) ^ m := by
      rw [mul_pow, pow_succ ((Q : ℝ)^2)]
      have : ((Q : ℝ)^2) ^ m * row ^ m = (1 + (Q : ℝ)^2 * ε) ^ m := by
        rw [← mul_pow]; congr 1; simp only [row]; field_simp
      rw [← this]; ring
    rw [mul_assoc, e]
    have h₃ : (1 + (Q : ℝ)^2 * ε) ^ m ≤ Real.exp (m * (X^2 * ε)) := by
      rw [Real.exp_natCast_mul]
      apply pow_le_pow_left₀ (by positivity)
      have : (Q : ℝ)^2 * ε ≤ X^2 * ε := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact pow_le_pow_left₀ hQ₀.le (by exact_mod_cast hQX) 2
      linarith [Real.add_one_le_exp ((X : ℝ)^2 * ε)]
    have h₄ : Real.exp (Real.exp F / D) ^ (m+1) = Real.exp ((m+1) * (Real.exp F / D)) := by
      rw [← Real.exp_natCast_mul]; push_cast; rfl
    rw [h₄, Real.exp_add, Real.exp_add]
    have h₅ : (Q : ℝ)^2 ≤ X^2 := pow_le_pow_left₀ hQ₀.le (by exact_mod_cast hQX) 2
    calc Real.exp (-(F*K)) * ((Q : ℝ)^2 * Real.exp ((m+1) * (Real.exp F / D)) *
          (1 + (Q : ℝ)^2 * ε) ^ m)
        ≤ Real.exp (-(F*K)) * ((X : ℝ)^2 * Real.exp ((m+1) * (Real.exp F / D)) *
          Real.exp (m * (X^2 * ε))) := by gcongr
      _ = _ := by ring
  · rw [Nat.card_Icc, Nat.add_sub_cancel]
    ring

end FiniteMath.SecondTerm
end
