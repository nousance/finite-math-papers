module

public import Review.ExpansionSecondProof.Cofactor
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! # The rectangular test, with an explicit bound -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Matrix
open scoped Classical Nat
open FiniteMath.Verification.ExpansionSwitch (mass weight)

variable {m N : ℕ}

/-- No rational relation between the columns uses at most L of them. -/
def NoShort (L : ℕ) (B : Fin m → Fin N → Fin 5) : Prop :=
  ∀ u : Fin N → ℤ, u ≠ 0 → (∀ i, dot u (B i) = 0) → L < (univ.filter fun j => u j ≠ 0).card

/-- A relation modulo some prime above D on at most K columns. -/
def Narrow (D K : ℕ) (B : Fin m → Fin N → Fin 5) : Prop :=
  ∃ p : ℕ, p.Prime ∧ D < p ∧ ∃ w : Fin N → ZMod p, w ≠ 0 ∧ (∀ i, test w (B i) = 0) ∧
    (univ.filter fun j => w j ≠ 0).card ≤ K

theorem card_primeFactors_le {n B : ℕ} (h : n ≤ 2 ^ B) : n.primeFactors.card ≤ B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h₁ : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    rw [← prod_const]
    exact prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h₂ := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (h₁.trans (h₂.trans h))

theorem factorial_mul_le (s N : ℕ) (h : s ≤ N) : s ! * 2 ^ s ≤ 2 ^ (2 * N ^ 2) := by
  have h₁ : s ! ≤ N ^ s := (Nat.factorial_le_pow s).trans (Nat.pow_le_pow_left h s)
  have h₂ : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
  calc s ! * 2 ^ s ≤ (2 ^ N) ^ s * 2 ^ s :=
        Nat.mul_le_mul_right _ (h₁.trans (Nat.pow_le_pow_left h₂ s))
    _ = 2 ^ (N * s + s) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (2 * N ^ 2) := by
      apply Nat.pow_le_pow_right (by norm_num)
      have : N * s ≤ N * N := Nat.mul_le_mul_left _ h
      have : s ≤ N * N := h.trans (Nat.le_mul_self N)
      nlinarith

/-- The first event: the cofactors give a rational relation. -/
def RatEvent (L : ℕ) (S : Finset (Fin N)) (I : Finset (Fin m)) (B : Fin m → Fin N → Fin 5) :
    Prop :=
  ∀ i ∉ I, L < (univ.filter fun j => cof S I B j ≠ 0).card ∧ dot (cof S I B) (B i) = 0

/-- The primes above D dividing the value on one further row. -/
def primesAt (D : ℕ) (S : Finset (Fin N)) (I : Finset (Fin m)) (i₀ : Fin m)
    (B : Fin m → Fin N → Fin 5) : Finset ℕ :=
  (dot (cof S I B) (B i₀)).natAbs.primeFactors.filter (D < ·)

/-- The second event: all other rows pass the test modulo one of these primes. -/
def ModEvent (D L : ℕ) (S : Finset (Fin N)) (I : Finset (Fin m)) (i₀ : Fin m)
    (B : Fin m → Fin N → Fin 5) : Prop :=
  ∃ p ∈ primesAt D S I i₀ B, ∀ i ∉ insert i₀ I,
    L < (univ.filter fun j => ((cof S I B j : ℤ) : ZMod p) ≠ 0).card ∧
      ((dot (cof S I B) (B i) : ℤ) : ZMod p) = 0

/-- The cofactor representation of a relation modulo a large prime. -/
theorem exists_cof_long {D L p : ℕ} (hD : L ! * 2 ^ L ≤ D) (hp : p.Prime) (hDp : D < p)
    (B : Fin m → Fin N → Fin 5) (h : NoShort L B) (w : Fin N → ZMod p) (hw : w ≠ 0)
    (hB : ∀ i, test w (B i) = 0) :
    ∃ (S : Finset (Fin N)) (I : Finset (Fin m)), S.card = I.card + 1 ∧
      S.card ≤ (univ.filter fun j => w j ≠ 0).card ∧
      (univ.filter fun j => ((cof S I B j : ℤ) : ZMod p) ≠ 0) = S ∧
      (∀ i, ((dot (cof S I B) (B i) : ℤ) : ZMod p) = 0) ∧ L < S.card := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S, I, hSI, hSw, hsupp, hdot⟩ := exists_cof B w hw hB
  refine ⟨S, I, hSI, hSw, hsupp, hdot, ?_⟩
  by_contra! hS
  have hz (i : Fin m) : dot (cof S I B) (B i) = 0 := by
    have hb := abs_dot_cof_le S I B (B i)
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hdot i)
    apply Int.eq_zero_of_abs_lt_dvd hd
    refine hb.trans_lt ?_
    have : (S.card)! * 2 ^ S.card < p := by
      refine lt_of_le_of_lt ?_ hDp
      refine le_trans ?_ hD
      exact Nat.mul_le_mul (Nat.factorial_le hS) (Nat.pow_le_pow_right (by norm_num) hS)
    exact_mod_cast this
  have hne : cof S I B ≠ 0 := by
    have : 0 < S.card := by omega
    obtain ⟨j, hj⟩ := card_pos.mp this
    rw [← hsupp] at hj
    exact fun h0 => (mem_filter.mp hj).2 (by rw [h0]; simp)
  have h₂ : (univ.filter fun j => cof S I B j ≠ 0) ⊆ S := by
    intro x hx
    by_contra hxS
    apply (mem_filter.mp hx).2
    rw [cof, dite_eq_left hSI, Function.extend_apply', Pi.zero_apply]
    rintro ⟨j, rfl⟩
    exact hxS (S.orderEmbOfFin_mem hSI j)
  exact (h _ hne hz).not_ge ((card_le_card h₂).trans hS)

theorem support_gt {D L p : ℕ} (hD : L ! * 2 ^ L ≤ D) (hp : p.Prime) (hDp : D < p)
    (B : Fin m → Fin N → Fin 5) (h : NoShort L B) (w : Fin N → ZMod p) (hw : w ≠ 0)
    (hB : ∀ i, test w (B i) = 0) : L < (univ.filter fun j => w j ≠ 0).card := by
  obtain ⟨S, I, -, h₁, -, -, h₂⟩ := exists_cof_long hD hp hDp B h w hw hB
  exact h₂.trans_le h₁

theorem narrow_cases {D K L : ℕ} (hD : L ! * 2 ^ L ≤ D) (B : Fin m → Fin N → Fin 5)
    (h : NoShort L B) (hn : Narrow D K B) :
    ∃ (S : Finset (Fin N)) (I : Finset (Fin m)), S.card = I.card + 1 ∧ S.card ≤ K ∧
      (RatEvent L S I B ∨ ∃ i₀ ∉ I, ModEvent D L S I i₀ B) := by
  obtain ⟨p, hp, hDp, w, hw, hB, hc⟩ := hn
  obtain ⟨S, I, hSI, hSw, hsupp, hdot, hL⟩ := exists_cof_long hD hp hDp B h w hw hB
  have hsub : S ⊆ univ.filter fun j => cof S I B j ≠ 0 := by
    intro j hj
    rw [← hsupp] at hj
    exact mem_filter.mpr ⟨mem_univ _, fun h0 => (mem_filter.mp hj).2 (by rw [h0]; simp)⟩
  refine ⟨S, I, hSI, hSw.trans hc, ?_⟩
  by_cases hz : ∀ i, dot (cof S I B) (B i) = 0
  · exact Or.inl fun i _ => ⟨hL.trans_le (card_le_card hsub), hz i⟩
  · push Not at hz
    obtain ⟨i₀, hi₀⟩ := hz
    refine Or.inr ⟨i₀, fun hi => hi₀ (dot_cof_mem S I B hi), p, ?_, fun i _ => ⟨?_, hdot i⟩⟩
    · refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, ?_, ?_⟩, hDp⟩
      · exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hdot i₀))
      · exact Int.natAbs_ne_zero.mpr hi₀
    · rw [hsupp]; exact hL

variable {a : ℝ} {l : Fin N → Fin 5 → ℝ}

/-- The cost of one test in the rectangular lemma. -/
def rectCost (a : ℝ) (D L : ℕ) : ℝ := 1 / D + 2 / Real.sqrt (a * (L + 1 : ℕ))

theorem rectCost_nonneg (a : ℝ) (D L : ℕ) : 0 ≤ rectCost a D L := by
  unfold rectCost; positivity

theorem mass_ratEvent (ha : 0 < a) (hl : ∀ j, Law (l j)) (hm : ∀ j, Mild a (l j)) (D L : ℕ)
    (S : Finset (Fin N)) (I : Finset (Fin m)) :
    mass (weight fun _ : Fin m => weight l) (RatEvent L S I) ≤
      rectCost a D L ^ (Iᶜ).card := by
  refine expose_tests _ (fun _ => Law.weight hl) I
    (fun B _ y => L < (univ.filter fun j => cof S I B j ≠ 0).card ∧ dot (cof S I B) y = 0)
    ?_ (rectCost_nonneg a D L) ?_
  · intro A B hAB
    simp only [cof_congr S I A B hAB]
  · intro A i _
    by_cases h : L < (univ.filter fun j => cof S I A j ≠ 0).card
    · refine (mass_mono (Law.weight hl).nonneg fun y hy => hy.2).trans
        ((atom_int ha (Nat.succ_pos L) l hl hm (cof S I A) h).trans ?_)
      unfold rectCost
      have : (0 : ℝ) ≤ 1 / D := by positivity
      linarith
    · refine le_trans (le_of_eq ?_) (rectCost_nonneg a D L)
      exact sum_eq_zero fun y _ => ite_eq_right fun hy => h hy.1

theorem mass_modEvent (ha : 0 < a) (hl : ∀ j, Law (l j)) (hm : ∀ j, Mild a (l j)) {D L : ℕ}
    (hD : 2 ≤ D) (S : Finset (Fin N)) (I : Finset (Fin m)) (i₀ : Fin m) :
    mass (weight fun _ : Fin m => weight l) (ModEvent D L S I i₀) ≤
      (2 * N ^ 2 : ℕ) * rectCost a D L ^ ((insert i₀ I)ᶜ).card := by
  refine expose_exists _ (fun _ => Law.weight hl) (insert i₀ I) (primesAt D S I i₀)
    (fun p B _ y => L < (univ.filter fun j => ((cof S I B j : ℤ) : ZMod p) ≠ 0).card ∧
      ((dot (cof S I B) y : ℤ) : ZMod p) = 0) ?_ ?_ ?_ (rectCost_nonneg a D L) ?_
  · intro A B hAB
    unfold primesAt
    rw [cof_congr S I A B fun i hi => hAB i (mem_insert_of_mem hi), hAB i₀ (mem_insert_self _ _)]
  · intro A
    refine (card_filter_le _ _).trans (card_primeFactors_le ?_)
    have h := abs_dot_cof_le S I A (A i₀)
    have h' : (dot (cof S I A) (A i₀)).natAbs ≤ (S.card)! * 2 ^ S.card := by
      zify
      exact h
    exact h'.trans (factorial_mul_le _ _ (by simpa using card_le_univ S))
  · intro p A B hAB
    simp only [cof_congr S I A B fun i hi => hAB i (mem_insert_of_mem hi)]
  · intro A p hp i _
    obtain ⟨hp, hDp⟩ := mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h : L < (univ.filter fun j => ((cof S I A j : ℤ) : ZMod p) ≠ 0).card
    · refine (mass_mono (Law.weight hl).nonneg (F := fun y => test (fun j =>
        ((cof S I A j : ℤ) : ZMod p)) y = 0) fun y hy => ?_).trans
          ((atom_prime hpp (by omega) ha (Nat.succ_pos L) l hm _ h).trans ?_)
      · have := hy.2
        simpa [dot, test] using this
      · unfold rectCost
        have : 1 / (p : ℝ) ≤ 1 / D := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast hDp.le
        linarith
    · refine le_trans (le_of_eq ?_) (rectCost_nonneg a D L)
      exact sum_eq_zero fun y _ => ite_eq_right fun hy => h hy.1

/-- The rectangular test: without a short rational relation, a relation modulo a prime
above D on at most K columns is unlikely. -/
theorem rect_test (ha : 0 < a) (hl : ∀ j, Law (l j)) (hm : ∀ j, Mild a (l j)) {D L K : ℕ}
    (hD : 2 ≤ D) (hD' : L ! * 2 ^ L ≤ D) (hc : rectCost a D L ≤ 1) :
    mass (weight fun _ : Fin m => weight l) (fun B => NoShort L B ∧ Narrow D K B) ≤
      2 ^ N * 2 ^ m * (1 + m * (2 * N ^ 2 : ℕ)) * rectCost a D L ^ (m - K) := by
  have hlaw := Law.weight (ι := Fin m) (fun _ : Fin m => Law.weight hl)
  set c := rectCost a D L with hcdef
  have hc₀ : 0 ≤ c := rectCost_nonneg a D L
  let T := (univ : Finset (Finset (Fin N) × Finset (Fin m))).filter
    fun z => z.1.card = z.2.card + 1 ∧ z.1.card ≤ K
  refine (mass_mono hlaw.nonneg (F := fun B => ∃ z ∈ T, RatEvent L z.1 z.2 B ∨
    ∃ i₀ ∈ univ.filter (· ∉ z.2), ModEvent D L z.1 z.2 i₀ B) ?_).trans ?_
  · rintro B ⟨h, hn⟩
    obtain ⟨S, I, h₁, h₂, h₃⟩ := narrow_cases hD' B h hn
    refine ⟨(S, I), mem_filter.mpr ⟨mem_univ _, h₁, h₂⟩, h₃.imp id ?_⟩
    rintro ⟨i₀, hi, h⟩
    exact ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi⟩, h⟩
  refine (mass_exists_mem_le_card hlaw.nonneg T _
    (c := (1 + m * (2 * N ^ 2 : ℕ)) * c ^ (m - K)) ?_).trans ?_
  · rintro ⟨S, I⟩ hz
    obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hz
    dsimp only at h₁ h₂ ⊢
    have hI : (Iᶜ).card = m - I.card := by rw [card_compl, Fintype.card_fin]
    refine (mass_or_le hlaw.nonneg _ _).trans ?_
    rw [add_mul, one_mul]
    apply add_le_add
    · refine (mass_ratEvent ha hl hm D L S I).trans ?_
      exact pow_le_pow_of_le_one hc₀ hc (by omega)
    · refine (mass_exists_mem_le_card hlaw.nonneg _ _
        (c := (2 * N ^ 2 : ℕ) * c ^ (m - K)) ?_).trans ?_
      · intro i₀ hi₀
        have hi₀ := (mem_filter.mp hi₀).2
        refine (mass_modEvent ha hl hm hD S I i₀).trans ?_
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply pow_le_pow_of_le_one hc₀ hc
        rw [card_compl, Fintype.card_fin, card_insert_of_notMem hi₀]
        omega
      · rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hc₀ _)
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast (card_filter_le _ _).trans (by simp)
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : T.card ≤ 2 ^ N * 2 ^ m := by
      refine (card_filter_le _ _).trans ?_
      simp [card_univ]
    exact_mod_cast this

end FiniteMath.SecondTerm
end
