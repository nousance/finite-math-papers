module

public import Review.ExpansionSecondProof.Walk
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! # One level of large atoms: exposure of a spanning set of rows at one prime -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight)

variable {m N : ℕ}

/-- Few of finitely many functionals have the same common kernel. -/
theorem exists_spanning_functionals {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Fin m → Module.Dual K V) {r : ℕ} (hr : Module.finrank K V ≤ r) :
    ∃ I : Finset (Fin m), I.card ≤ r ∧ ∀ z, (∀ i ∈ I, f i z = 0) → ∀ i, f i z = 0 := by
  obtain ⟨g, hg, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range f)
  choose e he using hg
  refine ⟨univ.image e, ?_, fun z hz i => ?_⟩
  · refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_fin]
    refine (Submodule.finrank_le _).trans ?_
    rwa [Subspace.dual_finrank_eq]
  · have hmem : f i ∈ Submodule.span K (Set.range g) := by
      rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩
    generalize f i = φ at hmem
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [← he a]
      exact hz _ (mem_image_of_mem e (mem_univ a))
    | zero => rfl
    | add a b _ _ ha hb => rw [LinearMap.add_apply, ha, hb, add_zero]
    | smul c a _ ha => rw [LinearMap.smul_apply, ha, smul_zero]

variable {Q Q' p : ℕ} (l : Fin N → Fin 5 → ℝ)

/-- The probability that a row passes the test w. -/
def atomOf {Q : ℕ} (w : Fin N → ZMod Q) : ℝ := mass (weight l) (test w · = 0)

/-- Reduction of a vector of residues. -/
def red (hd : Q' ∣ Q) (w : Fin N → ZMod Q) : Fin N → ZMod Q' :=
  fun i => ZMod.castHom hd (ZMod Q') (w i)

theorem test_red (hd : Q' ∣ Q) (w : Fin N → ZMod Q) (y : Fin N → Fin 5) :
    test (red hd w) y = ZMod.castHom hd (ZMod Q') (test w y) := by
  simp only [test, red, map_sum, map_mul, map_intCast]

/-- The event kept in the upper bound for fixed coefficient rows E. -/
def Repr (hd : Q' ∣ Q) (u : ℝ) (F : Finset (Fin N)) (E : Fin N → Fin N → Fin 5)
    (B : Fin m → Fin N → Fin 5) : Prop :=
  ∃ w : Fin N → ZMod Q, Fits F E w ∧ (∀ i, test w (B i) = 0) ∧ atomOf l w ≤ 2*u ∧
    atomOf l (red hd w) ≤ 16 / Q'

theorem castHom_eq_zero_iff (hd : Q' ∣ Q) (x : ZMod Q) :
    ZMod.castHom hd (ZMod Q') x = 0 ↔ (Q' : ℤ) ∣ x.cast := by
  rw [ZMod.castHom_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h : ((x.cast : ℤ) : ZMod Q) = x := ZMod.intCast_zmod_cast x
  conv_lhs => rw [← h]
  rw [ZMod.cast_intCast hd]

theorem zero_of_casts [NeZero Q] (hd : Q' ∣ Q) (hp : p ∣ Q) (hQ : Q = Q' * p)
    (hc : Nat.Coprime Q' p) {x : ZMod Q} (h : ZMod.castHom hd (ZMod Q') x = 0)
    (h' : ZMod.castHom hp (ZMod p) x = 0) : x = 0 := by
  rw [castHom_eq_zero_iff] at h h'
  have h₁ : ((Q' * p : ℕ) : ℤ) ∣ x.cast := by
    push_cast
    exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hc) h h'
  rw [← hQ, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_cast] at h₁
  exact h₁

theorem mass_repr_le (hl : ∀ j, Law (l j)) [NeZero Q] [NeZero Q'] (hp : p.Prime) (hd : Q' ∣ Q)
    (hpQ : p ∣ Q) (hQ : Q = Q' * p) (hc : Nat.Coprime Q' p) {u : ℝ} (hu : 0 ≤ u)
    (hu' : Q' * u ≤ 16) (F : Finset (Fin N)) (hF : F.card ≤ m) (E : Fin N → Fin N → Fin 5) :
    mass (weight fun _ : Fin m => weight l) (Repr l hd u F E) ≤
      2 ^ m * (32 ^ F.card * (2*u) ^ (m - F.card)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hlaw := Law.weight (ι := Fin m) (fun _ : Fin m => Law.weight hl)
  have hQ'₀ : (0 : ℝ) < Q' := by exact_mod_cast NeZero.pos Q'
  let r := F.card
  -- the candidates modulo Q'
  let C := univ.filter fun w : Fin N → ZMod Q' => Fits F E w ∧ atomOf l w ≤ 16 / Q'
  have hC : C.card ≤ Q' ^ r :=
    (card_le_card (monotone_filter_right _ fun _ _ h => h.1)).trans (card_fits_le F E)
  let S := (univ : Finset (Finset (Fin m) × (Fin N → ZMod Q'))).filter
    fun z => z.1.card ≤ r ∧ z.2 ∈ C
  -- the lift chosen from the exposed rows
  let Ψ (I : Finset (Fin m)) (w' : Fin N → ZMod Q') (B : Fin m → Fin N → Fin 5)
      (w : Fin N → ZMod Q) : Prop :=
    Fits F E w ∧ red hd w = w' ∧ (∀ i ∈ I, test w (B i) = 0) ∧ atomOf l w ≤ 2*u
  let T (I : Finset (Fin m)) (w' : Fin N → ZMod Q') (B : Fin m → Fin N → Fin 5)
      (_ : Fin m) (y : Fin N → Fin 5) : Prop :=
    ∃ h : ∃ w, Ψ I w' B w, test h.choose y = 0
  have hTc (I : Finset (Fin m)) (w' : Fin N → ZMod Q') (A B : Fin m → Fin N → Fin 5)
      (h : ∀ i ∈ I, A i = B i) : T I w' A = T I w' B := by
    have hΨ : Ψ I w' A = Ψ I w' B := by
      funext w
      simp only [Ψ]
      rw [forall₂_congr fun i hi => by rw [h i hi]]
    simp only [T, hΨ]
  refine (mass_mono hlaw.nonneg (F := fun B => ∃ z ∈ S,
    (∀ i ∈ z.1, test z.2 (B i) = 0) ∧ ∀ i ∉ z.1, T z.1 z.2 B i (B i)) ?_).trans ?_
  · rintro B ⟨w, hfit, hrel, ha, ha'⟩
    let f (i : Fin m) : Module.Dual (ZMod p) (fitSpace p F E) :=
      { toFun := fun z => test z.1 (B i)
        map_add' := fun a b => by simp [test, add_mul, sum_add_distrib]
        map_smul' := fun c a => by simp [test, mul_sum, mul_assoc] }
    obtain ⟨I, hI, hker⟩ := exists_spanning_functionals f (finrank_fitSpace_le p F E)
    refine ⟨(I, red hd w), mem_filter.mpr ⟨mem_univ _, hI, mem_filter.mpr
      ⟨mem_univ _, fits_cast hd hfit, ha'⟩⟩, fun i _ => ?_, fun i _ => ?_⟩
    · rw [test_red, hrel, map_zero]
    · have hex : ∃ w₁, Ψ I (red hd w) B w₁ := ⟨w, hfit, rfl, fun i _ => hrel i, ha⟩
      refine ⟨hex, ?_⟩
      obtain ⟨h₁, h₂, h₃, _⟩ := hex.choose_spec
      set w₁ := hex.choose
      apply zero_of_casts hd hpQ hQ hc
      · rw [← test_red, h₂, test_red, hrel, map_zero]
      · let z : fitSpace p F E := ⟨red hpQ w₁, fits_cast hpQ h₁⟩
        have := hker z (fun i hi => by
          change test (red hpQ w₁) (B i) = 0
          rw [test_red, h₃ i hi, map_zero]) i
        rw [← test_red]
        exact this
  · refine (mass_exists_mem_le hlaw.nonneg S _).trans ?_
    have hterm : ∀ z ∈ S, mass (weight fun _ : Fin m => weight l) (fun B =>
        (∀ i ∈ z.1, test z.2 (B i) = 0) ∧ ∀ i ∉ z.1, T z.1 z.2 B i (B i)) ≤
        (16 / Q') ^ z.1.card * (2*u) ^ (m - z.1.card) := by
      rintro ⟨I, w'⟩ hz
      obtain ⟨-, hI, hw'⟩ := mem_filter.mp hz
      have h := expose (fun _ : Fin m => weight l) (fun _ => Law.weight hl) I
        (fun _ y => test w' y = 0) (T I w') (hTc I w') (a := 16 / Q') (c := 2*u)
        (by positivity) (fun i _ => (mem_filter.mp hw').2.2) (fun B i _ => by
          by_cases hex : ∃ w, Ψ I w' B w
          · refine (mass_mono (Law.weight hl).nonneg fun y hy => ?_).trans
              hex.choose_spec.2.2.2
            exact hy.choose_spec
          · refine le_trans (le_of_eq ?_) (by positivity : 0 ≤ 2*u)
            exact sum_eq_zero fun y _ => ite_eq_right fun hy => hex hy.choose)
      rwa [card_compl, Fintype.card_fin] at h
    refine (sum_le_sum hterm).trans ?_
    have hbound : ∀ z ∈ S, (16 / (Q' : ℝ)) ^ z.1.card * (2*u) ^ (m - z.1.card) ≤
        (32 ^ r * (2*u) ^ (m - r)) / Q' ^ r := by
      intro z hz
      obtain ⟨-, hI, -⟩ := mem_filter.mp hz
      set j := z.1.card
      rw [le_div_iff₀ (by positivity)]
      have e₁ : m - j = (r - j) + (m - r) := by omega
      have e₂ : (Q' : ℝ) ^ r = Q' ^ j * Q' ^ (r - j) := by rw [← pow_add]; congr 1; omega
      have e₃ : (32 : ℝ) ^ r = 32 ^ j * 32 ^ (r - j) := by rw [← pow_add]; congr 1; omega
      rw [e₁, pow_add, e₂, e₃, div_pow]
      have : (16 : ℝ) ^ j / Q' ^ j * ((2*u) ^ (r - j) * (2*u) ^ (m - r)) *
          (Q' ^ j * Q' ^ (r - j)) = 16 ^ j * (Q' * (2*u)) ^ (r - j) * (2*u) ^ (m - r) := by
        rw [mul_pow (Q' : ℝ)]; field_simp
      rw [this]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
    refine (sum_le_sum hbound).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hS : (S.card : ℝ) ≤ 2 ^ m * Q' ^ r := by
      have h₁ : S ⊆ univ ×ˢ C := fun z hz =>
        mem_product.mpr ⟨mem_univ _, (mem_filter.mp hz).2.2⟩
      have h₂ := card_le_card h₁
      rw [card_product, card_univ, Fintype.card_finset, Fintype.card_fin] at h₂
      exact_mod_cast h₂.trans (Nat.mul_le_mul_left _ hC)
    calc (S.card : ℝ) * ((32 ^ r * (2*u) ^ (m - r)) / Q' ^ r)
        ≤ (2 ^ m * Q' ^ r) * ((32 ^ r * (2*u) ^ (m - r)) / Q' ^ r) :=
          mul_le_mul_of_nonneg_right hS (by positivity)
      _ = 2 ^ m * (32 ^ r * (2*u) ^ (m - r)) := by field_simp

/-- A relation at the level u with the free set F. -/
def AtLevel (hd : Q' ∣ Q) [NeZero Q] (β G u : ℝ) (F : Finset (Fin N))
    (B : Fin m → Fin N → Fin 5) : Prop :=
  ∃ w : Fin N → ZMod Q, (∀ i, test w (B i) = 0) ∧ u ≤ atomOf l w ∧ atomOf l w ≤ 2*u ∧
    atomOf l (red hd w) ≤ 16 / Q' ∧ free β w = F ∧ 2 * G * atomOf l w ≤ lazyProb β w

theorem mass_atLevel_le (hl : ∀ j, Law (l j)) [NeZero Q] [NeZero Q'] (hp : p.Prime)
    (hd : Q' ∣ Q) (hpQ : p ∣ Q) (hQ : Q = Q' * p) (hc : Nat.Coprime Q' p) {β G u : ℝ}
    (hβ : 0 < β) (hβ' : β ≤ 1) (hG : 0 ≤ G) (hu : 0 ≤ u) (hu' : Q' * u ≤ 16)
    (F : Finset (Fin N)) (hF : F.card ≤ m) :
    (G*u) ^ (N - F.card) * mass (weight fun _ : Fin m => weight l) (AtLevel l hd β G u F) ≤
      2 ^ m * (32 ^ F.card * (2*u) ^ (m - F.card)) := by
  have hlaw := Law.weight (ι := Fin m) (fun _ : Fin m => Law.weight hl)
  have hElaw := Law.weight (ι := Fin N) (fun _ : Fin N => Law.weight (ι := Fin N)
    fun _ : Fin N => law_lazy hβ.le hβ')
  set W := weight fun _ : Fin m => weight l
  set WE := weight fun _ : Fin N => weight fun _ : Fin N => lazy β
  have h₁ : (G*u) ^ (N - F.card) * mass W (AtLevel l hd β G u F) ≤
      ∑ B, W B * mass WE (fun E => Repr l hd u F E B) := by
    unfold mass
    rw [mul_sum]
    refine sum_le_sum fun B _ => ?_
    by_cases h : AtLevel l hd β G u F B
    · rw [ite_eq_left h, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (hlaw.nonneg B)
      obtain ⟨w, hrel, h₁, h₂, h₃, rfl, h₄⟩ := h
      refine (mass_fits hβ.le hβ' w (free β w) (by positivity) fun i hi => ?_).trans
        (mass_mono hElaw.nonneg fun E hE => ⟨w, hE, hrel, h₂, h₃⟩)
      refine le_trans ?_ (step_ge hβ hβ' w hi)
      have := mul_le_mul_of_nonneg_left h₁ hG
      linarith
    · rw [ite_eq_right h, mul_zero]
      exact mul_nonneg (hlaw.nonneg B) (mass_nonneg hElaw.nonneg _)
  refine h₁.trans ?_
  have h₂ : ∑ B, W B * mass WE (fun E => Repr l hd u F E B) =
      ∑ E, WE E * mass W (Repr l hd u F E) := by
    simp only [mass_eq_sum, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun E _ => sum_congr rfl fun B _ => by ring
  rw [h₂]
  calc ∑ E, WE E * mass W (Repr l hd u F E)
      ≤ ∑ E, WE E * (2 ^ m * (32 ^ F.card * (2*u) ^ (m - F.card))) :=
        sum_le_sum fun E _ => mul_le_mul_of_nonneg_left
          (mass_repr_le l hl hp hd hpQ hQ hc hu hu' F hF E) (hElaw.nonneg E)
    _ = _ := by rw [← sum_mul, hElaw.sum_one, one_mul]

end FiniteMath.SecondTerm
end
