module

public import Review.ExpansionSecondProof.Iterate
public import Review.ExpansionSecondProof.Fresh

@[expose] public section

/-! # The mass of the large orders at one level of the probability -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function Filter Topology
open scoped Classical Nat
open FiniteMath.Verification.ExpansionSwitch (mass weight)

/-- The law of an original column. -/
def orCol (ρ δ : ℝ) (m : ℕ) : (Fin m → Fin 5) → ℝ := weight fun _ : Fin m => orig ρ δ

/-- The laws considered: a small mass at zero and a small bias. -/
def Near0 (ρ δ : ℝ) : Prop := 0 ≤ ρ ∧ ρ ≤ 1/10^11 ∧ |δ| ≤ 1/10^11

theorem Near0.law {ρ δ : ℝ} (h : Near0 ρ δ) : Law (orig ρ δ) :=
  law_orig h.1 (h.2.1.trans (by norm_num)) (h.2.2.trans (by norm_num))

theorem Near0.mild {ρ δ : ℝ} (h : Near0 ρ δ) : Mild (1/20) (orig ρ δ) :=
  mild_orig h.1 (h.2.1.trans (by norm_num)) (h.2.2.trans (by norm_num))

theorem Near0.lawCol {ρ δ : ℝ} (h : Near0 ρ δ) (m : ℕ) : Law (orCol ρ δ m) :=
  Law.weight fun _ => h.law

theorem Near0.letter_le {ρ δ : ℝ} (h : Near0 ρ δ) (a : Fin 5) : orig ρ δ a ≤ 0.51 := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have h₄ := abs_le.mp h₃
  norm_num at h₂ h₄
  fin_cases a <;> simp [orig] <;> nlinarith

/-- The probability that one original column passes the test v modulo q. -/
def passes (ρ δ : ℝ) (m q : ℕ) (v : Fin m → ℤ) : ℝ := mass (orCol ρ δ m) (hit q v)

/-- Eligible orders in the list with a witness. -/
structure Wit (D m q : ℕ) (v : Fin m → ℤ) : Prop where
  large : Large D m q
  ge : Real.exp (0.31 * m) ≤ q
  prim : PrimZ q v

/-- Orders with a witness of small probability. -/
def fitsLow (D m : ℕ) (ρ δ : ℝ) (q : ℕ) (v : Fin m → ℤ) : Prop :=
  Wit D m q v ∧ passes ρ δ m q v ≤ Real.exp (-(cost * m))

/-- Orders with a witness at the level exp(−αm) suited to the law k. -/
def fitsAt (D m : ℕ) (ρ δ α : ℝ) (k : Option (Fin 8)) (q : ℕ) (v : Fin m → ℤ) : Prop :=
  Wit D m q v ∧ Real.exp (-(α * m)) ≤ passes ρ δ m q v ∧
    passes ρ δ m q v ≤ Real.exp (1/20000) * Real.exp (-(α * m)) ∧
    Real.exp (0.293 - α) * passes ρ δ m q v ≤ mass (newLaw m k) (hit q v)

theorem fair_low (D m : ℕ) (ρ δ : ℝ) : Fair D (fitsLow D m ρ δ) :=
  ⟨fun _ _ h => h.1.prim, fun _ _ h => h.1.large⟩

theorem fair_at (D m : ℕ) (ρ δ α : ℝ) (k : Option (Fin 8)) : Fair D (fitsAt D m ρ δ α k) :=
  ⟨fun _ _ h => h.1.prim, fun _ _ h => h.1.large⟩

/-- The conclusion of the lemma on removing a column at the size m. -/
def Removes (D L m : ℕ) : Prop := ∀ l : Fin (m+1) → Fin 5 → ℝ,
  (∀ j, Law (l j)) → (∀ j, Mild (1/20) (l j)) →
    mass (weight fun _ : Fin m => weight l) (Stuck D L (1/10^8)) ≤ Real.exp (-(3*m))

theorem mixed_empty {m : ℕ} (o ν : (Fin m → Fin 5) → ℝ) :
    mixed o ν (∅ : Finset (Fin (m+1))) = fun _ => o := by
  funext j; simp [mixed]

/-- The exceptional marks for all mixed arrays. -/
theorem bad_mixed_le {D L m : ℕ} {K : ℝ} (hrem : Removes D L m) (hK : FewOrders D m K)
    (hK₀ : 0 ≤ K) {ρ δ : ℝ} (hρ : Near0 ρ δ) {fits : ℕ → (Fin m → ℤ) → Prop} (hf : Fair D fits)
    (k : Option (Fin 8)) (hk : Law (newLaw m k) ∧ ∀ y, newLaw m k y ≤
      Real.exp (1/((m:ℝ)+1)) * weight (fun _ : Fin m => sparse (newMass k)) y)
    (S : Finset (Fin (m+1))) :
    marks (mixed (orCol ρ δ m) (newLaw m k) S) (Bad D L (1/10^8) fits) ≤
      K * (Real.exp 1 * Real.exp (-(3*m))) := by
  have hw := law_mixed (hρ.lawCol m) hk.1 S
  refine (marks_bad_le hf hK hw).trans (mul_le_mul_of_nonneg_left ?_ hK₀)
  let l : Fin (m+1) → Fin 5 → ℝ := fun j => if j ∈ S then sparse (newMass k) else orig ρ δ
  have h1 : (1:ℝ) ≤ Real.exp (1/((m:ℝ)+1)) := Real.one_le_exp (by positivity)
  have hk₁ := newMass_ge k
  have hk₂ := newMass_le k
  refine mass_stuck_mixed (l := l) hw (fun j y => ?_) (hrem l (fun j => ?_) fun j => ?_)
  · by_cases hj : j ∈ S
    · simp only [mixed, l, ite_eq_left hj]; exact hk.2 y
    · simp only [mixed, l, ite_eq_right hj]
      exact le_mul_of_one_le_left ((hρ.lawCol m).nonneg y) h1
  · by_cases hj : j ∈ S
    · simp only [l, ite_eq_left hj]; exact law_sparse (by linarith) (by linarith)
    · simp only [l, ite_eq_right hj]; exact hρ.law
  · by_cases hj : j ∈ S
    · simp only [l, ite_eq_left hj]; exact mild_sparse hk₁ hk₂
    · simp only [l, ite_eq_right hj]; exact hρ.mild

/-- The small atoms. -/
theorem marks_low_le {D L m : ℕ} {K : ℝ} (hrem : Removes D L m) (hK : FewOrders D m K)
    (hK₀ : 0 ≤ K) {ρ δ : ℝ} (hρ : Near0 ρ δ)
    (hk : Law (newLaw m none) ∧ ∀ y, newLaw m none y ≤
      Real.exp (1/((m:ℝ)+1)) * weight (fun _ : Fin m => sparse (newMass none)) y) :
    marks (fun _ : Fin (m+1) => orCol ρ δ m) (Mark L (fitsLow D m ρ δ)) ≤
      K * (Real.exp 1 * Real.exp (-(3*m))) + (m+1) * (K * Real.exp (-(cost * m))) := by
  have hf := fair_low D m ρ δ
  have hbad := bad_mixed_le hrem hK hK₀ hρ hf none hk (L := L) ∅
  rw [mixed_empty] at hbad
  have h := marks_last (L := L) (ε := 1/10^8) hf hK hK₀ (Real.exp_pos (-(cost * m))).le
    (fun _ : Fin (m+1) => hρ.lawCol m) univ (by
      rw [card_univ, Fintype.card_fin]
      push_cast
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m
      norm_num
      linarith) (fun _ _ q v hv => hv.2)
  rw [card_univ, Fintype.card_fin] at h
  push_cast at h
  linarith

/-- One level and one law, with the numerical requirements on m listed. -/
theorem marks_at_le {D L m : ℕ} {K : ℝ} (hrem : Removes D L m) (hK : FewOrders D m K)
    (hK₀ : 0 ≤ K) {ρ δ : ℝ} (hρ : Near0 ρ δ) (k : Option (Fin 8))
    (hk : Law (newLaw m k) ∧ ∀ y, newLaw m k y ≤
      Real.exp (1/((m:ℝ)+1)) * weight (fun _ : Fin m => sparse (newMass k)) y)
    {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ cost)
    (hc : ∀ y, newLaw m k y ≤ Real.exp (-((α + 1/10^11) * m)))
    (hm : 1000 ≤ m)
    (hd : (m+1 : ℝ)^L * 5^L ≤ 1/10^5 * Real.exp (1/10^11 * m)) :
    marks (fun _ : Fin (m+1) => orCol ρ δ m) (Mark L (fitsAt D m ρ δ α k)) ≤
      (m+1) * (K * (2 * Real.exp (-(0.2905*m)))) +
        (m+1) * (K * (Real.exp 1 * Real.exp (-(3*m)))) := by
  have hcost := cost_lt
  have hm₀ : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have hf := fair_at D m ρ δ α k
  set u := Real.exp (-(α * m)) with hu
  have hu₀ : 0 < u := Real.exp_pos _
  set e := K * (Real.exp 1 * Real.exp (-(3*m)))
  have he₀ : 0 ≤ e := by positivity
  set c := Real.exp (-((α + 1/10^11) * m)) with hcdef
  set a := Real.exp (0.293 - α) * u with ha
  set b := Real.exp (1/20000) * u with hb
  set r := Real.exp (α - 0.292) with hr
  let J := ⌊0.995 * (m : ℝ)⌋₊
  have hJ₁ : (J : ℝ) ≤ 0.995 * m := Nat.floor_le (by positivity)
  have hJ₂ : 0.995 * (m : ℝ) < J + 1 := Nat.lt_floor_add_one _
  have hbad := bad_mixed_le (L := L) hrem hK hK₀ hρ hf k hk
  have hcu : (m+1 : ℝ)^L * (5^L * c) ≤ 1/10^5 * u := by
    have h₁ : u = Real.exp (1/10^11 * m) * c := by
      rw [hu, hcdef, ← Real.exp_add]; congr 1; ring
    rw [h₁, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le
  have hau : u ≤ a := by
    rw [ha]
    exact le_mul_of_one_le_left hu₀.le (Real.one_le_exp (by linarith))
  have hra : r * a = Real.exp 0.001 * u := by
    rw [hr, ha, ← mul_assoc, ← Real.exp_add]; congr 2; norm_num
  have hcompl (S : Finset (Fin (m+1))) : ((Sᶜ).card : ℝ) = m + 1 - S.card := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ S)]
    push_cast; rfl
  -- the number of original columns
  have hI (S : Finset (Fin (m+1))) (hS : S.card ≤ J) : 0.005 * (m : ℝ) ≤ ((Sᶜ).card : ℝ) := by
    rw [hcompl]
    have : (S.card : ℝ) ≤ J := by exact_mod_cast hS
    linarith
  have hstep := marks_iterate (J := J) (L := L) (ε := 1/10^8) (a := a) (b := b) (c := c) (e := e)
    (r := r) (τ := e + (m+1) * (K * b)) hf (hρ.lawCol m) hk.1 (by positivity)
    (fun q v hv => ?_) (fun q v hv => hv.2.2.1) hc (by linarith) (fun S hS => ?_) he₀ hbad
    (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) (by positivity) (fun S hS => ?_)
    J ∅ (by simp)
  · rw [mixed_empty] at hstep
    refine hstep.trans ?_
    have h₁ : r ^ J * (e + (m+1) * (K * b)) ≤ e + (m+1) * (K * (r ^ J * b)) := by
      have : r ^ J ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
      have h₂ : r ^ J * e ≤ 1 * e := mul_le_mul_of_nonneg_right this he₀
      calc _ = r ^ J * e + (m+1) * (K * (r ^ J * b)) := by ring
        _ ≤ _ := by linarith
    have h₂ : r ^ J * b ≤ 2 * Real.exp (-(0.2905*m)) := by
      have h₃ : r ^ J = Real.exp ((α - 0.292) * J) := by
        rw [hr, ← Real.exp_natCast_mul]; congr 1; ring
      have h₄ : Real.exp 0.5 ≤ 2 := by
        have h := exp_div_le (k := 1) (n := 2) (r := 2) (by norm_num) (by norm_num) (by norm_num)
        norm_num at h ⊢
        exact h
      rw [h₃, hb, hu, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      calc Real.exp ((α - 0.292) * J + 1/20000 + -(α * m)) ≤ Real.exp (0.5 + -(0.2905*m)) := by
            apply Real.exp_le_exp.mpr
            have h₅ : (0.292 - α) * (0.995 * m) ≤ (0.292 - α) * (J + 1) :=
              mul_le_mul_of_nonneg_left hJ₂.le (by linarith)
            have h₆ : 0 ≤ α * m := by positivity
            norm_num at h₅ ⊢
            linarith
        _ = Real.exp 0.5 * Real.exp (-(0.2905*m)) := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right h₄ (Real.exp_pos _).le
    have h₃ : ((m:ℝ)+1) * (K * (r ^ J * b)) ≤ (m+1) * (K * (2 * Real.exp (-(0.2905*m)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left h₂ hK₀
    have h₄ : (J : ℝ) * e + e ≤ (m+1) * e := by
      have := mul_le_mul_of_nonneg_right (show (J : ℝ) + 1 ≤ m + 1 by linarith) he₀
      linarith
    linarith
  · exact (mul_le_mul_of_nonneg_left hv.2.1 (Real.exp_pos _).le).trans hv.2.2.2
  · have h₁ := hI S hS.le
    refine ⟨by norm_num at h₁ ⊢; linarith, ?_⟩
    set I := ((Sᶜ).card : ℝ)
    have hI₀ : 0 < I := by linarith
    have h₂ : (1 - 2/10^6) * I ≤ I - 1/10^8 * m := by norm_num at h₁ ⊢; linarith
    have h₃ : (1 - 1/10^5) * a ≤ a - (m+1 : ℝ)^L * (5^L * c) := by linarith
    have h₄ : Real.exp (1/20000) ≤ Real.exp 0.001 * ((1 - 1/10^5) * (1 - 2/10^6)) := by
      have h₅ := Real.add_one_le_exp (0.00095 : ℝ)
      have h₆ : Real.exp 0.001 = Real.exp (1/20000) * Real.exp 0.00095 := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [h₆, mul_assoc]
      apply le_mul_of_one_le_right (Real.exp_pos _).le
      norm_num at h₅ ⊢
      linarith
    calc b * I = Real.exp (1/20000) * (u * I) := by rw [hb]; ring
      _ ≤ Real.exp 0.001 * ((1 - 1/10^5) * (1 - 2/10^6)) * (u * I) :=
          mul_le_mul_of_nonneg_right h₄ (by positivity)
      _ = (r * a) * (1 - 1/10^5) * ((1 - 2/10^6) * I) := by rw [hra]; ring
      _ = r * (((1 - 1/10^5) * a) * ((1 - 2/10^6) * I)) := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have ha₀ : 0 < a := hu₀.trans_le hau
          apply mul_le_mul h₃ h₂
          · apply mul_nonneg (by norm_num) hI₀.le
          · exact (mul_nonneg (by norm_num) ha₀.le).trans h₃
  · have h₁ := hI S hS.le
    refine (marks_last (ε := 1/10^8) hf hK hK₀ (b := b) (by positivity)
      (law_mixed (hρ.lawCol m) hk.1 S) Sᶜ (by norm_num at h₁ ⊢; linarith)
      (fun i hi q v hv => ?_)).trans ?_
    · have : mixed (orCol ρ δ m) (newLaw m k) S i = orCol ρ δ m :=
        ite_eq_right (mem_compl.mp hi)
      rw [this]
      exact hv.2.2.1
    · refine add_le_add (hbad S) (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [hcompl]
      linarith [Nat.cast_nonneg (α := ℝ) S.card]

end FiniteMath.SecondTerm
end
