module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Review.ExpansionProjection.Kernel
public import Review.ExpansionInput.Solution

@[expose] public section

/-!
# Small atoms with a prescribed subspace of image vectors

The deterministic subspace is chosen outside the exceptional probability.
Both the deficit and its dimension bound are allowed to be arbitrary
fixed constants. The fresh tests may use an exposed-block dependent
choice of vector and of the target scalars.
-/

noncomputable section
namespace FiniteMath.Review.ExpansionProjection

open Finset
open scoped Classical

def value : Option Bool → ℝ
  | none => 0
  | some true => 1
  | some false => -1

def entry (ρ δ : ℝ) : Option Bool → ℝ
  | none => ρ
  | some true => (1 - ρ) * (1 / 2 + δ)
  | some false => (1 - ρ) * (1 / 2 - δ)

def linear {n : ℕ} (x : Fin n → ℝ) (v : Fin n → Option Bool) : ℝ :=
  ∑ i, value (v i) * x i

def freshAtom {n : ℕ} (ρ δ : ℝ) (x : Fin n → ℝ) (z : ℝ) : ℝ :=
  ∑ v : Fin n → Option Bool, (∏ i, entry ρ δ (v i)) * if linear x v = z then 1 else 0

def incompressible {n : ℕ} (α ν : ℝ) (x : Fin n → ℝ) : Prop :=
  (∑ i, x i ^ 2) = 1 ∧
  ∀ y : Fin n → ℝ, ((univ.filter (fun i => y i ≠ 0)).card : ℝ) ≤ α * n →
    ν < Real.sqrt (∑ i, (x i - y i) ^ 2)

abbrev Block (m n : ℕ) := Fin m → Fin n → Option Bool

def fits {m n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (M : Block m n) (x : Fin n → ℝ) : Prop :=
  WithLp.toLp 2 (fun i => linear x (M i)) ∈ V

def bad {m n : ℕ} (ρ δ α ν η : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (M : Block m n) : Prop :=
  ∃ x : Fin n → ℝ, incompressible α ν x ∧ fits V M x ∧
    ∃ z : ℝ, (1 / 2 + η) ^ n < freshAtom ρ δ x z

def mass {m n : ℕ} (ρ δ : ℝ) (M : Block m n) : ℝ :=
  ∏ i, ∏ j, entry ρ δ (M i j)

def eventMass {m n : ℕ} (ρ δ : ℝ) (E : Block m n → Prop) : ℝ :=
  ∑ M : Block m n, mass ρ δ M * if E M then 1 else 0

/-- Probability of an exposed event together with all the fresh scalar tests.
The functions selecting a vector and centers see the revealed block only. -/
def exposure {m n s : ℕ} (ρ δ : ℝ) (E : Block m n → Prop)
    (u : Block m n → Fin n → ℝ) (z : Block m n → Fin s → ℝ) : ℝ :=
  ∑ M : Block m n, mass ρ δ M * if E M then
    eventMass (m := s) (n := n) ρ δ (fun Y => ∀ i, linear (u M) (Y i) = z M i)
    else 0

open Tikhomirov _root_.RareZero _root_.RareZero.Projection

open FiniteMath.Review.ExpansionInput (row_bound row_absorb second_bound square_comparison)

theorem entry_eq (ρ δ : ℝ) (z : Option Bool) :
    entry ρ δ z = ExpansionInput.entry ρ δ z := by
  cases z with
  | none => rfl
  | some b => cases b <;> rfl

theorem entry_nonneg {ρ δ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hδ : |δ| ≤ 1 / 2)
    (z : Option Bool) : 0 ≤ entry ρ δ z := by
  rw [entry_eq]
  exact ExpansionInput.entry_nonneg h₀ h₁ hδ z

theorem value_eq (z : Option Bool) : value z = ternaryValue z := by
  rw [← ExpansionInput.value_eq]
  cases z with
  | none => rfl
  | some b => cases b <;> rfl

theorem atom_eq {n : ℕ} (ρ δ : ℝ) (x : Fin n → ℝ) (z : ℝ) :
    freshAtom ρ δ x z = ExpansionInput.freshAtom ρ δ x z := by
  simp only [freshAtom, ExpansionInput.freshAtom, linear, ExpansionInput.linear,
    entry_eq, value_eq, ExpansionInput.value_eq]

theorem bad_subset {ρ δ α ν η L : ℝ} {m n : ℕ}
    (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hδ : |δ| ≤ 1 / 2) (hL : 1 ≤ L)
    (habs : (1 + 2 * |δ|) ^ n * (L * (1 / 2 + η / 2) ^ n) ≤ (1 / 2 + η) ^ n)
    (V : Target m) (M : Block m n) (he : bad ρ δ α ν η V M) :
    ProjectedBad V ρ L α ν (1 / 2 + η / 2) M := by
  obtain ⟨x, ⟨hx, htail⟩, hM, z, hz⟩ := he
  have hi : x ∈ Incomp n α ν := by
    refine ⟨hx, ?_⟩
    rintro ⟨_, y, hy, hxy⟩
    exact (not_lt_of_ge hxy) (htail y hy)
  have hK : (ternaryRealMat M).mulVec x = fun i => linear x (M i) := by
    funext i
    rw [ternaryRealMat_mulVec]
    simp only [linear, value_eq, ternarySum]
  refine ⟨x, hi, ?_, ?_⟩
  · rw [hK]
    exact hM
  by_contra! h
  have hξ := ternary_atom_le_of_threshold_le h₀ h₁ hL x h z
  rw [atom_eq] at hz
  exact hz.not_ge ((row_bound h₀ h₁ hδ x z).trans
    ((mul_le_mul_of_nonneg_left hξ (by positivity)).trans habs))

theorem mass_nonneg {ρ δ : ℝ} {m n : ℕ}
    (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hδ : |δ| ≤ 1 / 2)
    (M : Block m n) : 0 ≤ mass ρ δ M :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => entry_nonneg h₀ h₁ hδ _

theorem event_le_one {ρ δ : ℝ} {m n : ℕ}
    (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hδ : |δ| ≤ 1 / 2)
    (E : Block m n → Prop) : eventMass ρ δ E ≤ 1 := by
  have hμ : IsLaw (entry ρ δ) := by
    refine ⟨entry_nonneg h₀ h₁ hδ, ?_⟩
    simp [Fintype.sum_option, entry]
    ring
  have hr : IsLaw (piW (fun _ : Fin n => entry ρ δ)) := IsLaw.pi fun _ => hμ
  have hm : IsLaw (piW (fun _ : Fin m => piW (fun _ : Fin n => entry ρ δ))) :=
    IsLaw.pi fun _ => hr
  exact hm.prob_le_one E

theorem independent_tests {s n : ℕ} (ρ δ : ℝ) (u : Fin n → ℝ) (z : Fin s → ℝ) :
    eventMass (m := s) (n := n) ρ δ (fun Y => ∀ i, linear u (Y i) = z i) =
      ∏ i, freshAtom ρ δ u (z i) := by
  unfold freshAtom eventMass
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun Y _ => ?_
  rw [prod_mul_distrib]
  unfold mass
  by_cases h : ∀ i, linear u (Y i) = z i
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ite_eq_right h]
    congr 1
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

theorem test_bound {ρ δ α ν η : ℝ} {m n s : ℕ}
    (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hδ : |δ| ≤ 1 / 2) (hη : 0 < η)
    (V : Target m) (E : Block m n → Prop) (u : Block m n → Fin n → ℝ)
    (z : Block m n → Fin s → ℝ)
    (hu : ∀ M, E M → incompressible α ν (u M) ∧ fits V M (u M)) :
    exposure ρ δ E u z ≤ eventMass (n := n) ρ δ (bad ρ δ α ν η V) +
      eventMass ρ δ E * ((1 / 2 + η) ^ n) ^ s := by
  unfold eventMass exposure
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun M _ => ?_
  rw [mul_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg h₀ h₁ hδ M)
  by_cases he : E M
  · rw [ite_eq_left he, ite_eq_left he, one_mul]
    by_cases hb : bad ρ δ α ν η V M
    · rw [ite_eq_left hb]
      exact (event_le_one h₀ h₁ hδ _).trans (le_add_of_nonneg_right (by positivity))
    rw [ite_eq_right hb, zero_add, independent_tests ρ δ (u M) (z M)]
    have hmass (i : Fin s) : 0 ≤ freshAtom ρ δ (u M) (z M i) := by
      exact sum_nonneg fun _ _ => mul_nonneg
        (prod_nonneg fun _ _ => entry_nonneg h₀ h₁ hδ _) (ind_nonneg _)
    have ht (i : Fin s) : freshAtom ρ δ (u M) (z M i) ≤ (1 / 2 + η) ^ n :=
      le_of_not_gt fun hh => hb ⟨u M, (hu M he).1, (hu M he).2, z M i, hh⟩
    simpa using prod_le_prod₀ (s := univ) (fun i _ => hmass i) (fun i _ => ht i)
  · rw [ite_eq_right he, ite_eq_right he, zero_mul, add_zero]
    split <;> simp

theorem projected_atoms {α ν η : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2)
    (hν : 0 < ν) (hν' : ν ≤ 1) (hη : 0 < η) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧
      ∀ T : ℝ, 0 ≤ T → ∀ j k : ℕ, ∀ ξ : ℝ, 0 < ξ →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n m : ℕ, N ≤ n → m ≤ n → n - m ≤ j →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ 1 / 2 → n * δ ^ 2 ≤ T →
        ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin m)), Module.finrank ℝ V ≤ k →
          eventMass (n := n) ρ δ (bad ρ δ α ν η V) ≤ ξ ^ n := by
  obtain ⟨w, L, hw, hw', hL, h⟩ :=
    subspace_threshold hα hα' hν hν' (show 0 < η / 2 by positivity)
  refine ⟨w, hw, hw', ?_⟩
  intro T _ j k ξ hξ
  let r := ξ ^ 2 / Real.exp (4 * T)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨N, hN, H⟩ := h j k r hr
  obtain ⟨K, hK⟩ := row_absorb (T := T) hL hη
  refine ⟨max N K, hN.trans (le_max_left _ _), ?_⟩
  intro n m hn hm hj ρ δ h₀ hρ hδ hT V hV
  have h₁ : ρ ≤ 1 := by linarith
  obtain ⟨hn₁, hn₂⟩ := max_le_iff.mp hn
  have hμ := isLaw_ternaryMat h₀ h₁ m n
  have he : prob (ternaryMat ρ m n) (bad ρ δ α ν η V) ≤ r ^ n :=
    (prob_mono hμ.nonneg (bad_subset h₀ h₁ hδ hL (hK n hn₂ δ hT) V)).trans
      (H n m hn₁ hm hj ρ h₀ hρ V hV)
  have hs : eventMass (n := n) ρ δ (bad ρ δ α ν η V) ^ 2 ≤ (ξ ^ n) ^ 2 := by
    calc
      _ ≤ prob (ternaryMat ρ m n) (bad ρ δ α ν η V) *
          ((1 + 4 * (1 - ρ) * δ ^ 2) ^ n) ^ m :=
        by
          unfold eventMass mass
          simp only [entry_eq]
          exact square_comparison (n := n) h₀ h₁ (bad ρ δ α ν η V)
      _ ≤ r ^ n * Real.exp (4 * T) ^ n :=
        mul_le_mul he (second_bound h₀ h₁ hm hT)
          (pow_nonneg (pow_nonneg (add_nonneg zero_le_one
            (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _))) _) _)
          (by positivity)
      _ = _ := by
        rw [← mul_pow, show r * Real.exp (4 * T) = ξ ^ 2 from
          div_mul_cancel₀ _ (Real.exp_pos _).ne', ← pow_mul, ← pow_mul, Nat.mul_comm]
  exact le_of_sq_le_sq hs (by positivity)

theorem adaptive_exposure {α ν η : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2)
    (hν : 0 < ν) (hν' : ν ≤ 1) (hη : 0 < η) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧
      ∀ T : ℝ, 0 ≤ T → ∀ j k : ℕ, ∀ ξ : ℝ, 0 < ξ →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n m : ℕ, N ≤ n → m ≤ n → n - m ≤ j →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ 1 / 2 → n * δ ^ 2 ≤ T →
        ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin m)), Module.finrank ℝ V ≤ k →
          ∀ s : ℕ, ∀ E : Block m n → Prop, ∀ u : Block m n → Fin n → ℝ,
            ∀ z : Block m n → Fin s → ℝ,
            (∀ M, E M → incompressible α ν (u M) ∧ fits V M (u M)) →
            exposure ρ δ E u z ≤ ξ ^ n + eventMass ρ δ E * ((1 / 2 + η) ^ n) ^ s := by
  obtain ⟨w, hw, hw', H⟩ := projected_atoms hα hα' hν hν' hη
  refine ⟨w, hw, hw', ?_⟩
  intro T hT j k ξ hξ
  obtain ⟨N, hN, hn⟩ := H T hT j k ξ hξ
  refine ⟨N, hN, ?_⟩
  intro n m h hmn hj ρ δ h₀ hρ hδ hd V hV s E u z hu
  exact (test_bound h₀ (by linarith) hδ hη V E u z hu).trans
    (add_le_add_left (hn n m h hmn hj ρ δ h₀ hρ hδ hd V hV) _)

#print axioms projected_atoms
#print axioms adaptive_exposure

end FiniteMath.Review.ExpansionProjection
end
