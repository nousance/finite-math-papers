module

public import Review.ExpansionInput.Solution
public import Review.NearFair.FixedNormal
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# A row selected against a prescribed family of independent constraints

All real normals used here depend only on the retained rows and fixed vectors.
The exposed matrix keeps its biased ternary product law.
-/

noncomputable section
namespace FiniteMath.Boundary.Coarse

open Finset Matrix Tikhomirov
open FiniteMath.Review.ExpansionInput
open _root_.RareZero (ternaryRealMat ternaryValue)
open _root_.NearFair (AugmentedRelation exists_fixed_normal)
open scoped Classical

abbrev Block (m n : ℕ) := Fin m → Fin n → Option Bool

def rowWeight (ρ δ : ℝ) (n : ℕ) : (Fin n → Option Bool) → ℝ :=
  piW fun _ => entry ρ δ

def blockWeight (ρ δ : ℝ) (m n : ℕ) : Block m n → ℝ :=
  piW fun _ => rowWeight ρ δ n

variable {m n i : ℕ} {α ν η ρ δ : ℝ}

theorem row_law (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (n : ℕ) :
    IsLaw (rowWeight ρ δ n) := by
  apply IsLaw.pi
  intro _
  refine ⟨entry_nonneg hρ hρ' hδ, ?_⟩
  simp [Fintype.sum_option, entry]
  ring

theorem block_law (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (m n : ℕ) :
    IsLaw (blockWeight ρ δ m n) :=
  IsLaw.pi fun _ => row_law hρ hρ' hδ n

/-- A compressible unit right kernel vector of the random rows. -/
def badComp (α ν : ℝ) (W : Block m n) : Prop :=
  ∃ y : Fin n → ℝ, (∑ j, y j ^ 2) = 1 ∧ ¬ incompressible α ν y ∧
    ∀ j, linear y (W j) = 0

def omitRow (k : Fin (m + 1)) (W : Block (m + 1) n) : Block m n :=
  fun j => W (k.succAbove j)

/-- A single independent row tested against a function of the retained block. -/
theorem fresh_row_identity (ρ δ : ℝ) (k : Fin (m + 1)) (Y : Block m n → Fin n → ℝ) :
    Tikhomirov.prob (blockWeight ρ δ (m + 1) n)
        (fun A => linear (Y (omitRow k A)) (A k) = 0) =
      ∑ W, blockWeight ρ δ m n W * freshAtom ρ δ (Y W) 0 := by
  let e : Block (m + 1) n ≃ Block m n × (Fin n → Option Bool) :=
    (Fin.insertNthEquiv (fun _ => Fin n → Option Bool) k).symm.trans (Equiv.prodComm _ _)
  let f (p : Block m n × (Fin n → Option Bool)) :=
    blockWeight ρ δ m n p.1 * (rowWeight ρ δ n p.2 * ind (linear (Y p.1) p.2 = 0))
  calc
    _ = ∑ p, f p := by
      refine Fintype.sum_equiv e _ f fun A => ?_
      have h : blockWeight ρ δ (m + 1) n A =
          rowWeight ρ δ n (A k) * blockWeight ρ δ m n (omitRow k A) :=
        Fin.prod_univ_succAbove (fun j => rowWeight ρ δ n (A j)) k
      change blockWeight ρ δ (m + 1) n A * ind (linear (Y (omitRow k A)) (A k) = 0) =
        blockWeight ρ δ m n (omitRow k A) *
          (rowWeight ρ δ n (A k) * ind (linear (Y (omitRow k A)) (A k) = 0))
      rw [h, mul_comm (rowWeight _ _ _ _), mul_assoc]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun W _ => ?_
      rw [freshAtom, Finset.mul_sum]
      rfl

/-- The auxiliary constraints and retained rows jointly leave a unit normal. -/
def chosenNormal (hsize : m + i < n) (g : Fin i → Fin n → ℝ) (W : Block m n) : Fin n → ℝ :=
  Classical.choose (exists_fixed_normal hsize (ternaryRealMat W) g)

theorem chosen_spec (hsize : m + i < n) (g : Fin i → Fin n → ℝ) (W : Block m n) :
    chosenNormal hsize g W ∈ Tikhomirov.sphere n ∧
      ternaryRealMat W *ᵥ chosenNormal hsize g W = 0 ∧
      ∀ k, g k ⬝ᵥ chosenNormal hsize g W = 0 :=
  Classical.choose_spec (exists_fixed_normal hsize (ternaryRealMat W) g)

theorem linear_eq_row (W : Block m n) (v : Fin n → ℝ) (k : Fin m) :
    linear v (W k) = ternaryRealMat W k ⬝ᵥ v := by
  simp only [linear, value_eq]
  rfl

/-- A dependence with independent prescribed rows implies one random row
passes the test against its deletion normal. -/
theorem deletion_cover (hsize : m + i < n) (g : Fin i → Fin n → ℝ)
    (hg : LinearIndependent ℝ g) (A : Block (m + 1) n)
    (h : AugmentedRelation (ternaryRealMat A) g) :
    ∃ k : Fin (m + 1), linear (chosenNormal hsize g (omitRow k A)) (A k) = 0 := by
  obtain ⟨z, c, hz, hzc⟩ := h
  obtain ⟨k, hk⟩ := UniformCorank.row_space_covering (ternaryRealMat A) g hg z c hz hzc
  obtain ⟨_, hker, horth⟩ := chosen_spec hsize g (omitRow k A)
  refine ⟨k, ?_⟩
  rw [linear_eq_row]
  refine hk _ ?_ horth
  funext r
  obtain ⟨j, hj⟩ := (finSuccAboveEquiv k).surjective r
  have he : k.succAbove j = r.val := congrArg Subtype.val hj
  change ternaryRealMat A r.val ⬝ᵥ chosenNormal hsize g (omitRow k A) = 0
  rw [← he]
  exact congrFun hker j

/-- Conditional cost of the selected normal. The two exceptional sets are
charged on the retained matrix before testing the deleted row. -/
theorem deletion_cost (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (hη : 0 < η) (α ν : ℝ) (hsize : m + i < n) (g : Fin i → Fin n → ℝ)
    (k : Fin (m + 1)) :
    Tikhomirov.prob (blockWeight ρ δ (m + 1) n)
        (fun A => linear (chosenNormal hsize g (omitRow k A)) (A k) = 0) ≤
      Tikhomirov.prob (blockWeight ρ δ m n) (badComp α ν) +
        exceptionProbability ρ δ α ν η m n + (1 / 2 + η) ^ n := by
  let E : Block m n → Prop := fun W => badComp α ν W ∨ exceptional ρ δ α ν η W
  let μ := blockWeight ρ δ m n
  have hμ : IsLaw μ := block_law hρ hρ' hδ m n
  have point (W : Block m n) :
      freshAtom ρ δ (chosenNormal hsize g W) 0 ≤ ind (E W) + (1 / 2 + η) ^ n := by
    by_cases h : E W
    · rw [ind_of h]
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      exact (row_law hρ hρ' hδ n).prob_le_one
        (fun v => linear (chosenNormal hsize g W) v = 0)
    rw [ind_of_not h, zero_add]
    obtain ⟨hunit, hker, _⟩ := chosen_spec hsize g W
    have hz (j : Fin m) : linear (chosenNormal hsize g W) (W j) = 0 := by
      rw [linear_eq_row]
      exact congrFun hker j
    have hinc : incompressible α ν (chosenNormal hsize g W) :=
      by_contra fun hbad => h (Or.inl ⟨_, hunit, hbad, hz⟩)
    exact le_of_not_gt fun hlarge => h (Or.inr ⟨_, hinc, hz, 0, hlarge⟩)
  rw [fresh_row_identity]
  calc
    _ ≤ ∑ W, μ W * (ind (E W) + (1 / 2 + η) ^ n) :=
      sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (point W) (hμ.nonneg W)
    _ = Tikhomirov.prob μ E + (1 / 2 + η) ^ n := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hμ.sum_one, one_mul, Tikhomirov.prob]
    _ ≤ _ := add_le_add_left (prob_or_le hμ.nonneg (badComp α ν)
      (exceptional ρ δ α ν η)) _

/-- Finite selected-normal bound with arbitrary prescribed vectors and the
original rectangular random-row law. -/
theorem augmented_cost (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (hη : 0 < η) (α ν : ℝ) (hsize : m + i < n) (g : Fin i → Fin n → ℝ)
    (hg : LinearIndependent ℝ g) :
    Tikhomirov.prob (blockWeight ρ δ (m + 1) n)
      (fun A => AugmentedRelation (ternaryRealMat A) g) ≤
    ((m : ℝ) + 1) * (Tikhomirov.prob (blockWeight ρ δ m n) (badComp α ν) +
      exceptionProbability ρ δ α ν η m n + (1 / 2 + η) ^ n) := by
  have hμ := block_law hρ hρ' hδ (m + 1) n
  let cost := Tikhomirov.prob (blockWeight ρ δ m n) (badComp α ν) +
    exceptionProbability ρ δ α ν η m n + (1 / 2 + η) ^ n
  let test (k : Fin (m + 1)) (A : Block (m + 1) n) :=
    linear (chosenNormal hsize g (omitRow k A)) (A k) = 0
  have incl (A : Block (m + 1) n) (h : AugmentedRelation (ternaryRealMat A) g) :
      ∃ k ∈ univ, test k A := by
    obtain ⟨k, hk⟩ := deletion_cover hsize g hg A h
    exact ⟨k, mem_univ _, hk⟩
  refine (prob_mono hμ.nonneg incl).trans ((prob_exists_le hμ.nonneg univ test).trans ?_)
  calc
    _ ≤ ∑ _ : Fin (m + 1), cost :=
      sum_le_sum fun k _ => deletion_cost hρ hρ' hδ hη α ν hsize g k
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]

end FiniteMath.Boundary.Coarse
end
