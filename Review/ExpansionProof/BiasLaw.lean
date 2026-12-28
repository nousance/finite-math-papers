module

public import Review.ExpansionProof.BiasDefs
public import Review.ExpansionProof.CoreFair
public import Review.ExpansionProof.Law

@[expose] public section

/-!
# Expanding the entry law on active coordinates

Write the law as the fair law plus a correction of mass ρ toward zero
and a signed correction of scale (1 − ρ)δ. The expansion is exact and
keeps the fair law on every inactive coordinate.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Bias

open Finset Core Tikhomirov
open scoped Classical

variable {m : ℕ}

/-- Fair sign weights on the common ternary alphabet. -/
def base : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]

/-- Move all mass of the fair law onto the zero letter. -/
def shift : Fin 3 → ℝ := ![1, -1 / 2, -1 / 2]

/-- Move one unit from the negative to the positive letter. -/
def tilt : Fin 3 → ℝ := ![0, 1, -1]

theorem base_sum : ∑ a, base a = 1 := by
  norm_num [base, Fin.sum_univ_three]

theorem entry_eq (ρ δ : ℝ) (a : Fin 3) :
    ![ρ, pos ρ δ, neg ρ δ] a =
      ρ * shift a + ((1 - ρ) * δ * tilt a + base a) := by
  fin_cases a <;> norm_num [shift, tilt, base, pos, neg] <;> ring

/-- Coordinate replacement, allowing signed weights for the new entry. -/
theorem replace_law (μ : Fin m → Fin 3 → ℝ) (i : Fin m) (hμ : ∑ a, μ i a = 1)
    (ν : Fin 3 → ℝ) (F : Word m → ℝ) :
    ∑ x, piW (Function.update μ i ν) x * F x =
      ∑ x, piW μ x * ∑ a, ν a * F (Function.update x i a) := by
  let G : Word m × Fin 3 → ℝ := fun z =>
    piW μ z.1 * ν z.2 * F (Function.update z.1 i z.2)
  have he (x : Word m) (a : Fin 3) :
      G (swapCoord i (x, a)) = piW (Function.update μ i ν) x * μ i a * F x := by
    change piW μ (Function.update x i a) * ν (x i) *
      F (Function.update (Function.update x i a) i (x i)) = _
    rw [Function.update_idem, Function.update_eq_self]
    unfold piW
    rw [← mul_prod_erase univ (fun j => μ j (Function.update x i a j)) (mem_univ i),
      ← mul_prod_erase univ (fun j => Function.update μ i ν j (x j)) (mem_univ i)]
    have hprod : (∏ j ∈ univ.erase i, μ j (Function.update x i a j)) =
        ∏ j ∈ univ.erase i, Function.update μ i ν j (x j) := by
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (mem_erase.mp hj).1, Function.update_of_ne (mem_erase.mp hj).1]
    rw [hprod, Function.update_self, Function.update_self]
    ring
  have h := (swapCoord (α := fun _ : Fin m => Fin 3) i).sum_comp G
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp_rw [he] at h
  simpa only [G, ← sum_mul, ← mul_sum, hμ, one_mul, mul_assoc] using h

def indicator (V : Space m) (x : Word m) : ℝ := if wordVec x ∈ V then 1 else 0

private theorem change_inactive (V : Space m) (ν : Fin 3 → ℝ)
    (hν : ∑ a, ν a = 1) (S : Finset (Fin m)) (hs : Disjoint S (active V)) :
    (∑ x, piW (fun i => if i ∈ S then base else ν) x * indicator V x) =
      ∑ x, piW (fun _ => ν) x * indicator V x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [disjoint_insert_left] at hs
    let μ := fun j => if j ∈ S then base else ν
    have he : (fun j => if j ∈ insert i S then base else ν) =
        Function.update μ i base := by
      funext j
      by_cases h : j = i <;> simp [h, μ]
    have hμ : ∑ a, μ i a = 1 := by simpa [μ, hi] using hν
    have hu (x : Word m) (a : Fin 3) : indicator V (Function.update x i a) = indicator V x := by
      have hv : wordVec (Function.update x i a) ∈ V ↔ wordVec x ∈ V := by
        apply mem_iff_of_active_eq
        intro j hj
        have hji : j ≠ i := fun e => hs.1 (e ▸ hj)
        simp [wordVec, vector, hji]
      simp only [indicator, hv]
    rw [he, replace_law μ i hμ, ← ih hs.2]
    simp only [hu, ← sum_mul, base_sum, one_mul, μ]

theorem actual_active (V : Space m) (ρ δ : ℝ) :
    actual ρ (pos ρ δ) (neg ρ δ) V =
      ∑ x : Word m, ((∏ i ∈ active V, ![ρ, pos ρ δ, neg ρ δ] (x i)) *
        (∏ i ∈ (active V)ᶜ, base (x i))) * indicator V x := by
  let ν := ![ρ, pos ρ δ, neg ρ δ]
  have hν : ∑ a, ν a = 1 := entryMass_sum (pos_neg_sum ρ δ)
  have h := change_inactive V ν hν (active V)ᶜ disjoint_compl_left
  calc
    _ = ∑ x, piW (fun _ => ν) x * indicator V x := by
      simp only [actual, indicator, mul_ite, mul_one, mul_zero]
      rfl
    _ = _ := by
      rw [← h]
      apply sum_congr rfl
      intro x _
      rw [piW, ← prod_mul_prod_compl (active V)]
      congr 2
      · exact prod_congr rfl fun i hi => by simp [hi, ν]
      · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]

/-- Signed product weight for the disjoint sets carrying the zero and
bias corrections. -/
def term (Z D : Finset (Fin m)) (x : Word m) : ℝ :=
  (∏ i ∈ Z, shift (x i)) * (∏ i ∈ D, tilt (x i)) * ∏ i ∈ (Z ∪ D)ᶜ, base (x i)

def coeff (V : Space m) (Z D : Finset (Fin m)) : ℝ :=
  ∑ x : Word m, term Z D x * indicator V x

def factor (ρ δ : ℝ) (Z D : Finset (Fin m)) : ℝ :=
  ρ^Z.card * ((1 - ρ) * δ)^D.card

theorem product_expansion (A : Finset (Fin m)) (x : Word m) (ρ δ : ℝ) :
    ((∏ i ∈ A, ![ρ, pos ρ δ, neg ρ δ] (x i)) * (∏ i ∈ Aᶜ, base (x i))) =
      ∑ Z ∈ A.powerset, ∑ D ∈ (A \ Z).powerset, factor ρ δ Z D * term Z D x := by
  simp_rw [entry_eq]
  rw [prod_add, sum_mul]
  refine sum_congr rfl fun Z hz => ?_
  rw [prod_add, mul_sum, sum_mul]
  refine sum_congr rfl fun D hd => ?_
  have he : (Z ∪ D)ᶜ = ((A \ Z) \ D) ∪ Aᶜ := by
    ext i
    have h₁ := mem_powerset.mp hz
    have h₂ := mem_powerset.mp hd
    simp only [mem_compl, mem_union, mem_sdiff]
    specialize h₁ (x := i)
    specialize h₂ (x := i)
    rw [mem_sdiff] at h₂
    tauto
  have hdis : Disjoint ((A \ Z) \ D) Aᶜ := by
    exact disjoint_compl_right.mono_left (sdiff_subset.trans sdiff_subset)
  rw [prod_mul_distrib, prod_const, prod_mul_distrib, prod_const, factor, term, he,
    prod_union hdis]
  ring

/-- The finite polynomial expansion on the active coordinates is exact. -/
theorem actual_expansion (V : Space m) (ρ δ : ℝ) :
    actual ρ (pos ρ δ) (neg ρ δ) V =
      ∑ Z ∈ (active V).powerset, ∑ D ∈ (active V \ Z).powerset,
        factor ρ δ Z D * coeff V Z D := by
  rw [actual_active]
  simp_rw [product_expansion, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun Z _ => ?_
  rw [sum_comm]
  simp only [coeff, mul_sum, mul_assoc]

end FiniteMath.Boundary.Expansion.Bias
end
