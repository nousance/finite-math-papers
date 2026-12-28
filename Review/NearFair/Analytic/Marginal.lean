module

public import Review.Tikhomirov.Levy
public import Review.Tikhomirov.Corollary43.Box
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

/-!
# Exact marginals under coordinate selection

Deleting coordinates of a product law leaves the product law on the
selected coordinates. We prove this for arbitrary finite coordinate laws,
then specialize to uniform lattice boxes and to Bernoulli sums. These are
the exact probability and counting transports used in Lemma A.
-/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Finset

noncomputable section

section Product

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {α : ι → Type*} [∀ i, Fintype (α i)]

theorem expect_piW_subtype (μ : ∀ i, α i → ℝ) (hμ : ∀ i, ∑ a, μ i a = 1)
    (P : ι → Prop) [DecidablePred P]
    (F : (∀ i : {i // P i}, α i) → ℝ) :
    (∑ ω : ∀ i, α i, piW μ ω * F (fun i => ω i)) =
      ∑ x : ∀ i : {i // P i}, α i, piW (fun i : {i // P i} => μ i) x * F x := by
  let e := Equiv.piEquivPiSubtypeProd P α
  have hweight (ω : ∀ i, α i) :
      piW μ ω = piW (fun i : {i // P i} => μ i) (e ω).1 *
        piW (fun i : {i // ¬P i} => μ i) (e ω).2 := by
    exact (Fintype.prod_subtype_mul_prod_subtype P (fun i => μ i (ω i))).symm
  have hsum : (∑ z : ∀ i : {i // ¬P i}, α i,
      piW (fun i : {i // ¬P i} => μ i) z) = 1 := by
    rw [sum_piW]
    simp [hμ]
  have hproj (ω : ∀ i, α i) : F (e ω).1 = F (fun i => ω i) := rfl
  calc (∑ ω : ∀ i, α i, piW μ ω * F (fun i => ω i))
      = ∑ z : (∀ i : {i // P i}, α i) × (∀ i : {i // ¬P i}, α i),
          (piW (fun i : {i // P i} => μ i) z.1 *
            piW (fun i : {i // ¬P i} => μ i) z.2) * F z.1 := by
        simpa only [← hweight, hproj] using e.sum_comp
          (fun z : (∀ i : {i // P i}, α i) × (∀ i : {i // ¬P i}, α i) =>
            (piW (fun i : {i // P i} => μ i) z.1 *
              piW (fun i : {i // ¬P i} => μ i) z.2) * F z.1)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      calc (∑ z, (piW (fun i : {i // P i} => μ i) x *
            piW (fun i : {i // ¬P i} => μ i) z) * F x)
          = piW (fun i : {i // P i} => μ i) x * F x *
              ∑ z, piW (fun i : {i // ¬P i} => μ i) z := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [hsum, mul_one]

theorem expect_piW_equiv (μ : ∀ i, α i → ℝ) (e : κ ≃ ι)
    (F : (∀ j : κ, α (e j)) → ℝ) :
    (∑ ω : ∀ i, α i, piW μ ω * F (fun j => ω (e j))) =
      ∑ x : ∀ j : κ, α (e j), piW (fun j : κ => μ (e j)) x * F x := by
  let e' := (Equiv.piCongrLeft α e).symm
  have hweight (ω : ∀ i, α i) : piW (fun j : κ => μ (e j)) (e' ω) = piW μ ω :=
    e.prod_comp (fun i => μ i (ω i))
  have hproj (ω : ∀ i, α i) : F (e' ω) = F (fun j => ω (e j)) := rfl
  simpa only [hweight, hproj] using e'.sum_comp
    (fun x : ∀ j : κ, α (e j) => piW (fun j : κ => μ (e j)) x * F x)

/-- Exact marginal under any injective coordinate selection. -/
theorem expect_piW_embedding (μ : ∀ i, α i → ℝ) (hμ : ∀ i, ∑ a, μ i a = 1)
    (e : κ ↪ ι) (F : (∀ j : κ, α (e j)) → ℝ) :
    (∑ ω : ∀ i, α i, piW μ ω * F (fun j => ω (e j))) =
      ∑ x : ∀ j : κ, α (e j), piW (fun j : κ => μ (e j)) x * F x := by
  classical
  let er := Equiv.ofInjective e e.injective
  refine (expect_piW_subtype μ hμ (fun i => i ∈ Set.range e)
    (fun x => F (fun j => x (er j)))).trans ?_
  convert (expect_piW_equiv (fun i : Set.range e => μ i) er F) using 1
  · dsimp only [er, Equiv.ofInjective]
    congr 3
    · apply Subsingleton.elim
    · funext x
      congr 2
      apply Subsingleton.elim
  · rfl

end Product

/-- A uniform point in a product restricts to a uniform point in the
selected product. Nonempty factors are stated explicitly. -/
theorem prob_unifBox_embedding {n m : ℕ} (A : Fin n → Finset ℤ)
    (hA : ∀ i, (A i).Nonempty) (e : Fin m ↪ Fin n)
    (E : (Fin m → ℤ) → Prop) :
    prob (unifBox A) (fun X => E (fun j => (X (e j) : ℤ))) =
      prob (unifBox (fun j => A (e j))) (fun X => E (fun j => (X j : ℤ))) := by
  have hμ : ∀ i, ∑ a : ↥(A i), unif ↥(A i) a = 1 := by
    intro i
    obtain ⟨a, ha⟩ := hA i
    let : Nonempty ↥(A i) := ⟨⟨a, ha⟩⟩
    exact (isLaw_unif ↥(A i)).sum_one
  exact expect_piW_embedding (fun i => unif ↥(A i)) hμ e
    (fun X => ind (E (fun j => (X j : ℤ))))

open Classical in
/-- A count bound on the selected product lifts to the identical fraction
of the full product, with no unrecorded fiber-size loss. -/
theorem count_restriction_le {n m : ℕ} (A : Fin n → Finset ℤ)
    (hA : ∀ i, (A i).Nonempty) (e : Fin m ↪ Fin n)
    (E : (Fin m → ℤ) → Prop) (c : ℝ)
    (hcount : (((Fintype.piFinset (fun j => A (e j))).filter E).card : ℝ) ≤
      c * ((Fintype.piFinset (fun j => A (e j))).card : ℝ)) :
    (((Fintype.piFinset A).filter (fun x => E (fun j => x (e j)))).card : ℝ) ≤
      c * ((Fintype.piFinset A).card : ℝ) := by
  classical
  have hcard : (0 : ℝ) < (Fintype.piFinset (fun j => A (e j))).card := by
    exact_mod_cast Finset.card_pos.mpr (Fintype.piFinset_nonempty.mpr (fun j => hA (e j)))
  rw [← Corollary43.prob_unifBox_mul_card] at hcount ⊢
  have hp := (mul_le_mul_iff_left₀ hcard).1 hcount
  rw [← prob_unifBox_embedding A hA e E] at hp
  exact mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)

/-- The concentration function of an embedded partial Bernoulli sum is
exactly that of the sum in the smaller dimension. -/
theorem levy_sum_embedding (p : ℝ) {n m : ℕ} (e : Fin m ↪ Fin n)
    (x : Fin n → ℝ) (t : ℝ) :
    levy (bernVec p (Fin n)) (fun b => ∑ j : Fin m, bit (b (e j)) * x (e j)) t =
      bernLevy p (fun j : Fin m => x (e j)) t := by
  have hprob (lam : ℝ) :
      prob (bernVec p (Fin n))
        (fun b => |(∑ j : Fin m, bit (b (e j)) * x (e j)) - lam| ≤ t) =
      prob (bernVec p (Fin m))
        (fun b => |bsum (fun j : Fin m => x (e j)) b - lam| ≤ t) :=
    expect_piW_embedding (fun _ : Fin n => bern p) (fun _ => sum_bern p) e
      (fun b => ind (|bsum (fun j : Fin m => x (e j)) b - lam| ≤ t))
  apply le_antisymm
  · apply levy_le
    intro lam
    rw [hprob]
    exact prob_le_levy _ _ _ lam
  · apply levy_le
    intro lam
    rw [← hprob]
    exact prob_le_levy _ _ _ lam

end

end FiniteMath.NearFair.Analytic
