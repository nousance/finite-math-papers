module

public import FiniteMath.ExactWalk.VolumeBase

@[expose] public section

/-!
# Equality in the pair-energy bound

One row with two entries equal to one has two disjoint column bases.
A symmetric law on the four bit patterns realizes every signed
correlation in the interval from minus one to one.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

/-- The one-row matrix [1 1], with columns indexed by the two Booleans. -/
def pairFrame : Matrix (Fin 1) Bool ℝ := Matrix.of fun _ _ => 1

/-- Select one of the two possible column bases. -/
def pairColumn (b : Bool) : Fin 1 ↪ Bool :=
  ⟨fun _ => b, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Each equal-bit pattern has weight (1+ρ)/4 and each unequal pattern
has weight (1-ρ)/4. Both individual signs are unbiased. -/
def pairLaw (ρ : ℝ) (x : Bool → Bit) : ℝ :=
  if x false = x true then (1+ρ)/4 else (1-ρ)/4

private lemma pairFrame_basis (b : Bool) : goodBasis pairFrame (pairColumn b) := by
  rw [goodBasis, Matrix.det_unique]
  exact one_ne_zero

private lemma pairFrame_exposed : (exposed (pairColumn false) (pairColumn true)).card = 2 := by
  have h : exposed (pairColumn false) (pairColumn true) = univ := by
    ext b
    cases b <;> simp [exposed, pairColumn, Set.mem_range]
  rw [h, card_univ, Fintype.card_bool]

private lemma pairFrame_extra (s : Bool → Bit) :
    extra pairFrame s = if s false = s true then 0 else 1 := by
  let D := stack pairFrame s
  have htop : D.rank ≤ 2 := D.rank_le_card_width.trans Fintype.card_bool.le
  change D.rank - 1 = _
  split
  · next he =>
    let U := D.submatrix id (fun _ : Fin 1 => false)
    have hf : D = U * pairFrame := by
      ext i b
      rcases i with i | i <;> cases b <;>
        simp [U, D, stack, Matrix.mul_apply, Matrix.fromRows_apply_inl,
          Matrix.fromRows_apply_inr, pairFrame, mask, Matrix.diagonal_apply, he]
    have hl : D.rank ≤ 1 := by
      rw [hf]
      exact (Matrix.rank_mul_le_right _ _).trans
        (rank_eq_of_goodBasis _ (pairFrame_basis false)).le
    omega
  · next he =>
    let r : Fin 2 → Fin 1 ⊕ Fin 1 := fun i => if i = 0 then Sum.inl 0 else Sum.inr 0
    let c : Fin 2 → Bool := fun i => if i = 0 then false else true
    have hd : (D.submatrix r c).det ≠ 0 := by
      have hs : sign (s false) ≠ sign (s true) :=
        (show Function.Injective sign from by decide).ne he
      have hs' : (sign (s false) : ℝ) ≠ (sign (s true) : ℝ) := by exact_mod_cast hs
      simp [Matrix.det_fin_two, r, c, D, stack, pairFrame, mask]
      intro hz
      apply hs'
      linarith only [hz]
    have hlo := D.rank_submatrix_le r c
    rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at hlo
    omega

private def pairBits (a b : Bit) : Bool → Bit := fun i => if i then b else a

private lemma sum_pairBits (f : (Bool → Bit) → ℝ) :
    ∑ x, f x = (f (pairBits 0 0) + f (pairBits 0 1)) +
      (f (pairBits 1 0) + f (pairBits 1 1)) := by
  let e : (Bit × Bit) ≃ (Bool → Bit) :=
    ⟨fun p => pairBits p.1 p.2, fun x => (x false, x true),
      fun _ => rfl, fun x => by ext i; cases i <;> rfl⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [sum_bits]
  rfl

private lemma pairLaw_mass (ρ : ℝ) : (∑ x, pairLaw ρ x) = 1 := by
  rw [sum_pairBits]
  simp [pairLaw, pairBits]
  ring

private lemma pairLaw_unbiased (ρ : ℝ) (i : Bool) :
    ∑ x, pairLaw ρ x * vec x i = 0 := by
  rw [sum_pairBits]
  cases i <;>
    simp [pairLaw, pairBits, vec, show sign 0 = -1 by decide, show sign 1 = 1 by decide]

private lemma pairLaw_corr (ρ : ℝ) (i j : Bool) (hne : i ≠ j) :
    corr (pairLaw ρ) i j = ρ := by
  have same : (fun a b : Bool => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq Bool) := Subsingleton.elim _ _
  rw [corr, same, sum_pairBits]
  cases i <;> cases j <;> first | contradiction |
    (simp [pairLaw, pairBits, vec, show sign 0 = -1 by decide, show sign 1 = 1 by decide]; ring)

private lemma pairLaw_energy (ρ : ℝ) :
    (∑ x, ∑ y, pairLaw ρ x * pairLaw ρ y * (extra pairFrame (x+y) : ℝ)) =
      (1 - ρ^2) / 2 := by
  simp only [sum_pairBits, pairFrame_extra, Pi.add_apply]
  simp [pairLaw, pairBits, bit_add_self]
  ring

/-- The coefficient 1/4 in the pair-energy lower bound is attained with
two exposed coordinates and unbiased signs for every correlation in [-1,1].
The computation uses the four patterns directly. -/
theorem pair_energy_witness {ρ : ℝ} (hρ : -1 ≤ ρ) (hρ' : ρ ≤ 1) :
    let C := pairFrame
    let u := pairColumn false
    let v := pairColumn true
    let μ := pairLaw ρ
    C.rank = 1 ∧ goodBasis C u ∧ goodBasis C v ∧ (exposed u v).card = 2 ∧
    (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x) = 1 ∧ (∀ i, ∑ x, μ x * vec x i = 0) ∧
    (∀ i j : Bool, i ≠ j → corr μ i j = ρ) ∧
    (∑ x, ∑ y, μ x * μ y * (extra C (x+y) : ℝ)) =
      (1 - ρ^2) * ((exposed u v).card : ℝ) / 4 := by
  refine ⟨rank_eq_of_goodBasis _ (pairFrame_basis false), pairFrame_basis false,
    pairFrame_basis true, pairFrame_exposed, ?_, pairLaw_mass ρ, pairLaw_unbiased ρ,
    pairLaw_corr ρ, ?_⟩
  · intro x
    unfold pairLaw
    split <;> linarith
  · rw [pairLaw_energy, pairFrame_exposed]
    push_cast
    ring

end LazyWalk.Exact
