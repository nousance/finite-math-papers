module

public import Review.ExpansionRectProof.StripBridge
public import Review.ExpansionProof.FreshStripsLaw

@[expose] public section

/-! # The two strips next to a fixed square, for arbitrary tests -/

noncomputable section
namespace FiniteMath.Verification.ExpansionRectSteps

open Filter Module Finset FiniteMath.Boundary
open scoped Classical Matrix

variable {m n l k s : ℕ} {ρ δ β e u : ℝ}

/-- The labels that a selection leaves out, in increasing order. -/
theorem exists_rest (r : Fin l ↪o Fin m) : ∃ r' : Fin (m-l) → Fin m, Function.Injective r' ∧
    (∀ i j, r i ≠ r' j) ∧ ∀ i, i ∉ Set.range r ↔ i ∈ Set.range r' := by
  let I := univ.map r.toEmbedding
  have hI : Iᶜ.card = m-l := by rw [card_compl, Fintype.card_fin, card_map, card_univ, Fintype.card_fin]
  have hr (i) : i ∈ Set.range (Iᶜ.orderEmbOfFin hI) ↔ i ∉ Set.range r := by
    rw [range_orderEmbOfFin, mem_coe, mem_compl, Finset.mem_map]
    simp
  refine ⟨Iᶜ.orderEmbOfFin hI, (Iᶜ.orderEmbOfFin hI).injective, fun i j h => ?_, fun i => (hr i).symm⟩
  exact (hr _).mp ⟨j, rfl⟩ ⟨i, h⟩

/-- A family of tests by one vector, one for each fresh column. -/
theorem tests_eq (w : Fin l → ℝ) (k : ℕ) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun z : Sample l k => ∀ j, ∑ i, w i * (letter (z j i) : ℝ) = 0) =
      zeroMass ρ δ w ^ k := by
  rw [zeroMass_words]
  exact prob_all_col k fun y => ∑ i, w i * (letter (y i) : ℝ) = 0

theorem strips_eq (r : Fin l ↪o Fin m) (c : Fin l ↪o Fin n)
    (P : Matrix (Fin l) (Fin l) ℝ → Prop) (U V : Matrix (Fin l) (Fin l) ℝ → Fin l → ℝ) :
    probability m n ρ δ (fun A => P (A.submatrix r c) ∧
        (∀ j, j ∉ Set.range c → ∑ i, U (A.submatrix r c) i * A (r i) j = 0) ∧
        (∀ i, i ∉ Set.range r → ∑ j, V (A.submatrix r c) j * A i (c j) = 0)) =
      mean l l ρ δ (fun Q => if P Q then
        zeroMass ρ δ (U Q) ^ (n-l) * zeroMass ρ δ (V Q) ^ (m-l) else 0) := by
  obtain ⟨r', hr', hrr, hr⟩ := exists_rest r
  obtain ⟨c', hc', hcc, hc⟩ := exists_rest c
  have hinj : Function.Injective (Prod.map c r' ∘ Prod.swap : Entry l (m-l) → Entry m n) :=
    (c.injective.prodMap hr').comp Prod.swap_injective
  have h := prob_three_blocks (pos_neg_sum ρ δ) (c.injective.prodMap r.injective)
    (hc'.prodMap r.injective) hinj
    (fun i j he => hcc i.1 j.1 (congrArg Prod.fst he))
    (fun i j he => hrr i.2 j.1 (congrArg Prod.snd he))
    (fun i j he => hrr i.2 j.1 (congrArg Prod.snd he))
    (fun y : Sample l l => P (realMat y))
    (fun y (z : Sample l (n-l)) => ∀ j, ∑ i, U (realMat y) i * (letter (z j i) : ℝ) = 0)
    (fun y (z : Sample l (m-l)) => ∀ j, ∑ i, V (realMat y) i * (letter (z j i) : ℝ) = 0)
  rw [probability_eq, mean_eq]
  refine (prob_congr fun x => ?_).trans (h.trans (sum_congr rfl fun y _ => ?_))
  · refine and_congr Iff.rfl (and_congr ?_ ?_)
    · constructor
      · exact fun h j => h (c' j) ((hc _).mpr ⟨j, rfl⟩)
      · rintro h j hj
        obtain ⟨j, rfl⟩ := (hc j).mp hj
        exact h j
    · constructor
      · exact fun h j => h (r' j) ((hr _).mpr ⟨j, rfl⟩)
      · rintro h j hj
        obtain ⟨j, rfl⟩ := (hr j).mp hj
        exact h j
  · by_cases hy : P (realMat y)
    · rw [ite_eq_left hy, ite_eq_left hy, tests_eq, tests_eq]
    · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]

theorem weight_nonneg' (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (x : Sample m n) :
    0 ≤ weight ρ (pos ρ δ) (neg ρ δ) x :=
  weight_nonneg hρ (pos_nonneg hρ' hδ) (neg_nonneg hρ' hδ) x

theorem mean_mono (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    {f g : Matrix (Fin m) (Fin n) ℝ → ℝ} (h : ∀ A, f A ≤ g A) :
    mean m n ρ δ f ≤ mean m n ρ δ g := by
  rw [mean_eq, mean_eq]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h _) (weight_nonneg' hρ hρ' hδ x)

theorem mean_mul (f : Matrix (Fin m) (Fin n) ℝ → ℝ) (C : ℝ) :
    mean m n ρ δ (fun A => f A * C) = mean m n ρ δ f * C := by
  unfold mean
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem zeroMass_nonneg (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (w : Fin l → ℝ) :
    0 ≤ zeroMass ρ δ w := by
  rw [zeroMass_words]
  refine sum_nonneg fun y _ => ?_
  split
  · exact colMass_nonneg hρ (pos_nonneg hρ' hδ) (neg_nonneg hρ' hδ) y
  · exact le_rfl

theorem probability_or (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (E F : Matrix (Fin m) (Fin n) ℝ → Prop) :
    probability m n ρ δ (fun A => E A ∨ F A) ≤ probability m n ρ δ E + probability m n ρ δ F := by
  simp only [probability_eq]
  exact prob_or_le hρ (pos_nonneg hρ' hδ) (neg_nonneg hρ' hδ) _ _

theorem probability_sub (r : Fin l ↪o Fin m) (c : Fin k ↪o Fin n)
    (E : Matrix (Fin l) (Fin k) ℝ → Prop) :
    probability m n ρ δ (fun A => E (A.submatrix r c)) = probability l k ρ δ E := by
  rw [probability_eq, probability_eq]
  exact prob_subSample (pos_neg_sum ρ δ) r.injective c.injective fun y : Sample l k => E (realMat y)

theorem probability_transpose (E : Matrix (Fin m) (Fin n) ℝ → Prop) :
    probability n m ρ δ (fun A => E Aᵀ) = probability m n ρ δ E := by
  rw [probability_eq, probability_eq]
  exact prob_transpose fun y : Sample m n => E (realMat y)

end FiniteMath.Verification.ExpansionRectSteps
end
