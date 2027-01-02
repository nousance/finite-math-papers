module

public import Review.ExpansionRectProof.Strips
public import Review.ExpansionRectProof.Square
public import Review.ExpansionRectProof.Opposite
public import Review.ExpansionProof.OneTransfer
public import Review.ExpansionProof.Singularity

@[expose] public section

/-! # One position of the square, and the sum over all positions -/

noncomputable section
namespace FiniteMath.Verification.ExpansionRectSteps

open Filter Module Finset FiniteMath.Boundary
open scoped Classical Matrix

variable {m n l k s t a b : ℕ} {ρ δ β e u : ℝ}

/-- Every relation of the square extends over its strip. -/
def Extends (r : Fin l ↪o Fin m) (c : Fin l ↪o Fin n) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ w, w ᵥ* A.submatrix r c = 0 → w ᵥ* A.submatrix r id = 0) ∧
  ∀ w, A.submatrix r c *ᵥ w = 0 → A.submatrix id c *ᵥ w = 0

/-- One left relation of a singular square, chosen from the square alone. -/
def chosen (Q : Matrix (Fin l) (Fin l) ℝ) : Fin l → ℝ :=
  if h : ∃ w, w ≠ 0 ∧ w ᵥ* Q = 0 then h.choose else 0

theorem chosen_spec {Q : Matrix (Fin l) (Fin l) ℝ} (h : Q.det = 0) :
    chosen Q ≠ 0 ∧ chosen Q ᵥ* Q = 0 := by
  have h' := Matrix.exists_vecMul_eq_zero_iff.mpr h
  rw [chosen, dite_eq_left h']
  exact h'.choose_spec

theorem fixed_le (r : Fin l ↪o Fin m) (c : Fin l ↪o Fin n)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (hβ : 0 ≤ β)
    (he : probability l l ρ δ (Exceptional ρ δ (β^l) s) ≤ e)
    (hu : probability l l ρ δ (Retained s) ≤ u) :
    probability m n ρ δ (fun A => Retained s (A.submatrix r c) ∧ Extends r c A) ≤
      2*e + u * β^(l * ((m-l)+(n-l))) := by
  let bad (Q : Matrix (Fin l) (Fin l) ℝ) := Exceptional ρ δ (β^l) s Q
  let P (Q : Matrix (Fin l) (Fin l) ℝ) := Retained s Q ∧ ¬bad Q ∧ ¬bad Qᵀ
  let G (A : Matrix (Fin m) (Fin n) ℝ) := P (A.submatrix r c) ∧
    (∀ j, j ∉ Set.range c → ∑ i, chosen (A.submatrix r c) i * A (r i) j = 0) ∧
    (∀ i, i ∉ Set.range r → ∑ j, chosen (A.submatrix r c)ᵀ j * A i (c j) = 0)
  have hcover (A : Matrix (Fin m) (Fin n) ℝ) (h : Retained s (A.submatrix r c) ∧ Extends r c A) :
      (bad (A.submatrix r c) ∨ bad (A.submatrix r c)ᵀ) ∨ G A := by
    by_cases h₁ : bad (A.submatrix r c)
    · exact Or.inl (Or.inl h₁)
    by_cases h₂ : bad (A.submatrix r c)ᵀ
    · exact Or.inl (Or.inr h₂)
    obtain ⟨hQ, hl, hr⟩ := h
    have h₃ := hl _ (chosen_spec hQ.1).2
    have h₄ := hr (chosen (A.submatrix r c)ᵀ) (by
      rw [← Matrix.vecMul_transpose]
      exact (chosen_spec (by rw [Matrix.det_transpose, hQ.1])).2)
    refine Or.inr ⟨⟨hQ, h₁, h₂⟩, fun j _ => congrFun h₃ j, fun i _ => ?_⟩
    exact (sum_congr rfl fun j _ => mul_comm _ _).trans (congrFun h₄ i)
  have hbad : probability m n ρ δ (fun A => bad (A.submatrix r c) ∨ bad (A.submatrix r c)ᵀ) ≤ 2*e := by
    refine (probability_or hρ hρ' hδ _ _).trans ?_
    rw [probability_sub r c bad, probability_sub r c (fun Q => bad Qᵀ), probability_transpose, two_mul]
    exact add_le_add he he
  have hgood : probability m n ρ δ G ≤ u * β^(l * ((m-l)+(n-l))) := by
    refine (strips_eq r c P chosen (fun Q => chosen Qᵀ)).trans_le
      (le_trans (mean_mono hρ hρ' hδ (g := fun Q => (if Retained s Q then 1 else 0) *
        β^(l * ((m-l)+(n-l)))) fun Q => ?_) ((mean_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right hu (pow_nonneg hβ _))))
    by_cases h : P Q
    · obtain ⟨hQ, h₁, h₂⟩ := h
      rw [ite_eq_left ⟨hQ, h₁, h₂⟩, ite_eq_left hQ, one_mul, Nat.add_comm (m-l), Nat.mul_add, pow_add,
        pow_mul, pow_mul]
      have h₃ := chosen_spec hQ.1
      have h₄ := chosen_spec (show Qᵀ.det = 0 by rw [Matrix.det_transpose, hQ.1])
      have z₁ : zeroMass ρ δ (chosen Q) ≤ β^l :=
        le_of_not_gt fun h => h₁ ⟨_, h₃.2, hQ.2.1 _ h₃.2 h₃.1, h⟩
      have z₂ : zeroMass ρ δ (chosen Qᵀ) ≤ β^l :=
        le_of_not_gt fun h => h₂ ⟨_, h₄.2, hQ.2.2.1 _ (by
          rw [← Matrix.vecMul_transpose]; exact h₄.2) h₄.1, h⟩
      exact mul_le_mul (pow_le_pow_left₀ (zeroMass_nonneg hρ hρ' hδ _) z₁ _)
        (pow_le_pow_left₀ (zeroMass_nonneg hρ hρ' hδ _) z₂ _)
        (pow_nonneg (zeroMass_nonneg hρ hρ' hδ _) _) (pow_nonneg (pow_nonneg hβ _) _)
    · rw [ite_eq_right h]
      exact mul_nonneg (by split <;> norm_num) (pow_nonneg hβ _)
  exact (probability_mono hρ hρ' hδ hcover).trans
    ((probability_or hρ hρ' hδ _ _).trans (add_le_add hbad hgood))

theorem union_le (hs : 2 ≤ s) (ha : 0 < a) (hb : 0 < b)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (hβ : 0 ≤ β)
    (he : probability (t+1) (t+1) ρ δ (Exceptional ρ δ (β^(t+1)) s) ≤ e)
    (hu : probability (t+1) (t+1) ρ δ (Retained s) ≤ u) :
    probability (t+a) (t+b) ρ δ
      (fun A => A.rank ≤ t ∧ ¬ LocalWitness a s A ∧ ¬ LocalWitness b s Aᵀ) ≤
      ((t+a).choose (t+1) : ℝ) * ((t+b).choose (t+1) : ℝ) * (2*e + u * β^((t+1) * (a+b-2))) := by
  let S := powersetCard (t+1) (univ : Finset (Fin (t+a))) ×ˢ
    powersetCard (t+1) (univ : Finset (Fin (t+b)))
  let F (p : Finset (Fin (t+a)) × Finset (Fin (t+b))) (A : Matrix (Fin (t+a)) (Fin (t+b)) ℝ) : Prop :=
    ∃ (hi : p.1.card = t+1) (hj : p.2.card = t+1),
      Retained s (A.submatrix (p.1.orderEmbOfFin hi) (p.2.orderEmbOfFin hj)) ∧
        Extends (p.1.orderEmbOfFin hi) (p.2.orderEmbOfFin hj) A
  have hcover (A : Matrix (Fin (t+a)) (Fin (t+b)) ℝ)
      (h : A.rank ≤ t ∧ ¬ LocalWitness a s A ∧ ¬ LocalWitness b s Aᵀ) : ∃ p ∈ S, F p A := by
    obtain ⟨r, c, _, _, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
      ExpansionRectLocal.common_square hs A h.1 h.2.1 h.2.2
    have hcard {k : ℕ} (r : Fin (t+1) ↪o Fin k) : (univ.map r.toEmbedding).card = t+1 := by simp
    have huniq {k : ℕ} (r : Fin (t+1) ↪o Fin k) :
        (univ.map r.toEmbedding).orderEmbOfFin (hcard r) = r :=
      (orderEmbOfFin_unique' (hcard r) fun i => by simp).symm
    refine ⟨(univ.map r.toEmbedding, univ.map c.toEmbedding), mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard r⟩, mem_powersetCard.mpr ⟨subset_univ _, hcard c⟩⟩,
      hcard r, hcard c, ?_⟩
    rw [huniq r, huniq c]
    exact ⟨⟨h₁, h₄, h₅, h₆, h₇⟩, h₂, h₃⟩
  have hp := pos_nonneg hρ' hδ
  have hn := neg_nonneg hρ' hδ
  refine (probability_mono hρ hρ' hδ hcover).trans ?_
  rw [probability_eq]
  refine (prob_exists_mem_le hρ hp hn S fun p x => F p (realMat x)).trans ?_
  have hS : (S.card : ℝ) = ((t+a).choose (t+1) : ℝ) * ((t+b).choose (t+1) : ℝ) := by
    simp only [S, card_product, card_powersetCard, card_univ, Fintype.card_fin, Nat.cast_mul]
  rw [← hS, ← nsmul_eq_mul]
  refine sum_le_card_nsmul S _ _ fun p hp => ?_
  obtain ⟨hi, hj⟩ := mem_product.mp hp
  have hi := (mem_powersetCard.mp hi).2
  have hj := (mem_powersetCard.mp hj).2
  have h := fixed_le (p.1.orderEmbOfFin hi) (p.2.orderEmbOfFin hj) hρ hρ' hδ hβ he hu
  rw [show (t+a-(t+1)) + (t+b-(t+1)) = a+b-2 by omega] at h
  rw [← probability_eq]
  exact (probability_mono hρ hρ' hδ fun A ⟨_, _, h⟩ => h).trans h

theorem opposite_le (V : Submodule ℝ (Fin m → ℝ)) (U : Submodule ℝ (Fin n → ℝ))
    (I : Finset (Fin m)) (J : Finset (Fin n)) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (hV : finrank ℝ V + a ≤ m) (hI : ∀ i, i ∉ I → Pi.single i (1:ℝ) ∈ V)
    (hU : finrank ℝ U + b ≤ n) :
    probability m n ρ δ (fun A => (∀ j, (fun i => A i j) ∈ V) ∧ ∀ i, A i ∈ U) ≤
      largest ρ δ ^ (a * (n - J.card) + b * (m - I.card)) := by
  have hp := pos_nonneg hρ' hδ
  have hn := neg_nonneg hρ' hδ
  have hsum := pos_neg_sum ρ δ
  have hbig : largest ρ δ ≤ 1 :=
    max_le hρ' (max_le (show pos ρ δ ≤ 1 by linarith) (show neg ρ δ ≤ 1 by linarith))
  have h₀ : 0 ≤ largest ρ δ := hρ.trans (le_max_left _ _)
  have ha : a ≤ I.card := by
    have hfree : LinearIndependent ℝ fun i : ↥(Iᶜ) => (Pi.single i.val (1:ℝ) : Fin m → ℝ) :=
      (Pi.linearIndependent_single_one (Fin m) ℝ).comp _ Subtype.val_injective
    have hle : Submodule.span ℝ (Set.range fun i : ↥(Iᶜ) => (Pi.single i.val (1:ℝ) : Fin m → ℝ)) ≤ V := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hI i (mem_compl.mp i.2)
    have hd := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hfree, Fintype.card_coe, card_compl, Fintype.card_fin] at hd
    have := card_le_univ I
    rw [Fintype.card_fin] at this
    omega
  rw [probability_eq]
  refine (LinkSteps.opposite_le (u := largest ρ δ) hρ hp hn hsum (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    V U hV hU).trans ?_
  exact pow_le_pow_of_le_one h₀ hbig (Nat.add_le_add (Nat.mul_le_mul_left a (Nat.sub_le _ _))
    (Nat.mul_le_mul_left b (Nat.sub_le_sub_left ha m)))

end FiniteMath.Verification.ExpansionRectSteps
end
