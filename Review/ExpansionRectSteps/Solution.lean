module

public import Review.ExpansionRectProof.Padding
public import Review.ExpansionRectProof.StripUnion

@[expose] public section

noncomputable section
namespace FiniteMath.Verification.ExpansionRectSteps

open Filter Module Finset
open scoped Classical Matrix

variable {m n l : ℕ}

/-- Extend a relation among the first m rows by zero coefficients. It is a relation of the
whole matrix with the same number of nonzero coefficients. -/
theorem pad_relation :
    ∀ (m r n : ℕ) (M : Matrix (Fin (m+r)) (Fin n) ℝ) (u : Fin m → ℝ),
      u ᵥ* M.submatrix (Fin.castAdd r) id = 0 →
        Fin.append u (0 : Fin r → ℝ) ᵥ* M = 0 ∧
        (support (Fin.append u (0 : Fin r → ℝ))).card = (support u).card := by
  intro m r n M u hu
  exact ⟨by rw [append_vecMul, hu], card_append u⟩

#print axioms pad_relation

/-- When the event holds for the first m rows, every completion by r rows has rank at most
t+r and satisfies the event with the same s. -/
theorem pad_rows :
    ∀ (m r n t s : ℕ) (M : Matrix (Fin (m+r)) (Fin n) ℝ),
      LongRelation t s (M.submatrix (Fin.castAdd r) id) → LongRelation (t+r) s M := by
  intro m r n t s M h
  exact long_append M h

#print axioms pad_rows

/-- Append n−h−t independent rows of the same law to t+a rows. The enlarged matrix has
n−h+a rows, its target rank is n−h, and the event became at least as likely. The number of
columns and the law are the same on both sides. -/
theorem padded_probability :
    ∀ (t a h n s : ℕ) (ρ δ : ℝ), 0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 → t+h ≤ n →
      (t+a)+(n-h-t) = n-h+a ∧ t+(n-h-t) = n-h ∧
      probability (t+a) n ρ δ (LongRelation t s) ≤
        probability (n-h+a) n ρ δ (LongRelation (n-h) s) := by
  intro t a h n s ρ δ hρ hρ' hδ hn
  exact ⟨by omega, by omega, probability_pad hρ hρ' hδ (by omega)⟩

#print axioms padded_probability

/-- The example with θ = 1/8, where the least h is 4. A matrix with 40 rows and 100 columns
at target rank 38 is padded with 58 rows. The new target is 96, the row defect stays 2, and
the column defect drops from 62 to 4. -/
theorem padding_example :
    IsLeast {h : ℕ | 0 < h ∧ (1/2:ℝ)^h < 1/8} 4 ∧
    (40-38 = 2 ∧ 100-38 = 62 ∧ 98-96 = 2 ∧ 100-96 = 4) ∧
    (∀ (s : ℕ) (M : Matrix (Fin (40+58)) (Fin 100) ℝ),
      LongRelation 38 s (M.submatrix (Fin.castAdd 58) id) → LongRelation 96 s M) ∧
    ∀ (s : ℕ) (ρ δ : ℝ), 0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 →
      probability 40 100 ρ δ (LongRelation 38 s) ≤
        probability 98 100 ρ δ (LongRelation 96 s) := by
  refine ⟨⟨by norm_num, fun h hh => ?_⟩, by norm_num, fun s M h => long_append M h,
    fun s ρ δ hρ hρ' hδ => probability_pad (t := 38) (t' := 96) (a := 2) hρ hρ' hδ (by norm_num)⟩
  by_contra hlt
  obtain ⟨h₀, h₁⟩ := hh
  have : h ≤ 3 := by omega
  interval_cases h <;> norm_num at h₁

#print axioms padding_example

/-- The bound for all widths. One s₀, one base c below θ and one window serve every defect
a from 1 to h, every target with t+h ≤ n and every larger s. -/
theorem uniform_long :
    ∀ (θ : ℝ) (h : ℕ), 0 < h → (1/2:ℝ)^h < θ → ∀ T : ℝ,
      ∃ (s₀ : ℕ) (c ε : ℝ), 0 < c ∧ c < θ ∧ 0 < ε ∧
        ∀ᶠ n : ℕ in atTop, ∀ s a t : ℕ, s₀ ≤ s → 1 ≤ a → a ≤ h → t+h ≤ n →
          ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ T →
            probability (t+a) n ρ δ (LongRelation t s) ≤ c^n := by
  intro θ h hh hθ T
  obtain ⟨s₀, c, ε, hc, hc', hε, hε', hn⟩ := long_uniform hh hθ T h
  refine ⟨s₀, c, ε, hc, hc', hε, ?_⟩
  filter_upwards [hn, Boundary.Square.eventually_bias_small T]
    with n hn hsmall s a t hs ha ha' ht ρ δ hρ hρ' hδ
  exact (probability_mono hρ (hρ'.trans hε') (hsmall δ hδ) (long_anti hs)).trans
    (hn a t ha ha' ht ρ δ hρ hρ' hδ)

#print axioms uniform_long

/-- Defects a ≥ h. The list for the row sum is empty, and rank at most t on t+a rows
implies rank at most t on the first t+h of them. -/
theorem large_defects :
    ∀ (θ : ℝ) (h a : ℕ), (1/2:ℝ)^h < θ → ∀ ha : h ≤ a,
      (∀ (D : Bool) (m : ℕ) (V : Submodule ℝ (Fin m → ℝ)), ¬ Listed D θ a V) ∧
      (∀ (t n : ℕ) (A : Matrix (Fin (t+a)) (Fin n) ℝ), A.rank ≤ t →
        (A.submatrix (Fin.castLE (Nat.add_le_add_left ha t)) id).rank ≤ t) ∧
      ∀ (t n : ℕ) (ρ δ : ℝ), 0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 →
        probability (t+a) n ρ δ (fun A => A.rank ≤ t) ≤
          probability (t+h) n ρ δ (fun A => A.rank ≤ t) := by
  intro θ h a hθ ha
  refine ⟨fun D m V => not_listed hθ ha D V,
    fun t n A hA => (Matrix.rank_submatrix_le A _ id).trans hA, fun t n ρ δ hρ hρ' hδ => ?_⟩
  rw [probability_eq, probability_eq]
  exact Boundary.OneSide.trim_rows hρ (Boundary.pos_nonneg hρ' hδ) (Boundary.neg_nonneg hρ' hδ)
    (Boundary.pos_neg_sum ρ δ) (Nat.add_le_add_left ha t)

#print axioms large_defects

/-- The rows r and the columns c select a square Q. The vectors U Q and V Q are chosen from
the square alone. The remaining columns meet the selected rows in one strip, and the
remaining rows meet the selected columns in a disjoint strip. Conditional on the square the
two families of tests are independent, one factor for each column or row outside the square.
An empty strip costs one. The corner outside both strips is not restricted. -/
theorem strips_independent :
    ∀ (m n l : ℕ) (r : Fin l ↪o Fin m) (c : Fin l ↪o Fin n) (ρ δ : ℝ)
      (P : Matrix (Fin l) (Fin l) ℝ → Prop) (U V : Matrix (Fin l) (Fin l) ℝ → Fin l → ℝ),
      probability m n ρ δ (fun A =>
        P (A.submatrix r c) ∧
        (∀ j, j ∉ Set.range c → ∑ i, U (A.submatrix r c) i * A (r i) j = 0) ∧
        (∀ i, i ∉ Set.range r → ∑ j, V (A.submatrix r c) j * A i (c j) = 0)) =
      mean l l ρ δ (fun Q => if P Q then
        zeroMass ρ δ (U Q) ^ (n-l) * zeroMass ρ δ (V Q) ^ (m-l) else 0) := by
  intro m n l r c ρ δ P U V
  exact strips_eq r c P U V

#print axioms strips_independent

/-- Both exceptions have the same probability, by transposition. -/
theorem exceptions_equal :
    ∀ (l s : ℕ) (ρ δ p : ℝ),
      probability l l ρ δ (fun Q => Exceptional ρ δ p s Qᵀ) =
        probability l l ρ δ (Exceptional ρ δ p s) := by
  intro l s ρ δ p
  exact probability_transpose (Exceptional ρ δ p s)

#print axioms exceptions_equal

/-- One fixed position of the square. The square event holds, and every relation of the
square extends over its strip. The number e bounds the probability of an exception and u
that of the retained square event. -/
theorem fixed_square :
    ∀ (m n l s : ℕ) (r : Fin l ↪o Fin m) (c : Fin l ↪o Fin n) (ρ δ β e u : ℝ),
      0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 → 0 ≤ β →
      probability l l ρ δ (Exceptional ρ δ (β^l) s) ≤ e →
      probability l l ρ δ (Retained s) ≤ u →
        probability m n ρ δ (fun A =>
          Retained s (A.submatrix r c) ∧
          (∀ w, w ᵥ* A.submatrix r c = 0 → w ᵥ* A.submatrix r id = 0) ∧
          (∀ w, A.submatrix r c *ᵥ w = 0 → A.submatrix id c *ᵥ w = 0)) ≤
        2*e + u * β^(l * ((m-l)+(n-l))) := by
  intro m n l s r c ρ δ β e u hρ hρ' hδ hβ he hu
  exact fixed_le r c hρ hρ' hδ hβ he hu

#print axioms fixed_square

/-- The displayed bound, summed over all positions of the square. Here l = t+1 and
r = a+b−2. -/
theorem square_union :
    ∀ (t a b s : ℕ) (ρ δ β e u : ℝ), 0 < a → 0 < b → 2 ≤ s →
      0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 → 0 ≤ β →
      let l := t+1
      probability l l ρ δ (Exceptional ρ δ (β^l) s) ≤ e →
      probability l l ρ δ (Retained s) ≤ u →
        probability (t+a) (t+b) ρ δ
          (fun A => A.rank ≤ t ∧ ¬ LocalWitness a s A ∧ ¬ LocalWitness b s Aᵀ) ≤
        ((t+a).choose l : ℝ) * ((t+b).choose l : ℝ) * (2*e + u * β^(l * (a+b-2))) := by
  intro t a b s ρ δ β e u ha hb hs hρ hρ' hδ hβ l he hu
  exact union_le hs ha hb hρ hρ' hδ hβ he hu

#print axioms square_union

/-- The conclusion for B = 2^(1−a−b) ≤ θ. Rank at most t without a local witness on either
side has probability at most c^t with one base c strictly below θ. -/
theorem no_witness_rate :
    ∀ (a b : ℕ), 0 < a → 0 < b → ∀ θ : ℝ, (1/2:ℝ)^(a+b-1) ≤ θ → ∀ T : ℝ,
      ∃ (s₀ : ℕ) (c ε : ℝ), 0 < c ∧ c < θ ∧ 0 < ε ∧
        ∀ᶠ t : ℕ in atTop, ∀ s : ℕ, s₀ ≤ s → ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (t:ℝ)*δ^2 ≤ T →
          probability (t+a) (t+b) ρ δ
            (fun A => A.rank ≤ t ∧ ¬ LocalWitness a s A ∧ ¬ LocalWitness b s Aᵀ) ≤ c^t := by
  intro a b ha hb θ hθ T
  obtain ⟨s₀, c, ε, _, hc, hc', hε, h⟩ :=
    Boundary.OneSide.core_strict Boundary.square_gap a b ha hb T
  refine ⟨s₀, c, min ε 1, hc, hc'.trans_le hθ, lt_min hε one_pos, ?_⟩
  filter_upwards [h, Boundary.Square.eventually_bias_small T] with t ht hsmall s hs ρ δ hρ hρ' hδ
  obtain ⟨hρ₁, hρ₂⟩ := le_min_iff.mp hρ'
  have hd := hsmall δ hδ
  rw [probability_eq]
  refine le_trans ?_ (ht ρ δ hρ hρ₁ hδ)
  exact Boundary.prob_mono hρ (Boundary.pos_nonneg hρ₂ hd) (Boundary.neg_nonneg hρ₂ hd)
    fun x h => Boundary.unlocalized_anti hs ⟨h.1, mt (witness_iff x).mpr h.2.1,
      mt (witness_iff (Boundary.transpose x)).mpr h.2.2⟩

#print axioms no_witness_rate

/-- Both local events. The space V has codimension at least a and restricts only the rows in
I, and U has codimension at least b and restricts only the columns in J. The strips I × Jᶜ
and Iᶜ × J give the bound with the largest entry mass. -/
theorem opposite_strips :
    ∀ (m n a b : ℕ) (V : Submodule ℝ (Fin m → ℝ)) (U : Submodule ℝ (Fin n → ℝ))
      (I : Finset (Fin m)) (J : Finset (Fin n)) (ρ δ : ℝ),
      0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 →
      finrank ℝ V + a ≤ m → (∀ i, i ∉ I → Pi.single i (1:ℝ) ∈ V) →
      finrank ℝ U + b ≤ n → (∀ j, j ∉ J → Pi.single j (1:ℝ) ∈ U) →
        probability m n ρ δ (fun A => (∀ j, (fun i => A i j) ∈ V) ∧ ∀ i, A i ∈ U) ≤
          largest ρ δ ^ (a * (n - J.card) + b * (m - I.card)) := by
  intro m n a b V U I J ρ δ hρ hρ' hδ hV hI hU _
  exact opposite_le V U I J hρ hρ' hδ hV hI hU

#print axioms opposite_strips

end FiniteMath.Verification.ExpansionRectSteps
end
