module

public import Review.ExpansionRectProof.StepStatement
public import Review.ExpansionRectProof.Example
public import Review.ExpansionRectProof.Opposite
public import Review.ExpansionRectProof.Selections
public import Review.ExpansionLinkProof.Support
public import Review.ExpansionProof.OneReview
public import Review.ExpansionProof.LinkUnique
public import Review.ExpansionProof.LinkConditioningReview
public import Review.ExpansionProof.Singularity

@[expose] public section

/-! # The steps for the connections in the language of the library -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkSteps.Bridge

open Filter Module Finset FiniteMath.Boundary FiniteMath.Boundary.Expansion
open scoped Classical Matrix

variable {m n k d : ℕ} {ρ δ θ : ℝ} {D : Bool}

theorem maximal_iff {V : Space m} : Maximal k V ↔ V ∈ Partition.family m k :=
  ExpansionLinkSupport.maximal_iff_family

theorem admissible_iff (V : Space m) : Admissible D θ d V ↔ listed D θ d V :=
  Boundary.Verification.Rectangles.FiniteSum.admissible_iff V

theorem mass_eq (V : Space m) : mass ρ δ V = actual ρ (pos ρ δ) (neg ρ δ) V :=
  Boundary.Verification.Rectangles.FiniteSum.mass_eq ρ δ V

theorem weights {L : Finset (Space m)} {α : Space m → ℝ} (h : WeightedList D θ d L α)
    (i : Witness D θ m d) : α (space i) = w i :=
  congrFun (Boundary.Verification.Rectangles.FiniteSum.weights_eq h) i

theorem probability_eq (E : Matrix (Fin m) (Fin n) ℝ → Prop) :
    probability m n ρ δ E =
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => E (realMat x)) := by
  have hl (i : Fin 3) : ![(0:ℝ),1,-1] i = (letter i : ℝ) := by
    fin_cases i <;> norm_num [letter]
  refine sum_congr rfl fun x _ => ?_
  have he : Matrix.of (fun i j => ![(0:ℝ),1,-1] (x j i)) = realMat x := by
    ext i j
    exact hl (x j i)
  exact ite_congr (congrArg E he) (fun _ => rfl) (fun _ => rfl)

theorem fair_eq (E : Matrix (Fin m) (Fin n) ℝ → Prop) :
    fairProbability m n E = prob 0 (1/2) (1/2) (fun x => E (realMat x)) :=
  Boundary.Verification.Conditioning.probability_eq E

theorem fair_law (E : Matrix (Fin m) (Fin n) ℝ → Prop) :
    fairProbability m n E = probability m n 0 0 E := by
  rw [fair_eq, probability_eq, show pos 0 0 = 1/2 by norm_num [pos],
    show neg 0 0 = 1/2 by norm_num [neg]]

theorem count_eq (F : Finset (Space m)) (G : Finset (Space n)) (x : Sample m n) :
    count F G (realMat x) = Links.countBoth F G x := by
  rw [count, ← realMat_transpose, Links.countBoth, Links.rowCount, Links.rowCount]
  congr 2

theorem lists_eq {R : Finset (Space m)} {C : Finset (Space n)} (h : Lists k R C) :
    R = Partition.family m k ∧ C = Links.colList m n k := by
  refine ⟨Finset.ext fun V => (h.1 V).trans maximal_iff, Finset.ext fun U => (h.2 U).trans ?_⟩
  by_cases he : m = n
  · simp [Links.colList, he, maximal_iff]
  · simp [Links.colList, he]

theorem lists_mk (m n k : ℕ) : Lists (m := m) (n := n) k (Partition.family m k) (Links.colList m n k) := by
  refine ⟨fun V => maximal_iff.symm, fun U => ?_⟩
  by_cases he : m = n
  · simp [Links.colList, he, maximal_iff]
  · simp [Links.colList, he]

/-- The average of a function over fair sign matrices. -/
theorem expectation_eq (F : Finset (Space m)) (G : Finset (Space n)) :
    expectation F G = Links.cost F G := by
  have hz (x : Sample m n) (h : x ∉ (univ : Finset (SignArray m n)).image signSample) :
      weight 0 (1/2) (1/2) x = 0 := by
    by_contra hn
    obtain ⟨y, rfl⟩ := exists_signSample_of_nonzero hn
    exact h (mem_image_of_mem _ (mem_univ y))
  unfold expectation Links.cost
  rw [← sum_subset (subset_univ ((univ : Finset (SignArray m n)).image signSample))
    (fun x _ h => by rw [hz x h, mul_zero]), sum_image signSample_injective.injOn, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [weight_signSample, mul_one_div, ← count_eq, realMat_signSample]
  rfl

theorem pos_count {F G : Finset (Space n)} (x : Sample n n) :
    0 < count F G (realMat x) ↔ LinkSteps.either F G x := by
  rw [count_eq, Links.countBoth, Nat.add_pos_iff_pos_or_pos, Links.rowCount_pos, Links.rowCount_pos]
  rfl

theorem fair_sum (E : Matrix (Fin m) (Fin n) ℝ → Prop) :
    fairProbability m n E =
      (∑ x : Fin m → Fin n → Bool, if E (signMatrix x) then (1:ℝ) else 0) / 2^(m*n) := by
  rw [fairProbability, card_filter]
  push_cast
  rfl

theorem fair_mono {E E' : Matrix (Fin m) (Fin n) ℝ → Prop} (h : ∀ A, E A → E' A) :
    fairProbability m n E ≤ fairProbability m n E' := by
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  exact monotone_filter_right _ fun x _ => h _

theorem fair_le_expectation (F : Finset (Space m)) (G : Finset (Space n))
    {E : Matrix (Fin m) (Fin n) ℝ → Prop} (h : ∀ A, E A → 0 < count F G A) :
    fairProbability m n E ≤ expectation F G := by
  rw [fair_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  split
  next hx => exact_mod_cast h _ hx
  next => exact Nat.cast_nonneg _

/-- The library measures the largest entry mass by any common upper bound. -/
theorem entry_le (ρ δ : ℝ) : ρ ≤ largest ρ δ ∧ pos ρ δ ≤ largest ρ δ ∧ neg ρ δ ≤ largest ρ δ :=
  ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem opposite (V : Space m) (U : Space n) {a b : ℕ} (hV : finrank ℝ V + a ≤ m)
    (hU : finrank ℝ U + b ≤ n) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) :
    probability m n ρ δ (fun A => Occurs V A ∧ Occurs U Aᵀ) ≤ largest ρ δ ^ (a*n + b*(m-a)) := by
  obtain ⟨h₀, h₁, h₂⟩ := entry_le ρ δ
  rw [probability_eq]
  exact LinkSteps.opposite_le hρ (pos_nonneg hρ' hδ) (neg_nonneg hρ' hδ) (pos_neg_sum ρ δ)
    h₀ h₁ h₂ V U hV hU

theorem family_size (k m n : ℕ) (hmn : m ≤ n) (hn : 1 ≤ n) :
    (Partition.family m k).card ≤ (∑ s ∈ range (2*k+1), Partition.aCoeff k s) * n^(2*k) := by
  rw [Partition.card_family, Partition.A_choose, sum_mul]
  refine sum_le_sum fun s hs => ?_
  rw [mul_comm (m.choose s)]
  refine Nat.mul_le_mul_left _ ((Nat.choose_le_pow m s).trans ?_)
  exact (Nat.pow_le_pow_left hmn s).trans
    (Nat.pow_le_pow_right hn (Nat.le_of_lt_succ (mem_range.mp hs)))

/-- An explicit constant for the size of one list. -/
def listConstant (k : ℕ) : ℝ := ((∑ s ∈ range (2*k+1), Partition.aCoeff k s : ℕ) : ℝ)

theorem family_size_real (k m n : ℕ) (hmn : m ≤ n) (hn : 1 ≤ n) :
    ((Partition.family m k).card : ℝ) ≤ listConstant k * (n:ℝ)^(2*k) := by
  unfold listConstant
  exact_mod_cast family_size k m n hmn hn

theorem lists_size (k m n : ℕ) (hmn : m ≤ n) (hn : 1 ≤ n) :
    ((Partition.family m k).card + (Links.colList m n k).card : ℝ) ≤
      2 * listConstant k * (n:ℝ)^(2*k) := by
  have h₁ := family_size_real k m n hmn hn
  have h₂ : ((Links.colList m n k).card : ℝ) ≤ (Partition.family n k).card :=
    Nat.cast_le.mpr (card_le_card (Links.colList_subset m n k))
  linarith only [h₁, h₂, family_size_real k n n le_rfl hn]

end FiniteMath.Verification.ExpansionLinkSteps.Bridge
end
