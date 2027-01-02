module

public import Review.ExpansionRectProof.StepBridge
public import Review.ExpansionRectProof.Surjections
public import Review.ExpansionProof.LinkWindow

@[expose] public section

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkSteps

open Filter Finset Module Topology
open scoped Classical Matrix
open FiniteMath.Boundary FiniteMath.Boundary.Expansion FiniteMath.Boundary.RectExample

variable {m n : ℕ}

/-- A space of codimension at least d has fair mass at most 2^(−d). -/
theorem pivot_mass : ∀ (m d : ℕ) (V : Space m), finrank ℝ V + d ≤ m → fairMass V ≤ (1/2)^d := by
  intro m d V h
  exact fair_le V h

#print axioms pivot_mass

/-- The list of Proposition 1 consists of the maximal spaces. None
contains another and each has weight one. -/
theorem retained_list :
    ∀ (D : Bool) (m k : ℕ),
      (∀ V : Space m, Admissible D ((1/2)^k) k V ↔ Maximal k V) ∧
      ∀ (L : Finset (Space m)) (w : Space m → ℝ), WeightedList D ((1/2)^k) k L w →
        ∀ V ∈ L, (∀ U ∈ L, V ≤ U → U = V) ∧ w V = 1 := by
  intro D m k
  have hiff (V : Space m) : Admissible D ((1/2)^k) k V ↔ Maximal k V :=
    (Bridge.admissible_iff V).trans (Links.listed_iff_family.trans Bridge.maximal_iff.symm)
  refine ⟨hiff, fun L w hL V hV => ⟨fun U hU hVU => ?_, ?_⟩⟩
  · have h₁ := ((hiff V).mp ((hL.1 V).mp hV)).1
    have h₂ := ((hiff U).mp ((hL.1 U).mp hU)).1
    exact (Submodule.eq_of_le_of_finrank_le hVU (by omega)).symm
  · have hF := Bridge.maximal_iff.mp ((hiff V).mp ((hL.1 V).mp hV))
    exact (Bridge.weights hL (OrderDual.toDual ⟨V, Links.listed_iff_family.mpr hF⟩)).trans
      (Links.weight_one _)

#print axioms retained_list

/-- The transposed list has minimum codimension b = k+n−m. It is empty for
m < n. Both lists for the next tail are empty in every shape. -/
theorem empty_lists :
    ∀ (D : Bool) (m n k : ℕ), m ≤ n →
      (m < n → ∀ U : Space n, ¬ Admissible D ((1/2)^k) (k+(n-m)) U) ∧
      (∀ V : Space m, ¬ Admissible D ((1/2)^k) (k+1) V) ∧
      (∀ U : Space n, ¬ Admissible D ((1/2)^k) (k+(n-m)+1) U) := by
  intro D m n k _
  have h (m d : ℕ) (hd : k < d) (V : Space m) : ¬ Admissible D ((1/2)^k) d V := by
    rw [Bridge.admissible_iff]
    exact not_listed (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hd) V
  exact ⟨fun hmn => h n _ (by omega), h m _ (by omega), h n _ (by omega)⟩

#print axioms empty_lists

/-- The admissibility condition 2^(1−a−b) ≤ θ at a = k, b = k+n−m and
θ = 2^(−k). It is strict except for m = n and k = 1. -/
theorem strict_cutoff :
    ∀ m n k : ℕ, 1 ≤ k → m ≤ n →
      (1/2:ℝ)^(k+(k+(n-m))-1) ≤ (1/2)^k ∧
      ((1/2:ℝ)^(k+(k+(n-m))-1) = (1/2)^k ↔ m = n ∧ k = 1) := by
  intro m n k hk hmn
  refine ⟨pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega), ?_⟩
  rw [pow_right_inj₀ (by norm_num) (by norm_num)]
  omega

#print axioms strict_cutoff

/-- The two lists exist, and together have O(n^(2k)) members. -/
theorem list_size :
    ∀ k : ℕ, ∃ K : ℝ, ∀ m n : ℕ, m ≤ n → 1 ≤ n →
      ∃ (R : Finset (Space m)) (C : Finset (Space n)), Lists k R C ∧
        (R.card + C.card : ℝ) ≤ K * (n:ℝ)^(2*k) := by
  intro k
  refine ⟨2 * Bridge.listConstant k, fun m n hmn hn => ?_⟩
  exact ⟨_, _, Bridge.lists_mk m n k, Bridge.lists_size k m n hmn hn⟩

#print axioms list_size

/-- The expected count of a selection. A selection of one member shows that
each has probability 2^(−kn). -/
theorem expectation_value :
    ∀ (m n k : ℕ) (R F : Finset (Space m)) (C G : Finset (Space n)),
      Lists k R C → F ⊆ R → G ⊆ C →
        expectation F G = ((F.card : ℝ) + G.card) * (1/2)^(k*n) := by
  intro m n k R F C G h hF hG
  obtain ⟨rfl, rfl⟩ := Bridge.lists_eq h
  rw [Bridge.expectation_eq, Links.cost_eq hF hG, pow_mul]

#print axioms expectation_value

/-- Deeper deficiencies keep a smaller base after multiplication by the
size of the list. -/
theorem deeper_tail :
    ∀ k : ℕ, 1 ≤ k → ∃ γ : ℝ, 0 < γ ∧ γ < (1/2)^k ∧
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, k < m → m ≤ n →
        ∀ (R : Finset (Space m)) (C : Finset (Space n)), Lists k R C →
          fairProbability m n (fun A => A.rank + k < m) ≤ γ^n ∧
          ((R.card : ℝ) + C.card) * fairProbability m n (fun A => A.rank + k < m) ≤ γ^n := by
  intro k hk
  obtain ⟨a, ha, ha', h⟩ := Links.cost_errors true (fun _ => square_gap) k hk
  obtain ⟨γ, haγ, hγ⟩ := exists_between ha'
  have hK : 0 ≤ Bridge.listConstant k := Nat.cast_nonneg _
  refine ⟨γ, ha.trans haγ, hγ, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1, Square.eventually_poly_mul_pow ha.le haγ 2 0,
    Square.eventually_poly_mul_pow ha.le haγ (2 * Bridge.listConstant k * 2) (2*k)]
    with n hn hn₁ h₁ h₂ m hkm hmn R C hL
  obtain ⟨rfl, rfl⟩ := Bridge.lists_eq hL
  have hp := (hn m hkm hmn (Or.inl rfl) true).1
  have ht := (hn m hkm hmn (Or.inl rfl) false).1
  have hsplit : fairProbability m n (fun A => A.rank + k < m) =
      prob 0 (1/2) (1/2) (Links.rankEvent (m := m) (n := n) false k) -
        prob 0 (1/2) (1/2) (Links.rankEvent (m := m) (n := n) true k) := by
    rw [Bridge.fair_eq]
    simp only [prob, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [Links.rankEvent, Bool.false_eq_true, ite_false, ite_true]
    split_ifs <;> first | omega | simp
  have hd : fairProbability m n (fun A => A.rank + k < m) ≤ 2 * a^n := by
    rw [hsplit]
    linarith only [(abs_le.mp ht).2, (abs_le.mp hp).1]
  refine ⟨hd.trans (by simpa using h₁.le), ?_⟩
  refine (mul_le_mul (Bridge.lists_size k m n hmn hn₁) hd (by unfold fairProbability; positivity)
    (by positivity)).trans (le_trans (le_of_eq ?_) h₂.le)
  ring

#print axioms deeper_tail

/-- At exact deficiency an occurring space of codimension k is the column
span. Two spaces on one side therefore cannot both occur. -/
theorem column_span :
    ∀ (m n k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (V : Space m),
      A.rank + k = m → finrank ℝ V + k = m → Occurs V A →
        V = Submodule.span ℝ (Set.range fun j i => A i j) := by
  intro m n k A V hr hV h
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact h j
  · have : finrank ℝ (Submodule.span ℝ (Set.range fun j i => A i j)) = A.rank :=
      Matrix.finrank_span_range_col A
    omega

#print axioms column_span

/-- An upper bound for fixed systems on both sides of a square. The column
system costs 2^(−k(n−k)) on n−k rows and the row system prescribes the other
kn signs. -/
theorem opposite_sides :
    ∀ (n k : ℕ) (V U : Space n), finrank ℝ V + k ≤ n → finrank ℝ U + k ≤ n →
      fairProbability n n (fun A => Occurs V A ∧ Occurs U Aᵀ) ≤
        (1/2)^(k*(n-k)) * (1/2)^(k*n) := by
  intro n k V U hV hU
  have h := Bridge.opposite (ρ := 0) (δ := 0) V U hV hU le_rfl zero_le_one (by norm_num)
  rw [← Bridge.fair_law, show largest 0 0 = 1/2 by norm_num [largest], pow_add, mul_comm] at h
  exact h

#print axioms opposite_sides

/-- The estimate Δ = O(η^n) with η < 2^(−k), uniformly in the short side. -/
theorem expected_loss :
    ∀ k : ℕ, 1 ≤ k → ∃ η : ℝ, 0 < η ∧ η < (1/2)^k ∧
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, k < m → m ≤ n →
        ∀ (R : Finset (Space m)) (C : Finset (Space n)), Lists k R C →
          0 ≤ loss k R C ∧ loss k R C ≤ η^n := by
  intro k hk
  obtain ⟨a, ha, ha', h⟩ := Links.cost_errors true (fun _ => square_gap) k hk
  refine ⟨a, ha, ha', ?_⟩
  filter_upwards [h] with n hn m hkm hmn R C hL
  constructor
  · exact sub_nonneg.mpr (Bridge.fair_le_expectation R C fun A hA => hA.2)
  · obtain ⟨rfl, rfl⟩ := Bridge.lists_eq hL
    have hp := (hn m hkm hmn (Or.inl rfl) true).2
    unfold loss
    rw [Bridge.expectation_eq, Links.price, Bridge.fair_eq]
    simp only [Bridge.count_eq]
    exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le hp)

#print axioms expected_loss

/-- The pointwise comparison for a selection inside the full list. It holds
for every real matrix and any two lists. -/
theorem pointwise :
    ∀ (m n k : ℕ) (R F : Finset (Space m)) (C G : Finset (Space n))
      (A : Matrix (Fin m) (Fin n) ℝ), F ⊆ R → G ⊆ C →
        (0:ℝ) ≤ count F G A - (if Unique k R F C G A then 1 else 0) ∧
        (count F G A : ℝ) - (if Unique k R F C G A then 1 else 0) ≤
          2 * (count R C A - (if A.rank + k = m ∧ 0 < count R C A then 1 else 0)) := by
  intro m n k R F C G A hF hG
  have hab : count F G A ≤ count R C A := Nat.add_le_add
    (card_le_card (filter_subset_filter _ hF)) (card_le_card (filter_subset_filter _ hG))
  unfold Unique
  generalize count F G A = a at *
  generalize count R C A = b at *
  have h : (a:ℝ) ≤ b := by exact_mod_cast hab
  have h₀ : (0:ℝ) ≤ a := Nat.cast_nonneg _
  by_cases hc : A.rank + k = m ∧ b = 1 ∧ a = 1
  · simp [hc.1, hc.2.1, hc.2.2]
  rw [ite_eq_right hc, sub_zero]
  refine ⟨h₀, ?_⟩
  split
  next hb =>
    by_cases h2 : 2 ≤ b
    · have h2' : (2:ℝ) ≤ b := by exact_mod_cast h2
      linarith
    · have ha : a = 0 := by
        by_contra hn
        exact hc ⟨hb.1, by omega, by omega⟩
      rw [ha, show b = 1 by omega]
      norm_num
  next => linarith

#print axioms pointwise

/-- Both joint probabilities lie between that of the unique event and the
expected selected count, and these two differ by at most 2Δ. -/
theorem between :
    ∀ (m n k : ℕ) (R F : Finset (Space m)) (C G : Finset (Space n)),
      F ⊆ R → G ⊆ C → ∀ point : Bool,
        let J := fairProbability m n (Unique k R F C G)
        let a := fairProbability m n (fun A => Deficient point k A ∧ 0 < count F G A)
        let b := fairProbability m n (fun A => Deficient point k A ∧ Unique k R F C G A)
        (J ≤ a ∧ a ≤ expectation F G) ∧ (J ≤ b ∧ b ≤ expectation F G) ∧
          expectation F G - J ≤ 2 * loss k R C := by
  intro m n k R F C G hF hG point
  have hd (A : Matrix (Fin m) (Fin n) ℝ) (h : Unique k R F C G A) : Deficient point k A := by
    cases point
    · exact h.1.le
    · exact h.1
  refine ⟨⟨Bridge.fair_mono fun A h => ⟨hd A h, by rw [h.2.2]; exact one_pos⟩,
      Bridge.fair_le_expectation F G fun A h => h.2⟩,
    ⟨Bridge.fair_mono fun A h => ⟨hd A h, h⟩,
      Bridge.fair_le_expectation F G fun A h => by rw [h.2.2.2]; exact one_pos⟩, ?_⟩
  unfold loss
  rw [Bridge.fair_sum, Bridge.fair_sum, expectation, expectation, ← sub_div, ← sub_div,
    ← mul_div_assoc, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun x _ => by convert (pointwise m n k R F C G (signMatrix x) hF hG).2)
    (by positivity)

#print axioms between

/-- A fixed pair of systems on opposite sides, in any shape and any
codimensions at least a and b. -/
theorem opposite_cost :
    ∀ (m n a b : ℕ) (V : Space m) (U : Space n),
      finrank ℝ V + a ≤ m → finrank ℝ U + b ≤ n →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 →
        probability m n ρ δ (fun A => Occurs V A ∧ Occurs U Aᵀ) ≤
          largest ρ δ ^ (a*n + b*(m-a)) := by
  intro m n a b V U hV hU ρ δ hρ hρ' hδ
  exact Bridge.opposite V U hV hU hρ hρ' hδ

#print axioms opposite_cost

/-- The cost u^(4n−4) in the proof of Proposition 5. -/
theorem opposite_cost_two :
    ∀ (n : ℕ) (V U : Space n), Maximal 2 V → Maximal 2 U →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 →
        probability n n ρ δ (fun A => Occurs V A ∧ Occurs U Aᵀ) ≤ largest ρ δ ^ (4*n-4) := by
  intro n V U hV hU ρ δ hρ hρ' hδ
  have h := Bridge.opposite V U hV.1.le hU.1.le hρ hρ' hδ
  have := hV.1
  rwa [show 2*n + 2*(n-2) = 4*n-4 by omega] at h

#print axioms opposite_cost_two

/-- The bound u ≤ 3/5 for a small zero window and large n. -/
theorem largest_bound :
    (3/5:ℝ)^4 < 1/4 ∧ ∀ L : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ,
      0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ L → largest ρ δ ≤ 3/5 := by
  refine ⟨by norm_num, fun L => ⟨1/2, by norm_num, ?_⟩⟩
  filter_upwards [eventually_bias_le L (show (0:ℝ) < 1/10 by norm_num)] with n hn ρ δ hρ hρ' hδ
  obtain ⟨h₁, h₂⟩ := abs_le.mp (hn δ hδ)
  refine max_le (by linarith) (max_le ?_ ?_) <;> nlinarith

#print axioms largest_bound

/-- All pairs of maximal systems on opposite sides together. -/
theorem opposite_pairs :
    ∀ L : ℝ, ∃ γ ε : ℝ, 0 < γ ∧ γ < 1/4 ∧ 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ L →
        probability n n ρ δ (fun A => ∃ V U : Space n,
          Maximal 2 V ∧ Maximal 2 U ∧ Occurs V A ∧ Occurs U Aᵀ) ≤ γ^n := by
  intro L
  obtain ⟨hlt, hL⟩ := largest_bound
  obtain ⟨ε, hε, hu⟩ := hL L
  obtain ⟨γ, hγ, hγ'⟩ := exists_between hlt
  have hK : 0 ≤ Bridge.listConstant 2 := Nat.cast_nonneg _
  refine ⟨γ, min ε 1, lt_trans (by norm_num) hγ, hγ', lt_min hε one_pos, ?_⟩
  filter_upwards [hu, eventually_ge_atTop 1, Square.eventually_bias_small L,
    Square.eventually_poly_mul_pow (by norm_num : (0:ℝ) ≤ (3/5)^4) hγ
      (Bridge.listConstant 2 ^ 2 * (5/3)^4) 8] with n hn hn₁ hb hp ρ δ hρ hρε hδ
  obtain ⟨hρ₁, hρ₂⟩ := le_min_iff.mp hρε
  have hd := hb δ hδ
  have hl := hn ρ δ hρ hρ₁ hδ
  let S := Partition.family n 2 ×ˢ Partition.family n 2
  have hcost (z : Space n × Space n) (hz : z ∈ S) :
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n n =>
        Occurs z.1 (realMat x) ∧ Occurs z.2 (realMat x)ᵀ) ≤ (3/5)^(4*n-4) := by
    obtain ⟨h₁, h₂⟩ := mem_product.mp hz
    rw [← Bridge.probability_eq (fun A => Occurs z.1 A ∧ Occurs z.2 Aᵀ)]
    refine (opposite_cost_two n z.1 z.2 (Bridge.maximal_iff.mpr h₁) (Bridge.maximal_iff.mpr h₂)
      ρ δ hρ hρ₂ hd).trans (pow_le_pow_left₀ (hρ.trans (le_max_left _ _)) hl _)
  rw [Bridge.probability_eq]
  refine (prob_mono hρ (pos_nonneg hρ₂ hd) (neg_nonneg hρ₂ hd) (F := fun x : Sample n n =>
    ∃ z ∈ S, Occurs z.1 (realMat x) ∧ Occurs z.2 (realMat x)ᵀ) fun x ⟨V, U, hV, hU, h⟩ =>
      ⟨(V, U), mem_product.mpr ⟨Bridge.maximal_iff.mp hV, Bridge.maximal_iff.mp hU⟩, h⟩).trans ?_
  refine (prob_exists_mem_le hρ (pos_nonneg hρ₂ hd) (neg_nonneg hρ₂ hd) S _).trans ?_
  refine (sum_le_card_nsmul S _ _ hcost).trans (le_trans ?_ hp.le)
  have hc := Bridge.family_size_real 2 n n le_rfl hn₁
  have he : (3/5:ℝ)^(4*n-4) = (5/3)^4 * ((3/5)^4)^n := by
    rw [← pow_mul, show 4*n = (4*n-4)+4 by omega, pow_add, Nat.add_sub_cancel, mul_left_comm,
      ← mul_pow]
    norm_num
  rw [nsmul_eq_mul, card_product, Nat.cast_mul, he]
  have h₂ := mul_le_mul hc hc (Nat.cast_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans (le_of_eq ?_)
  ring

#print axioms opposite_pairs

/-- The bound for each selection, with powers of the actual masses. The
selections on the two sides can differ and may depend on n and the law. -/
theorem selection_errors :
    ∀ L : ℝ, ∃ γ ε : ℝ, 0 < γ ∧ γ < 1/4 ∧ 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ L → ∀ point : Bool,
        ∀ F G : Finset (Space n), (∀ V ∈ F, Maximal 2 V) → (∀ U ∈ G, Maximal 2 U) →
          |probability n n ρ δ (fun A => Deficient point 2 A ∧ 0 < count F G A) -
            (∑ V ∈ F, mass ρ δ V ^ n + ∑ U ∈ G, mass ρ δ U ^ n)| ≤ γ^n := by
  intro L
  obtain ⟨γ, ε, hγ, hγ', hε, h⟩ := LinkSteps.selection_rate 2 le_rfl L
  refine ⟨γ, ε, hγ, hγ'.trans_eq (by norm_num), hε, ?_⟩
  filter_upwards [h] with n hn ρ δ hρ hρε hδ point F G hF hG
  have hx := hn ρ δ hρ hρε hδ point F G (fun V hV => Bridge.maximal_iff.mp (hF V hV))
    (fun U hU => Bridge.maximal_iff.mp (hG U hU))
  rw [Bridge.probability_eq]
  simp only [Bridge.pos_count, Bridge.mass_eq]
  exact hx

#print axioms selection_errors

/-- The limits n^s (2^(s−1) w)^n → q^s exp(λt) for the four block masses. -/
theorem block_limits :
    ∀ (ρ δ : ℕ → ℝ) (y t : ℝ),
      Tendsto (fun n : ℕ => (n:ℝ) * ρ n - Real.log n) atTop (𝓝 y) →
      Tendsto (fun n : ℕ => (n:ℝ) * δ n ^ 2) atTop (𝓝 t) →
      let q := Real.exp (-y)
      let a := fun n => (1-ρ n)*(1/2+δ n)
      let b := fun n => (1-ρ n)*(1/2-δ n)
      Tendsto (fun n : ℕ => (n:ℝ)^2 * (2 * (ρ n^2 + a n^2 + b n^2))^n) atTop
        (𝓝 (q^2 * Real.exp (4*t))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^2 * (2 * (ρ n^2 + 2 * a n * b n))^n) atTop
        (𝓝 (q^2 * Real.exp (-4*t))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^3 * (4 * (ρ n^3 + a n^3 + b n^3))^n) atTop
        (𝓝 (q^3 * Real.exp (12*t))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^3 * (4 * (ρ n^3 + a n * b n * (a n + b n)))^n) atTop
        (𝓝 (q^3 * Real.exp (-4*t))) := by
  intro ρ δ y t hw ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Links.window_block_limit hw ht 2 le_rfl 2 4
      (fun r d => 2 * (r^2 + ((1-r)*(1/2+d))^2 + ((1-r)*(1/2-d))^2)) (fun r d => by ring)
  · exact Links.window_block_limit hw ht 2 le_rfl 2 (-4)
      (fun r d => 2 * (r^2 + 2 * ((1-r)*(1/2+d)) * ((1-r)*(1/2-d)))) (fun r d => by ring)
  · exact Links.window_block_limit hw ht 3 (by omega) 4 12
      (fun r d => 4 * (r^3 + ((1-r)*(1/2+d))^3 + ((1-r)*(1/2-d))^3)) (fun r d => by ring)
  · exact Links.window_block_limit hw ht 3 (by omega) 4 (-4)
      (fun r d => 4 * (r^3 + ((1-r)*(1/2+d)) * ((1-r)*(1/2-d)) *
        ((1-r)*(1/2+d) + (1-r)*(1/2-d)))) (fun r d => by ring)

#print axioms block_limits

/-- Maps from t labels onto a blocks. -/
theorem surjections :
    ∀ t a : ℕ, (univ.filter fun f : Fin t → Fin a => Function.Surjective f).card =
      a.factorial * Nat.stirlingSecond t a := by
  exact LinkSteps.onto_eq

#print axioms surjections

/-- The fraction of maps missing a label is at most a(1−1/a)^t. -/
theorem missed_labels :
    ∀ t a : ℕ, 1 ≤ a →
      ((univ.filter fun f : Fin t → Fin a => ¬ Function.Surjective f).card : ℝ) / a^t ≤
        a * (1 - 1/a)^t := by
  exact LinkSteps.missed_le

#print axioms missed_labels

end FiniteMath.Verification.ExpansionLinkSteps
end
