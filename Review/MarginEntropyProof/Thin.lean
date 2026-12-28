module

public import Review.MarginEntropyProof.Class
public import Review.MarginEntropyProof.Order

@[expose] public section

/-! # Wide tables, and a good order for each table

Paper 8, Section 11.3, first paragraph and "Ordering the lines". -/

noncomputable section
namespace MarginEntropy
open Finset Matrix
open scoped Classical

/-- The table as a real matrix. -/
def realMat {m n : ℕ} (A : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if A i j then 1 else 0

/-- Total deviation of the line sums. -/
def deviation {m n : ℕ} (p : ℝ) (A : Fin m → Fin n → Bool) : ℝ :=
  ∑ i, |(#{j | A i j = true} : ℝ) - p * n| + ∑ j, |(#{i | A i j = true} : ℝ) - p * m|

theorem thin {η p D₀ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p) (h2 : p ≤ 1 - η) {m n r₀ : ℕ} :
    (#{A : Fin m → Fin n → Bool | deviation p A ≤ D₀ ∧ (realMat A).rank ≤ r₀} : ℝ) ≤
      Real.exp (n * r₀ * Real.binEntropy p + Real.log (1 / η) * D₀ + m + n + m * m) := by
  have H0 : 0 ≤ Real.binEntropy p := le_trans (by positivity) (entropy_lower hη h1 h2)
  set F : Finset (Fin m → Fin n → Bool) := {A | deviation p A ≤ D₀ ∧ (realMat A).rank ≤ r₀} with hF
  have ex : ∀ A : Fin m → Fin n → Bool, ∃ IJ : Finset (Fin m) × Finset (Fin n),
      #IJ.1 = (realMat A).rank ∧ #IJ.2 = (realMat A).rank ∧
        (∀ i, realMat A i ∈ Submodule.span ℝ (realMat A '' IJ.1)) ∧
        ∀ j, (realMat A)ᵀ j ∈ Submodule.span ℝ ((realMat A)ᵀ '' IJ.2) := by
    intro A
    obtain ⟨I, -, i2, -, i4⟩ := extend_rows (realMat A) (subset_univ (∅ : Finset (Fin m))) (fun i hi => absurd (mem_univ i) hi)
    obtain ⟨J, -, j2, -, j4⟩ := extend_rows (realMat A)ᵀ (subset_univ (∅ : Finset (Fin n))) (fun i hi => absurd (mem_univ i) hi)
    rw [rank_transpose] at j2
    exact ⟨(I, J), i2, j2, i4, j4⟩
  choose piv hpiv using ex
  set Q : ℝ := Real.exp (r₀ * n * Real.binEntropy p + Real.log (1 / η) * D₀) * Real.exp (m * m) with hQ
  have stage : ∀ IJ : Finset (Fin m) × Finset (Fin n), (#{A ∈ F | piv A = IJ} : ℝ) ≤ Q := by
    rintro ⟨I, J⟩
    rcases ({A ∈ F | piv A = (I, J)} : Finset _).eq_empty_or_nonempty with h0 | ⟨A₁, hA₁⟩
    · rw [h0]; simp only [card_empty, Nat.cast_zero]; positivity
    set 𝒯 := ({A ∈ F | piv A = (I, J)} : Finset _) with h𝒯
    have get : ∀ A ∈ 𝒯, deviation p A ≤ D₀ ∧ (realMat A).rank ≤ r₀ ∧ #I = (realMat A).rank ∧ #J = (realMat A).rank ∧
        (∀ i, realMat A i ∈ Submodule.span ℝ (realMat A '' I)) ∧
        ∀ j, (realMat A)ᵀ j ∈ Submodule.span ℝ ((realMat A)ᵀ '' J) := by
      intro A hA
      obtain ⟨a1, a2⟩ := mem_filter.1 hA
      have a3 := (mem_filter.1 a1).2
      have P := hpiv A
      rw [a2] at P
      exact ⟨a3.1, a3.2, P⟩
    have cI : #I ≤ r₀ := (get A₁ hA₁).2.2.1.le.trans (get A₁ hA₁).2.1
    have cIJ : #J = #I := (get A₁ hA₁).2.2.2.1.trans (get A₁ hA₁).2.2.1.symm
    have cJ : #J ≤ m := by rw [cIJ]; simpa using card_le_univ I
    let e : Fin #I ≃ I := (I.equivFin).symm
    let f : Fin #I ≃ J := (J.equivFinOfCardEq cIJ).symm
    have piv2 : ∀ A ∈ 𝒯, realMat A = (realMat A).submatrix id (fun k => (f k).1) *
        ((realMat A).submatrix (fun k => (e k).1) (fun k => (f k).1))⁻¹ * (realMat A).submatrix (fun k => (e k).1) id := by
      intro A hA
      obtain ⟨-, -, a1, -, a3, a4⟩ := get A hA
      refine (pivot_identity (realMat A) _ _ a1.symm (fun i => ?_) (fun i => ?_)).2
      · have := a3 i
        rwa [show realMat A '' I = Set.range fun k => realMat A (e k).1 by
          ext x; constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨e.symm ⟨i, hi⟩, by simp⟩
          · rintro ⟨k, rfl⟩; exact ⟨_, (e k).2, rfl⟩] at this
      · have := a4 i
        rwa [show (realMat A)ᵀ '' J = Set.range fun k => (realMat A)ᵀ (f k).1 by
          ext x; constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨f.symm ⟨i, hi⟩, by simp⟩
          · rintro ⟨k, rfl⟩; exact ⟨_, (f k).2, rfl⟩] at this
    have cnt : #𝒯 ≤ #(({S ∈ (I ×ˢ (univ : Finset (Fin n))).powerset | |(#S : ℝ) - p * #(I ×ˢ (univ : Finset (Fin n)))| ≤ D₀}) ×ˢ
        ((univ : Finset (Fin m)) ×ˢ J).powerset) := by
      apply card_le_card_of_injOn (fun A => (cells A I univ, cells A univ J))
      · intro A hA
        refine mem_product.2 ⟨mem_filter.2 ⟨cells_powerset _ _ _, ?_⟩, cells_powerset _ _ _⟩
        have e1 : ((#(cells A I univ) : ℕ) : ℝ) - p * #(I ×ˢ (univ : Finset (Fin n))) =
            ∑ i ∈ I, ((#{j | A i j = true} : ℝ) - p * n) := by
          rw [cells_row, sum_sub_distrib, sum_const, card_product, nsmul_eq_mul, card_univ, Fintype.card_fin]
          push_cast; ring
        rw [e1]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun _ _ _ => abs_nonneg _).trans (le_trans ?_ (get A hA).1))
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
      · intro A hA B hB hAB
        simp only [Prod.mk.injEq] at hAB
        have s : ∀ i j, (i ∈ I ∨ j ∈ J) → realMat A i j = realMat B i j := by
          intro i j h
          have : A i j = B i j := by
            rcases h with h | h
            · exact cells_eq hAB.1 h (mem_univ _)
            · exact cells_eq hAB.2 (mem_univ _) h
          simp only [realMat, of_apply, this]
        have m1 : realMat A = realMat B := by
          rw [piv2 A hA, piv2 B hB]
          congr 1
          · congr 1
            · ext i k; exact s _ _ (Or.inr (f k).2)
            · congr 1; ext i k; exact s _ _ (Or.inr (f k).2)
          · ext k j; exact s _ _ (Or.inl (e k).2)
        funext i j
        have := congrFun (congrFun m1 i) j
        simp only [realMat, of_apply] at this
        cases hA' : A i j <;> cases hB' : B i j <;> rw [hA', hB'] at this <;> simp at this ⊢
    rw [card_product, card_powerset (univ ×ˢ J), card_product (univ : Finset (Fin m)) J, card_univ, Fintype.card_fin] at cnt
    have s1 := string_count (δ := D₀) hη hη1 h1 h2 (I ×ˢ (univ : Finset (Fin n)))
    calc (#𝒯 : ℝ) ≤ (#({S ∈ (I ×ˢ (univ : Finset (Fin n))).powerset | |(#S : ℝ) - p * #(I ×ˢ (univ : Finset (Fin n)))| ≤ D₀}) : ℝ) *
          2 ^ (m * #J) := by exact_mod_cast cnt
      _ ≤ Q := by
        rw [hQ]
        refine mul_le_mul (s1.trans (Real.exp_le_exp.2 ?_)) ((two_pow_le (m * #J)).trans (Real.exp_le_exp.2 ?_)) (by positivity) (by positivity)
        · rw [card_product, card_univ, Fintype.card_fin]; push_cast
          have : (#I : ℝ) ≤ r₀ := by exact_mod_cast cI
          gcongr
        · push_cast; have : (#J : ℝ) ≤ m := by exact_mod_cast cJ
          gcongr
  rw [card_eq_sum_card_fiberwise (f := piv) (t := univ) (fun _ _ => mem_univ _)]
  push_cast
  calc _ ≤ ∑ _ : Finset (Fin m) × Finset (Fin n), Q := sum_le_sum fun IJ _ => stage IJ
    _ = 2 ^ (m + n) * Q := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_finset, ← pow_add,
        Fintype.card_fin, Fintype.card_fin]
      push_cast; rfl
    _ ≤ Real.exp ((m + n : ℕ)) * Q := by gcongr; exact two_pow_le _
    _ = _ := by rw [hQ, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring

lemma card_grp {m b K a : ℕ} (b0 : 0 < b) (h : K * b ≤ m) (ha : a < K) : #(grp b a : Finset (Fin m)) = b := by
  have := line_count (u := 1) b0 (show K * (1 * b) ≤ m by simpa using h) ha 0 (fun _ => true)
  simpa using this.symm

/-- Groups of lines whose average is far from p. -/
def badLines {m n : ℕ} (b K : ℕ) (p z : ℝ) (B : Fin m → Fin n → Bool) : Finset (Fin m) :=
  {i | i.1 / b < K ∧ ¬ ∑ j, |(#{i' ∈ grp b (i.1 / b) | B i' j = true} : ℝ) / b - p| ≤ z}

/-- One side of the good order. -/
lemma half_order {m n b K J s : ℕ} {p D₀ z : ℝ} (b0 : 0 < b) (K0 : 0 < K) (n0 : 0 < n) (hK : K * b ≤ m) (hJ : J * s ≤ m)
    (z0 : 0 < z) (D0 : 0 ≤ D₀) (A : Fin m → Fin n → Bool) (hA : ∑ j, |(#{i | A i j = true} : ℝ) - p * m| ≤ D₀) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ k ≤ J, ∑ j, |(#{i ∈ pre (k * s) | A (σ i) j = true} : ℝ) - p * #(pre (m := m) (k * s))| ≤ 2 * ((J + 1) * (n * √m + D₀))) ∧
      #(badLines b K p z fun i => A (σ i)) * z ≤ 2 * (K * (n * √b + b * D₀ / m)) := by
  have m0 : 0 < m := lt_of_lt_of_le (Nat.mul_pos K0 b0) hK
  have mr : (0 : ℝ) < m := by exact_mod_cast m0
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have br : (0 : ℝ) < b := by exact_mod_cast b0
  have Kr : (0 : ℝ) < K := by exact_mod_cast K0
  obtain ⟨σ, g1, g2⟩ := good_order (A := A) (p := p) (D := D₀) (by simpa using m0) (by simpa using hA)
    (range K) (range (J + 1)) (fun a => grp b a) (fun k => pre (k * s))
    (B₁ := K * (n * √b + b * D₀ / m)) (B₂ := (J + 1) * (n * √m + D₀)) (by positivity) (by positivity)
    (by
      simp only [Fintype.card_fin]
      calc _ = ∑ a ∈ range K, ((n : ℝ) * √b + b * D₀ / m) :=
            sum_congr rfl fun a ha => by rw [card_grp b0 hK (mem_range.1 ha)]
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ _ := le_rfl)
    (by
      simp only [Fintype.card_fin]
      calc _ ≤ ∑ k ∈ range (J + 1), ((n : ℝ) * √m + D₀) := by
            refine sum_le_sum fun k hk => ?_
            have c : k * s ≤ m := (Nat.mul_le_mul_right _ (by have := mem_range.1 hk; omega)).trans hJ
            rw [card_pre c]
            have cr : ((k * s : ℕ) : ℝ) ≤ m := by exact_mod_cast c
            have : ((k * s : ℕ) : ℝ) * D₀ / m ≤ D₀ := by
              rw [div_le_iff₀ mr, mul_comm D₀]; gcongr
            gcongr
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring)
  refine ⟨σ, fun k hk => ?_, ?_⟩
  · exact (single_le_sum (f := fun k => ∑ j, |(#{i ∈ pre (k * s) | A (σ i) j = true} : ℝ) - p * #(pre (m := m) (k * s))|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_range.2 (Nat.lt_succ_of_le hk))).trans g2
  · set bad : Finset ℕ := {a ∈ range K | ¬ ∑ j, |(#{i' ∈ grp b a | A (σ i') j = true} : ℝ) / b - p| ≤ z} with hbad
    have c1 : #(badLines b K p z fun i => A (σ i)) ≤ #bad * b := by
      have sub : badLines b K p z (fun i => A (σ i)) ⊆ bad.biUnion fun a => grp b a := by
        intro i hi
        obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
        exact mem_biUnion.2 ⟨i.1 / b, mem_filter.2 ⟨mem_range.2 h1, h2⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
      refine (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ fun a ha => ?_)
      exact (card_grp b0 hK (mem_range.1 (mem_filter.1 ha).1)).le
    have c2 : #bad * (b * z) ≤ 2 * (K * (n * √b + b * D₀ / m)) := by
      refine le_trans ?_ g1
      rw [← nsmul_eq_mul]
      refine (card_nsmul_le_sum bad _ _ fun a ha => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      obtain ⟨a1, a2⟩ := mem_filter.1 ha
      rw [card_grp b0 hK (mem_range.1 a1)]
      have : ∀ j, |(#{i' ∈ grp b a | A (σ i') j = true} : ℝ) - p * b| = b * |(#{i' ∈ grp b a | A (σ i') j = true} : ℝ) / b - p| := by
        intro j
        rw [← abs_of_pos br, ← abs_mul, abs_of_pos br, mul_sub, mul_div_cancel₀ _ br.ne', mul_comm p]
      simp_rw [this]
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (not_le.1 a2).le br.le
    calc _ ≤ ((#bad * b : ℕ) : ℝ) * z := by gcongr
      _ = #bad * (b * z) := by push_cast; ring
      _ ≤ _ := c2

end MarginEntropy
