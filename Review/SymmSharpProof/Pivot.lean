module

public import Review.SymmSharpProof.Scalar
public import Review.SymmWeightProof.PivotSum

@[expose] public section

/-! # The strict saving for two prescribed rational borders

We keep the weights of `SymmWeightProof`, including arbitrary admissible
position weights. The label sum below follows `SymmWeightProof.Named`,
with the new quadratic saving from `encoding_raw`. The passage to shorter
borders is performed before estimating any one fibre of the count.
-/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Matrix FiniteMath.SymmCount
open scoped Classical

variable {s d : ℕ} {β B κ : ℝ}

/-- Weighted bordered rank bound for two controlled bases. -/
theorem bordered_raw (h : Regime β B s) (κ0 : 0 ≤ κ) {σ : Sym2 (Fin s) → Bool → ℝ}
    (hσ : IsSym ((2:ℝ)^κ) σ)
    (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℚ) (h₁ : Λ₁.rank = d) (h₂ : Λ₂.rank = d)
    (t₁ : Tame (s+2) (2*s) Λ₁) (t₂ : Tame (s+2) (2*s) Λ₂)
    (hd : 2*d ≤ s) (r : ℕ) :
    (∑ U ∈ (univ : Finset (Fin s → Fin s → Bool)).filter (fun U =>
      (∀ i j, U i j = U j i) ∧ (bordered (entries ℚ U) Λ₁ Λ₂).rank ≤ s + r), bwt σ U) ≤
      (2:ℝ) ^ (κ*((s:ℝ)^2/2 - raw s d + r*s/2) + costC β B κ * ((s:ℝ)^2/scaleT s) + (κ+5)*s) := by
  let E := costC β B κ * ((s:ℝ)^2/scaleT s)
  have hs := h.hs
  have a1 : (1:ℝ) ≤ (2:ℝ)^κ := Real.one_le_rpow one_le_two κ0
  set F := (univ : Finset (Fin s → Fin s → Bool)).filter (fun U =>
      (∀ i j, U i j = U j i) ∧ (bordered (entries ℚ U) Λ₁ Λ₂).rank ≤ s + r) with hF
  let I := (Finset (Fin s) × Finset (Fin s)) × Finset (Fin s) × Finset (Fin s)
  let L : I → Finset (Fin s → Fin s → Bool) := fun l => F.filter fun U =>
    ∃ κ δ : ℕ, (bordered (entries ℚ U) Λ₁ Λ₂).rank + κ = s + d ∧ l.2.1 ⊆ l.1.1 \ l.1.2 ∧
      l.2.2 ⊆ l.1.1ᶜ \ l.1.2 ∧ l.2.1.card = δ ∧ l.2.2.card = δ ∧ l.1.2.card + δ = κ ∧
      (kept l.1.1 l.1.2 l.2.1 l.2.2).card + κ + δ = s ∧ Labelled Λ₁ Λ₂ l.1.1 l.1.2 l.2.1 l.2.2 U
  have b0 := hσ.bwt_nonneg
  have cover : ∀ U ∈ F, ∃ l, U ∈ L l := by
    intro U hU
    have hU' := (mem_filter.1 hU).2
    have hle : (bordered (entries ℚ U) Λ₁ Λ₂).rank ≤ s + d := by
      have := Matrix.rank_le_card_width (bordered (entries ℚ U) Λ₁ Λ₂)
      simpa using this
    obtain ⟨κ, hκ⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨A, T, Δ₂, Δ₁, δ, h⟩ := exists_label Λ₁ Λ₂ h₁ h₂ U hU'.1 κ hκ.symm
    exact ⟨((A, T), Δ₂, Δ₁), mem_filter.2 ⟨hU, κ, δ, hκ.symm, h⟩⟩
  have each : ∀ l, ∑ U ∈ L l, bwt σ U ≤ (2:ℝ) ^ (κ*((s:ℝ)^2/2 - raw s d + r*s/2) + E + (κ+1)*s) := by
    rintro ⟨⟨A, T⟩, Δ₂, Δ₁⟩
    rcases (L ((A, T), Δ₂, Δ₁)).eq_empty_or_nonempty with h0 | ⟨U₀, h0⟩
    · rw [h0, sum_empty]; positivity
    obtain ⟨hU₀, k, δ, hκ, a1', a2, a3, a4, a5, a6, -⟩ := mem_filter.1 h0
    have hr := (mem_filter.1 hU₀).2.2
    change Δ₁.card = δ at a4
    change T.card + δ = k at a5
    let x : ℝ := κ*(((k:ℝ)-δ) * (s-k+d) / 2) + E
    have hM := encoding_mass a1 hσ Λ₁ Λ₂ A T Δ₂ Δ₁ a1' a2 δ a3 a4 _ _ ((2:ℝ)^x) (by positivity) rfl rfl
      (by
        intro U _ P p1 p2
        have hu : IntB (s+2) (entries ℚ U) := IntB.bool (by omega) fun i j => U i j = true
        refine (tuple_bits h κ0 hd (entries ℚ U) hu Λ₁ Λ₂ t₁ t₂ A T Δ₂ Δ₁ a1' a2 P p1 p2
          (fun c => rowGrid σ (kept A T Δ₂ Δ₁) c) (fun c hc => hσ.row fun hc' => ?_)).trans ?_
        · rw [kept, mem_union] at hc'
          rcases hc' with hi | hi <;> exact (mem_sdiff.1 hi).2 (mem_union_left _ hc)
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hdis : Disjoint T Δ₁ := Finset.disjoint_left.2 fun i hi hi' =>
          (Finset.mem_sdiff.1 (a2 hi')).2 hi
        have cc : Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) + k = s + d := by
          have := Finset.card_add_card_compl (T ∪ Δ₁)
          rw [Finset.card_union_of_disjoint hdis, Fintype.card_fin] at this
          rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega
        have cc' : (Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) : ℝ) = s - k + d := by
          have : (Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) : ℝ) + k = s + d := by exact_mod_cast cc
          linarith
        have cT : (T.card : ℝ) = k - δ := by
          have : (T.card : ℝ) + δ = k := by exact_mod_cast a5
          linarith
        rw [cc', cT])
    have hsub : ∑ U ∈ L ((A, T), Δ₂, Δ₁), bwt σ U ≤
        ∑ U ∈ (univ : Finset (Fin s → Fin s → Bool)).filter (Labelled Λ₁ Λ₂ A T Δ₂ Δ₁), bwt σ U := by
      refine sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) fun U _ _ => b0 U
      obtain ⟨-, _, _, -, -, -, -, -, -, -, h⟩ := mem_filter.1 hU
      exact mem_filter.2 ⟨mem_univ _, h⟩
    set g := (kept A T Δ₂ Δ₁).card with hg
    set e := rowsRank Λ₁ (A \ (T ∪ Δ₂)) + rowsRank Λ₂ (Aᶜ \ (T ∪ Δ₁)) with he
    have e1 : e ≤ 2*d := by
      have := rowsRank_le Λ₁ (A \ (T ∪ Δ₂)); have := rowsRank_le Λ₂ (Aᶜ \ (T ∪ Δ₁)); omega
    have e2 : e ≤ g := by
      have := rowsRank_le_card Λ₁ (A \ (T ∪ Δ₂)); have := rowsRank_le_card Λ₂ (Aᶜ \ (T ∪ Δ₁))
      have : g = (A \ (T ∪ Δ₂)).card + (Aᶜ \ (T ∪ Δ₁)).card := by
        rw [hg, kept, card_union_of_disjoint]
        exact disjoint_left.2 fun x hx hx' => mem_compl.1 (mem_sdiff.1 hx').1 (mem_sdiff.1 hx).1
      omega
    have ch : ∀ n : ℕ, ((n.choose 2 : ℕ):ℝ) ≤ (n:ℝ)*(n+1)/2 := fun n => by
      rw [Nat.choose_two_right]
      refine Nat.cast_div_le.trans ?_
      have : ((n*(n-1) : ℕ):ℝ) ≤ (n:ℝ)*(n+1) := by exact_mod_cast Nat.mul_le_mul_left n (by omega : n-1 ≤ n+1)
      push_cast at this ⊢
      linarith
    have ex := encoding_raw (s := s) (d := d) (k := k) (δ := δ) (g := g) (e := e) (r := r)
      (by positivity) (by exact_mod_cast hd) (by positivity) (by exact_mod_cast (by omega : δ ≤ k))
      (by exact_mod_cast a6) (by exact_mod_cast e1) (by exact_mod_cast e2) (by positivity)
      (by exact_mod_cast (by omega : d ≤ k + r))
    calc ∑ U ∈ L ((A, T), Δ₂, Δ₁), bwt σ U
        ≤ ((2:ℝ)^κ) ^ (g.choose 2 + δ*(g+e) + (δ.choose 2 + δ.choose 2)) * 2 ^ (g+δ+δ) * (2:ℝ)^x := hsub.trans hM
      _ = (2:ℝ)^(κ*((g.choose 2 + δ*(g+e) + (δ.choose 2 + δ.choose 2) : ℕ):ℝ) + ((g+δ+δ : ℕ):ℝ) + x) := by
          rw [pow_two, ← Real.rpow_natCast 2 (g+δ+δ), ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have c1 := ch g
          have c2 := ch δ
          have c3 : ((g.choose 2 + δ*(g+e) + (δ.choose 2 + δ.choose 2) : ℕ):ℝ) ≤
              (g:ℝ)*(g+1)/2 + δ*(g+e) + δ*(δ+1) := by push_cast; linarith
          have c4 : ((g+δ+δ : ℕ):ℝ) ≤ s := by exact_mod_cast (by omega : g+δ+δ ≤ s)
          have c5 := mul_le_mul_of_nonneg_left (add_le_add_left c3 (((k:ℝ)-δ) * (s-k+d) / 2)) κ0
          have c6 := mul_le_mul_of_nonneg_left ex κ0
          simp only [x]
          linarith
  calc ∑ U ∈ F, bwt σ U ≤ ∑ l : I, ∑ U ∈ L l, bwt σ U :=
        sum_cover _ _ _ _ b0 fun U hU => by
          obtain ⟨l, hl⟩ := cover U hU
          exact ⟨l, mem_univ _, hl⟩
    _ ≤ ∑ _l : I, (2:ℝ) ^ (κ*((s:ℝ)^2/2 - raw s d + r*s/2) + E + (κ+1)*s) := sum_le_sum fun l _ => each l
    _ = (2:ℝ) ^ (4*(s:ℝ)) * (2:ℝ) ^ (κ*((s:ℝ)^2/2 - raw s d + r*s/2) + E + (κ+1)*s) := by
        have : Fintype.card I = 2 ^ (4*s) := by
          simp only [I, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]; ring
        rw [sum_const, card_univ, this, nsmul_eq_mul]
        congr 1
        push_cast
        rw [← Real.rpow_natCast]; push_cast; rfl
    _ = _ := by rw [← Real.rpow_add two_pos]; congr 1; unfold E; ring

/-- Restriction to independent columns works over any field. -/
theorem rank_trim {K : Type} [Field K] {a : ℕ} (Λ : Matrix (Fin s) (Fin d) K)
    (hΛ : Λ.rank = d) (ha : a ≤ d) :
    (Λ.submatrix id (Fin.castLE ha)).rank = a := by
  have li : LinearIndependent K Λ.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
      ← Matrix.range_mulVecLin, Matrix.finrank_range_mulVecLin, hΛ]
  have li' : LinearIndependent K (Λ.submatrix id (Fin.castLE ha)).col :=
    li.comp _ (Fin.castLE_injective ha)
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
    ← Matrix.range_mulVecLin, Matrix.finrank_range_mulVecLin] at li'
  exact li'.symm

/-- Trimming both borders takes a principal submatrix. This also applies
to singular pivots in the finite-field version. -/
theorem bordered_trim {K : Type} [Field K] {a : ℕ} (U : Matrix (Fin s) (Fin s) K)
    (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (ha : a ≤ d) :
    (bordered U (Λ₁.submatrix id (Fin.castLE ha)) (Λ₂.submatrix id (Fin.castLE ha))).rank ≤
      (bordered U Λ₁ Λ₂).rank := by
  let f := Sum.map (id : Fin s → Fin s) (Fin.castLE ha)
  have e : bordered U (Λ₁.submatrix id (Fin.castLE ha)) (Λ₂.submatrix id (Fin.castLE ha)) =
      (bordered U Λ₁ Λ₂).submatrix f f := by
    ext (i|i) (j|j) <;> rfl
  rw [e]
  exact Matrix.rank_submatrix_le _ _ _

/-- Strict saving for prescribed rational borders, with the original
coefficient 1/2 on the residual rank. -/
theorem strict_bordered (h : Regime β B s) (κ0 : 0 ≤ κ) {σ : Sym2 (Fin s) → Bool → ℝ}
    (hσ : IsSym ((2:ℝ)^κ) σ)
    (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℚ) (h₁ : Λ₁.rank = d) (h₂ : Λ₂.rank = d)
    (t₁ : Tame (s+2) (2*s) Λ₁) (t₂ : Tame (s+2) (2*s) Λ₂)
    (hd : 2*d ≤ s) (r : ℕ) :
    (∑ U ∈ (univ : Finset (Board s)).filter (fun U =>
      (∀ i j, U i j = U j i) ∧ (bordered (entries ℚ U) Λ₁ Λ₂).rank ≤ s+r), bwt σ U) ≤
      (2:ℝ)^(κ*((s:ℝ)^2/2 - d*s/4 - s*margin s d/50 + r*s/2) +
        (costC β B κ + 2*κ + 5)*((s:ℝ)^2/scaleT s)) := by
  obtain ⟨a, ha, save⟩ := choose_width hd
  have main := bordered_raw h κ0 hσ _ _ (rank_trim Λ₁ h₁ ha) (rank_trim Λ₂ h₂ ha)
    (t₁.submatrix _ _) (t₂.submatrix _ _) (by omega) r
  refine le_trans ?_ (main.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
  · refine sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) fun U _ _ => hσ.bwt_nonneg U
    obtain ⟨hu, sym, rk⟩ := mem_filter.1 hU
    exact mem_filter.2 ⟨hu, sym, (bordered_trim _ _ _ ha).trans rk⟩
  · have q1 : (s:ℝ) ≤ (s:ℝ)^2/scaleT s := by
      rw [sq, mul_div_assoc]
      exact le_mul_of_one_le_right (by positivity) h.one_le_quot
    have sm := mul_le_mul_of_nonneg_right save κ0
    have qs := mul_le_mul_of_nonneg_left q1 (show 0 ≤ 2*κ+5 by positivity)
    linarith [show 0 ≤ κ*s by positivity]

end FiniteMath.SymmWeight.Sharp
