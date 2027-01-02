module

public import Review.NearFair.Analytic.BalancedPairFiber
public import Review.NearFair.Analytic.CircuitPairNormalForm

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov Matrix
open _root_.NearFair
open scoped Classical

noncomputable section

def coefficientCounts {r : ℕ} (c : Fin r → Fin 3) (j : Fin 3) : ℕ :=
  Fintype.card {i : Fin r // c i = j}

def coefficientEquiv {r : ℕ} (c : Fin r → Fin 3) :
    (Σ j : Fin 3, Fin (coefficientCounts c j)) ≃ Fin r :=
  (Equiv.sigmaCongrRight (fun j => (Fintype.equivFin {i : Fin r // c i = j}).symm)).trans
    (Equiv.sigmaFiberEquiv c)

theorem coefficientEquiv_color {r : ℕ} (c : Fin r → Fin 3)
    (i : Σ j : Fin 3, Fin (coefficientCounts c j)) : c (coefficientEquiv c i) = i.1 :=
  ((Fintype.equivFin {j : Fin r // c j = i.1}).symm i.2).property

theorem coefficientCounts_sum {r : ℕ} (c : Fin r → Fin 3) :
    coefficientCounts c 0 + coefficientCounts c 1 + coefficientCounts c 2 = r := by
  have h := Fintype.card_congr (coefficientEquiv c)
  simp only [Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_succ, Fin.sum_univ_zero] at h
  change coefficientCounts c 0 + (coefficientCounts c 1 + (coefficientCounts c 2 + 0)) = r at h
  omega

def balancedPairCoefficients {r m : ℕ} (a : Fin r ↪ Fin m) (B : Finset (Fin m))
    (σ τ : Fin m → Bool) (i : Fin r) : Fin 3 :=
  if a i ∈ B then if σ (a i) = τ (a i) then 2 else 0 else 1

theorem balancedPairCoefficient_zero_iff {r m : ℕ} (a : Fin r ↪ Fin m)
    (B : Finset (Fin m)) (σ τ : Fin m → Bool) (i : Fin r) :
    balancedPairCoefficients a B σ τ i = 1 ↔ a i ∉ B := by
  by_cases hb : a i ∈ B <;> by_cases hs : σ (a i) = τ (a i) <;>
    simp [balancedPairCoefficients, hb, hs]

theorem balancedPairCoefficient_term {r m : ℕ} (a : Fin r ↪ Fin m)
    (B : Finset (Fin m)) (σ τ v : Fin m → Bool) (i : Fin r) :
    ((balancedPairCoefficients a B σ τ i).val - 1 : ℤ) * signInt (xor (σ (a i)) (v (a i))) =
      if a i ∈ B then signInt (xor (τ (a i)) (v (a i))) else 0 := by
  by_cases hb : a i ∈ B
  · cases hs : σ (a i) <;> cases ht : τ (a i) <;> cases hv : v (a i) <;>
      norm_num [balancedPairCoefficients, hb, hs, ht, hv, signInt]
  · simp [balancedPairCoefficients, hb]

theorem coefficientCounts_zero {r m : ℕ} (a : Fin r ↪ Fin m)
    (B : Finset (Fin m)) (σ τ : Fin m → Bool) :
    coefficientCounts (balancedPairCoefficients a B σ τ) 1 = (selectedSet a \ B).card := by
  have he := Equiv.subtypeEquivRight (fun i => balancedPairCoefficient_zero_iff a B σ τ i)
  have hc := Fintype.card_congr he
  change coefficientCounts (balancedPairCoefficients a B σ τ) 1 = _ at hc
  rw [Fintype.card_subtype] at hc
  rw [hc]
  have hm : (univ.filter (fun i : Fin r => a i ∉ B)).map a = selectedSet a \ B := by
    ext j
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_sdiff, selectedSet]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hi, rfl⟩
  rw [← hm, card_map]

def sumDisjointEmbedding {α β γ : Type*} (a : α ↪ γ) (b : β ↪ γ)
    (h : ∀ i j, a i ≠ b j) : α ⊕ β ↪ γ where
  toFun := Sum.elim a b
  inj' := by
    intro x y hxy
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (a.injective hxy)
      | inr y => exact False.elim (h x y hxy)
    | inr x =>
      cases y with
      | inl y => exact False.elim (h y x hxy.symm)
      | inr y => exact congrArg Sum.inr (b.injective hxy)

theorem sdiff_card_pos_of_same_card_ne {ι : Type*} [DecidableEq ι]
    (A B : Finset ι) (hc : A.card = B.card) (hne : A ≠ B) : 0 < (A \ B).card := by
  by_contra h
  have hz : A \ B = ∅ := card_eq_zero.mp (by omega)
  have hs : A ⊆ B := sdiff_eq_empty_iff_subset.mp hz
  exact hne (eq_of_subset_of_card_le hs hc.symm.le)

theorem balancedPair_normal_form {r m : ℕ} (a : Fin r ↪ Fin m)
    (B : Finset (Fin m)) (σ τ : Fin m → Bool) :
    ∃ N : Fin 3 → ℕ, ∃ t : ℕ, ∃ e : PairFiber N t ↪ Fin m,
      ∃ μ : PairFiber N t → Bool,
      N 0 + N 1 + N 2 = r ∧ N 0 + N 2 + t = B.card ∧
      N 1 = (selectedSet a \ B).card ∧
      ∀ v : Fin m → Bool,
        (∑ i : Fin r, signInt (xor (σ (a i)) (v (a i)))) = 0 →
        (∑ j ∈ B, signInt (xor (τ j) (v j))) = 0 →
        fiberPairPattern N t (fun l => xor (μ l) (v (e l))) := by
  let A := selectedSet a
  let T := B \ A
  let c := balancedPairCoefficients a B σ τ
  let N := coefficientCounts c
  let f := coefficientEquiv c
  have hdisj (i : Σ j : Fin 3, Fin (N j)) (j : Fin T.card) :
      a (f i) ≠ subsetEmbedding T j := by
    intro h
    have hj := (mem_sdiff.mp (subsetEmbedding_mem T j)).2
    exact hj (h ▸ mem_selectedSet a (f i))
  let e : PairFiber N T.card ↪ Fin m :=
    sumDisjointEmbedding (f.toEmbedding.trans a) (subsetEmbedding T) hdisj
  let μ : PairFiber N T.card → Bool :=
    Sum.elim (fun i => σ (a (f i))) (fun j => τ (subsetEmbedding T j))
  have hNsum : N 0 + N 1 + N 2 = r := coefficientCounts_sum c
  have hNzero : N 1 = (A \ B).card := coefficientCounts_zero a B σ τ
  have hNsecond : N 0 + N 2 + T.card = B.card := by
    have h1 := card_sdiff_add_card_inter A B
    have h2 := card_sdiff_add_card_inter B A
    have hA : A.card = r := by simp [A, selectedSet]
    rw [inter_comm B A] at h2
    dsimp [T]
    omega
  refine ⟨N, T.card, e, μ, hNsum, hNsecond, hNzero, ?_⟩
  intro v hfirst hsecond
  have hleft :
      (∑ i : Σ j : Fin 3, Fin (N j), (i.1.val - 1 : ℤ) *
        signInt (xor (μ (Sum.inl i)) (v (e (Sum.inl i))))) =
      ∑ j ∈ A ∩ B, signInt (xor (τ j) (v j)) := by
    calc (∑ i : Σ j : Fin 3, Fin (N j), (i.1.val - 1 : ℤ) *
          signInt (xor (μ (Sum.inl i)) (v (e (Sum.inl i)))))
        = ∑ i : Fin r, ((c i).val - 1 : ℤ) * signInt (xor (σ (a i)) (v (a i))) := by
            change (∑ i : Σ j : Fin 3, Fin (N j), (i.1.val - 1 : ℤ) *
              signInt (xor (σ (a (f i))) (v (a (f i))))) = _
            have h := f.sum_comp
              (fun i : Fin r => ((c i).val - 1 : ℤ) * signInt (xor (σ (a i)) (v (a i))))
            simpa only [f, coefficientEquiv_color] using h
      _ = ∑ i : Fin r, if a i ∈ B then signInt (xor (τ (a i)) (v (a i))) else 0 := by
            apply sum_congr rfl
            intro i _
            exact balancedPairCoefficient_term a B σ τ v i
      _ = ∑ j ∈ A, if j ∈ B then signInt (xor (τ j) (v j)) else 0 :=
            sum_selectedSet a (fun j => if j ∈ B then signInt (xor (τ j) (v j)) else 0)
      _ = ∑ j ∈ A ∩ B, signInt (xor (τ j) (v j)) := by
            rw [← sum_filter, filter_mem_eq_inter]
  constructor
  · change (∑ i : Σ j : Fin 3, Fin (N j), signInt (xor (σ (a (f i))) (v (a (f i))))) = 0
    exact (f.sum_comp (fun i => signInt (xor (σ (a i)) (v (a i))))).trans hfirst
  · change (∑ i : Σ j : Fin 3, Fin (N j), (i.1.val - 1 : ℤ) *
        signInt (xor (μ (Sum.inl i)) (v (e (Sum.inl i))))) +
      (∑ j : Fin T.card, signInt (xor (τ (subsetEmbedding T j)) (v (subsetEmbedding T j)))) = 0
    rw [hleft, sum_subsetEmbedding_int T (fun j => signInt (xor (τ j) (v j)))]
    have hs := sum_inter_add_sum_sdiff B A (fun j => signInt (xor (τ j) (v j)))
    rw [inter_comm B A] at hs
    exact hs.trans hsecond

/-- Normal form of two actual balanced matrix circuits, uniformly in column count. -/
theorem balancedCircuits_pair_normal_form {r s m : ℕ}
    (a : Fin r ↪ Fin m) (b : Fin s ↪ Fin m) (σ₀ : Fin r → Bool) (τ₀ : Fin s → Bool) :
    ∃ N : Fin 3 → ℕ, ∃ t : ℕ, ∃ e : PairFiber N t ↪ Fin m,
      ∃ μ : PairFiber N t → Bool,
      N 0 + N 1 + N 2 = r ∧ N 0 + N 2 + t = s ∧
      N 1 = (selectedSet a \ selectedSet b).card ∧
      ∀ {n : ℕ} (W : Fin m → Fin n → Bool),
        BalancedCircuitOn a σ₀ W → BalancedCircuitOn b τ₀ W →
        columnEvent (fun v => fiberPairPattern N t (fun l => xor (μ l) (v (e l)))) W := by
  let B := selectedSet b
  let σ := Function.extend a σ₀ (fun _ => false)
  let τ := Function.extend b τ₀ (fun _ => false)
  have hσ (i : Fin r) : σ (a i) = σ₀ i := a.injective.extend_apply σ₀ (fun _ => false) i
  have hτ (i : Fin s) : τ (b i) = τ₀ i := b.injective.extend_apply τ₀ (fun _ => false) i
  have hB : B.card = s := by simp [B, selectedSet]
  obtain ⟨N, t, e, μ, h1, h2, hz, hnorm⟩ := balancedPair_normal_form a B σ τ
  refine ⟨N, t, e, μ, h1, h2.trans hB, hz, ?_⟩
  intro n W ha hb j
  apply hnorm (fun i => W i j)
  · have h := (balancedCircuitOn_iff_columnEvent a σ₀ W).mp ha j
    simpa only [circuit, Nat.not_lt_zero, ite_false, one_mul, hσ] using h
  · have h := (balancedCircuitOn_iff_columnEvent b τ₀ W).mp hb j
    have hi : (∑ i : Fin s, signInt (xor (τ (b i)) (W (b i) j))) = 0 := by
      simpa only [circuit, Nat.not_lt_zero, ite_false, one_mul, hτ] using h
    rw [sum_selectedSet b (fun l => signInt (xor (τ l) (W l j)))] at hi
    exact hi

end

end FiniteMath.NearFair.Analytic
