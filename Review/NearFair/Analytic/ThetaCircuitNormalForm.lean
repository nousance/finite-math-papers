module

public import Review.NearFair.Analytic.ThetaCircuitSpan
public import Review.NearFair.Analytic.ThetaCircuitReindex

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov Matrix
open _root_.NearFair
open scoped Classical

noncomputable section

theorem thetaCircuitSupport_add_zero (c : Fin 6 → Fin 3) :
    thetaCircuitSupport c + coefficientCounts c 1 = 6 := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (fun i => c i = 1)
  rw [coefficientCounts, Fintype.card_subtype]
  unfold thetaCircuitSupport
  simpa only [card_univ, Fintype.card_fin, Nat.add_comm] using h

theorem thetaCircuit_normal_form {m r : ℕ} (l : ThetaLabel m)
    (b : Fin r ↪ Fin m) (τ₀ : Fin r → Bool) :
    ∃ t : ℕ, ∃ c : Fin 6 → Fin 3, ∃ e : ThetaCircuitFiber t ↪ Fin m,
      ∃ μ : ThetaCircuitFiber t → Bool,
      thetaCircuitSupport c + t = r ∧
      (t = 0 ∧ ThetaCoefficientSpan c →
        embeddedRelation b (fun i => copySign (τ₀ i)) ∈ thetaSpace l) ∧
      ∀ v : Fin m → Bool, thetaLabelPattern l v →
        (∑ i : Fin r, signInt (xor (τ₀ i) (v (b i)))) = 0 →
        thetaCircuitPattern c t (fun j => xor (μ j) (v (e j))) := by
  let a := thetaEmbedding l
  let A := selectedSet a
  let B := selectedSet b
  let T := B \ A
  let σ := Function.extend a (thetaSigns l) (fun _ => false)
  let τ := Function.extend b τ₀ (fun _ => false)
  have hσ (i : Fin 6) : σ (a i) = thetaSigns l i :=
    a.injective.extend_apply (thetaSigns l) (fun _ => false) i
  have hτ (i : Fin r) : τ (b i) = τ₀ i := b.injective.extend_apply τ₀ (fun _ => false) i
  let c := balancedPairCoefficients a B σ τ
  have hdisj (i : Fin 6) (j : Fin T.card) : a i ≠ subsetEmbedding T j := by
    intro h
    have hj := (mem_sdiff.mp (subsetEmbedding_mem T j)).2
    exact hj (h ▸ mem_selectedSet a i)
  let e : ThetaCircuitFiber T.card ↪ Fin m := sumDisjointEmbedding a (subsetEmbedding T) hdisj
  let μ : ThetaCircuitFiber T.card → Bool :=
    Sum.elim (fun i => σ (a i)) (fun j => τ (subsetEmbedding T j))
  have hcount : thetaCircuitSupport c + T.card = r := by
    have h0 := thetaCircuitSupport_add_zero c
    have hz : coefficientCounts c 1 = (A \ B).card := coefficientCounts_zero a B σ τ
    have h1 := card_sdiff_add_card_inter A B
    have h2 := card_sdiff_add_card_inter B A
    have hA : A.card = 6 := by simp [A, selectedSet]
    have hB : B.card = r := by simp [B, selectedSet]
    rw [inter_comm B A] at h2
    dsimp [T]
    omega
  refine ⟨T.card, c, e, μ, hcount, ?_, ?_⟩
  · rintro ⟨hT, hc⟩
    have hsub : B ⊆ A := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hT)
    have h := thetaCircuit_span_of_coefficients l b σ τ hσ hsub hc
    simpa only [hτ] using h
  · intro v htheta hsecond
    have hleft :
        (∑ i : Fin 6, ((c i).val - 1 : ℤ) * signInt (xor (σ (a i)) (v (a i)))) =
        ∑ j ∈ A ∩ B, signInt (xor (τ j) (v j)) := by
      calc _ = ∑ i : Fin 6, if a i ∈ B then signInt (xor (τ (a i)) (v (a i))) else 0 := by
               apply sum_congr rfl
               intro i _
               exact balancedPairCoefficient_term a B σ τ v i
        _ = ∑ j ∈ A, if j ∈ B then signInt (xor (τ j) (v j)) else 0 :=
              sum_selectedSet a (fun j => if j ∈ B then signInt (xor (τ j) (v j)) else 0)
        _ = ∑ j ∈ A ∩ B, signInt (xor (τ j) (v j)) := by
              rw [← sum_filter, filter_mem_eq_inter]
    constructor
    · change theta (fun i => xor (σ (a i)) (v (a i)))
      change theta (fun i => xor (thetaSigns l i) (v (a i))) at htheta
      simpa only [hσ] using htheta
    · change (∑ i : Fin 6, ((c i).val - 1 : ℤ) * signInt (xor (σ (a i)) (v (a i)))) +
        (∑ j : Fin T.card, signInt (xor (τ (subsetEmbedding T j)) (v (subsetEmbedding T j)))) = 0
      rw [hleft, sum_subsetEmbedding_int T (fun j => signInt (xor (τ j) (v j)))]
      have hs := sum_inter_add_sum_sdiff B A (fun j => signInt (xor (τ j) (v j)))
      rw [inter_comm B A] at hs
      apply hs.trans
      have hi : (∑ i : Fin r, signInt (xor (τ (b i)) (v (b i)))) = 0 := by
        simpa only [hτ] using hsecond
      rw [sum_selectedSet b (fun j => signInt (xor (τ j) (v j)))] at hi
      exact hi

theorem thetaCircuit_canonical_form {m r : ℕ} (l : ThetaLabel m)
    (b : Fin r ↪ Fin m) (τ : Fin r → Bool) :
    ∃ t : ℕ, ∃ a : Fin 56, ∃ e : ThetaCircuitFiber t ↪ Fin m,
      ∃ μ : ThetaCircuitFiber t → Bool,
      thetaCircuitSupport (thetaCircuitRep a) + t = r ∧
      (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep a) →
        embeddedRelation b (fun i => copySign (τ i)) ∈ thetaSpace l) ∧
      ∀ {n : ℕ} (W : Fin m → Fin n → Bool),
        columnEvent (thetaLabelPattern l) W → BalancedCircuitOn b τ W →
        columnEvent (fun v => thetaCircuitPattern (thetaCircuitRep a) t
          (fun j => xor (μ j) (v (e j)))) W := by
  obtain ⟨t, c, e, μ, hcount, hspan, hnorm⟩ := thetaCircuit_normal_form l b τ
  let E := thetaCircuitEquiv c t
  refine ⟨t, thetaCircuitClass c, E.toEmbedding.trans e, fun j => μ (E j), ?_, ?_, ?_⟩
  · rw [thetaCircuitSupport_class]
    exact hcount
  · rintro ⟨ht, hc⟩
    exact hspan ⟨ht, (thetaClass_correct c).2.mp hc⟩
  · intro n W htheta hcircuit j
    apply (thetaCircuitPattern_reindex c t (fun i => xor (μ i) (W (e i) j))).mpr
    apply hnorm _ (htheta j)
    have h := (balancedCircuitOn_iff_columnEvent b τ W).mp hcircuit j
    simpa only [circuit, Nat.not_lt_zero, ite_false, one_mul] using h

end

end FiniteMath.NearFair.Analytic
