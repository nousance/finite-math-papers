module

public import Review.NearFair.Analytic.CircuitPairNormalForm
public import Review.NearFair.Analytic.CircuitProbabilities

@[expose] public section

/-! # Two distinct four-circuits under the actual biased matrix law -/

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov Matrix
open _root_.NearFair
open scoped Classical

noncomputable section

theorem sign_eq_of_flipped_pair (a b s x y : Bool)
    (h : xor a x = xor s (xor b y)) :
    signReal x = copySign (xor a (xor s b)) * signReal y := by
  cases a <;> cases b <;> cases s <;> cases x <;> cases y <;>
    simp_all [signReal, copySign]

theorem forcedSignedPair_disallowed {m n : ℕ}
    (e : Fin 8 ↪ Fin m) (μ : Fin 8 → Bool) (P : (Fin 8 → Bool) → Prop)
    (hP : ForcedSignedPair P) (W : Fin m → Fin n → Bool)
    (hp : NoProportionalRows (signMatrixRect W))
    (hcols : ∀ j, P (fun i => xor (μ i) (W (e i) j))) : False := by
  obtain ⟨i, j, hij, s, hs⟩ := hP
  apply hp (e i) (e j) (e.injective.ne hij) (copySign (xor (μ i) (xor s (μ j))))
  funext l
  have hb := hs (fun t => xor (μ t) (W (e t) l)) (hcols l)
  exact sign_eq_of_flipped_pair (μ i) (μ j) s (W (e i) l) (W (e j) l) hb

theorem pairless_canonical_probability {m n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hph : p ≤ h) (hqh : 1 - p ≤ h)
    (e : Fin 8 ↪ Fin m) (μ : Fin 8 → Bool) (c : Fin 4 → Fin 3)
    (hneg : c ≠ fun _ => 0) (hpos : c ≠ fun _ => 2) :
    prob (bernMat p (Fin m) (Fin n))
      (fun W => NoProportionalRows (signMatrixRect W) ∧
        columnEvent (fun v => canonicalCircuitPair c (fun i => xor (μ i) (v (e i)))) W) ≤
      (40 * h ^ 8) ^ n := by
  have hlaw := isLaw_bernMat hp0 hp1 (Fin m) (Fin n)
  have hh : 0 ≤ h := hp0.trans hph
  rcases canonicalCircuitPair_bound c hneg hpos with hcard | hforce
  · have hcR : (((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair c)).card : ℝ) ≤ 40 :=
      Nat.cast_le.mpr hcard
    have hcol := columnMass_flip_le_of_card hp0 hp1 hph hqh μ (canonicalCircuitPair c)
      (q := 40) (by
        convert hcR using 1
        congr 1
        congr 1
        ext x
        simp only [mem_filter])
    have he := columnMass_embedding p e
      (fun x => canonicalCircuitPair c (fun i => xor (μ i) (x i)))
    change columnMass p (fun v => canonicalCircuitPair c (fun i => xor (μ i) (v (e i)))) = _ at he
    have hm := prob_mono hlaw.nonneg
      (fun W (hW : NoProportionalRows (signMatrixRect W) ∧
        columnEvent (fun v => canonicalCircuitPair c (fun i => xor (μ i) (v (e i)))) W) => hW.2)
    rw [prob_columnEvent, Fintype.card_fin, he] at hm
    exact hm.trans (pow_le_pow_left₀ ((isLaw_bernVec hp0 hp1 (Fin 8)).prob_nonneg _)
      (by simpa only [Fintype.card_fin, columnMass] using hcol) n)
  · have hm := prob_mono hlaw.nonneg
      (fun W (hW : NoProportionalRows (signMatrixRect W) ∧
        columnEvent (fun v => canonicalCircuitPair c (fun i => xor (μ i) (v (e i)))) W) =>
        forcedSignedPair_disallowed e μ (canonicalCircuitPair c) hforce W hW.1 hW.2)
    have hz : prob (bernMat p (Fin m) (Fin n)) (fun _ => False) = 0 := by simp [prob, ind]
    rw [hz] at hm
    exact hm.trans (by positivity)

theorem pairCoefficients_ne_constant_of_support_ne {m : ℕ}
    (a : Fin 4 ↪ Fin m) (B : Finset (Fin m)) (hB : B.card = 4)
    (hab : selectedSet a ≠ B) (σ τ : Fin m → Bool) (r : Fin 3) (hr : r ≠ 1) :
    pairCoefficients a B σ τ ≠ fun _ => r := by
  intro hc
  have hs : selectedSet a ⊆ B := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := mem_map.mp hj
    by_contra hi
    have hz := (pairCoefficient_zero_iff a B σ τ i).mpr hi
    rw [hc] at hz
    exact hr hz
  apply hab
  exact eq_of_subset_of_card_le hs (by simp [selectedSet, hB])

/-- Two four-circuits with distinct row supports, restricted to matrices with
no proportional row pair. This is the exact estimate used after deleting a
row of the first circuit in the square corank-two remainder. -/
theorem two_circuits_pairless_probability {m n : ℕ} (hm : 8 ≤ m) {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hph : p ≤ h) (hqh : 1 - p ≤ h)
    (a b : Fin 4 ↪ Fin m) (σ₀ τ₀ : Fin 4 → Bool)
    (hab : selectedSet a ≠ selectedSet b) :
    prob (bernMat p (Fin m) (Fin n))
      (fun W => BalancedCircuitOn a σ₀ W ∧ BalancedCircuitOn b τ₀ W ∧
        NoProportionalRows (signMatrixRect W)) ≤
      ((5 / 32 : ℝ) * (2 * h) ^ 8) ^ n := by
  let B := selectedSet b
  let σ := Function.extend a σ₀ (fun _ => false)
  let τ := Function.extend b τ₀ (fun _ => false)
  have hσ (i : Fin 4) : σ (a i) = σ₀ i := a.injective.extend_apply σ₀ (fun _ => false) i
  have hτ (i : Fin 4) : τ (b i) = τ₀ i := b.injective.extend_apply τ₀ (fun _ => false) i
  have hB : B.card = 4 := by simp [B, selectedSet]
  obtain ⟨e, μ, hnorm⟩ := exists_circuit_pair_normal_form hm a B hB σ τ
  let c := pairCoefficients a B σ τ
  have hneg : c ≠ fun _ => 0 :=
    pairCoefficients_ne_constant_of_support_ne a B hB hab σ τ 0 (by decide)
  have hpos : c ≠ fun _ => 2 :=
    pairCoefficients_ne_constant_of_support_ne a B hB hab σ τ 2 (by decide)
  have hcover (W : Fin m → Fin n → Bool)
      (hW : BalancedCircuitOn a σ₀ W ∧ BalancedCircuitOn b τ₀ W ∧
        NoProportionalRows (signMatrixRect W)) :
      NoProportionalRows (signMatrixRect W) ∧
        columnEvent (fun v => canonicalCircuitPair c (fun i => xor (μ i) (v (e i)))) W := by
    refine ⟨hW.2.2, ?_⟩
    intro j
    apply hnorm (fun i => W i j)
    · have h := (balancedCircuitOn_iff_columnEvent a σ₀ W).mp hW.1 j
      simpa only [circuit, Nat.not_lt_zero, ite_false, one_mul, hσ] using h
    · have h := (balancedCircuitOn_iff_columnEvent b τ₀ W).mp hW.2.1 j
      have hi : (∑ i : Fin 4, signInt (xor (τ (b i)) (W (b i) j))) = 0 := by
        simpa only [circuit, Nat.not_lt_zero, ite_false, one_mul, hτ] using h
      rw [sum_selectedSet b (fun l => signInt (xor (τ l) (W l j)))] at hi
      exact hi
  have hbound := (prob_mono (isLaw_bernMat hp0 hp1 (Fin m) (Fin n)).nonneg hcover).trans
    (pairless_canonical_probability hp0 hp1 hph hqh e μ c hneg hpos)
  have heq : (40 : ℝ) * h ^ 8 = (5 / 32 : ℝ) * (2 * h) ^ 8 := by ring
  simpa only [heq] using hbound

end

end FiniteMath.NearFair.Analytic
