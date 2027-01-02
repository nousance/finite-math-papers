module

public import Review.NearFair.CircuitDeletion
public import Review.NearFair.CircuitExclusions
public import Review.NearFair.Analytic.CircuitClassification
public import Review.NearFair.ZeroPatterns

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Matrix Finset
open _root_.NearFair
open scoped Classical

noncomputable section

theorem noProportionalRows_of_no_two_circuit {m n : ℕ} (hn : 0 < n)
    (W : Fin m → Fin n → Bool) (hno : ¬HasBalancedCircuit 2 W) :
    NoProportionalRows (signMatrixRect W) := by
  apply (noProportionalRows_iff_no_copy hn W).mpr
  intro i j hij s hs
  let e : Fin 2 ↪ Fin m := ⟨![i, j], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩
  have hrow := signMatrix_rows_proportional_of_xor W s i j hs
  apply hno
  refine ⟨e, ![s, true], ?_⟩
  intro k
  have hk := congrFun hrow k
  change signReal (W j k) = copySign s * signReal (W i k) at hk
  change copySign s * signReal (W i k) + (copySign true * signReal (W j k) + 0) = 0
  norm_num only [copySign, ite_true] at hk ⊢
  linarith only [hk]

theorem noShortRows_iff_circuits {m n : ℕ} (hn : 0 < n) (K : Finset ℕ)
    (W : Fin m → Fin n → Bool) :
    NoShortRows K W ↔ ∀ r ∈ insert 2 K, ¬HasBalancedCircuit r W := by
  constructor
  · intro h r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact noBalancedCircuit_two W h.1
    · exact h.2 r hr
  · intro h
    exact ⟨noProportionalRows_of_no_two_circuit hn W (h 2 (mem_insert_self _ _)),
      fun r hr => h r (mem_insert_of_mem hr)⟩

theorem rank_defect_dropRow_lift {m n : ℕ} (W : Fin (m + 1) → Fin n → Bool)
    (k : Fin (m + 1)) (h : (signMatrixRect (dropRow k W)).rank + 1 ≤ m) :
    (signMatrixRect W).rank + 1 ≤ m + 1 := by
  by_contra hbad
  have hrle := (signMatrixRect W).rank_le_card_height
  simp only [Fintype.card_fin] at hrle
  have hfull : (signMatrixRect W).rank = m + 1 := by omega
  have hsurj : Function.Surjective (signMatrixRect W).mulVec :=
    mulVec_surjective_iff_rank_eq_card.mpr (by simpa only [Fintype.card_fin] using hfull)
  have hs : Function.Surjective (signMatrixRect (dropRow k W)).mulVec := by
    intro y
    obtain ⟨x, hx⟩ := hsurj (Fin.insertNth k 0 y)
    refine ⟨x, ?_⟩
    funext i
    have hi := congrFun hx (k.succAbove i)
    change (signMatrixRect W *ᵥ x) (k.succAbove i) = y i
    exact (Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) => ℝ) k 0 y i) ▸ hi
  have hsub := mulVec_surjective_iff_rank_eq_card.mp hs
  simp only [Fintype.card_fin] at hsub
  omega

def removeAvoidingEmbedding {r m : ℕ} (k : Fin (m + 1)) (b : Fin r ↪ Fin (m + 1))
    (h : ∀ i, b i ≠ k) : Fin r ↪ Fin m where
  toFun i := (finSuccAboveEquiv k).symm ⟨b i, h i⟩
  inj' := by
    intro i j hij
    apply b.injective
    have he := congrArg (finSuccAboveEquiv k) hij
    simp only [Equiv.apply_symm_apply] at he
    exact congrArg Subtype.val he

theorem removeAvoidingEmbedding_apply {r m : ℕ} (k : Fin (m + 1))
    (b : Fin r ↪ Fin (m + 1)) (h : ∀ i, b i ≠ k) (i : Fin r) :
    k.succAbove (removeAvoidingEmbedding k b h i) = b i :=
  congrArg Subtype.val ((finSuccAboveEquiv k).apply_symm_apply ⟨b i, h i⟩)

theorem balancedCircuit_dropRow_of_avoids {r m n : ℕ} (k : Fin (m + 1))
    (b : Fin r ↪ Fin (m + 1)) (σ : Fin r → Bool) (h : ∀ i, b i ≠ k)
    (W : Fin (m + 1) → Fin n → Bool) (hW : BalancedCircuitOn b σ W) :
    HasBalancedCircuit r (dropRow k W) := by
  refine ⟨removeAvoidingEmbedding k b h, σ, ?_⟩
  intro j
  change (∑ i, copySign (σ i) * signMatrixRect W
    (k.succAbove (removeAvoidingEmbedding k b h i)) j) = 0
  simpa only [removeAvoidingEmbedding_apply] using hW j

end

end FiniteMath.NearFair.Analytic
