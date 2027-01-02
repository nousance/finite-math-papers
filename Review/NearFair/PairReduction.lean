module

public import Review.NearFair.CircuitCover
public import Review.NearFair.CorankTwoStructureProbability
public import Review.NearFair.CircuitExclusions

@[expose] public section

/-! # Pair deletion with arbitrary retained circuit exclusions -/

namespace NearFair
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
open scoped Classical
noncomputable section

def PairReduction {m n : ℕ} (H : (Fin m → Fin n → Bool) → Prop)
    (W : Fin (m + 1) → Fin n → Bool) : Prop :=
  ∃ k : Fin (m + 1), ∃ i : Fin m, ∃ s : Bool,
    SignedCopy W (k.succAbove i) k s ∧ H (dropRow k W)

theorem prob_pairReduction_le {m n : ℕ} {p h : ℝ}
    (H : (Fin m → Fin n → Bool) → Prop)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    prob (bernMat p (Fin (m + 1)) (Fin n)) (PairReduction H) ≤
      2 * ((m : ℝ) + 1) * m * h ^ n *
        prob (bernMat p (Fin m) (Fin n)) H := by
  let E : (Fin (m + 1) × Fin m × Bool) → (Fin (m + 1) → Fin n → Bool) → Prop :=
    fun l A => H (dropRow l.1 A) ∧ SignedCopy A (l.1.succAbove l.2.1) l.1 l.2.2
  have hb (l : Fin (m + 1) × Fin m × Bool) :
      prob (bernMat p (Fin (m + 1)) (Fin n)) (E l) ≤
        h ^ n * prob (bernMat p (Fin m) (Fin n)) H := by
    exact prob_dropRow_and_le hp0 hp1 l.1 H
      (fun W v => ∀ j, v j = xor l.2.2 (W l.2.1 j))
      (fun W _ => prob_prescribed_copy_le hp0 hp1 hh hp hpc (W l.2.1) l.2.2)
  have hcover : ∀ A, (PairReduction H) A →
      ∃ l ∈ (univ : Finset (Fin (m + 1) × Fin m × Bool)), E l A := by
    rintro A ⟨k, i, s, hs, hret⟩
    exact ⟨(k, i, s), mem_univ _, hret, hs⟩
  have hu := (prob_mono (isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin n)).nonneg hcover).trans
    (prob_exists_le (isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin n)).nonneg univ E)
  have hs := sum_le_sum (fun l (_ : l ∈ (univ : Finset (Fin (m + 1) × Fin m × Bool))) => hb l)
  refine hu.trans (hs.trans_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

theorem pairReduction_of_unstructured {m n : ℕ} (hn : 0 < n)
    (K : Finset ℕ) (hK : ∀ k ∈ K, 0 < k) (W : Fin (m + 1) → Fin n → Bool)
    (hrank : (signMatrixRect W).rank + 2 ≤ m + 1) (hpair : HasRowPair W)
    (hcopy : ¬∃ l : Copy2Label (m + 1), columnEvent (copy2Pattern l) W)
    (hcircuits : ∀ r : ℕ, r + 1 ∈ K → ¬HasCopyCircuit r W) :
    PairReduction (RankDefectWith 1 (NoShortRows K)) W := by
  obtain ⟨s, a, hs⟩ := rowPair_has_canonical_support W hpair
  let i := selectedRows s 0
  let j := selectedRows s 1
  have hij : i ≠ j := (selectedRows s).injective.ne (by decide)
  obtain ⟨i', hi'⟩ := (finSuccAboveEquiv j).surjective ⟨i, hij⟩
  have he : j.succAbove i' = i := congrArg Subtype.val hi'
  refine ⟨j, i', a, ?_, ?_, ?_, ?_⟩
  · simpa only [he] using hs
  · rw [drop_copy_rank_eq W i j hij a hs]
    omega
  · exact drop_copy_pairless hn W i j hij a hs hcopy
  · intro k hk hc
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have h := hK k hk; omega : k ≠ 0)
    exact hcircuits r hk (copy_and_deleted_circuit_has_label W s a hs hc)

end

end NearFair
