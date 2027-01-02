module

public import Review.NearFair.NearSparse.Reduction
public import Review.NearFair.NearSparse.Conditioning

@[expose] public section

/-! # A finite row/pair cover for the nearly-two-sparse kernel event -/

namespace NearFair.NearSparse

open Tikhomirov Finset Matrix Compressible TailSmallBall

noncomputable section

def rowVector {n : ℕ} (v : Fin n → Bool) : Fin n → ℝ := fun j => signValue (v j)

/-- No row is a scalar multiple of a distinct row. -/
def Pairless {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  ∀ u v : Fin m, u ≠ v → ∀ c : ℝ, rowVector (W u) ≠ c • rowVector (W v)

def NearlyTwoSparseKernel {m n : ℕ} (κ : ℝ) (W : Fin m → Fin n → Bool) : Prop :=
  ∃ y : Fin m → ℝ, l2norm y = 1 ∧ signAction (fun j i => W i j) y = 0 ∧
    ∃ S : Finset (Fin m), S.card ≤ 2 ∧ l2norm (restrictTo Sᶜ y) ≤ κ

def fixedOne {n : ℕ} (v : Fin n → Bool) : Fin 1 → Fin n → ℝ := fun _ => rowVector v

def fixedPair {n : ℕ} (a b : Fin n → Bool) : Fin 2 → Fin n → ℝ := ![rowVector a, rowVector b]

theorem rowVector_ne_zero {n : ℕ} (hn : 1 ≤ n) (v : Fin n → Bool) : rowVector v ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, by omega⟩
  change signValue (v ⟨0, by omega⟩) = 0 at h0
  rcases signValue_mem (v ⟨0, by omega⟩) with h1 | h1 <;> linarith

theorem fixedOne_independent {n : ℕ} (hn : 1 ≤ n) (v : Fin n → Bool) :
    LinearIndependent ℝ (fixedOne v) :=
  linearIndependent_unique_iff.mpr (rowVector_ne_zero hn v)

theorem fixedPair_independent {m n : ℕ} (hn : 1 ≤ n) (W : Fin m → Fin n → Bool)
    (hW : Pairless W) (u v : Fin m) (huv : u ≠ v) :
    LinearIndependent ℝ (fixedPair (W u) (W v)) := by
  apply linearIndependent_fin2.mpr
  constructor
  · exact rowVector_ne_zero hn (W v)
  · intro a h
    exact hW u v huv a h.symm

theorem kernel_dropRow_augmented {m n : ℕ} (W : Fin (m + 1) → Fin n → Bool)
    (y : Fin (m + 1) → ℝ) (hker : signAction (fun j i => W i j) y = 0)
    (k : Fin (m + 1)) (hyk : y k ≠ 0) :
    AugmentedRelation (signMatrixRect (dropRow k W)) (fixedOne (W k)) := by
  refine ⟨fun i => y (k.succAbove i), fun _ => -y k, ?_, Or.inr ?_⟩
  · funext j
    have h := congrFun hker j
    change (∑ i, signValue (W i j) * y i) = 0 at h
    rw [Fin.sum_univ_succAbove _ k] at h
    have hs : (∑ i : Fin m, signValue (W (k.succAbove i) j) * y (k.succAbove i)) =
        ∑ i : Fin m, y (k.succAbove i) * signValue (W (k.succAbove i) j) :=
      sum_congr rfl fun i _ => mul_comm _ _
    rw [hs] at h
    simp only [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, fixedOne, rowVector]
    change (∑ i, y (k.succAbove i) * signValue (W (k.succAbove i) j)) = -y k * signValue (W k j)
    nlinarith
  · intro h
    have h0 := congrFun h (0 : Fin 1)
    exact hyk (neg_eq_zero.mp h0)

theorem kernel_dropTwo_augmented {m n : ℕ} (W : Fin (m + 2) → Fin n → Bool)
    (y : Fin (m + 2) → ℝ) (hker : signAction (fun j i => W i j) y = 0)
    (k : Fin (m + 2)) (l : Fin (m + 1)) (hyk : y k ≠ 0) :
    AugmentedRelation (signMatrixRect (dropTwo k l W))
      (fixedPair (W k) ((dropRow k W) l)) := by
  refine ⟨fun i => y (k.succAbove (l.succAbove i)), ![-y k, -y (k.succAbove l)], ?_, Or.inr ?_⟩
  · funext j
    have h := congrFun hker j
    change (∑ i, signValue (W i j) * y i) = 0 at h
    rw [Fin.sum_univ_succAbove _ k, Fin.sum_univ_succAbove _ l] at h
    have hs : (∑ i : Fin m, signValue (W (k.succAbove (l.succAbove i)) j) * y (k.succAbove (l.succAbove i))) =
        ∑ i : Fin m, y (k.succAbove (l.succAbove i)) * signValue (W (k.succAbove (l.succAbove i)) j) :=
      sum_congr rfl fun i _ => mul_comm _ _
    rw [hs] at h
    simp only [Fin.sum_univ_two, fixedPair, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, rowVector]
    change (∑ i, y (k.succAbove (l.succAbove i)) * signValue (W (k.succAbove (l.succAbove i)) j)) =
      -y k * signValue (W k j) + -y (k.succAbove l) * signValue (W (k.succAbove l) j)
    nlinarith
  · intro h
    have h0 := congrFun h (0 : Fin 2)
    exact hyk (neg_eq_zero.mp h0)

def RowEvent {m n : ℕ} (k : Fin (m + 1)) (W : Fin (m + 1) → Fin n → Bool) : Prop :=
  W k ∈ nearConstant n ∧ AugmentedRelation (signMatrixRect (dropRow k W)) (fixedOne (W k))

def PairEvent {m n : ℕ} (k : Fin (m + 2)) (l : Fin (m + 1))
    (W : Fin (m + 2) → Fin n → Bool) : Prop :=
  (dropRow k W) l ∈ nearPair (W k) ∧
    LinearIndependent ℝ (fixedPair (W k) ((dropRow k W) l)) ∧
      AugmentedRelation (signMatrixRect (dropTwo k l W)) (fixedPair (W k) ((dropRow k W) l))

theorem near_sparse_cover {p K κ : ℝ} (hK : 1 ≤ K) (hκ : κ ≤ 1 / (200 * K))
    {m n : ℕ} (hn : 1 ≤ n) (W : Fin (m + 2) → Fin n → Bool)
    (hpair : Pairless W) (hnear : NearlyTwoSparseKernel κ W)
    (hW : CenteredNormEvent p K (fun j i => W i j)) :
    (∃ k : Fin (m + 2), RowEvent k W) ∨
      ∃ k : Fin (m + 2), ∃ l : Fin (m + 1), PairEvent k l W := by
  obtain ⟨y, hy, hker, S, hS, ht⟩ := hnear
  obtain ⟨u, v, huv, hyu, hrows⟩ :=
    kernel_sparse_tail_near_family hK hκ (by omega) W hW y hy S hS ht hker
  have hyu0 : y u ≠ 0 := by intro h; rw [h, abs_zero] at hyu; norm_num at hyu
  rcases hrows with hu | ⟨_, hv⟩
  · exact Or.inl ⟨u, hu, kernel_dropRow_augmented W y hker u hyu0⟩
  · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq huv.symm
    refine Or.inr ⟨u, l, ?_, ?_, kernel_dropTwo_augmented W y hker u l hyu0⟩
    · simpa only [dropRow, hl] using hv
    · simpa only [dropRow, hl] using fixedPair_independent hn W hpair u v huv

end

end NearFair.NearSparse
