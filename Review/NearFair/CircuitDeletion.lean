module

public import Review.NearFair.Analytic.Circuits
public import Review.NearFair.CorankTwoStructureProbability

@[expose] public section

/-!
# Deleting a row with a prescribed linear relation

Conditioning on the retained matrix, a nonzero pivot coefficient determines
the missing sign row uniquely. Its full row probability is at most `h^n`.
The remaining event is arbitrary and is evaluated on the actual retained
matrix; the estimate therefore multiplies a rectangular remainder.
-/

namespace NearFair

open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic

noncomputable section

theorem relation_insertRow_subsingleton {m n : ℕ} (a : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) (ha : a k ≠ 0) (W : Fin m → Fin n → Bool) :
    Set.Subsingleton {v : Fin n → Bool |
      a ᵥ* signMatrixRect (Fin.insertNth k v W) = 0} := by
  intro v hv u hu
  funext j
  have hvj := congrFun hv j
  have huj := congrFun hu j
  change (∑ i, a i * (if Fin.insertNth (α := fun _ => Fin n → Bool) k v W i j then (1 : ℝ) else -1)) = 0 at hvj
  change (∑ i, a i * (if Fin.insertNth (α := fun _ => Fin n → Bool) k u W i j then (1 : ℝ) else -1)) = 0 at huj
  rw [Fin.sum_univ_succAbove _ k] at hvj huj
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hvj huj
  have he : (if v j then (1 : ℝ) else -1) = (if u j then (1 : ℝ) else -1) :=
    mul_left_cancel₀ ha (by linarith only [hvj, huj])
  cases hv' : v j <;> cases hu' : u j <;> simp_all <;> norm_num at he

theorem prob_prescribed_relation_le {m n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (a : Fin (m + 1) → ℝ) (k : Fin (m + 1)) (ha : a k ≠ 0)
    (W : Fin m → Fin n → Bool) :
    prob (bernVec p (Fin n))
      (fun v => a ᵥ* signMatrixRect (Fin.insertNth k v W) = 0) ≤ h ^ n := by
  apply prob_le_atom_of_subsingleton _ _ (pow_nonneg hh n)
  · intro v
    simpa only [Fintype.card_fin] using bernVec_le_pow hp0 hp1 hp hpc v
  · intro x y hx hy
    exact relation_insertRow_subsingleton a k ha W hx hy

theorem prob_relation_dropRow_and_le {m n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (a : Fin (m + 1) → ℝ) (k : Fin (m + 1)) (ha : a k ≠ 0)
    (H : (Fin m → Fin n → Bool) → Prop) :
    prob (bernMat p (Fin (m + 1)) (Fin n))
      (fun W => H (dropRow k W) ∧ a ᵥ* signMatrixRect W = 0) ≤
        h ^ n * prob (bernMat p (Fin m) (Fin n)) H := by
  have hc := prob_dropRow_and_le hp0 hp1 k H
    (fun W v => a ᵥ* signMatrixRect (Fin.insertNth k v W) = 0)
    (fun W _ => prob_prescribed_relation_le hp0 hp1 hh hp hpc a k ha W)
  have he (W : Fin (m + 1) → Fin n → Bool) : Fin.insertNth k (W k) (dropRow k W) = W :=
    Fin.insertNth_self_removeNth k W
  simpa only [he] using hc

theorem balancedCircuitOn_iff_vecMul {r m n : ℕ} (e : Fin r ↪ Fin m)
    (σ : Fin r → Bool) (W : Fin m → Fin n → Bool) :
    BalancedCircuitOn e σ W ↔
      embeddedRelation e (fun i => copySign (σ i)) ᵥ* signMatrixRect W = 0 := by
  rw [embeddedRelation_vecMul]
  constructor
  · intro h
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h j
  · intro h j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun h j

theorem balancedCircuit_drop_rank {r m n : ℕ} (e : Fin (r + 1) ↪ Fin (m + 1))
    (σ : Fin (r + 1) → Bool) (W : Fin (m + 1) → Fin n → Bool)
    (hW : BalancedCircuitOn e σ W) :
    (signMatrixRect (dropRow (e 0) W)).rank = (signMatrixRect W).rank := by
  let a := embeddedRelation e (fun i => copySign (σ i))
  have ha : a (e 0) ≠ 0 := by
    dsimp [a]
    rw [embeddedRelation_apply]
    exact copySign_ne_zero _
  have hrel : a ᵥ* signMatrixRect W = 0 := (balancedCircuitOn_iff_vecMul e σ W).mp hW
  have hker := dropRow_kernel_iff W a hrel ha
  apply UniformCorank.rank_eq_of_ker_mulVecLin_eq (signMatrixRect W)
    (signMatrixRect (dropRow (e 0) W))
  ext x
  exact hker x

theorem prob_circuit_dropRow_and_le {r m n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (e : Fin (r + 1) ↪ Fin (m + 1)) (σ : Fin (r + 1) → Bool)
    (H : (Fin m → Fin n → Bool) → Prop) :
    prob (bernMat p (Fin (m + 1)) (Fin n))
      (fun W => H (dropRow (e 0) W) ∧ BalancedCircuitOn e σ W) ≤
        h ^ n * prob (bernMat p (Fin m) (Fin n)) H := by
  have ha : embeddedRelation e (fun i => copySign (σ i)) (e 0) ≠ 0 := by
    rw [embeddedRelation_apply]
    exact copySign_ne_zero _
  have he := prob_congr (bernMat p (Fin (m + 1)) (Fin n))
    (fun W => and_congr_right (fun (_ : H (dropRow (e 0) W)) => balancedCircuitOn_iff_vecMul e σ W))
  rw [he]
  exact prob_relation_dropRow_and_le hp0 hp1 hh hp hpc _ _ ha H

def CircuitReduction (r : ℕ) {m n : ℕ}
    (H : (Fin m → Fin n → Bool) → Prop) (W : Fin (m + 1) → Fin n → Bool) : Prop :=
  ∃ e : Fin (r + 1) ↪ Fin (m + 1), ∃ σ : Fin (r + 1) → Bool,
    H (dropRow (e 0) W) ∧ BalancedCircuitOn e σ W

theorem prob_circuitReduction_le {r m n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (H : (Fin m → Fin n → Bool) → Prop) :
    prob (bernMat p (Fin (m + 1)) (Fin n)) (CircuitReduction r H) ≤
      (2 * ((m : ℝ) + 1)) ^ (r + 1) * h ^ n *
        prob (bernMat p (Fin m) (Fin n)) H := by
  classical
  let L := (Fin (r + 1) ↪ Fin (m + 1)) × (Fin (r + 1) → Bool)
  let E : L → (Fin (m + 1) → Fin n → Bool) → Prop :=
    fun l W => H (dropRow (l.1 0) W) ∧ BalancedCircuitOn l.1 l.2 W
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin n)
  have hcover : ∀ W, CircuitReduction r H W → ∃ l ∈ (univ : Finset L), E l W := by
    rintro W ⟨e, σ, h⟩
    exact ⟨(e, σ), mem_univ _, h⟩
  have hUnion := (prob_mono hlaw.nonneg hcover).trans (prob_exists_le hlaw.nonneg univ E)
  have hb (l : L) := prob_circuit_dropRow_and_le hp0 hp1 hh hp hpc l.1 l.2 H
  have hs := hUnion.trans (sum_le_sum (fun l _ => hb l))
  have hcard : Fintype.card (Fin (r + 1) ↪ Fin (m + 1)) ≤ (m + 1) ^ (r + 1) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective (fun e : Fin (r + 1) ↪ Fin (m + 1) => (e : Fin (r + 1) → Fin (m + 1)))
        Function.Embedding.coe_injective
  have hcardR : (Fintype.card L : ℝ) ≤ (2 * ((m : ℝ) + 1)) ^ (r + 1) := by
    have hc : Fintype.card L ≤ (2 * (m + 1)) ^ (r + 1) := by
      change Fintype.card ((Fin (r + 1) ↪ Fin (m + 1)) × (Fin (r + 1) → Bool)) ≤ _
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, mul_pow]
      nlinarith only [Nat.mul_le_mul_right (2 ^ (r + 1)) hcard]
    exact_mod_cast hc
  simp only [sum_const, card_univ, nsmul_eq_mul] at hs
  calc
    _ ≤ (Fintype.card L : ℝ) * (h ^ n * prob (bernMat p (Fin m) (Fin n)) H) := hs
    _ ≤ (2 * ((m : ℝ) + 1)) ^ (r + 1) *
        (h ^ n * prob (bernMat p (Fin m) (Fin n)) H) :=
      mul_le_mul_of_nonneg_right hcardR
        (mul_nonneg (pow_nonneg hh _) ((isLaw_bernMat hp0 hp1 _ _).prob_nonneg H))
    _ = _ := by ring

end

end NearFair
