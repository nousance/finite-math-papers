module

public import Review.NearFair.Analytic.Circuits

@[expose] public section

/-! # Finite-cube probabilities for actual balanced circuits -/

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov Matrix
open _root_.NearFair
open scoped Classical

noncomputable section

theorem cube_count_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι → Bool) (P : (ι → Bool) → Prop) :
    ((univ : Finset (ι → Bool)).filter (fun x => P (fun i => xor (σ i) (x i)))).card =
      ((univ : Finset (ι → Bool)).filter P).card := by
  have h := columnMass_half_flip σ P
  rw [columnMass_half, columnMass_half] at h
  have hp : (1 / 2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  exact_mod_cast mul_right_cancel₀ hp h

theorem columnMass_flip_le_of_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p h q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hph : p ≤ h) (hqh : 1 - p ≤ h)
    (σ : ι → Bool) (P : (ι → Bool) → Prop)
    (hcard : (((univ : Finset (ι → Bool)).filter P).card : ℝ) ≤ q) :
    columnMass p (fun x => P (fun i => xor (σ i) (x i))) ≤ q * h ^ Fintype.card ι := by
  have hb := columnMass_le_card_mul_pow hp0 hp1 hph hqh
    (fun x => P (fun i => xor (σ i) (x i)))
  rw [cube_count_flip] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hcard
    (pow_nonneg (hp0.trans hph) _))

theorem circuit_columnMass_le {k m : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hph : p ≤ h) (hqh : 1 - p ≤ h)
    (e : Fin k ↪ Fin m) (σ : Fin k → Bool) :
    columnMass p (fun x => circuit k 0 (fun i => xor (σ i) (x (e i)))) ≤
      (((univ : Finset (Fin k → Bool)).filter (circuit k 0)).card : ℝ) * h ^ k := by
  have he := columnMass_embedding p e
    (fun x : Fin k → Bool => circuit k 0 (fun i => xor (σ i) (x i)))
  change columnMass p (fun x => circuit k 0 (fun i => xor (σ i) (x (e i)))) = _ at he
  rw [he]
  let P : (Fin k → Bool) → Prop := fun x => circuit k 0 (fun i => xor (σ i) (x i))
  have hbound := columnMass_le_card_mul_pow hp0 hp1 hph hqh P
  have hc := cube_count_flip σ (circuit k 0)
  have heq : (univ.filter P).card = ((univ : Finset (Fin k → Bool)).filter (circuit k 0)).card := by
    convert hc using 1 <;> congr 1 <;> ext x <;> simp only [mem_filter, P]
  rw [heq] at hbound
  simpa only [Fintype.card_fin] using hbound

theorem balancedCircuitOn_prob_le {k m n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hph : p ≤ h) (hqh : 1 - p ≤ h)
    (e : Fin k ↪ Fin m) (σ : Fin k → Bool) :
    prob (bernMat p (Fin m) (Fin n)) (BalancedCircuitOn e σ) ≤
      ((((univ : Finset (Fin k → Bool)).filter (circuit k 0)).card : ℝ) * h ^ k) ^ n := by
  have he : BalancedCircuitOn (n := n) e σ =
      columnEvent (fun x => circuit k 0 (fun i => xor (σ i) (x (e i)))) := by
    funext W
    exact propext (balancedCircuitOn_iff_columnEvent e σ W)
  rw [he, prob_columnEvent, Fintype.card_fin]
  exact pow_le_pow_left₀ ((isLaw_bernVec hp0 hp1 (Fin m)).prob_nonneg _)
    (circuit_columnMass_le hp0 hp1 hph hqh e σ) n

theorem eight_circuit_count :
    ((univ : Finset (Fin 8 → Bool)).filter (circuit 8 0)).card = 70 := by
  decide

theorem eight_circuit_mass_half : columnMass (1 / 2) (circuit 8 0) = 35 / 128 := by
  rw [columnMass_half, eight_circuit_count]
  norm_num

end

end FiniteMath.NearFair.Analytic
