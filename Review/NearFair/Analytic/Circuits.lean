module

public import Review.NearFair.Analytic.OneRow
public import Review.NearFair.CircuitRank

@[expose] public section

/-! # Shared actual balanced-circuit events

These definitions refer to real linear relations among injectively selected
rows of the actual sign matrix. The column-event equivalence connects them
to the integer finite-cube probabilities used in the label calculations.
-/

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov Matrix
open _root_.NearFair

noncomputable section

def BalancedCircuitOn {k m n : ℕ} (e : Fin k ↪ Fin m) (σ : Fin k → Bool)
    (W : Fin m → Fin n → Bool) : Prop :=
  ∀ j, (∑ i, copySign (σ i) * signMatrixRect W (e i) j) = 0

def HasBalancedCircuit (k : ℕ) {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  ∃ e : Fin k ↪ Fin m, ∃ σ : Fin k → Bool, BalancedCircuitOn e σ W

theorem balancedCircuitOn_iff_columnEvent {k m n : ℕ}
    (e : Fin k ↪ Fin m) (σ : Fin k → Bool) (W : Fin m → Fin n → Bool) :
    BalancedCircuitOn e σ W ↔
      columnEvent (fun x => circuit k 0 (fun i => xor (σ i) (x (e i)))) W := by
  constructor
  · intro h j
    have hz : (∑ i, (if xor (σ i) (W (e i) j) then (1 : ℝ) else -1)) = 0 := by
      simpa only [sign_xor_eq, signMatrixRect] using h j
    have hi : (∑ i, signInt (xor (σ i) (W (e i) j))) = 0 := by
      unfold signInt
      exact_mod_cast hz
    simpa [circuit] using hi
  · intro h j
    have hi : (∑ i, signInt (xor (σ i) (W (e i) j))) = 0 := by
      simpa [circuit] using h j
    have hz : (∑ i, (if xor (σ i) (W (e i) j) then (1 : ℝ) else -1)) = 0 := by
      unfold signInt at hi
      exact_mod_cast hi
    simpa only [sign_xor_eq, signMatrixRect] using hz

theorem hasBalancedCircuit_of_row_restriction {k r m n : ℕ}
    (f : Fin r ↪ Fin m) (W : Fin m → Fin n → Bool)
    (h : HasBalancedCircuit k (fun i => W (f i))) : HasBalancedCircuit k W := by
  obtain ⟨e, σ, he⟩ := h
  exact ⟨e.trans f, σ, he⟩

theorem noBalancedCircuit_row_restriction {k r m n : ℕ}
    (f : Fin r ↪ Fin m) (W : Fin m → Fin n → Bool) (h : ¬HasBalancedCircuit k W) :
    ¬HasBalancedCircuit k (fun i => W (f i)) :=
  fun h' => h (hasBalancedCircuit_of_row_restriction f W h')

theorem balancedCircuitOn_of_oriented {r m n : ℕ}
    (e : Fin (r + 1) ↪ Fin m) (σ : Fin r → Bool) (W : Fin m → Fin n → Bool)
    (h : columnEvent (fun x => orientedCircuit r σ (fun i => x (e i))) W) :
    BalancedCircuitOn e (Fin.cons false σ) W := by
  exact (balancedCircuitOn_iff_columnEvent e (Fin.cons false σ) W).mpr h

end

end FiniteMath.NearFair.Analytic
