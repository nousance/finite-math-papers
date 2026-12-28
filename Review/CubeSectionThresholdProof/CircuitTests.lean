module

public import Review.CubeSectionThresholdProof.Adders

@[expose] public section

/-! # The tests of an encoded system, by circuits

For a string `z` of `m (k+2) L` bits, `blk z j l` is the block of the `L` digits of `c_{j,l}`. With
`L ≥ 1` every digit of its sign extension is an input bit. Circuits of bounded depth and polynomial
size decide: whether `c_{j,l}` is nonzero (an OR of its digits); whether the set of variables with a
nonzero coefficient in test `j` is a given set `Y` (`Supp`); and whether test `j` passes at the
assignment that is one exactly on a set `Y'` of at most `w` variables (`TPred`), by the sum of at most
`w + 1` numbers and two comparisons. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionThresholds.Thr

open Finset
open scoped Classical

variable {k m L N : ℕ}

/-- The position of digit `i` of `c_{j,l}`. -/
def pos (j : Fin m) (l : Fin (k+2)) (i : Fin L) : Fin (m * (k+2) * L) :=
  finProdFinEquiv (finProdFinEquiv (j, l), i)

/-- The digits of `c_{j,l}`. -/
def blk (z : Fin (m * (k+2) * L) → Bool) (j : Fin m) (l : Fin (k+2)) : Fin L → Bool :=
  fun i => z (pos j l i)

theorem coeff_eq (z : Fin (m * (k+2) * L) → Bool) (j : Fin m) (l : Fin (k+2)) :
    coeff z j l = twos (blk z j l) := rfl

/-- The index of the coefficient of variable `v`. -/
def var (v : Fin k) : Fin (k+2) := ⟨v + 1, by omega⟩

theorem decides_ext (hL : 1 ≤ L) (j : Fin m) (l : Fin (k+2)) (p : ℕ) :
    Decides N 0 0 (fun z : Fin (m * (k+2) * L) → Bool => ext (blk z j l) p = true) := by
  by_cases hp : p < L
  · exact (decides_input (pos j l ⟨p, hp⟩)).congr fun z => by simp [ext, hp, blk]
  · exact (decides_input (pos j l ⟨L - 1, by omega⟩)).congr fun z => by
      simp [ext, hp, blk, show 0 < L by omega]

theorem coeff_ne_zero_iff (hL : 1 ≤ L) (z : Fin (m * (k+2) * L) → Bool) (j : Fin m) (l : Fin (k+2)) :
    coeff z j l ≠ 0 ↔ ∃ i ∈ (univ : Finset (Fin L)), z (pos j l i) = true := by
  rw [coeff_eq, Ne, twos_eq_zero hL]
  simp [blk]

theorem decides_ne_zero (hN : 2 ≤ N) (hL : 1 ≤ L) (hLN : L ≤ N) (j : Fin m) (l : Fin (k+2)) :
    Decides N 1 2 (fun z : Fin (m * (k+2) * L) → Bool => coeff z j l ≠ 0) := by
  have := decides_any hN (c := 1) (univ : Finset (Fin L)) (by simpa using hLN)
    (P := fun i z => z (pos j l i) = true) fun i _ => decides_input _
  exact (this.mono (by omega) (by omega) (by omega)).congr fun z => (coeff_ne_zero_iff hL z j l).symm

/-- The variables with a nonzero coefficient in test `j` are those of `Y`. -/
def Supp (z : Fin (m * (k+2) * L) → Bool) (j : Fin m) (Y : Finset (Fin k)) : Prop :=
  ∀ v ∈ (univ : Finset (Fin k)), (coeff z j (var v) ≠ 0 ↔ v ∈ Y)

theorem decides_supp (hN : 2 ≤ N) (hL : 1 ≤ L) (hLN : L ≤ N) (hkN : k ≤ N) (j : Fin m)
    (Y : Finset (Fin k)) : Decides N 3 5 (fun z : Fin (m * (k+2) * L) → Bool => Supp z j Y) := by
  have h1 : ∀ v ∈ (univ : Finset (Fin k)), Decides N 2 3 (fun z : Fin (m * (k+2) * L) → Bool =>
      if v ∈ Y then coeff z j (var v) ≠ 0 else ¬ coeff z j (var v) ≠ 0) := fun v _ =>
    decides_ite _ (fun _ => (decides_ne_zero hN hL hLN j _).mono (by omega) (by omega) (by omega))
      (fun _ => (decides_ne_zero hN hL hLN j _).not hN)
  have := decides_all hN (c := 1) univ (by simpa using hkN) h1
  refine (this.mono (by omega) (by omega) (by omega)).congr fun z => ?_
  unfold Supp
  refine forall₂_congr fun v _ => ?_
  by_cases hv : v ∈ Y <;> simp [hv]

/-- Test `j` passes at the assignment that is one exactly on `Y'`. -/
def TPred (z : Fin (m * (k+2) * L) → Bool) (j : Fin m) (Y' : Finset (Fin k)) : Prop :=
  coeff z j 0 + ∑ v ∈ Y', coeff z j (var v) = 0 ∨
    coeff z j 0 + ∑ v ∈ Y', coeff z j (var v) = coeff z j (Fin.last (k+1))

/-- The indices of the summands of `TPred`. -/
def lst (Y' : Finset (Fin k)) : List (Fin (k+2)) := 0 :: Y'.toList.map var

theorem sum_lst (z : Fin (m * (k+2) * L) → Bool) (j : Fin m) (Y' : Finset (Fin k)) :
    coeff z j 0 + ∑ v ∈ Y', coeff z j (var v) = (((lst Y').map (blk z j)).map twos).sum := by
  simp only [lst, List.map_cons, List.map_map, List.sum_cons]
  rw [Finset.sum_map_toList]
  rfl

theorem tpred_iff (hL : 1 ≤ L) {L' : ℕ} (z : Fin (m * (k+2) * L) → Bool) (j : Fin m)
    (Y' : Finset (Fin k)) (hL' : L + #Y' + 2 ≤ L') :
    TPred z j Y' ↔
      (∀ i ∈ range L', sumBits ((lst Y').map fun t => ext (blk z j t)) i = false) ∨
      (∀ i ∈ range L', sumBits ((lst Y').map fun t => ext (blk z j t)) i =
        ext (blk z j (Fin.last (k+1))) i) := by
  have hlen : L + ((lst Y').map (blk z j)).length + 1 ≤ L' := by simp [lst]; omega
  have e1 := sum_eq_iff hL _ (fun _ => false) hlen
  have e2 := sum_eq_iff hL _ (blk z j (Fin.last (k+1))) hlen
  simp only [twos_zero, ext_zero, List.map_map, Function.comp_def] at e1 e2
  unfold TPred
  rw [sum_lst, coeff_eq z j (Fin.last (k+1))]
  simp only [List.map_map, Function.comp_def]
  exact or_congr e1 e2

theorem decides_tpred (hN : 2 ≤ N) (hL : 1 ≤ L) {c L' : ℕ} (hL'N : L' ≤ N ^ c) (j : Fin m)
    (Y' : Finset (Fin k)) (hL' : L + #Y' + 2 ≤ L') :
    Decides N (8 * #Y' + 14) ((2 * c + 17) * (#Y' + 1) + c + 11)
      (fun z : Fin (m * (k+2) * L) → Bool => TPred z j Y') := by
  have hN1 : 1 ≤ N := by omega
  have hX : ∀ t ∈ lst Y', ∀ p < L', Decides N 1 1
      (fun z : Fin (m * (k+2) * L) → Bool => ext (blk z j t) p = true) :=
    fun t _ p _ => (decides_ext hL j t p).mono hN1 (by omega) (by omega)
  have hS := decides_sumBits hN (le_refl 1) (le_refl 1) hL'N (fun t z => ext (blk z j t)) (lst Y') hX
  have hlen : (lst Y').length = #Y' + 1 := by simp [lst]
  rw [hlen] at hS
  have hZ : ∀ p < L', Decides N (1 + 8 * (#Y' + 1)) (1 + (2 * c + 17) * (#Y' + 1))
      (fun _ : Fin (m * (k+2) * L) → Bool => false = true) := fun p _ =>
    ((decides_false hN1).mono hN1 (by omega) (by omega)).congr fun z => by simp
  have hU : ∀ p < L', Decides N (1 + 8 * (#Y' + 1)) (1 + (2 * c + 17) * (#Y' + 1))
      (fun z : Fin (m * (k+2) * L) → Bool => ext (blk z j (Fin.last (k+1))) p = true) := fun p _ =>
    (decides_ext hL j _ p).mono hN1 (by omega) (by omega)
  have d1 := decides_bitsEq hN hL'N
    (S := fun z => sumBits ((lst Y').map fun t => ext (blk z j t))) (U := fun _ _ => false) hS hZ
  have d2 := decides_bitsEq hN hL'N
    (S := fun z => sumBits ((lst Y').map fun t => ext (blk z j t)))
    (U := fun z => ext (blk z j (Fin.last (k+1)))) hS hU
  have := d1.or hN d2
  exact (this.mono hN1 (by omega) (by omega)).congr fun z => (tpred_iff hL z j Y' (by omega)).symm

/-- The variables of `Y` at which `γ` is one. -/
def ones (Y : Finset (Fin k)) (γ : Y → Bool) : Finset (Fin k) :=
  univ.filter fun v => ∃ h : v ∈ Y, γ ⟨v, h⟩ = true

theorem card_ones (Y : Finset (Fin k)) (γ : Y → Bool) : #(ones Y γ) ≤ #Y := by
  refine card_le_card fun v hv => ?_
  simp only [ones, mem_filter, mem_univ, true_and] at hv
  exact hv.1

/-- The tests of the string pass at `x`. -/
def IntPass (z : Fin (m * (k+2) * L) → Bool) (j : Fin m) (x : Fin k → Bool) : Prop :=
  coeff z j 0 + ∑ i : Fin k, coeff z j ⟨i + 1, by omega⟩ * (x i).toNat = 0 ∨
    coeff z j 0 + ∑ i : Fin k, coeff z j ⟨i + 1, by omega⟩ * (x i).toNat = coeff z j (Fin.last (k+1))

/-- If the variables of test `j` are those of `Y`, the test passes at `x` exactly when it passes at
the assignment that is one on the variables of `Y` where `x` is one. -/
theorem intPass_iff {z : Fin (m * (k+2) * L) → Bool} {j : Fin m} {Y : Finset (Fin k)}
    (hS : Supp z j Y) (x : Fin k → Bool) :
    IntPass z j x ↔ TPred z j (ones Y fun v => x v) := by
  have hsum : ∑ i : Fin k, coeff z j ⟨i + 1, by omega⟩ * ((x i).toNat : ℤ) =
      ∑ v ∈ ones Y (fun v => x v), coeff z j (var v) := by
    rw [ones, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    have hv := hS v (mem_univ v)
    by_cases hY : v ∈ Y
    · cases hx : x v <;> simp [hY, hx, var]
    · have h0 : coeff z j (var v) = 0 := by
        by_contra h
        exact hY (hv.mp h)
      simp only [var] at h0
      simp [hY, h0]
  unfold IntPass TPred
  rw [hsum]

end FiniteMath.Verification.CubeSectionThresholds.Thr
