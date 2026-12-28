module

public import Review.ExpansionProof.Model
public import Review.ExpansionAuxiliary.Solution
public import Review.ExpansionSieve.Solution
public import Review.ExpansionSparse.Solution
public import Review.ExpansionTransport.Solution

@[expose] public section

/-! # A fixed atom level, complementary divisor, and set of free coordinates

A sample determines its witness before drawing the independent triangular array.
Conditioning is used only on predetermined column sets in the sieve.
-/

noncomputable section
namespace FiniteMath.Boundary

open Finset Matrix FiniteMath.Review.ExpansionIndex
open scoped Classical

variable {m l : ℕ}

abbrev Prefixes (m : ℕ) := (i : Fin m) → Fin i.val → Fin 3

/-- The primitive witness, including the lower bound on its chance of representation. -/
def sliceWitness (r p b β u : ℝ) (d : ℕ) (F : Finset (Fin m)) (x : Sample m l)
    (w : ℕ × (Fin m → ℤ)) : Prop :=
  full (mat x) ∧ d.Coprime w.1 ∧ IsPrimePow w.1 ∧
    primitive (d * w.1) w.2 ∧ kills (d * w.1) w.2 (mat x) ∧
    atom r p b d w.2 ≤ 16 / (d : ℝ) ∧ atom r p b (d * w.1) w.2 ≤ 3 * u / 2 ∧
    (2 * u) ^ (m - F.card) ≤ ∑ z : Prefixes m,
      if Auxiliary.fits (d * w.1) w.2 F z then Auxiliary.auxWeight β z else 0

private def transformed (F : Finset (Fin m)) (z : Prefixes m) (y : Word m) : ↥F → ℤ :=
  (Triangular.Z F (Auxiliary.digits z))ᵀ *ᵥ vector y

private theorem transformed_bound (F : Finset (Fin m)) (z : Prefixes m) (y : Word m)
    (i : ↥F) : |transformed F z y i| ≤ (2 : ℤ) ^ m := by
  let A : Matrix (Fin m) Unit ℤ := Matrix.of fun j _ => vector y j
  have hA : ∀ j k, |A j k| ≤ 1 := fun j _ => Sparse.abs_letter_le (y j)
  exact (Triangular.abs_projected_entry_le F (Auxiliary.digits z) A
    (fun a _ b _ => Auxiliary.digits_bound z a b) hA i ()).trans (by omega)

private theorem transformed_matrix (F : Finset (Fin m)) (z : Prefixes m) (x : Sample m l) :
    Sieve.projected (transformed F z) x = (Triangular.Z F (Auxiliary.digits z))ᵀ * mat x := by
  rfl

private theorem fits_representation (F : Finset (Fin m)) (z : Prefixes m) (q : ℕ)
    (v : Fin m → ℤ) (hz : Auxiliary.fits q v F z) :
    (fun j => (v j : ZMod q)) = (fun j : ↥F => (v j.val : ZMod q)) ᵥ*
      ((Triangular.Z F (Auxiliary.digits z)).map (Int.castRingHom (ZMod q)))ᵀ := by
  apply Triangular.represent_mod
  intro i hi
  exact (hz i hi).trans (Triangular.sum_earlier i
    (fun j => (Auxiliary.digits z i j : ZMod q) * (v j : ZMod q))).symm

/-- The bound is simultaneous over the selected prime power, primitive row, and
exposed minor. The auxiliary mass appears only on the left. -/
theorem slice_bound {r p b β u : ℝ} {d : ℕ} (l : ℕ) (F : Finset (Fin m))
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (hsum : r + p + b = 1)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hu : 0 ≤ u) (hd : 0 < d) :
    prob (l := l) r p b (fun x => ∃ w, sliceWitness r p b β u d F x w) *
      (2 * u) ^ (m - F.card) ≤
      (l.choose F.card : ℝ) * 16 ^ F.card * ((2 * m ^ 2 : ℕ) : ℝ) *
        (3 * u / 2) ^ (l - F.card) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hcard : Fintype.card ↥F ≤ m := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using card_le_univ F
  have hμ := Sparse.iid_law (α := Fin m) _ (Sparse.symbol_law hr hp hb hsum)
  let hit := fun (w : ℕ × (Fin m → ℤ)) (z : Prefixes m) => Auxiliary.fits (d*w.1) w.2 F z
  have h := Sieve.trial_bound (l := l) d hcard (colMass r p b) (Auxiliary.auxWeight β)
    (transformed F) (sliceWitness r p b β u d F) hit ((2*u)^(m-F.card)) (3*u/2)
    (by positivity) hμ (Auxiliary.aux_law hβ hβ' m) (transformed_bound F)
  rw [Fintype.card_coe] at h
  refine h ?_ ?_
  · rintro x ⟨w, hw⟩
    exact ⟨w, hw, hw.2.2.2.2.2.2.2⟩
  · rintro x z ⟨t,v⟩ ⟨hfull,hcop,ht,hprim,hkill,hdcost,hqcost,_⟩ hz
    rw [transformed_matrix]
    have hrep := fits_representation F z (d*t) v hz
    have hminor := Triangular.exists_nonzero_minor_of_row_injective _
      (Triangular.projected_injective F (Auxiliary.digits z) ℚ (mat x) hfull)
    refine ⟨hminor, t, hcop, ht, (fun i : ↥F => (v i.val : ZMod (d*t))),
      Transport.primitive_compressed hrep hprim, ?_, ?_,
      (Transport.annihilates_iff hrep (mat x)).mp hkill⟩
    · refine le_trans (le_of_eq ?_) hdcost
      refine Finset.sum_congr rfl fun y _ => ?_
      exact ite_congr (propext (Transport.dvd_pairing_iff_fst hcop hrep (vector y)).symm)
        (fun _ => rfl) (fun _ => rfl)
    · refine le_trans (le_of_eq ?_) hqcost
      refine Finset.sum_congr rfl fun y _ => ?_
      exact ite_congr (propext (Transport.dvd_pairing_iff hrep (vector y)).symm)
        (fun _ => rfl) (fun _ => rfl)

#print axioms slice_bound

end FiniteMath.Boundary
end
