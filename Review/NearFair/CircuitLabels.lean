module

public import Review.NearFair.CopyAssembly
public import Review.NearFair.LabelPolynomials

@[expose] public section

/-!
# Canonical copy-and-circuit labels

The dependent member of the copy pair is excluded from the circuit. This is
the representative convention used in the second- and third-scale notes.
The first moment below is a sum of probabilities of these actual events.
-/

namespace NearFair

open Finset Tikhomirov
open scoped Classical

noncomputable section

def flipEquiv {ι : Type*} (s : ι → Bool) : (ι → Bool) ≃ (ι → Bool) where
  toFun x i := xor (s i) (x i)
  invFun x i := xor (s i) (x i)
  left_inv x := by
    funext i
    change xor (s i) (xor (s i) (x i)) = x i
    cases s i <;> cases x i <;> rfl
  right_inv x := by
    funext i
    change xor (s i) (xor (s i) (x i)) = x i
    cases s i <;> cases x i <;> rfl

theorem columnMass_half_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Bool) (P : (ι → Bool) → Prop) :
    columnMass (1 / 2) (fun x => P (fun i => xor (s i) (x i))) =
      columnMass (1 / 2) P := by
  apply Tikhomirov.Reduction.prob_comp_equiv (flipEquiv s)
  intro x
  simp only [Tikhomirov.Consequences.bernVec_half]

/-- At fairness, imposing one prescribed signed copy has conditional
probability exactly one half when the other event omits that coordinate. -/
theorem columnMass_half_copy_and {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : (ι → Bool) → Prop) (s : Bool) {i j : ι} (hij : i ≠ j)
    (hP : ∀ x b, P (Function.update x j b) ↔ P x) :
    columnMass (1 / 2) (fun x => x j = xor s (x i) ∧ P x) =
      (1 / 2) * columnMass (1 / 2) P := by
  have hinner (x : ι → Bool) :
      (∑ b : Bool, bern (1 / 2) b *
        ind (Function.update x j b j = xor s (Function.update x j b i) ∧
          P (Function.update x j b))) = (1 / 2) * ind (P x) := by
    simp_rw [Function.update_self, Function.update_of_ne hij, hP]
    cases xor s (x i) <;> by_cases h : P x <;> norm_num [bern, ind, h]
  unfold columnMass prob bernVec
  rw [sum_piW_update j (sum_bern (1 / 2))]
  simp_rw [hinner]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring

/-- A circuit orientation modulo its common sign. -/
def orientedCircuit (r : ℕ) (σ : Fin r → Bool) (x : Fin (r + 1) → Bool) : Prop :=
  circuit (r + 1) 0 (fun i => xor (Fin.cons (α := fun _ : Fin (r + 1) => Bool) false σ i) (x i))

theorem orientedCircuit_mass_half (r : ℕ) (σ : Fin r → Bool) :
    columnMass (1 / 2) (orientedCircuit r σ) = columnMass (1 / 2) (circuit (r + 1) 0) :=
  columnMass_half_flip (Fin.cons false σ) (circuit (r + 1) 0)

abbrev AvailableRows {n : ℕ} (s : RowSupport n 2) :=
  {i : Fin n // i ≠ selectedRows s 1}

abbrev CircuitSupport {n : ℕ} (s : RowSupport n 2) (r : ℕ) :=
  {B : Finset (AvailableRows s) // B.card = r}

def circuitRows {n r : ℕ} {s : RowSupport n 2} (B : CircuitSupport s r) : Fin r ↪ Fin n :=
  (B.val.orderEmbOfFin B.property).toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

theorem circuitRows_ne_dependent {n r : ℕ} {s : RowSupport n 2}
    (B : CircuitSupport s r) (i : Fin r) : circuitRows B i ≠ selectedRows s 1 :=
  (B.val.orderEmbOfFin B.property i).property

theorem card_availableRows {n : ℕ} (s : RowSupport n 2) :
    Fintype.card (AvailableRows s) = n - 1 := by
  simp [AvailableRows]

theorem card_circuitSupport {n : ℕ} (s : RowSupport n 2) (r : ℕ) :
    Fintype.card (CircuitSupport s r) = (n - 1).choose r := by
  change Fintype.card {B : Finset (AvailableRows s) // B.card = r} = _
  rw [Fintype.card_finset_len, card_availableRows]

abbrev CopyCircuitLabel (n r : ℕ) :=
  Σ s : RowSupport n 2, Bool × CircuitSupport s (r + 1) × (Fin r → Bool)

def copyCircuitPattern {n r : ℕ} (l : CopyCircuitLabel n r) (x : Fin n → Bool) : Prop :=
  x (selectedRows l.1 1) = xor l.2.1 (x (selectedRows l.1 0)) ∧
    orientedCircuit r l.2.2.2 (fun i => x (circuitRows l.2.2.1 i))

theorem copyCircuitPattern_mass_half {n r : ℕ} (l : CopyCircuitLabel n r) :
    columnMass (1 / 2) (copyCircuitPattern l) =
      (1 / 2) * columnMass (1 / 2) (circuit (r + 1) 0) := by
  have hne : selectedRows l.1 0 ≠ selectedRows l.1 1 :=
    (selectedRows l.1).injective.ne (by decide)
  have hP : ∀ (x : Fin n → Bool) b,
      orientedCircuit r l.2.2.2
          (fun i => Function.update x (selectedRows l.1 1) b (circuitRows l.2.2.1 i)) ↔
        orientedCircuit r l.2.2.2 (fun i => x (circuitRows l.2.2.1 i)) := by
    intro x b
    have he : (fun i => Function.update x (selectedRows l.1 1) b (circuitRows l.2.2.1 i)) =
        (fun i => x (circuitRows l.2.2.1 i)) := by
      funext i
      exact Function.update_of_ne (circuitRows_ne_dependent l.2.2.1 i) b x
    rw [he]
  have h := columnMass_half_copy_and
    (fun x : Fin n → Bool => orientedCircuit r l.2.2.2 (fun i => x (circuitRows l.2.2.1 i)))
    l.2.1 hne hP
  change columnMass (1 / 2) (copyCircuitPattern l) = _ at h
  rw [columnMass_embedding, orientedCircuit_mass_half] at h
  exact h

theorem card_copyCircuitLabel (n r : ℕ) :
    Fintype.card (CopyCircuitLabel n r) = n.choose 2 * (2 * (n - 1).choose (r + 1) * 2 ^ r) := by
  change Fintype.card (Σ s : RowSupport n 2, Bool × CircuitSupport s (r + 1) × (Fin r → Bool)) = _
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    card_circuitSupport, Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul, card_rowSupport]
  simp [mul_comm, mul_left_comm, mul_assoc]

def copyCircuitFirstMoment (n r c : ℕ) : ℝ :=
  ∑ l : CopyCircuitLabel n r,
    prob (bernMat (1 / 2) (Fin n) (Fin c)) (columnEvent (copyCircuitPattern l))

theorem copyCircuitFirstMoment_eq (n r c : ℕ) :
    copyCircuitFirstMoment n r c =
      (n.choose 2 * (2 * (n - 1).choose (r + 1) * 2 ^ r) : ℕ) *
        ((1 / 2) * columnMass (1 / 2) (circuit (r + 1) 0)) ^ c := by
  unfold copyCircuitFirstMoment
  simp_rw [prob_columnEvent, copyCircuitPattern_mass_half]
  simp only [Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul, card_copyCircuitLabel]

/-- The second-family polynomial is the exact first moment of the actual
canonical row labels and their column copies at the fair law. -/
theorem second_firstMoment_fair (n : ℕ) :
    2 * copyCircuitFirstMoment n 3 n =
      (480 * (n.choose 6 : ℝ) + 320 * n.choose 5) * (3 / 16 : ℝ) ^ n := by
  rw [copyCircuitFirstMoment_eq, four_circuit_mass_half]
  norm_num
  have h := second_count_polynomial n
  have hr : (32 : ℝ) * ((n.choose 2 : ℝ) * (n - 1).choose 4) =
      480 * n.choose 6 + 320 * n.choose 5 := by exact_mod_cast h
  nlinarith only [congrArg (fun x : ℝ => x * (3 / 16 : ℝ) ^ n) hr]

end

end NearFair
