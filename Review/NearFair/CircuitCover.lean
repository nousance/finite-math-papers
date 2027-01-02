module

public import Review.NearFair.Analytic.Circuits
public import Review.NearFair.CorankTwoStructureCases

@[expose] public section

/-!
# Canonical circuit labels cover the actual deleted-row configurations

The support is sorted and the common circuit sign is normalized explicitly.
No factor is lost by treating different presentations of one circuit as
different main-term labels.
-/

namespace NearFair

open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic

noncomputable section

theorem copySign_xor_mul (a b : Bool) : copySign (xor a b) = copySign a * copySign b := by
  cases a <;> cases b <;> norm_num [copySign]

theorem normalize_circuit_orientation {r : ℕ} (σ : Fin (r + 1) → Bool) :
    ∃ τ : Fin r → Bool, ∀ x : Fin (r + 1) → Bool,
      (∑ i, copySign (σ i) * (if x i then (1 : ℝ) else -1)) = 0 →
        orientedCircuit r τ x := by
  let τ : Fin r → Bool := fun i => xor (σ 0) (σ i.succ)
  refine ⟨τ, ?_⟩
  intro x hx
  have hs (i : Fin (r + 1)) : Fin.cons (α := fun _ : Fin (r + 1) => Bool) false τ i = xor (σ 0) (σ i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rfl
  have hz : (∑ i, copySign (Fin.cons (α := fun _ : Fin (r + 1) => Bool) false τ i) *
      (if x i then (1 : ℝ) else -1)) = 0 := by
    simp_rw [hs, copySign_xor_mul, mul_assoc]
    rw [← mul_sum, hx, mul_zero]
  let e := Function.Embedding.refl (Fin (r + 1))
  let W : Fin (r + 1) → Fin 1 → Bool := fun i _ => x i
  have hrel : BalancedCircuitOn e (Fin.cons false τ) W := fun _ => hz
  have hcol := (balancedCircuitOn_iff_columnEvent e (Fin.cons false τ) W).mp hrel 0
  simpa only [orientedCircuit, e, W, Function.Embedding.refl_apply] using hcol

theorem exists_circuit_support_permutation {m r : ℕ} (s : RowSupport m 2)
    (e : Fin r ↪ Fin m) (he : ∀ i, e i ≠ selectedRows s 1) :
    ∃ B : CircuitSupport s r, ∃ π : Equiv.Perm (Fin r), ∀ i, circuitRows B (π i) = e i := by
  classical
  let e' : Fin r ↪ AvailableRows s := ⟨fun i => ⟨e i, he i⟩, by
    intro i j hij
    exact e.injective (congrArg Subtype.val hij)⟩
  let B : CircuitSupport s r := ⟨univ.map e', by simp⟩
  let f := B.val.orderIsoOfFin B.property
  let g : Fin r → B.val := fun i => ⟨e' i, mem_map.mpr ⟨i, mem_univ i, rfl⟩⟩
  let π : Fin r → Fin r := fun i => f.symm (g i)
  have hπe (i : Fin r) : circuitRows B (π i) = e i := by
    have h := congrArg Subtype.val (f.apply_symm_apply (g i))
    exact congrArg Subtype.val h
  have hπ : Function.Injective π := by
    intro i j hij
    apply e.injective
    rw [← hπe i, ← hπe j, hij]
  exact ⟨B, Equiv.ofBijective π hπ.bijective_of_finite, hπe⟩

theorem circuit_has_canonical_orientation {m n r : ℕ}
    (s : RowSupport m 2) (e : Fin (r + 1) ↪ Fin m) (σ : Fin (r + 1) → Bool)
    (he : ∀ i, e i ≠ selectedRows s 1) (W : Fin m → Fin n → Bool)
    (hW : BalancedCircuitOn e σ W) :
    ∃ B : CircuitSupport s (r + 1), ∃ τ : Fin r → Bool,
      columnEvent (fun x => orientedCircuit r τ (fun i => x (circuitRows B i))) W := by
  obtain ⟨B, π, hπ⟩ := exists_circuit_support_permutation s e he
  let σ' : Fin (r + 1) → Bool := fun i => σ (π.symm i)
  obtain ⟨τ, hτ⟩ := normalize_circuit_orientation σ'
  refine ⟨B, τ, fun j => hτ (fun i => W (circuitRows B i) j) ?_⟩
  calc
    (∑ i, copySign (σ' i) * (if W (circuitRows B i) j then (1 : ℝ) else -1)) =
        ∑ i, copySign (σ' (π i)) * (if W (circuitRows B (π i)) j then (1 : ℝ) else -1) :=
      (Equiv.sum_comp π _).symm
    _ = ∑ i, copySign (σ i) * (if W (e i) j then (1 : ℝ) else -1) := by simp only [σ', π.symm_apply_apply, hπ]
    _ = 0 := hW j

def HasCopyCircuit (r : ℕ) {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  ∃ l : CopyCircuitLabel m r, columnEvent (copyCircuitPattern l) W

theorem copy_circuit_has_label {m n r : ℕ} (W : Fin m → Fin n → Bool)
    (s : RowSupport m 2) (a : Bool)
    (hcopy : SignedCopy W (selectedRows s 0) (selectedRows s 1) a)
    (e : Fin (r + 1) ↪ Fin m) (σ : Fin (r + 1) → Bool)
    (he : ∀ i, e i ≠ selectedRows s 1) (hW : BalancedCircuitOn e σ W) :
    HasCopyCircuit r W := by
  obtain ⟨B, τ, hτ⟩ := circuit_has_canonical_orientation s e σ he W hW
  refine ⟨⟨s, a, B, τ⟩, ?_⟩
  intro j
  exact ⟨hcopy j, hτ j⟩

theorem copy_and_deleted_circuit_has_label {m n r : ℕ}
    (W : Fin (m + 1) → Fin n → Bool) (s : RowSupport (m + 1) 2) (a : Bool)
    (hcopy : SignedCopy W (selectedRows s 0) (selectedRows s 1) a)
    (hcircuit : HasBalancedCircuit (r + 1) (dropRow (selectedRows s 1) W)) :
    HasCopyCircuit r W := by
  obtain ⟨e, σ, he⟩ := hcircuit
  let f : Fin m ↪ Fin (m + 1) :=
    ⟨(selectedRows s 1).succAbove, Fin.succAbove_right_injective⟩
  exact copy_circuit_has_label W s a hcopy (e.trans f) σ
    (fun i => Fin.succAbove_ne _ _) he

theorem pair_pattern_reindex (π : Fin 2 → Fin 2) (hπ : Function.Bijective π) (s : Bool) :
    ∀ x : Fin 2 → Bool, x (π 1) = xor s (x (π 0)) ↔ x 1 = xor s (x 0) := by
  revert π s
  decide

theorem rowPair_has_canonical_support {m n : ℕ} (W : Fin m → Fin n → Bool)
    (hW : HasRowPair W) :
    ∃ s : RowSupport m 2, ∃ a : Bool, SignedCopy W (selectedRows s 0) (selectedRows s 1) a := by
  obtain ⟨i, j, hij, a, hcopy⟩ := hW
  let e : Fin 2 ↪ Fin m := ⟨![i, j], by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all⟩
  obtain ⟨π, hπ, he⟩ := exists_canonical_permutation e
  refine ⟨supportOfEmbedding e, a, fun t => ?_⟩
  apply (pair_pattern_reindex π hπ a (fun u => W (selectedRows (supportOfEmbedding e) u) t)).mp
  simp only [he]
  change W j t = xor a (W i t)
  exact hcopy t

end

end NearFair
