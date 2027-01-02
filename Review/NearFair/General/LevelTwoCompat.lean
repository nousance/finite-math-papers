module

public import Review.NearFair.General.MotifLift
public import Review.NearFair.ThirdMain

@[expose] public section

namespace NearFair.General
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
open scoped Classical
noncomputable section

def edgeCopyPartition {n : ℕ} (D : Finset (Fin n)) (f : Fin n → Fin n) (σ : Fin n → Bool)
    (hf : ∀ i ∈ D, f i ∉ D ∧ f i < i) : CopyPartition n :=
  ⟨(fun i => if i ∈ D then f i else i, fun i => if i ∈ D then σ i else false), by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ D
      · simp [hi, (hf i hi).1]
      · simp [hi]
    · intro i
      by_cases hi : i ∈ D
      · simpa [hi] using (hf i hi).2.le
      · simp [hi]
    · intro i he
      by_cases hi : i ∈ D
      · exact False.elim ((hf i hi).2.ne (by simpa [hi] using he))
      · simp [hi]⟩

theorem edgeCopyPartition_dependent {n : ℕ} (D : Finset (Fin n))
    (f : Fin n → Fin n) (σ : Fin n → Bool) (hf : ∀ i ∈ D, f i ∉ D ∧ f i < i) :
    copyDependent (edgeCopyPartition D f σ hf) = D := by
  ext i
  by_cases hi : i ∈ D
  · simp [copyDependent, copyParent, edgeCopyPartition, hi, (hf i hi).2.ne]
  · simp [copyDependent, copyParent, edgeCopyPartition, hi]

theorem edgeCopyPartition_pattern {n : ℕ} (D : Finset (Fin n))
    (f : Fin n → Fin n) (σ : Fin n → Bool) (hf : ∀ i ∈ D, f i ∉ D ∧ f i < i)
    (x : Fin n → Bool) (hx : ∀ i ∈ D, x i = xor (σ i) (x (f i))) :
    copyPartitionPattern (edgeCopyPartition D f σ hf) x := by
  intro i
  by_cases hi : i ∈ D
  · simpa only [copyParent, copyOrientation, edgeCopyPartition, ite_eq_left hi] using hx i hi
  · simp [copyParent, copyOrientation, edgeCopyPartition, hi]

def singletonCopyLevel {n : ℕ} (i j : Fin n) (hij : i < j) (s : Bool) : CopyLevelLabel n 1 :=
  ⟨edgeCopyPartition {j} (fun _ => i) (fun _ => s) (by
      intro t ht
      have ht' : t = j := mem_singleton.mp ht
      subst t
      exact ⟨by simpa using hij.ne, hij⟩), by
    rw [copyDefect, edgeCopyPartition_dependent, card_singleton]⟩

theorem singletonCopyLevel_dependent {n : ℕ} (i j : Fin n) (hij : i < j) (s : Bool) :
    copyDependent (singletonCopyLevel i j hij s).val = {j} := by
  simp only [singletonCopyLevel, edgeCopyPartition_dependent]

theorem singletonCopyLevel_pattern {n : ℕ} (i j : Fin n) (hij : i < j) (s : Bool)
    (x : Fin n → Bool) (hx : x j = xor s (x i)) :
    copyPartitionPattern (singletonCopyLevel i j hij s).val x := by
  apply edgeCopyPartition_pattern {j} (fun _ => i) (fun _ => s) (by
    intro t ht
    have ht' : t = j := mem_singleton.mp ht
    subst t
    exact ⟨by simpa using hij.ne, hij⟩) x
  intro t ht
  have ht' : t = j := mem_singleton.mp ht
  subst t
  exact hx

theorem twoCopyLevel_exists {n : ℕ} (i j k l : Fin n) (hij : i < j) (hkl : k < l)
    (hjl : j ≠ l) (hil : i ≠ l) (hkj : k ≠ j) (a b : Bool) :
    ∃ L : CopyLevelLabel n 2, ∀ x : Fin n → Bool,
      x j = xor a (x i) ∧ x l = xor b (x k) → copyPartitionPattern L.val x := by
  let D : Finset (Fin n) := {j, l}
  let f := fun t : Fin n => if t = j then i else k
  let σ := fun t : Fin n => if t = j then a else b
  have hf : ∀ t ∈ D, f t ∉ D ∧ f t < t := by
    intro t ht
    simp only [D, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · simpa [f, D, hij.ne, hil] using hij
    · simpa [f, D, hjl.symm, hkj, hkl.ne] using hkl
  let L : CopyLevelLabel n 2 := ⟨edgeCopyPartition D f σ hf, by
    rw [copyDefect, edgeCopyPartition_dependent]
    exact card_pair hjl⟩
  refine ⟨L, ?_⟩
  intro x hx
  apply edgeCopyPartition_pattern D f σ hf x
  intro t ht
  simp only [D, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl
  · simpa [f, σ] using hx.1
  · simpa [f, σ, hjl.symm] using hx.2

theorem copy2_has_level_label {n : ℕ} (l : Copy2Label n) :
    ∃ L : CopyLevelLabel n 2, ∀ x, copy2Pattern l x → copyPartitionPattern L.val x := by
  rcases l with ⟨s, a, b⟩ | ⟨s, t, a, b⟩
  · exact twoCopyLevel_exists (selectedRows s 0) (selectedRows s 1)
      (selectedRows s 0) (selectedRows s 2)
      ((s.val.orderEmbOfFin s.property).strictMono (by decide))
      ((s.val.orderEmbOfFin s.property).strictMono (by decide))
      ((selectedRows s).injective.ne (by decide))
      ((selectedRows s).injective.ne (by decide))
      ((selectedRows s).injective.ne (by decide)) a b
  · fin_cases t
    · exact twoCopyLevel_exists (selectedRows s 0) (selectedRows s 1)
        (selectedRows s 2) (selectedRows s 3)
        ((s.val.orderEmbOfFin s.property).strictMono (by decide))
        ((s.val.orderEmbOfFin s.property).strictMono (by decide))
        ((selectedRows s).injective.ne (by decide))
        ((selectedRows s).injective.ne (by decide))
        ((selectedRows s).injective.ne (by decide)) a b
    · exact twoCopyLevel_exists (selectedRows s 0) (selectedRows s 2)
        (selectedRows s 1) (selectedRows s 3)
        ((s.val.orderEmbOfFin s.property).strictMono (by decide))
        ((s.val.orderEmbOfFin s.property).strictMono (by decide))
        ((selectedRows s).injective.ne (by decide))
        ((selectedRows s).injective.ne (by decide))
        ((selectedRows s).injective.ne (by decide)) a b
    · exact twoCopyLevel_exists (selectedRows s 0) (selectedRows s 3)
        (selectedRows s 1) (selectedRows s 2)
        ((s.val.orderEmbOfFin s.property).strictMono (by decide))
        ((s.val.orderEmbOfFin s.property).strictMono (by decide))
        ((selectedRows s).injective.ne (by decide))
        ((selectedRows s).injective.ne (by decide))
        ((selectedRows s).injective.ne (by decide)) a b

theorem copy2Structured_implies_copyLevel {n : ℕ} (W : Fin n → Fin n → Bool)
    (hW : copy2StructuredEvent n W) : copyLevelStructuredEvent n 2 W := by
  obtain ⟨⟨side, l⟩, hl⟩ := hW
  obtain ⟨L, hL⟩ := copy2_has_level_label l
  refine ⟨(side, L), ?_⟩
  cases side <;> exact fun j => hL _ (hl j)

theorem copyCircuit_has_partition_label {m n r : ℕ} (l : CopyCircuitLabel m r)
    (W : Fin m → Fin n → Bool) (hW : columnEvent (copyCircuitPattern l) W) :
    ∃ L : PartitionCircuitLabel m 1 r, columnEvent (partitionCircuitPattern L) W := by
  have hij : selectedRows l.1 0 < selectedRows l.1 1 :=
    (l.1.val.orderEmbOfFin l.1.property).strictMono (by decide)
  let c := singletonCopyLevel (selectedRows l.1 0) (selectedRows l.1 1) hij l.2.1
  let e : Fin (r + 1) ↪ CopyRoot c.val := ⟨fun i => ⟨circuitRows l.2.2.1 i, by
      rw [show copyDependent c.val = {selectedRows l.1 1} from singletonCopyLevel_dependent ..]
      simpa only [mem_singleton] using circuitRows_ne_dependent l.2.2.1 i⟩, by
    intro i j he
    exact (circuitRows l.2.2.1).injective (congrArg (fun x : CopyRoot c.val => x.val) he)⟩
  let σ : Fin (r + 1) → Bool := Fin.cons false l.2.2.2
  have hc : BalancedCircuitOn (circuitRows l.2.2.1) σ W :=
    (balancedCircuitOn_iff_columnEvent _ _ _).mpr (fun j => (hW j).2)
  apply root_circuit_has_partition_label c W
    (fun j => singletonCopyLevel_pattern _ _ hij _ _ (hW j).1) e σ
  exact hc

theorem secondStructured_implies_higherSecond {n : ℕ} (W : Fin n → Fin n → Bool)
    (hW : secondStructuredEvent n W) : higherSecondStructuredEvent n 2 W := by
  apply (higherSecondStructuredEvent_iff W).mpr
  rcases (secondStructuredEvent_iff W).mp hW with h | ⟨l, hl⟩ | ⟨l, hl⟩
  · exact Or.inl (copy2Structured_implies_copyLevel W h)
  · exact Or.inr (Or.inl (copyCircuit_has_partition_label l W hl))
  · exact Or.inr (Or.inr (copyCircuit_has_partition_label l (fun j i => W i j) hl))

def emptyCopyLevel (n : ℕ) : CopyLevelLabel n 0 :=
  ⟨edgeCopyPartition ∅ id (fun _ => false) (by simp), by
    rw [copyDefect, edgeCopyPartition_dependent, card_empty]⟩

theorem emptyCopyLevel_dependent (n : ℕ) : copyDependent (emptyCopyLevel n).val = ∅ := by
  simp only [emptyCopyLevel, edgeCopyPartition_dependent]

theorem emptyCopyLevel_pattern {n : ℕ} (x : Fin n → Bool) :
    copyPartitionPattern (emptyCopyLevel n).val x := by
  apply edgeCopyPartition_pattern ∅ id (fun _ => false) (by simp) x
  simp

theorem theta_has_partition_label {m n : ℕ} (t : ThetaLabel m)
    (W : Fin m → Fin n → Bool) (hW : columnEvent (thetaLabelPattern t) W) :
    ∃ L : PartitionThetaLabel m 0, columnEvent (partitionThetaPattern L) W := by
  let l := emptyCopyLevel m
  let e₀ : Fin 6 ↪ CopyRoot l.val := ⟨fun i => ⟨thetaEmbedding t i, by
      rw [show copyDependent l.val = ∅ from emptyCopyLevel_dependent m]
      simp⟩, by
    intro i j he
    exact (thetaEmbedding t).injective (congrArg (fun x : CopyRoot l.val => x.val) he)⟩
  let e := e₀.trans (copyLevelRootEquiv l).symm.toEmbedding
  obtain ⟨t', ht'⟩ := theta_has_canonical_label e (thetaSigns t)
  refine ⟨⟨l, t'⟩, fun j => ⟨emptyCopyLevel_pattern _, ?_⟩⟩
  apply (ht' (fun i => W (copyLevelRootEmbedding l i) j)).mp
  have he (i : Fin 6) : copyLevelRootEmbedding l (e i) = thetaEmbedding t i := by
    change ((copyLevelRootEquiv l) ((copyLevelRootEquiv l).symm (e₀ i))).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  simp_rw [he]
  exact hW j

theorem thirdStructured_implies_higherThird {n : ℕ} (W : Fin n → Fin n → Bool)
    (hW : thirdStructuredEvent n W) : higherThirdStructuredEvent n 2 W := by
  apply (higherThirdStructuredEvent_iff W).mpr
  rcases (thirdStructuredEvent_iff W).mp hW with h | ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
  · exact Or.inl (secondStructured_implies_higherSecond W h)
  · exact Or.inr (Or.inl (copyCircuit_has_partition_label l W hl))
  · exact Or.inr (Or.inr (Or.inl (copyCircuit_has_partition_label l (fun j i => W i j) hl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (theta_has_partition_label t W ht))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (theta_has_partition_label t (fun j i => W i j) ht))))

#print axioms thirdStructured_implies_higherThird

end
end NearFair.General
