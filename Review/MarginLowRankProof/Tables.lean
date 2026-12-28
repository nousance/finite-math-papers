module

public import Review.MarginLowRankProof.Buffer
public import Review.MarginLowRankProof.Balance
public import Review.RegularSwitch.Solution
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-! # Regular tables of low rank and the cost of an exact rank -/

noncomputable section
namespace MarginLowRank
open Finset Matrix
open scoped Classical
open FiniteMath.Verification

abbrev Table (m n : ℕ) := Fin m → Fin n → Bool

/-- All row sums a and all column sums c. -/
def Reg {m n : ℕ} (a c : ℕ) (Y : Table m n) : Prop :=
  (∀ i, ∑ j, (Y i j).toNat = a) ∧ ∀ j, ∑ i, (Y i j).toNat = c

def real {m n : ℕ} (Y : Table m n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if Y i j then 1 else 0

lemma real_injective {m n : ℕ} : Function.Injective (real (m := m) (n := n)) := by
  intro Y Z h
  funext i j
  have := congrFun (congrFun h i) j
  simp only [real, of_apply] at this
  cases hy : Y i j <;> cases hz : Z i j <;> simp [hy, hz] at this ⊢

lemma real_entry {m n : ℕ} (Y : Table m n) (i : Fin m) (j : Fin n) :
    real Y i j = ((Y i j).toNat : ℝ) := by
  cases h : Y i j <;> simp [real, h]

lemma reg_iff {m n a c : ℕ} {p : ℝ} (ha : (a : ℝ) = p * n) (hc : (c : ℝ) = p * m) (Y : Table m n) :
    Reg a c Y ↔ RegularSwitch.Regular (real Y) p := by
  unfold Reg RegularSwitch.Regular
  simp only [real_entry, ← Nat.cast_sum, Fintype.card_fin, ← ha, ← hc, Nat.cast_inj]
  constructor
  · intro h
    refine ⟨fun i j => ?_, h.1, h.2⟩
    cases Y i j <;> simp
  · intro h; exact h.2

lemma exists_real {m n : ℕ} {p : ℝ} {A : Matrix (Fin m) (Fin n) ℝ} (h : RegularSwitch.Regular A p) :
    ∃ Y : Table m n, real Y = A := by
  refine ⟨fun i j => decide (A i j = 1), ?_⟩
  funext i j
  rcases h.1 i j with e | e <;> simp [real, e]

/-- The rank is at most the number of distinct rows. -/
lemma rank_le_rows {m n : ℕ} (Y : Table m n) : (real Y).rank ≤ #(univ.image Y) := by
  rw [← Matrix.finrank_span_range_row]
  have : Set.range (real Y).row = (((univ.image Y).image fun x : Fin n → Bool =>
      (fun j => if x j then (1 : ℝ) else 0)) : Set (Fin n → ℝ)) := by
    ext v
    simp only [Set.mem_range, coe_image, Set.mem_image,
      exists_exists_eq_and, coe_univ, Set.image_univ]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
  rw [this]
  exact (finrank_span_finset_le_card _).trans card_image_le

/-! ## Undoing switches -/

abbrev Mark (m n : ℕ) := Fin m × Fin m × Fin n × Fin n

def undo {m n : ℕ} : List (Mark m n) → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ
  | [], B => B
  | (i, j, a, b) :: w, B =>
    undo w (B - vecMulVec (Pi.single j 1 - Pi.single i 1) (Pi.single a 1 - Pi.single b 1))

lemma steps_undo {m n t : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ} (h : RegularSwitch.Steps A t B) :
    ∃ w : List (Mark m n), w.length = t ∧ A = undo w B := by
  induction t generalizing B with
  | zero => exact ⟨[], rfl, h.symm⟩
  | succ t ih =>
    obtain ⟨D, hD, i, j, a, b, -, hB⟩ := h
    obtain ⟨w, hw, hA⟩ := ih hD
    refine ⟨(i, j, a, b) :: w, by simp [hw], ?_⟩
    rw [hA, undo, hB, RegularSwitch.switched, add_sub_cancel_right]

/-- Few tables of each deficiency can reach one table by a bounded number of switches. -/
theorem switch_count {m n a c k s : ℕ} {p : ℝ} (hm : 0 < m) (hmn : m ≤ n)
    (ha : (a : ℝ) = p * n) (hc : (c : ℝ) = p * m) (hp : 0 < p) (hp1 : p < 1) (hk : k ≤ m)
    (hex : ¬(m = 4 ∧ n = 4 ∧ p = 1 / 2)) :
    #{Y : Table m n | Reg a c Y ∧ k ≤ m - (real Y).rank ∧ m - (real Y).rank ≤ k + s} ≤
      (s + 1) * (m * n) ^ (2 * s) * #{Y : Table m n | Reg a c Y ∧ m - (real Y).rank = k} := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have key : ∀ Y : Table m n, Reg a c Y ∧ k ≤ m - (real Y).rank ∧ m - (real Y).rank ≤ k + s →
      ∃ q : (Fin (s + 1) × (Fin s → Mark m n)) × Table m n,
        (Reg a c q.2 ∧ m - (real q.2).rank = k) ∧
          real Y = undo ((List.ofFn q.1.2).take q.1.1) (real q.2) := by
    rintro Y ⟨h1, h2, h3⟩
    have rm : (real Y).rank ≤ m := by simpa using (real Y).rank_le_card_height
    obtain ⟨⟨B, b1, b2, b3⟩, -⟩ := RegularSwitch.shortest ((reg_iff ha hc Y).1 h1) hp hp1
      (by simpa using hex) (r := m - k) (by omega) (by simp; omega)
    obtain ⟨Z, rfl⟩ := exists_real b2
    obtain ⟨w, w1, w2⟩ := steps_undo b1
    have ws : w.length ≤ s := by omega
    let d : Mark m n := (Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _,
      Classical.arbitrary _)
    refine ⟨⟨⟨⟨w.length, by omega⟩, fun i => w.getD i d⟩, Z⟩, ⟨(reg_iff ha hc Z).2 b2, by
      simp only [b3]; omega⟩, ?_⟩
    rw [w2]
    congr 1
    apply List.ext_getElem
    · simp [ws]
    · intro i h1 h2
      simp [List.getElem?_eq_getElem h1]
  choose! f hf using key
  calc _ ≤ #((univ : Finset (Fin (s + 1) × (Fin s → Mark m n))) ×ˢ
        ({Y : Table m n | Reg a c Y ∧ m - (real Y).rank = k} : Finset _)) := by
        apply card_le_card_of_injOn f
        · intro Y hY
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hY
          simpa using (hf Y hY).1
        · intro Y hY Z hZ e
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hY hZ
          apply real_injective
          rw [(hf Y hY).2, (hf Z hZ).2, e]
    _ = _ := by
        rw [card_product, card_univ]
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
        congr 2
        rw [pow_mul]; congr 1; ring

end MarginLowRank
