module

public import Review.NearFair.Analytic.BalancedPairProbability

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov
open _root_.NearFair

abbrev ThetaCircuitFiber (t : ℕ) := Fin 6 ⊕ Fin t

def thetaCircuitPattern (c : Fin 6 → Fin 3) (t : ℕ)
    (x : ThetaCircuitFiber t → Bool) : Prop :=
  theta (fun i => x (Sum.inl i)) ∧
    (∑ i : Fin 6, ((c i).val - 1 : ℤ) * signInt (x (Sum.inl i))) +
      (∑ j : Fin t, signInt (x (Sum.inr j))) = 0

instance thetaCircuitPatternDecidable (c : Fin 6 → Fin 3) (t : ℕ) :
    DecidablePred (thetaCircuitPattern c t) := fun _x => inferInstanceAs (Decidable (_ ∧ _ = (0 : ℤ)))

def ThetaCoefficientSpan (c : Fin 6 → Fin 3) : Prop :=
  c 0 = c 1 ∧ c 2 = c 3 ∧ c 4 = c 5 ∧
    ((c 0).val : ℤ) + (c 2).val + (c 4).val = 3

instance thetaCoefficientSpanDecidable (c : Fin 6 → Fin 3) : Decidable (ThetaCoefficientSpan c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def thetaCircuitSupport (c : Fin 6 → Fin 3) : ℕ :=
  ((univ : Finset (Fin 6)).filter (fun i => c i ≠ 1)).card

def thetaCircuitRep : Fin 56 → Fin 6 → Fin 3 :=
  ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 2], ![0, 0, 0, 0, 2, 2], ![0, 0, 0, 1, 0, 1], ![0, 0, 0, 1, 0, 2], ![0, 0, 0, 1, 1, 1], ![0, 0, 0, 1, 1, 2], ![0, 0, 0, 1, 2, 2], ![0, 0, 0, 2, 0, 2], ![0, 0, 0, 2, 1, 1], ![0, 0, 0, 2, 1, 2], ![0, 0, 0, 2, 2, 2], ![0, 0, 1, 1, 1, 1], ![0, 0, 1, 1, 1, 2], ![0, 0, 1, 1, 2, 2], ![0, 0, 1, 2, 1, 2], ![0, 0, 1, 2, 2, 2], ![0, 0, 2, 2, 2, 2], ![0, 1, 0, 1, 0, 1], ![0, 1, 0, 1, 0, 2], ![0, 1, 0, 1, 1, 1], ![0, 1, 0, 1, 1, 2], ![0, 1, 0, 1, 2, 2], ![0, 1, 0, 2, 0, 2], ![0, 1, 0, 2, 1, 1], ![0, 1, 0, 2, 1, 2], ![0, 1, 0, 2, 2, 2], ![0, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 2], ![0, 1, 1, 1, 2, 2], ![0, 1, 1, 2, 1, 2], ![0, 1, 1, 2, 2, 2], ![0, 1, 2, 2, 2, 2], ![0, 2, 0, 2, 0, 2], ![0, 2, 0, 2, 1, 1], ![0, 2, 0, 2, 1, 2], ![0, 2, 0, 2, 2, 2], ![0, 2, 1, 1, 1, 1], ![0, 2, 1, 1, 1, 2], ![0, 2, 1, 1, 2, 2], ![0, 2, 1, 2, 1, 2], ![0, 2, 1, 2, 2, 2], ![0, 2, 2, 2, 2, 2], ![1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 2], ![1, 1, 1, 1, 2, 2], ![1, 1, 1, 2, 1, 2], ![1, 1, 1, 2, 2, 2], ![1, 1, 2, 2, 2, 2], ![1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 2, 2], ![1, 2, 2, 2, 2, 2], ![2, 2, 2, 2, 2, 2]]

def thetaAutomorphism : Fin 48 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 4], ![0, 1, 3, 2, 4, 5], ![0, 1, 3, 2, 5, 4], ![1, 0, 2, 3, 4, 5], ![1, 0, 2, 3, 5, 4], ![1, 0, 3, 2, 4, 5], ![1, 0, 3, 2, 5, 4], ![0, 1, 4, 5, 2, 3], ![0, 1, 4, 5, 3, 2], ![0, 1, 5, 4, 2, 3], ![0, 1, 5, 4, 3, 2], ![1, 0, 4, 5, 2, 3], ![1, 0, 4, 5, 3, 2], ![1, 0, 5, 4, 2, 3], ![1, 0, 5, 4, 3, 2], ![2, 3, 0, 1, 4, 5], ![2, 3, 0, 1, 5, 4], ![2, 3, 1, 0, 4, 5], ![2, 3, 1, 0, 5, 4], ![3, 2, 0, 1, 4, 5], ![3, 2, 0, 1, 5, 4], ![3, 2, 1, 0, 4, 5], ![3, 2, 1, 0, 5, 4], ![2, 3, 4, 5, 0, 1], ![2, 3, 4, 5, 1, 0], ![2, 3, 5, 4, 0, 1], ![2, 3, 5, 4, 1, 0], ![3, 2, 4, 5, 0, 1], ![3, 2, 4, 5, 1, 0], ![3, 2, 5, 4, 0, 1], ![3, 2, 5, 4, 1, 0], ![4, 5, 0, 1, 2, 3], ![4, 5, 0, 1, 3, 2], ![4, 5, 1, 0, 2, 3], ![4, 5, 1, 0, 3, 2], ![5, 4, 0, 1, 2, 3], ![5, 4, 0, 1, 3, 2], ![5, 4, 1, 0, 2, 3], ![5, 4, 1, 0, 3, 2], ![4, 5, 2, 3, 0, 1], ![4, 5, 2, 3, 1, 0], ![4, 5, 3, 2, 0, 1], ![4, 5, 3, 2, 1, 0], ![5, 4, 2, 3, 0, 1], ![5, 4, 2, 3, 1, 0], ![5, 4, 3, 2, 0, 1], ![5, 4, 3, 2, 1, 0]]

def thetaCoefficientCode (c : Fin 6 → Fin 3) : Fin 729 :=
  ⟨(c 0).val + 3 * (c 1).val + 9 * (c 2).val + 27 * (c 3).val +
    81 * (c 4).val + 243 * (c 5).val, by
    have h0 := (c 0).isLt; have h1 := (c 1).isLt; have h2 := (c 2).isLt
    have h3 := (c 3).isLt; have h4 := (c 4).isLt; have h5 := (c 5).isLt
    omega⟩

def thetaClassTable : Fin 27 → Fin 27 → Fin 56 :=
  ![![0, 1, 2, 1, 3, 4, 2, 4, 5, 1, 6, 7, 6, 8, 9, 7, 9, 10, 2, 7, 11, 7, 12, 13, 11, 13, 14], ![1, 6, 7, 6, 8, 9, 7, 9, 10, 3, 8, 12, 8, 15, 16, 12, 16, 17, 4, 9, 13, 9, 16, 18, 13, 18, 19], ![2, 7, 11, 7, 12, 13, 11, 13, 14, 4, 9, 13, 9, 16, 18, 13, 18, 19, 5, 10, 14, 10, 17, 19, 14, 19, 20], ![1, 6, 7, 6, 8, 9, 7, 9, 10, 6, 21, 22, 21, 23, 24, 22, 24, 25, 7, 22, 26, 22, 27, 28, 26, 28, 29], ![6, 21, 22, 21, 23, 24, 22, 24, 25, 8, 23, 27, 23, 30, 31, 27, 31, 32, 9, 24, 28, 24, 31, 33, 28, 33, 34], ![7, 22, 26, 22, 27, 28, 26, 28, 29, 9, 24, 28, 24, 31, 33, 28, 33, 34, 10, 25, 29, 25, 32, 34, 29, 34, 35], ![2, 7, 11, 7, 12, 13, 11, 13, 14, 7, 22, 26, 22, 27, 28, 26, 28, 29, 11, 26, 36, 26, 37, 38, 36, 38, 39], ![7, 22, 26, 22, 27, 28, 26, 28, 29, 12, 27, 37, 27, 40, 41, 37, 41, 42, 13, 28, 38, 28, 41, 43, 38, 43, 44], ![11, 26, 36, 26, 37, 38, 36, 38, 39, 13, 28, 38, 28, 41, 43, 38, 43, 44, 14, 29, 39, 29, 42, 44, 39, 44, 45], ![1, 6, 7, 6, 8, 9, 7, 9, 10, 6, 21, 22, 21, 23, 24, 22, 24, 25, 7, 22, 26, 22, 27, 28, 26, 28, 29], ![6, 21, 22, 21, 23, 24, 22, 24, 25, 8, 23, 27, 23, 30, 31, 27, 31, 32, 9, 24, 28, 24, 31, 33, 28, 33, 34], ![7, 22, 26, 22, 27, 28, 26, 28, 29, 9, 24, 28, 24, 31, 33, 28, 33, 34, 10, 25, 29, 25, 32, 34, 29, 34, 35], ![3, 8, 12, 8, 15, 16, 12, 16, 17, 8, 23, 27, 23, 30, 31, 27, 31, 32, 12, 27, 37, 27, 40, 41, 37, 41, 42], ![8, 23, 27, 23, 30, 31, 27, 31, 32, 15, 30, 40, 30, 46, 47, 40, 47, 48, 16, 31, 41, 31, 47, 49, 41, 49, 50], ![12, 27, 37, 27, 40, 41, 37, 41, 42, 16, 31, 41, 31, 47, 49, 41, 49, 50, 17, 32, 42, 32, 48, 50, 42, 50, 51], ![4, 9, 13, 9, 16, 18, 13, 18, 19, 9, 24, 28, 24, 31, 33, 28, 33, 34, 13, 28, 38, 28, 41, 43, 38, 43, 44], ![9, 24, 28, 24, 31, 33, 28, 33, 34, 16, 31, 41, 31, 47, 49, 41, 49, 50, 18, 33, 43, 33, 49, 52, 43, 52, 53], ![13, 28, 38, 28, 41, 43, 38, 43, 44, 18, 33, 43, 33, 49, 52, 43, 52, 53, 19, 34, 44, 34, 50, 53, 44, 53, 54], ![2, 7, 11, 7, 12, 13, 11, 13, 14, 7, 22, 26, 22, 27, 28, 26, 28, 29, 11, 26, 36, 26, 37, 38, 36, 38, 39], ![7, 22, 26, 22, 27, 28, 26, 28, 29, 12, 27, 37, 27, 40, 41, 37, 41, 42, 13, 28, 38, 28, 41, 43, 38, 43, 44], ![11, 26, 36, 26, 37, 38, 36, 38, 39, 13, 28, 38, 28, 41, 43, 38, 43, 44, 14, 29, 39, 29, 42, 44, 39, 44, 45], ![4, 9, 13, 9, 16, 18, 13, 18, 19, 9, 24, 28, 24, 31, 33, 28, 33, 34, 13, 28, 38, 28, 41, 43, 38, 43, 44], ![9, 24, 28, 24, 31, 33, 28, 33, 34, 16, 31, 41, 31, 47, 49, 41, 49, 50, 18, 33, 43, 33, 49, 52, 43, 52, 53], ![13, 28, 38, 28, 41, 43, 38, 43, 44, 18, 33, 43, 33, 49, 52, 43, 52, 53, 19, 34, 44, 34, 50, 53, 44, 53, 54], ![5, 10, 14, 10, 17, 19, 14, 19, 20, 10, 25, 29, 25, 32, 34, 29, 34, 35, 14, 29, 39, 29, 42, 44, 39, 44, 45], ![10, 25, 29, 25, 32, 34, 29, 34, 35, 17, 32, 42, 32, 48, 50, 42, 50, 51, 19, 34, 44, 34, 50, 53, 44, 53, 54], ![14, 29, 39, 29, 42, 44, 39, 44, 45, 19, 34, 44, 34, 50, 53, 44, 53, 54, 20, 35, 45, 35, 51, 54, 45, 54, 55]]

def thetaPermTable : Fin 27 → Fin 27 → Fin 48 :=
  ![![0, 25, 25, 24, 24, 25, 24, 24, 24, 9, 35, 43, 33, 42, 43, 42, 42, 42, 9, 35, 35, 33, 42, 43, 33, 42, 42], ![8, 34, 41, 32, 40, 41, 40, 40, 40, 8, 34, 34, 32, 32, 41, 32, 40, 40, 9, 35, 35, 33, 33, 35, 33, 33, 42], ![8, 34, 34, 32, 40, 41, 32, 40, 40, 8, 34, 34, 32, 32, 34, 32, 32, 40, 8, 34, 34, 32, 32, 34, 32, 32, 32], ![1, 19, 27, 17, 26, 27, 26, 26, 26, 3, 7, 31, 3, 30, 31, 30, 30, 30, 11, 15, 39, 11, 46, 47, 37, 46, 46], ![1, 5, 27, 1, 26, 27, 26, 26, 26, 10, 14, 38, 10, 36, 45, 36, 44, 44, 11, 15, 39, 11, 37, 39, 37, 37, 46], ![10, 14, 38, 10, 44, 45, 36, 44, 44, 10, 14, 38, 10, 36, 38, 36, 36, 44, 10, 14, 38, 10, 36, 38, 36, 36, 36], ![1, 19, 19, 17, 26, 27, 17, 26, 26, 3, 7, 23, 3, 30, 31, 21, 30, 30, 3, 7, 7, 3, 30, 31, 3, 30, 30], ![1, 5, 19, 1, 26, 27, 17, 26, 26, 10, 14, 14, 10, 36, 45, 10, 44, 44, 11, 15, 15, 11, 37, 39, 11, 37, 46], ![1, 5, 5, 1, 26, 27, 1, 26, 26, 10, 14, 14, 10, 36, 38, 10, 36, 44, 10, 14, 14, 10, 36, 38, 10, 36, 36], ![0, 18, 25, 16, 24, 25, 24, 24, 24, 2, 6, 29, 2, 28, 29, 28, 28, 28, 9, 13, 35, 9, 42, 43, 33, 42, 42], ![0, 4, 25, 0, 24, 25, 24, 24, 24, 8, 12, 34, 8, 32, 41, 32, 40, 40, 9, 13, 35, 9, 33, 35, 33, 33, 42], ![8, 12, 34, 8, 40, 41, 32, 40, 40, 8, 12, 34, 8, 32, 34, 32, 32, 40, 8, 12, 34, 8, 32, 34, 32, 32, 32], ![0, 18, 18, 16, 16, 25, 16, 24, 24, 2, 6, 22, 2, 20, 29, 20, 28, 28, 2, 6, 6, 2, 20, 29, 2, 28, 28], ![0, 4, 18, 0, 16, 25, 16, 24, 24, 0, 4, 4, 0, 0, 25, 0, 24, 24, 9, 13, 13, 9, 9, 35, 9, 33, 42], ![0, 4, 4, 0, 16, 25, 0, 24, 24, 8, 12, 12, 8, 8, 34, 8, 32, 40, 8, 12, 12, 8, 8, 34, 8, 32, 32], ![1, 19, 19, 17, 17, 19, 17, 17, 26, 3, 7, 23, 3, 21, 23, 21, 21, 30, 3, 7, 7, 3, 21, 23, 3, 21, 30], ![1, 5, 19, 1, 17, 19, 17, 17, 26, 1, 5, 5, 1, 1, 19, 1, 17, 26, 3, 7, 7, 3, 3, 7, 3, 3, 30], ![1, 5, 5, 1, 17, 19, 1, 17, 26, 1, 5, 5, 1, 1, 5, 1, 1, 26, 10, 14, 14, 10, 10, 14, 10, 10, 36], ![0, 18, 18, 16, 24, 25, 16, 24, 24, 2, 6, 22, 2, 28, 29, 20, 28, 28, 2, 6, 6, 2, 28, 29, 2, 28, 28], ![0, 4, 18, 0, 24, 25, 16, 24, 24, 8, 12, 12, 8, 32, 41, 8, 40, 40, 9, 13, 13, 9, 33, 35, 9, 33, 42], ![0, 4, 4, 0, 24, 25, 0, 24, 24, 8, 12, 12, 8, 32, 34, 8, 32, 40, 8, 12, 12, 8, 32, 34, 8, 32, 32], ![0, 18, 18, 16, 16, 18, 16, 16, 24, 2, 6, 22, 2, 20, 22, 20, 20, 28, 2, 6, 6, 2, 20, 22, 2, 20, 28], ![0, 4, 18, 0, 16, 18, 16, 16, 24, 0, 4, 4, 0, 0, 18, 0, 16, 24, 2, 6, 6, 2, 2, 6, 2, 2, 28], ![0, 4, 4, 0, 16, 18, 0, 16, 24, 0, 4, 4, 0, 0, 4, 0, 0, 24, 8, 12, 12, 8, 8, 12, 8, 8, 32], ![0, 18, 18, 16, 16, 18, 16, 16, 16, 2, 6, 22, 2, 20, 22, 20, 20, 20, 2, 6, 6, 2, 20, 22, 2, 20, 20], ![0, 4, 18, 0, 16, 18, 16, 16, 16, 0, 4, 4, 0, 0, 18, 0, 16, 16, 2, 6, 6, 2, 2, 6, 2, 2, 20], ![0, 4, 4, 0, 16, 18, 0, 16, 16, 0, 4, 4, 0, 0, 4, 0, 0, 16, 0, 4, 4, 0, 0, 4, 0, 0, 0]]

def thetaTripleCode (a b c : Fin 3) : Fin 27 :=
  ⟨a.val + 3 * b.val + 9 * c.val, by omega⟩
def thetaCircuitClass (c : Fin 6 → Fin 3) : Fin 56 :=
  thetaClassTable (thetaTripleCode (c 3) (c 4) (c 5)) (thetaTripleCode (c 0) (c 1) (c 2))
def thetaCircuitPerm (c : Fin 6 → Fin 3) : Fin 48 :=
  thetaPermTable (thetaTripleCode (c 3) (c 4) (c 5)) (thetaTripleCode (c 0) (c 1) (c 2))

def coefficientHead (a b c : Fin 3) (v : Fin 3 → Fin 3) : Fin 6 → Fin 3 :=
  Fin.cons a (Fin.cons b (Fin.cons c v))

theorem thetaAutomorphism_bijective (a : Fin 48) : Function.Bijective (thetaAutomorphism a) := by
  revert a
  decide +kernel

theorem thetaAutomorphism_partition (a : Fin 48) :
    pairPartition (thetaAutomorphism a) = pairPartition id := by
  revert a
  decide +kernel

theorem thetaClass_0_0_0 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 0 0 0 v)) i =
      (coefficientHead 0 0 0 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 0 0 0 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 0 0 0 v))) ↔
      ThetaCoefficientSpan (coefficientHead 0 0 0 v)) := by
  revert v
  decide +kernel

theorem thetaClass_0_0_1 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 0 0 1 v)) i =
      (coefficientHead 0 0 1 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 0 0 1 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 0 0 1 v))) ↔
      ThetaCoefficientSpan (coefficientHead 0 0 1 v)) := by
  revert v
  decide +kernel

theorem thetaClass_0_0_2 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 0 0 2 v)) i =
      (coefficientHead 0 0 2 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 0 0 2 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 0 0 2 v))) ↔
      ThetaCoefficientSpan (coefficientHead 0 0 2 v)) := by
  revert v
  decide +kernel

theorem thetaClass_0_1_0 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 0 1 0 v)) i =
      (coefficientHead 0 1 0 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 0 1 0 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 0 1 0 v))) ↔
      ThetaCoefficientSpan (coefficientHead 0 1 0 v)) := by
  revert v
  decide +kernel

theorem thetaClass_0_1_1 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 0 1 1 v)) i =
      (coefficientHead 0 1 1 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 0 1 1 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 0 1 1 v))) ↔
      ThetaCoefficientSpan (coefficientHead 0 1 1 v)) := by
  revert v
  decide +kernel

theorem thetaClass_0_1_2 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 0 1 2 v)) i =
      (coefficientHead 0 1 2 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 0 1 2 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 0 1 2 v))) ↔
      ThetaCoefficientSpan (coefficientHead 0 1 2 v)) := by
  revert v
  decide +kernel

theorem thetaClass_0_2_0 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 0 2 0 v)) i =
      (coefficientHead 0 2 0 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 0 2 0 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 0 2 0 v))) ↔
      ThetaCoefficientSpan (coefficientHead 0 2 0 v)) := by
  revert v
  decide +kernel

theorem thetaClass_0_2_1 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 0 2 1 v)) i =
      (coefficientHead 0 2 1 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 0 2 1 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 0 2 1 v))) ↔
      ThetaCoefficientSpan (coefficientHead 0 2 1 v)) := by
  revert v
  decide +kernel

theorem thetaClass_0_2_2 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 0 2 2 v)) i =
      (coefficientHead 0 2 2 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 0 2 2 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 0 2 2 v))) ↔
      ThetaCoefficientSpan (coefficientHead 0 2 2 v)) := by
  revert v
  decide +kernel

theorem thetaClass_1_0_0 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 1 0 0 v)) i =
      (coefficientHead 1 0 0 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 1 0 0 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 1 0 0 v))) ↔
      ThetaCoefficientSpan (coefficientHead 1 0 0 v)) := by
  revert v
  decide +kernel

theorem thetaClass_1_0_1 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 1 0 1 v)) i =
      (coefficientHead 1 0 1 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 1 0 1 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 1 0 1 v))) ↔
      ThetaCoefficientSpan (coefficientHead 1 0 1 v)) := by
  revert v
  decide +kernel

theorem thetaClass_1_0_2 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 1 0 2 v)) i =
      (coefficientHead 1 0 2 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 1 0 2 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 1 0 2 v))) ↔
      ThetaCoefficientSpan (coefficientHead 1 0 2 v)) := by
  revert v
  decide +kernel

theorem thetaClass_1_1_0 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 1 1 0 v)) i =
      (coefficientHead 1 1 0 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 1 1 0 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 1 1 0 v))) ↔
      ThetaCoefficientSpan (coefficientHead 1 1 0 v)) := by
  revert v
  decide +kernel

theorem thetaClass_1_1_1 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 1 1 1 v)) i =
      (coefficientHead 1 1 1 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 1 1 1 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 1 1 1 v))) ↔
      ThetaCoefficientSpan (coefficientHead 1 1 1 v)) := by
  revert v
  decide +kernel

theorem thetaClass_1_1_2 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 1 1 2 v)) i =
      (coefficientHead 1 1 2 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 1 1 2 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 1 1 2 v))) ↔
      ThetaCoefficientSpan (coefficientHead 1 1 2 v)) := by
  revert v
  decide +kernel

theorem thetaClass_1_2_0 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 1 2 0 v)) i =
      (coefficientHead 1 2 0 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 1 2 0 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 1 2 0 v))) ↔
      ThetaCoefficientSpan (coefficientHead 1 2 0 v)) := by
  revert v
  decide +kernel

theorem thetaClass_1_2_1 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 1 2 1 v)) i =
      (coefficientHead 1 2 1 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 1 2 1 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 1 2 1 v))) ↔
      ThetaCoefficientSpan (coefficientHead 1 2 1 v)) := by
  revert v
  decide +kernel

theorem thetaClass_1_2_2 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 1 2 2 v)) i =
      (coefficientHead 1 2 2 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 1 2 2 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 1 2 2 v))) ↔
      ThetaCoefficientSpan (coefficientHead 1 2 2 v)) := by
  revert v
  decide +kernel

theorem thetaClass_2_0_0 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 2 0 0 v)) i =
      (coefficientHead 2 0 0 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 2 0 0 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 2 0 0 v))) ↔
      ThetaCoefficientSpan (coefficientHead 2 0 0 v)) := by
  revert v
  decide +kernel

theorem thetaClass_2_0_1 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 2 0 1 v)) i =
      (coefficientHead 2 0 1 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 2 0 1 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 2 0 1 v))) ↔
      ThetaCoefficientSpan (coefficientHead 2 0 1 v)) := by
  revert v
  decide +kernel

theorem thetaClass_2_0_2 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 2 0 2 v)) i =
      (coefficientHead 2 0 2 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 2 0 2 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 2 0 2 v))) ↔
      ThetaCoefficientSpan (coefficientHead 2 0 2 v)) := by
  revert v
  decide +kernel

theorem thetaClass_2_1_0 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 2 1 0 v)) i =
      (coefficientHead 2 1 0 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 2 1 0 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 2 1 0 v))) ↔
      ThetaCoefficientSpan (coefficientHead 2 1 0 v)) := by
  revert v
  decide +kernel

theorem thetaClass_2_1_1 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 2 1 1 v)) i =
      (coefficientHead 2 1 1 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 2 1 1 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 2 1 1 v))) ↔
      ThetaCoefficientSpan (coefficientHead 2 1 1 v)) := by
  revert v
  decide +kernel

theorem thetaClass_2_1_2 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 2 1 2 v)) i =
      (coefficientHead 2 1 2 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 2 1 2 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 2 1 2 v))) ↔
      ThetaCoefficientSpan (coefficientHead 2 1 2 v)) := by
  revert v
  decide +kernel

theorem thetaClass_2_2_0 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 2 2 0 v)) i =
      (coefficientHead 2 2 0 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 2 2 0 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 2 2 0 v))) ↔
      ThetaCoefficientSpan (coefficientHead 2 2 0 v)) := by
  revert v
  decide +kernel

theorem thetaClass_2_2_1 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 2 2 1 v)) i =
      (coefficientHead 2 2 1 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 2 2 1 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 2 2 1 v))) ↔
      ThetaCoefficientSpan (coefficientHead 2 2 1 v)) := by
  revert v
  decide +kernel

theorem thetaClass_2_2_2 (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead 2 2 2 v)) i =
      (coefficientHead 2 2 2 v) (thetaAutomorphism (thetaCircuitPerm (coefficientHead 2 2 2 v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead 2 2 2 v))) ↔
      ThetaCoefficientSpan (coefficientHead 2 2 2 v)) := by
  revert v
  decide +kernel

theorem thetaClass_cons (a b c : Fin 3) (v : Fin 3 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass (coefficientHead a b c v)) i =
      (coefficientHead a b c v)
        (thetaAutomorphism (thetaCircuitPerm (coefficientHead a b c v)) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass (coefficientHead a b c v))) ↔
      ThetaCoefficientSpan (coefficientHead a b c v)) := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact thetaClass_0_0_0 v
  · exact thetaClass_0_0_1 v
  · exact thetaClass_0_0_2 v
  · exact thetaClass_0_1_0 v
  · exact thetaClass_0_1_1 v
  · exact thetaClass_0_1_2 v
  · exact thetaClass_0_2_0 v
  · exact thetaClass_0_2_1 v
  · exact thetaClass_0_2_2 v
  · exact thetaClass_1_0_0 v
  · exact thetaClass_1_0_1 v
  · exact thetaClass_1_0_2 v
  · exact thetaClass_1_1_0 v
  · exact thetaClass_1_1_1 v
  · exact thetaClass_1_1_2 v
  · exact thetaClass_1_2_0 v
  · exact thetaClass_1_2_1 v
  · exact thetaClass_1_2_2 v
  · exact thetaClass_2_0_0 v
  · exact thetaClass_2_0_1 v
  · exact thetaClass_2_0_2 v
  · exact thetaClass_2_1_0 v
  · exact thetaClass_2_1_1 v
  · exact thetaClass_2_1_2 v
  · exact thetaClass_2_2_0 v
  · exact thetaClass_2_2_1 v
  · exact thetaClass_2_2_2 v

theorem thetaClass_correct (c : Fin 6 → Fin 3) :
    (∀ i, thetaCircuitRep (thetaCircuitClass c) i =
      c (thetaAutomorphism (thetaCircuitPerm c) i)) ∧
    (ThetaCoefficientSpan (thetaCircuitRep (thetaCircuitClass c)) ↔ ThetaCoefficientSpan c) := by
  have he : c = Fin.cons (c 0) (Fin.cons (c 1) (Fin.cons (c 2)
      (fun i => c i.succ.succ.succ))) := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact thetaClass_cons _ _ _ _

end FiniteMath.NearFair.Analytic
