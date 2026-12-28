module

public import Review.MarginPolyExtra.Iterate
public import Review.MarginPolyProof.Digraph

@[expose] public section

/-! # Reduction to the envelope integrals and the fixed-phase lift estimate -/

noncomputable section
namespace MarginPoly
open Finset MarginGood MarginCost MeasureTheory Filter
open scoped Classical

/-- Initial estimates on the scalar envelope. There are no congruences here. -/
def SharpBounds (η : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
    (d : ℝ) = p * n →
      Real.exp (-(0.51 * n * Real.log n)) ≤ denom n d ∧
      (∀ y : Fin n → T, envelope p d y ≤ 3 / 2) ∧
      (∫ y : Fin n → T, envelope p d y ^ n) ≤ 1 / 2 * (C * denom n d) ∧
      (∫ y : Fin n → T, envelope p d y ^ smallPower n) ≤
        1 / 2 * (Real.exp (C * n) * denom n d)

/-- A uniform bound on the number of lifts with a large odd translate at any
one fixed phase. This is the input from the short lists and the growing moment.
It uses no moment in the row phases. -/
def LiftTail (η : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ L : ℝ, A ≤ L ∧ ∃ k : ℕ, 1 ≤ k ∧ k * Real.log 2 ≤ 1.10 * L ∧
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∃ N : ℕ, ∀ n d : ℕ, N ≤ n →
      ∀ p, η ≤ p → p ≤ 1 - η → (d : ℝ) = p * n →
        ∀ s, MarginSingle.top δ p n ≤ s → s < last n d →
          FixedPhase n d s (s + 1 - k) k (threshold n d (s + 1)) (Real.exp (-(0.19 * L * n)))

variable {η p C L : ℝ} {n d t k : ℕ}

lemma tail_arithmetic (hC : 1 ≤ C) (large : 1000 * (C + 10) ≤ L)
    (hQ : k * Real.log 2 ≤ 1.10 * L) (hn : 0 < n) (hK : 1 ≤ last n d)
    (ht : t ≤ last n d) :
    let f := Real.exp (-(0.19 * L * n))
    f ≤ Real.exp (-(5 * n)) ∧
      (2 : ℝ) ^ n * (2 ^ k) ^ smallPower n * f * Real.exp (C * n) ≤
        Real.exp (-(5 * n)) * eps n d t := by
  intro f
  have ln : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have l : 0 < L := by linarith
  have hn' := mul_le_mul_of_nonneg_right large (Nat.cast_nonneg n)
  have c := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n)
  constructor
  · exact Real.exp_le_exp.2 (by linarith)
  have q : (smallPower n : ℝ) * (k * Real.log 2) ≤ 0.17 * n * (1.10 * L) :=
    mul_le_mul (Nat.floor_le (by positivity)) hQ
      (mul_nonneg (Nat.cast_nonneg _) (by linarith [Real.log_two_gt_d9])) (by positivity)
  have a : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_two_exp n) (by positivity)) (by unfold f; positivity))
      (by positivity)).trans ?_
  unfold f eps
  rw [a, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [(gap_bounds hn hK ht).2])

/-- No initial exception count or propagation estimate is assumed. -/
theorem reduction (hη : 0 < η) (hη1 : η ≤ 1 / 2) (sharp : SharpBounds η)
    (tail : LiftTail η) : DyadicMoments η := by
  obtain ⟨C, hC, N₁, H⟩ := sharp
  obtain ⟨L, large, k, hk, hQ, δ, hδ, hδ1, N₂, T₀⟩ :=
    tail (1000 * (C + 10)) (by linarith)
  obtain ⟨N₃, init⟩ := Start.initial hη hη1 hδ hδ1 k
  obtain ⟨N₄, prec⟩ := precisions hη hδ hδ1
  obtain ⟨N₅, log⟩ := exists_nat_ge (Real.exp 200)
  obtain ⟨N₆, largeN⟩ := exists_nat_ge (2 * (k : ℝ) / η)
  refine ⟨δ, hδ, hδ1, C, by linarith, max (max (max N₁ N₂) (max N₃ N₄))
    (max N₅ (max N₆ 1000)), ?_⟩
  intro n d hn p p1 p2 hd S
  have n0 : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have lg : 200 ≤ Real.log n := (Real.le_log_iff_exp_le nr).2 (log.trans (Nat.cast_le.2 (by omega)))
  have dn := degree_le (by linarith : p ≤ 1) hd
  obtain ⟨p0, mass, powN, powR⟩ := H n d (by omega) p p1 p2 hd
  have pos := (Real.exp_pos _).trans_le p0
  obtain ⟨S1, SK⟩ := prec n d (by omega) p p1 p2 hd
  change 1 ≤ S at S1
  change S < last n d at SK
  have K1 := S1.trans SK.le
  have ks : k ≤ S := by
    apply Nat.le_floor
    have l2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [le_div_iff₀ l2]
    have m := largeN.trans (Nat.cast_le.2 (show N₆ ≤ n by omega))
    rw [div_le_iff₀ hη] at m
    calc _ ≤ k * (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
      _ ≤ 1 / 2 * n * η := by linarith
      _ ≤ _ := by
        have := entropy_lower hη p1 p2
        have : 0 ≤ 1 - δ := by linarith
        gcongr; linarith
  obtain ⟨E, hE, seeds⟩ := init n d (by omega) p p1 p2 hd
  let B := Real.exp (C * n)
  have c0 : 0 < C := by linarith
  have b1 : 1 ≤ B := Real.one_le_exp (by positivity)
  have step (s : ℕ) : ∃ M : Finset (Point n (s + 1)), S ≤ s → s < last n d →
      (#M : ℝ) ≤ Real.exp (-(4 * n)) * ((2 : ℝ) ^ (s + 1)) ^ n ∧
      StepOK n d s (s + 1 - k) k (smallPower n) B (eps n d (s + 1))
        (threshold n d (s + 1)) M := by
    by_cases h : S ≤ s ∧ s < last n d
    · obtain ⟨f1, f2⟩ := tail_arithmetic hC large hQ n0 K1 (show s + 1 ≤ last n d by omega)
      obtain ⟨M, hm⟩ := make_marks (by omega : 2 ≤ n)
        (by omega : s + 1 - k + k = s + 1) (Real.exp_pos _) pos (Real.exp_pos _).le
        f1 f2 (T₀ n d (by omega) p p1 p2 hd s h.1 h.2)
      exact ⟨M, fun _ _ => hm⟩
    · exact ⟨∅, fun a b => (h ⟨a, b⟩).elim⟩
  choose M hm using step
  refine ⟨E, M, hE, fun s a b => (hm s a b).1, ?_⟩
  intro w bal norm both ok t tl tu avoid
  have base : ∀ j, S ≤ j + k → j ≤ S → Controlled d (smallPower n) C B (1 / 2) (reduce j w) := by
    intro j a b
    have seed := seeds w norm both ok j a b
    have powerBound := seed_power (by omega : 2 ≤ n) hη p1 p2 hd seed
    obtain ⟨z, bound⟩ := Start.envelope_at (by omega : 2 ≤ n) hη p1 p2 hd seed 0
    refine ⟨(bound.trans (mass _)).trans (by norm_num), ?_, ?_⟩
    · exact (powerBound n).trans ((mul_le_mul_of_nonneg_left powN (by positivity)).trans
        (le_of_eq (by ring)))
    · exact (powerBound (smallPower n)).trans
        ((mul_le_mul_of_nonneg_left powR (by positivity)).trans (le_of_eq (by unfold B; ring)))
  have cnt := iterate (by omega) lg hC b1 hk ks p0 bal
    (M := M) (fun s a b => (hm s a b).2) base tl tu avoid
  apply small_of_height dn
  exact cnt.2.1.trans (mul_le_of_le_one_left (by positivity) (allowance_le lg n0 K1 tu))

theorem digraphs_of_tail (cgm : MarginPairs.DenseEnumeration) (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (sharp : SharpBounds η) (tail : LiftTail η) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → η * n ≤ d → (d : ℝ) ≤ (1 - η) * n →
      LogRate D n (d / n) (MarginLoops.Answer.pr n d MarginDigraph.Singular) ∧
        ∀ b, LogRate D n (d / n) (MarginLoops.Answer.cond n d MarginDigraph.Singular
          (MarginLoops.Answer.Diagonal b)) :=
  digraphs cgm hη hη1 (reduction hη hη1 sharp tail)

end MarginPoly

#print axioms MarginPoly.reduction
#print axioms MarginPoly.digraphs_of_tail
