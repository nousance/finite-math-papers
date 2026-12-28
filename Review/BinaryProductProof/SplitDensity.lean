module

public import Review.BinaryProductProof.SplitDistance
public import Review.BinaryProductProof.SplitNumbers

@[expose] public section

/-! # Density of the terminal restriction

Charge each lost row against the original column count. The remaining
product forces both densities. The column density bounds the number of
cuts, which in turn controls the total cost of the lost rows.
-/

namespace SignProjection.Split

open Finset Length
open scoped Classical

variable {S T : System} {h k : ℕ}

private lemma cuts_le {q b : ℕ} (base : 5 ≤ q) (size : q+k = h+1)
    (width : b ≤ B h) (cols : 3*(q+1)*2^k < 4*b) : k ≤ K h := by
  by_contra! many
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show K h+1 ≤ k by omega)
  have coeff : h-K h+1 ≤ (q+1)*2^j := by
    rw [show h-K h+1 = q+1+j by omega]
    nlinarith only [Nat.mul_le_mul_left (q+1) (Hierarchy.pow_growth j), Nat.zero_le (q*j)]
  have twice : 2*B h ≤ (q+1)*2^k := by
    change 2*(2^K h*(h-K h+1)) ≤ _
    rw [e, pow_add, pow_succ]
    nlinarith only [Nat.mul_le_mul_left (2*2^K h) coeff]
  nlinarith only [cols, width, twice, Nat.zero_le b]

theorem Terminal.dense (endpt : Terminal S T h k) (a : Above S h) : Dense S T h k := by
  have cap := a.width
  have step : L h*S.b ≤ C h := by
    have one : 1 ≤ 2*K h := by unfold K scale u; omega
    exact (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ one) cap).trans (budget a.size)
  have retained : (T.rank+1)*C h < T.a*S.b := by
    nlinarith only [a.product, Nat.mul_le_mul_right S.b endpt.loss,
      Nat.mul_le_mul_left k step, congrArg (· * C h) endpt.size]
  have power : 8*C h = 3*2^T.rank*2^k := by
    rw [C, mul_assoc 3, ← pow_add, endpt.size, show h+1 = h-2+3 by have := a.size; omega,
      pow_add]
    ring
  have rows : 3*2^T.rank < 8*T.a := by
    have lift := endpt.lift
    rw [endpt.width] at lift
    apply Nat.lt_of_mul_lt_mul_left (a:=T.rank*2^k)
    nlinarith only [retained, Nat.mul_le_mul_left T.a lift,
      congrArg (T.rank * ·) power, Nat.zero_le (C h)]
  have cols : 3*(T.rank+1)*2^k < 4*S.b := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^T.rank)
    nlinarith only [retained, Nat.mul_le_mul_right S.b T.a_bound,
      congrArg ((T.rank+1) * ·) power]
  have cuts := cuts_le endpt.base endpt.size cap cols
  have loss : S.a-T.a ≤ K h*L h := by
    have head : S.a-T.a ≤ k*L h := by have := endpt.loss; omega
    exact head.trans (Nat.mul_le_mul_right _ cuts)
  refine ⟨endpt, rows, cols, ?_⟩
  calc
    _ ≤ 2*(K h*L h)*B h := Nat.mul_le_mul (Nat.mul_le_mul_left _ loss) cap
    _ ≤ C h := by rw [← mul_assoc]; exact budget a.size

end SignProjection.Split
