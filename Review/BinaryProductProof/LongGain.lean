module

public import Review.BinaryProductProof.LongBase
public import Review.BinaryProductProof.LongWidth

@[expose] public section

/-!
# The projected product dominates when at least t restrictions are single

If there are several double classes, the agreeing projection first
forces x > b/3. A positive gain would then force their rank close to h,
leaving too few possibilities for the changed rows.
-/

noncomputable section
namespace SignProjection.Length

open Finset Hierarchy Spectrum
open scoped Classical

variable {D : Cut} {h t : ℕ}

/-- Clear the factor two in the first endpoint. -/
private lemma lower_product (p : Step D h t) :
    3*(h+2)*H h ≤ 2*(D.S.a*D.S.b) := by
  have low : (h+2)*3*2^(h-2) ≤ D.S.a*D.S.b := (le_max_left _ _).trans p.big
  have hs := p.size
  rw [show H h = 2^(h-2)*2 from pow_step (by omega : 1 ≤ h-1)]
  nlinarith only [low]

private lemma rows_large (p : Step D h t) : h < D.a₀ := by
  by_contra! small
  have ha : D.S.a ≤ 2*h := by have := D.a_le; have := D.a_eq; omega
  have growth := Boundary.growth p.size
  nlinarith only [lower_product p, Nat.mul_le_mul ha (p.order.trans ha),
    Nat.mul_le_mul_left h growth, growth, p.size, Nat.zero_le (h*h)]

private lemma first_strict (p : Step D h t) : D.a₀*D.c < h*H h := by
  have hs := p.size
  refine (agree_first hs p.rank (rows_large p) p.agree_large).trans_lt ?_
  unfold Boundary.first
  have eq : h = h-1+1 := by omega
  nlinarith only [Boundary.growth hs, hs, eq, congrArg (· * H h) eq]

/-- If x ≤ y, then (a₀−2a₁)(y−x) is nonnegative. Expanding gives
2ab ≤ 3a₀c + 6xa₁, which contradicts the first endpoint. -/
private lemma doubles (p : Step D h t) (g : Geometry D h) (hx : 2 ≤ D.x) :
    D.S.b < 3*D.x := by
  by_contra! few
  have le : D.x ≤ D.y := by have := D.b_eq; omega
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le le
  have low := lower_product p
  have first := first_strict p
  rw [D.a_eq, D.b_eq, hu] at low
  rw [D.c_eq, hu] at first
  nlinarith only [low, first, changed_pairs p.size p.rank, Nat.mul_le_mul_right u (g.ratio hx)]

/-- A positive gain forces 2h−t < 2p+6, leaving at most ceil(t/2)+2
dimensions for the changed row patterns. -/
private lemma few_changed (p : Step D h t) (g : Geometry D h) (many : D.S.b < 3*D.x)
    (gain : 2*(D.a₀*D.c) < D.S.a*D.S.b) : D.a₁ ≤ 2^(scale t+2) := by
  have pay : D.S.a*D.S.b < 2*D.a₀*D.x + 2*D.S.b*D.a₁ := by
    rw [D.a_eq, D.b_eq, D.c_eq] at gain
    rw [D.a_eq, D.b_eq]
    nlinarith only [gain]
  have low : (2*h-t)*H h ≤ D.S.a*D.S.b := by
    have le : (2*h-t)*(H h+2^t) ≤ D.S.a*D.S.b := (le_max_right _ _).trans p.big
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans le
  have floor : 2*h-t < 2*D.p+6 := by
    apply Nat.lt_of_mul_lt_mul_right (a := H h)
    nlinarith only [low, pay, g.paired, Nat.mul_le_mul_right D.a₁ many.le,
      changed_pairs p.size p.rank]
  exact g.changed.trans (Nat.pow_le_pow_right (by decide) (by unfold scale; omega))

/-- The singles require more changed rows than the width budget permits. -/
private lemma gain_contradiction (v : Active h t) (p : Step D h t)
    (few : D.a₁ ≤ 2^(scale t+2)) (gain : 2*(D.a₀*D.c) < D.S.a*D.S.b) : False := by
  have cap := v.cap p.toCandidate
  have loss : D.a₀*D.y < D.S.b*D.a₁ := by
    rw [D.a_eq, D.b_eq, D.c_eq] at gain
    rw [D.b_eq]
    nlinarith only [gain]
  have short : D.S.a*t < (width h t+t)*2^(scale t+2) := by
    have req : D.S.a*t < (D.S.b+t)*D.a₁ := by
      rw [D.a_eq]
      nlinarith only [loss, Nat.mul_le_mul_left D.a₀ p.singles]
    exact req.trans_le (Nat.mul_le_mul (Nat.add_le_add_right cap t) few)
  have tiny := (Nat.mul_lt_mul_of_pos_left short D.S.b_pos).trans_le
    (Nat.mul_le_mul_right _ cap)
  nlinarith only [tiny, v.budget, Nat.mul_le_mul_right t (lower_product p), Nat.zero_le (t*H h)]

/-- In the active range, at least t single classes force the original
product to be at most twice the product on the agreeing rows. -/
theorem no_gain (v : Active h t) (p : Step D h t) (g : Geometry D h) :
    D.S.a*D.S.b ≤ 2*(D.a₀*D.c) := by
  by_cases one : D.x = 1
  · have dep : D.S.rank < D.S.b := by
      have := p.rank
      have := p.wide
      have := v.room
      omega
    have gram := D.gram dep
    rw [show D.S.b-1 = D.c by have := D.b_eq; have := D.c_eq; omega] at gram
    nlinarith only [gram]
  · have hx : 2 ≤ D.x := by have : 0 < D.x := D.pairs.a_pos; omega
    by_contra! gain
    exact gain_contradiction v p (few_changed p g (doubles p g hx) gain) gain

end SignProjection.Length
