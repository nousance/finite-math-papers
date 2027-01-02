module

public import Review.WalkRangeProof.PathCertificates
public import Review.WalkRangeProof.EntryCertificates

@[expose] public section

/-!
# Two families of paths

The first family serves small projection entries and the second one large entries, which
occur only near the end a = 1. In both families the projection entry stays fixed while
the path parameter moves.
-/

noncomputable section
namespace LazyWalk.Range

/-- The first family, its derivative and the coefficient of the displacement. -/
def low (l a : ℝ) : ℝ :=
  a / 8 + (1 - a) * (a / 50 + 9 * l / 20 - 7 * l ^ 2 / (8 * a))

def lowSlope (l a : ℝ) : ℝ :=
  1 / 8 - (a / 50 + 9 * l / 20 - 7 * l ^ 2 / (8 * a)) +
    (1 - a) * (1 / 50 + 7 * l ^ 2 / (8 * a ^ 2))

def lowTurn (l a : ℝ) : ℝ := a - 7 * l / 10 - 9 * a ^ 2 / 20

/-- The second family. -/
def high (l a : ℝ) : ℝ := a / 8 + (1 - a) * (29 / 50 * a - 23 / 25 * l)

def highSlope (l a : ℝ) : ℝ := 1 / 8 - (29 / 50 * a - 23 / 25 * l) + (1 - a) * (29 / 50)

def highTurn (l a : ℝ) : ℝ := 29 / 100 * a - 6 / 25 * l

private lemma low_scaled {a x : ℝ} (ha : a ≠ 0) :
    low (x * a) a = a * (1 / 8 + (1 - a) * (1 / 50 + 9 / 20 * x - 7 / 8 * x ^ 2)) := by
  unfold low; field_simp

private lemma lowSlope_scaled {a x : ℝ} (ha : a ≠ 0) :
    lowSlope (x * a) a = 1 / 8 - a * (1 / 50 + 9 / 20 * x - 7 / 8 * x ^ 2) +
      (1 - a) * (1 / 50 + 7 / 8 * x ^ 2) := by
  unfold lowSlope; field_simp

set_option maxHeartbeats 1000000 in
theorem slack_low {a l : ℝ} (ha : 8 / 25 ≤ a) (ha' : a ≤ 1) (hl : 0 ≤ l)
    (h : l ≤ 4 / 5 * a ∨ 7 / 10 ≤ a ∧ l ≤ 19 / 20 * a ∧ l ≤ 19 / 25) :
    Slack a l (low l a) (lowSlope l a) (lowTurn l a) := by
  have hp : 0 < a := by linarith
  obtain ⟨x, rfl⟩ : ∃ x, l = x * a := ⟨l / a, by field_simp⟩
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_left hl hp
  intro t ht ht'
  have key (h : 0 ≤ (-49/16)*a^4*x^5*t^2 + (63/20)*a^4*x^4*t^2 + (-67/100)*a^4*x^3*t^2 + (-9/125)*a^4*x^2*t^2 + (-1/625)*a^4*x*t^2 + (49/8)*a^3*x^5*t^2 + (-63/10)*a^3*x^4*t^2 + (-63/20)*a^3*x^3*t^3 + (519/100)*a^3*x^3*t^2 + (-21/4)*a^3*x^3*t + (81/50)*a^3*x^2*t^3 + (-389/250)*a^3*x^2*t^2 + (27/10)*a^3*x^2*t + (9/125)*a^3*x*t^3 + (-143/625)*a^3*x*t^2 + (3/25)*a^3*x*t + (-4/625)*a^3*t^2 + (-49/16)*a^2*x^5*t^2 + (-49/10)*a^2*x^4*t^3 + (469/40)*a^2*x^4*t^2 + (-49/4)*a^2*x^4*t + (1267/100)*a^2*x^3*t^3 + (-1873/100)*a^2*x^3*t^2 + (791/60)*a^2*x^3*t + (35/2)*a^2*x^3 + (-4129/500)*a^2*x^2*t^3 + (4827/1000)*a^2*x^2*t^2 + (-149/50)*a^2*x^2*t + (-9)*a^2*x^2 + (469/500)*a^2*x*t^3 + (-16871/10000)*a^2*x*t^2 + (2173/1500)*a^2*x*t + (-2/5)*a^2*x + (81/400)*a^2*t^4 + (639/2000)*a^2*t^3 + (-29/250)*a^2*t^2 + (-241/2500)*a^2*t + (49/10)*a*x^4*t^3 + (-833/40)*a*x^4*t^2 + (49/2)*a*x^4*t + (-721/50)*a*x^3*t^3 + (3171/100)*a*x^3*t^2 + (-308/15)*a*x^3*t + (-35/2)*a*x^3 + (7729/500)*a*x^2*t^3 + (-5009/375)*a*x^2*t^2 + (712/75)*a*x^2*t + (-5)*a*x^2 + (63/100)*a*x*t^4 + (-1939/500)*a*x*t^3 + (473/100)*a*x*t^2 + (1601/375)*a*x*t + (25/6)*a*x + (-9/10)*a*t^4 + (-691/500)*a*t^3 + (-3397/3000)*a*t^2 + (-877/3750)*a*t + (49/4)*x^4*t^2 + (-49/4)*x^4*t + (49/10)*x^3*t^3 + (-35/2)*x^3*t^2 + (63/5)*x^3*t + (49/100)*x^2*t^4 + (-1001/100)*x^2*t^3 + (121/30)*x^2*t^2 + (1243/150)*x^2*t + (7)*x^2 + (-7/5)*x*t^4 + (2441/750)*x*t^3 + (-1/6)*x*t^2 + (-2311/125)*x*t + (32/15)*x + (1)*t^4 + (112/75)*t^3 + (68869/22500)*t^2 + (-12769/22500)*t + (13/75)) :
      0 ≤ t ^ 2 * a ^ 2 * ((-49/16)*a^4*x^5*t^2 + (63/20)*a^4*x^4*t^2 + (-67/100)*a^4*x^3*t^2 + (-9/125)*a^4*x^2*t^2 + (-1/625)*a^4*x*t^2 + (49/8)*a^3*x^5*t^2 + (-63/10)*a^3*x^4*t^2 + (-63/20)*a^3*x^3*t^3 + (519/100)*a^3*x^3*t^2 + (-21/4)*a^3*x^3*t + (81/50)*a^3*x^2*t^3 + (-389/250)*a^3*x^2*t^2 + (27/10)*a^3*x^2*t + (9/125)*a^3*x*t^3 + (-143/625)*a^3*x*t^2 + (3/25)*a^3*x*t + (-4/625)*a^3*t^2 + (-49/16)*a^2*x^5*t^2 + (-49/10)*a^2*x^4*t^3 + (469/40)*a^2*x^4*t^2 + (-49/4)*a^2*x^4*t + (1267/100)*a^2*x^3*t^3 + (-1873/100)*a^2*x^3*t^2 + (791/60)*a^2*x^3*t + (35/2)*a^2*x^3 + (-4129/500)*a^2*x^2*t^3 + (4827/1000)*a^2*x^2*t^2 + (-149/50)*a^2*x^2*t + (-9)*a^2*x^2 + (469/500)*a^2*x*t^3 + (-16871/10000)*a^2*x*t^2 + (2173/1500)*a^2*x*t + (-2/5)*a^2*x + (81/400)*a^2*t^4 + (639/2000)*a^2*t^3 + (-29/250)*a^2*t^2 + (-241/2500)*a^2*t + (49/10)*a*x^4*t^3 + (-833/40)*a*x^4*t^2 + (49/2)*a*x^4*t + (-721/50)*a*x^3*t^3 + (3171/100)*a*x^3*t^2 + (-308/15)*a*x^3*t + (-35/2)*a*x^3 + (7729/500)*a*x^2*t^3 + (-5009/375)*a*x^2*t^2 + (712/75)*a*x^2*t + (-5)*a*x^2 + (63/100)*a*x*t^4 + (-1939/500)*a*x*t^3 + (473/100)*a*x*t^2 + (1601/375)*a*x*t + (25/6)*a*x + (-9/10)*a*t^4 + (-691/500)*a*t^3 + (-3397/3000)*a*t^2 + (-877/3750)*a*t + (49/4)*x^4*t^2 + (-49/4)*x^4*t + (49/10)*x^3*t^3 + (-35/2)*x^3*t^2 + (63/5)*x^3*t + (49/100)*x^2*t^4 + (-1001/100)*x^2*t^3 + (121/30)*x^2*t^2 + (1243/150)*x^2*t + (7)*x^2 + (-7/5)*x*t^4 + (2441/750)*x*t^3 + (-1/6)*x*t^2 + (-2311/125)*x*t + (32/15)*x + (1)*t^4 + (112/75)*t^3 + (68869/22500)*t^2 + (-12769/22500)*t + (13/75)) := mul_nonneg (by positivity) h
  have base : 0 ≤ (-49/16)*a^4*x^5*t^2 + (63/20)*a^4*x^4*t^2 + (-67/100)*a^4*x^3*t^2 + (-9/125)*a^4*x^2*t^2 + (-1/625)*a^4*x*t^2 + (49/8)*a^3*x^5*t^2 + (-63/10)*a^3*x^4*t^2 + (-63/20)*a^3*x^3*t^3 + (519/100)*a^3*x^3*t^2 + (-21/4)*a^3*x^3*t + (81/50)*a^3*x^2*t^3 + (-389/250)*a^3*x^2*t^2 + (27/10)*a^3*x^2*t + (9/125)*a^3*x*t^3 + (-143/625)*a^3*x*t^2 + (3/25)*a^3*x*t + (-4/625)*a^3*t^2 + (-49/16)*a^2*x^5*t^2 + (-49/10)*a^2*x^4*t^3 + (469/40)*a^2*x^4*t^2 + (-49/4)*a^2*x^4*t + (1267/100)*a^2*x^3*t^3 + (-1873/100)*a^2*x^3*t^2 + (791/60)*a^2*x^3*t + (35/2)*a^2*x^3 + (-4129/500)*a^2*x^2*t^3 + (4827/1000)*a^2*x^2*t^2 + (-149/50)*a^2*x^2*t + (-9)*a^2*x^2 + (469/500)*a^2*x*t^3 + (-16871/10000)*a^2*x*t^2 + (2173/1500)*a^2*x*t + (-2/5)*a^2*x + (81/400)*a^2*t^4 + (639/2000)*a^2*t^3 + (-29/250)*a^2*t^2 + (-241/2500)*a^2*t + (49/10)*a*x^4*t^3 + (-833/40)*a*x^4*t^2 + (49/2)*a*x^4*t + (-721/50)*a*x^3*t^3 + (3171/100)*a*x^3*t^2 + (-308/15)*a*x^3*t + (-35/2)*a*x^3 + (7729/500)*a*x^2*t^3 + (-5009/375)*a*x^2*t^2 + (712/75)*a*x^2*t + (-5)*a*x^2 + (63/100)*a*x*t^4 + (-1939/500)*a*x*t^3 + (473/100)*a*x*t^2 + (1601/375)*a*x*t + (25/6)*a*x + (-9/10)*a*t^4 + (-691/500)*a*t^3 + (-3397/3000)*a*t^2 + (-877/3750)*a*t + (49/4)*x^4*t^2 + (-49/4)*x^4*t + (49/10)*x^3*t^3 + (-35/2)*x^3*t^2 + (63/5)*x^3*t + (49/100)*x^2*t^4 + (-1001/100)*x^2*t^3 + (121/30)*x^2*t^2 + (1243/150)*x^2*t + (7)*x^2 + (-7/5)*x*t^4 + (2441/750)*x*t^3 + (-1/6)*x*t^2 + (-2311/125)*x*t + (32/15)*x + (1)*t^4 + (112/75)*t^3 + (68869/22500)*t^2 + (-12769/22500)*t + (13/75) := by
    rcases le_or_gt x (4 / 5) with h₁ | h₁
    · exact corner ha ha' hx h₁ ht ht'
    · obtain ⟨h₂, h₃, h₄⟩ := h.resolve_left fun h' => by
        have := le_of_mul_le_mul_right h' hp
        linarith
      have h₅ : x ≤ 19 / 20 := le_of_mul_le_mul_right h₃ hp
      rcases le_or_gt a (21 / 25) with h₆ | h₆
      · exact cornerA h₂ h₆ h₁.le h₅ ht ht'
      · rcases le_or_gt a (89 / 100) with h₇ | h₇
        · exact cornerB h₆.le h₇ h₁.le (by nlinarith) ht ht'
        · rcases le_or_gt a (19 / 20) with h₈ | h₈
          · exact cornerC h₇.le h₈ h₁.le (by nlinarith) ht ht'
          · nlinarith
  have hk := key base
  rw [low_scaled hp.ne', lowSlope_scaled hp.ne', ← sub_nonneg]
  refine hk.trans_eq ?_
  unfold fac num lowTurn
  ring

set_option maxHeartbeats 1000000 in
theorem slack_high {a l : ℝ} (ha : 4 / 5 ≤ a) (ha' : a ≤ 1) (hl : 3 / 4 ≤ l) (hl' : l ≤ 1) :
    Slack a l (high l a) (highSlope l a) (highTurn l a) := by
  intro t ht ht'
  have hk := mul_nonneg (sq_nonneg t) (cornerD ha ha' hl hl' ht ht')
  rw [← sub_nonneg]
  refine hk.trans_eq ?_
  unfold fac num high highSlope highTurn
  ring

lemma low_one (l : ℝ) : low l 1 = 1 / 8 := by unfold low; ring
lemma high_one (l : ℝ) : high l 1 = 1 / 8 := by unfold high; ring

lemma low_bounds {a l : ℝ} (ha : 8 / 25 ≤ a) (ha' : a ≤ 1) (hl : 0 ≤ l)
    (h : l ≤ 4 / 5 * a ∨ 7 / 10 ≤ a ∧ l ≤ 19 / 20 * a) :
    0 ≤ low l a ∧ low l a ≤ a / 4 := by
  have hp : 0 < a := by linarith
  obtain ⟨x, rfl⟩ : ∃ x, l = x * a := ⟨l / a, by field_simp⟩
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_left hl hp
  rw [low_scaled hp.ne']
  have hq : 1 / 50 + 9 / 20 * x - 7 / 8 * x ^ 2 ≤ 1 / 8 := by nlinarith [sq_nonneg (x - 9 / 35)]
  constructor
  · refine mul_nonneg hp.le ?_
    rcases h with h | ⟨h₁, h₂⟩
    · have h₃ : x ≤ 4 / 5 := le_of_mul_le_mul_right h hp
      have h₄ : -(9 / 50) ≤ 1 / 50 + 9 / 20 * x - 7 / 8 * x ^ 2 := by nlinarith
      nlinarith
    · have h₃ : x ≤ 19 / 20 := le_of_mul_le_mul_right h₂ hp
      have h₄ : -(7 / 20) ≤ 1 / 50 + 9 / 20 * x - 7 / 8 * x ^ 2 := by nlinarith
      nlinarith
  · have : (1 - a) * (1 / 50 + 9 / 20 * x - 7 / 8 * x ^ 2) ≤ 1 / 8 := by nlinarith
    nlinarith

lemma high_bounds {a l : ℝ} (ha : 4 / 5 ≤ a) (ha' : a ≤ 1) (hl : 3 / 4 ≤ l) (hl' : l ≤ 1) :
    0 ≤ high l a ∧ high l a ≤ a / 4 := by
  unfold high
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr ha),
    mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hl')]

lemma fac_pos {a b t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : b ≤ a / 4) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < fac a b t := by
  have h₁ : t ^ 2 ≤ 1 := pow_le_one₀ ht ht'
  have h₂ : b * t ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg t]
  unfold fac
  nlinarith [mul_nonneg ha ht]

end LazyWalk.Range
