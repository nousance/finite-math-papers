module

public import Review.MarginPolyExtra.Translate

@[expose] public section

/-! # Integration of the two powers

A small odd translate costs a uniform additive threshold. Convexity absorbs it
directly, so no separate partition by the size of the largest translate is needed.
The large odd translates are integrated against the smaller power at h. -/

noncomputable section
namespace MarginPoly
open Finset MarginGood MarginCost MeasureTheory
open scoped Classical

variable {n d s t h j r k : ℕ} {ε a : ℝ}

def cut (h : ℕ) (u : Point n s) : Point n h := fun i => ZMod.cast (u i)

lemma cut_reduce (hs : h ≤ s) (w : Lift n) : cut h (reduce s w) = reduce h w := by
  funext i
  have := red_cast hs (w i)
  rw [ZMod.castHom_apply] at this
  exact this

def power (d j : ℕ) (u : Point n t) : ℝ := ∫ y, height d u y ^ j

def oddHeight (d : ℕ) (u : Point n (s + 1)) (y : Fin n → T) : ℝ :=
  height d (prev u) (y + direction u)

def penalty (d h r : ℕ) (τ : ℝ) (u : Point n (s + 1)) : (Fin n → T) → ℝ :=
  {y | τ < oddHeight d u y}.indicator fun y => height d (cut h u) y ^ r

lemma penalty_nonneg (d h r : ℕ) (τ : ℝ) (u : Point n (s + 1)) (y : Fin n → T) :
    0 ≤ penalty d h r τ u y := by
  unfold penalty
  exact Set.indicator_nonneg (fun z _ => pow_nonneg (height_nonneg d (cut h u) z) _) _

lemma penalty_int (d h r : ℕ) (τ : ℝ) (u : Point n (s + 1)) (v : Fin n → T) :
    Integrable (fun y => penalty d h r τ u (y + v)) := by
  have m : MeasurableSet {y | τ < oddHeight d u (y + v)} :=
    measurableSet_lt measurable_const (by unfold oddHeight; fun_prop)
  have eq : (fun y => penalty d h r τ u (y + v)) =
      {y | τ < oddHeight d u (y + v)}.indicator fun y => height d (cut h u) (y + v) ^ r := by
    funext y
    simp only [penalty, Set.indicator, Set.mem_ofPred_eq]
  rw [eq]
  exact (integrable_of_continuous (by fun_prop)).indicator m

lemma weighted_pow {x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) (ha : 0 ≤ a) (hj : j ≤ n) :
    (x + ε * a) ^ j ≤ (1 + ε) ^ n * (x ^ j + ε * a ^ j) := by
  have eq : (1 / (1 + ε)) + ε / (1 + ε) = 1 := by field_simp
  have b := (convexOn_pow (𝕜 := ℝ) j).2 (show x ∈ Set.Ici 0 from hx)
    (show a ∈ Set.Ici 0 from ha) (by positivity) (by positivity) eq
  simp only [smul_eq_mul, div_mul_eq_mul_div, one_mul, ← add_div, div_pow] at b
  have c : (x + ε * a) ^ j ≤ (1 + ε) ^ j * (x ^ j + ε * a ^ j) := by
    rw [div_le_iff₀ (by positivity)] at b
    refine b.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) (by linarith)) (by positivity)
  exact c.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hj) (by positivity))

lemma prev_period (u : Point n (s + 1)) (d z : ℕ) (y : Fin n → T) :
    height d (prev u) (y + z • direction u) = height d (prev u) y ∨
    height d (prev u) (y + z • direction u) = oddHeight d u y := by
  have a : y + z • direction u =
      y + (z % 2) • direction u + (z / 2) • direction (prev u) := by
    conv_lhs => rw [← Nat.mod_add_div z 2, add_nsmul, mul_comm 2, ← smul_smul,
      double_direction, ← add_assoc]
  rw [a, height_period]
  rcases Nat.mod_two_eq_zero_or_one z with hz | hz
  · left; rw [hz, zero_smul, add_zero]
  · right; rw [hz, one_smul]; rfl

theorem power_step_point {w : Lift n} (hk : h + k = s + 1)
    (hε : 0 < ε) (ha : 0 ≤ a) (ha' : a ≤ 1) (hr : r ≤ j) (hj : j ≤ n)
    (cap : height d (reduce (s + 1) w) 0 ≤ 2) (y : Fin n → T) :
    let u := reduce (s + 1) w
    height d u y ^ j ≤
      (1 + ε) ^ n * (height d (prev u) y ^ j + oddHeight d u y ^ j + ε * a ^ r) +
      (2 : ℝ) ^ n * (2 ^ k) ^ r *
        ∑ z ∈ range (2 ^ k), penalty d h r (ε * a) u (y + z • direction u) := by
  intro u
  have mx := max_translate w d h k y
  rw [hk] at mx
  obtain ⟨z, hz, hd⟩ := mx
  let y' := y + z • direction u
  have H₀ := height_nonneg d u y
  have U₀ := height_nonneg d (prev u) y
  have V₀ : 0 ≤ oddHeight d u y := height_nonneg d _ _
  by_cases fail : ε * a < oddHeight d u y'
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have a₁ : height d u y ≤ 2 := (height_max _ _ _).trans cap
    have a₂ : height d u y ≤ 2 ^ k * height d (cut h u) y' := by
      unfold u
      rw [cut_reduce (by omega : h ≤ s + 1)]
      exact hd
    calc _ = height d u y ^ (j-r) * height d u y ^ r := by rw [← pow_add, Nat.sub_add_cancel hr]
      _ ≤ (2 : ℝ) ^ n * (2 ^ k * height d (cut h u) y') ^ r := by
        apply mul_le_mul _ (pow_le_pow_left₀ H₀ a₂ _) (pow_nonneg H₀ _) (by positivity)
        exact (pow_le_pow_left₀ H₀ a₁ _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      _ = (2 : ℝ) ^ n * (2 ^ k) ^ r * penalty d h r (ε * a) u y' := by
        rw [mul_pow, mul_assoc, penalty, Set.indicator_of_mem fail]
      _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum (f := fun z => penalty d h r (ε * a) u (y + z • direction u)) (fun _ _ => penalty_nonneg _ _ _ _ _ _)
        (mem_range.2 hz)) (by positivity)
  · have non : 0 ≤ ∑ z ∈ range (2 ^ k), penalty d h r (ε * a) u (y + z • direction u) :=
      sum_nonneg fun _ _ => penalty_nonneg _ _ _ _ _ _
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    have step : height d u y ≤ height d (prev u) y' + ε * a := by
      rw [← height_period u d y z]
      exact (height_add u d y').trans (add_le_add le_rfl (le_of_not_gt fail))
    have sum : height d (prev u) y' ^ j ≤ height d (prev u) y ^ j + oddHeight d u y ^ j := by
      unfold y'
      rcases prev_period u d z y with eq | eq
      · rw [eq]; exact le_add_of_nonneg_right (by positivity)
      · rw [eq]; exact le_add_of_nonneg_left (by positivity)
    refine (pow_le_pow_left₀ H₀ step _).trans
      ((weighted_pow hε (height_nonneg d _ _) ha hj).trans ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add sum (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ha ha' hr) hε.le)) (by positivity)

/-- The integrated bound, with exactly two copies of the preceding power. -/
theorem power_step {w : Lift n} (hk : h + k = s + 1)
    (hε : 0 < ε) (ha : 0 ≤ a) (ha' : a ≤ 1) (hr : r ≤ j) (hj : j ≤ n)
    (cap : height d (reduce (s + 1) w) 0 ≤ 2) :
    let u := reduce (s + 1) w
    power d j u ≤ (1 + ε) ^ n * (2 * power d j (prev u) + ε * a ^ r) +
      ((2 : ℝ) ^ n * (2 ^ k) ^ r * 2 ^ k) * ∫ y, penalty d h r (ε * a) u y := by
  intro u
  let V := fun y => height d (prev u) y ^ j
  let W := penalty d h r (ε * a) u
  let Z := range (2 ^ k)
  let A := fun y => V y + V (y + direction u) + ε * a ^ r
  let B := fun y => ∑ z ∈ Z, W (y + z • direction u)
  have intV : Integrable V := integrable_of_continuous (by unfold V; fun_prop)
  have intV' : Integrable (fun y => V (y + direction u)) :=
    integrable_of_continuous (by unfold V; fun_prop)
  have intA : Integrable A := (intV.add intV').add (integrable_const _)
  have intB : Integrable B := integrable_finsetSum Z fun _ _ => penalty_int _ _ _ _ _ _
  have avA : (∫ y, A y) = 2 * power d j (prev u) + ε * a ^ r := by
    unfold A
    have h : Integrable (fun y => V y + V (y + direction u)) := intV.add intV'
    refine (integral_add h (integrable_const (ε * a ^ r))).trans ?_
    rw [integral_add intV intV', integral_add_right_eq_self V, two_mul]
    simp [V, power]
  have avB : (∫ y, B y) = 2 ^ k * ∫ y, W y := by
    unfold B
    have ig (z : ℕ) : Integrable (fun y => W (y + z • direction u)) := penalty_int _ _ _ _ _ _
    rw [integral_finsetSum _ (fun z _ => ig z)]
    simp_rw [integral_add_right_eq_self W]
    simp [Z]
  calc power d j u ≤ ∫ y, ((1 + ε) ^ n * A y + 2 ^ n * (2 ^ k) ^ r * B y) := by
        exact integral_mono (integrable_of_continuous (by fun_prop))
          ((intA.const_mul _).add (intB.const_mul _))
          (fun y => power_step_point hk hε ha ha' hr hj cap y)
    _ = _ := by
      rw [integral_add (intA.const_mul _) (intB.const_mul _), integral_const_mul, integral_const_mul,
        avA, avB, ← mul_assoc _ (2 ^ k : ℝ) (∫ y, W y)]

/-- Apply the one-character majorant and translate under Haar measure. -/
theorem seed_power {w : Lift n} {p η : ℝ} (hn : 2 ≤ n) (hη : 0 < η)
    (p1 : η ≤ p) (p2 : p ≤ 1 - η) (hd : (d : ℝ) = p * n) (seed : Start.Seed η p d t w) (j : ℕ) :
    power d j (reduce t w) ≤ 2 ^ t * ∫ y : Fin n → T, envelope p d y ^ j := by
  let f := fun y : Fin n → T => envelope p d y ^ j
  have int (z : Start.Char t) : Integrable fun y => f (y + Start.phase w z) :=
    integrable_of_continuous (by unfold f; fun_prop)
  have pos (y : Fin n → T) : 0 ≤ f y := by
    have wt : 0 < MarginLower.rowWeight p n d := by
      rw [weight_exp (by linarith : 0 < p) (by linarith) hd]; positivity
    have := Psi_nonneg p y
    unfold f envelope; positivity
  calc _ ≤ ∫ y, ∑ z : Start.Char t, f (y + Start.phase w z) := by
        refine integral_mono (integrable_of_continuous (by fun_prop))
          (integrable_finsetSum _ (fun z _ => int z)) ?_
        intro y
        obtain ⟨z, hz⟩ := Start.envelope_at hn hη p1 p2 hd seed y
        exact (pow_le_pow_left₀ (height_nonneg _ _ _) hz _).trans
          (single_le_sum (f := fun z : Start.Char t => f (y + Start.phase w z))
            (fun _ _ => pos _) (mem_univ z))
    _ = _ := by
      rw [integral_finsetSum _ (fun z _ => int z)]
      simp_rw [integral_add_right_eq_self f]
      rw [sum_const, nsmul_eq_mul, card_univ, ← MarginSingle.gr_one (fun _ => t)]
      rfl

end MarginPoly
