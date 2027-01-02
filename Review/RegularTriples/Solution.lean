module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! # Packing possible completions on three rows

The three residuals of a null vector from one completion evaluated against another
are integers. Their sum and their weighted sum vanish. The third residual is a
matrix of rank at most two because all the null vectors belong to a common plane.
The results are deterministic and do not include the probability estimates. -/

noncomputable section
namespace FiniteMath.Verification.RegularTriples

open Finset

/-- A pair of columns maximizing absolute determinant bounds both Cramer coefficients by one. -/
private theorem two_pivots {T : Type} [Fintype T] (x y : T → ℝ)
    (h : ∃ i j, x i * y j - x j * y i ≠ 0) :
    ∃ (r s : T) (a b : T → ℝ), ∀ t,
      |a t| ≤ 1 ∧ |b t| ≤ 1 ∧ x t = a t * x r + b t * x s ∧
      y t = a t * y r + b t * y s := by
  let D : T → T → ℝ := fun i j => x i * y j - x j * y i
  obtain ⟨i, j, hij⟩ := h
  obtain ⟨⟨r, s⟩, _, hmax⟩ := exists_max_image
    (univ : Finset (T × T)) (fun ij => |D ij.1 ij.2|) ⟨(i, j), mem_univ _⟩
  have hp : 0 < |D r s| := (abs_pos.mpr hij).trans_le (hmax (i, j) (mem_univ _))
  have hne : D r s ≠ 0 := abs_pos.mp hp
  refine ⟨r, s, fun t => D t s / D r s, fun t => D r t / D r s, ?_⟩
  intro t
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_div]
    exact (div_le_one hp).mpr (hmax (t, s) (mem_univ _))
  · rw [abs_div]
    exact (div_le_one hp).mpr (hmax (r, t) (mem_univ _))
  all_goals
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
    dsimp [D]
    ring1

/-- In either affine chart there is at most one direction per interval of width 1/M. -/
private theorem slope_count {T : Type} [Fintype T] (a b : T → ℝ) (M : ℕ)
    (ha : ∀ t, |a t| ≤ 1) (hb : ∀ t, |b t| ≤ 1)
    (hn : ∀ t, a t ≠ 0 ∨ b t ≠ 0)
    (hs : ∀ i j, i ≠ j →
      max |a i| |b i| * max |a j| |b j| ≤ (M : ℝ) * |a i * b j - b i * a j|) :
    Fintype.card T ≤ 4 * M + 2 := by
  let tag (t : T) : Bool := if |b t| ≤ |a t| then true else false
  let slope (t : T) := if |b t| ≤ |a t| then b t / a t else a t / b t
  have scale (t : T) : max |a t| |b t| ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨?_, max_le (ha t) (hb t)⟩
    rcases hn t with h | h
    · exact (abs_pos.mpr h).trans_le (le_max_left _ _)
    · exact (abs_pos.mpr h).trans_le (le_max_right _ _)
  have bounded (t : T) : |slope t| ≤ 1 := by
    dsimp [slope]
    split <;> rename_i h <;> rw [abs_div]
    · exact div_le_one_of_le₀ h (abs_nonneg _)
    · exact div_le_one_of_le₀ (le_of_not_ge h) (abs_nonneg _)
  -- In each chart the absolute determinant factors through the slope difference.
  have factor (x y u v : ℝ) (hx : x ≠ 0) (hu : u ≠ 0) :
      |x * v - y * u| = |x| * |u| * |y / x - v / u| := by
    rw [abs_sub_comm, ← abs_mul, ← abs_mul]
    congr 1
    calc
      y * u - x * v = (y / x * x) * u - x * (v / u * u) := by
        rw [div_mul_cancel₀ _ hx, div_mul_cancel₀ _ hu]
      _ = _ := by
        rw [mul_sub]
        congr 1 <;> ac_rfl
  have chart (i j : T) (h : tag i = tag j) :
      |a i * b j - b i * a j| =
        max |a i| |b i| * max |a j| |b j| * |slope i - slope j| := by
    have pi := (scale i).1
    have pj := (scale j).1
    by_cases hi : |b i| ≤ |a i| <;> by_cases hj : |b j| ≤ |a j| <;>
      simp [tag, hi, hj] at h
    · rw [max_eq_left hi] at pi
      rw [max_eq_left hj] at pj
      simp only [slope, ite_eq_left hi, ite_eq_left hj, max_eq_left hi, max_eq_left hj]
      exact factor _ _ _ _ (abs_pos.mp pi) (abs_pos.mp pj)
    · have ei := max_eq_right (le_of_not_ge hi)
      have ej := max_eq_right (le_of_not_ge hj)
      rw [ei] at pi
      rw [ej] at pj
      simp only [slope, ite_eq_right hi, ite_eq_right hj, ei, ej]
      rw [abs_sub_comm]
      exact factor _ _ _ _ (abs_pos.mp pi) (abs_pos.mp pj)
  -- The shifted slopes lie in [0, 2M]. Keep the right endpoint as its own bin.
  let height (t : T) := (M : ℝ) * (1 + slope t)
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have lower (t : T) : 0 ≤ height t := by
    apply mul_nonneg hM
    simpa only [add_neg_cancel] using
      add_le_add (le_refl (1 : ℝ)) (abs_le.mp (bounded t)).1
  have upper (t : T) : ⌊height t⌋₊ < 2 * M + 1 := by
    have bound : height t ≤ ((2 * M : ℕ) : ℝ) := calc
      _ ≤ (M : ℝ) * (1 + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (abs_le.mp (bounded t)).2) hM
      _ = _ := by rw [Nat.cast_mul, Nat.cast_ofNat, one_add_one_eq_two, mul_comm]
    exact Nat.lt_succ_of_le ((Nat.floor_le_floor bound).trans_eq (Nat.floor_natCast _))
  let code (t : T) : Bool × Fin (2 * M + 1) := (tag t, ⟨⌊height t⌋₊, upper t⟩)
  have inj : Function.Injective code := by
    intro i j e
    have same : tag i = tag j := congrArg Prod.fst e
    have bins : ⌊height i⌋₊ = ⌊height j⌋₊ := congrArg (fun c => c.2.val) e
    have close : |height i - height j| < 1 := by
      rw [abs_sub_lt_iff]
      constructor
      · apply sub_lt_iff_lt_add'.2
        refine (Nat.lt_floor_add_one _).trans_le ?_
        rw [bins]
        exact add_le_add (Nat.floor_le (lower j)) le_rfl
      · apply sub_lt_iff_lt_add'.2
        refine (Nat.lt_floor_add_one _).trans_le ?_
        rw [← bins]
        exact add_le_add (Nat.floor_le (lower i)) le_rfl
    dsimp [height] at close
    rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_nonneg hM] at close
    by_contra ne
    have sep := hs i j ne
    rw [chart i j same, mul_left_comm] at sep
    exact (not_lt_of_ge sep) (by
      simpa only [mul_one] using mul_lt_mul_of_pos_left close (mul_pos (scale i).1 (scale j).1))
  calc
    _ ≤ Fintype.card (Bool × Fin (2 * M + 1)) := Fintype.card_le_of_injective code inj
    _ = 4 * M + 2 := by
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one]

/-- Two equations force a large third residual. -/
theorem three_residuals (a b c x y z : ℤ) (hab : a ≠ b) (hs : x + y + z = 0)
    (hw : a * x + b * y + c * z = 0) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    z ≠ 0 ∧ |a - b| ≤ (Int.gcd (a - b) (a - c) : ℤ) * |z| := by
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h : (a - c) * z = -((a - b) * y) := by
    have hsum := congrArg (a * ·) hs
    simp only [mul_add, mul_zero] at hsum
    rw [sub_mul, sub_mul]
    omega
  have hz : z ≠ 0 := by
    intro hz
    rw [hz, mul_zero, eq_comm, neg_eq_zero] at h
    have hy := (mul_eq_zero.mp h).resolve_left hd
    omega
  refine ⟨hz, ?_⟩
  -- Multiply Bézout's identity by z so both terms are divisible by a - b.
  have hdiv : a - b ∣ (Int.gcd (a - b) (a - c) : ℤ) * z := by
    rw [Int.gcd_eq_gcd_ab, add_mul, mul_right_comm (a - c) _ z, h]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_mul_right _ _)) _)
  have hg : 0 < (Int.gcd (a - b) (a - c) : ℤ) :=
    Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ hd)
  have hle := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero hg.ne' hz))
    ((abs_dvd_abs _ _).mpr hdiv)
  rwa [abs_mul, abs_of_pos hg] at hle

#print axioms three_residuals

/-- The factorization is a rank-at-most-two hypothesis, with no symmetry assumed. -/
theorem plane_bound {T : Type} [Fintype T] (R : T → T → ℝ) (M : ℕ)
    (hplane : ∃ f g x y : T → ℝ, ∀ i j, R i j = f i * x j + g i * y j)
    (hzero : ∀ i, R i i = 0) (hcap : ∀ i j, |R i j| ≤ (M : ℝ))
    (hprod : ∀ i j, i ≠ j → 1 ≤ |R i j| * |R j i|) :
    Fintype.card T ≤ 4 * M + 2 := by
  classical
  cases subsingleton_or_nontrivial T with
  | inl h =>
    exact (Fintype.card_le_one_iff.mpr (fun a b : T => h.elim a b)).trans (by omega)
  | inr h =>
    obtain ⟨f, g, x, y, fac⟩ := hplane
    have nonzero (i j : T) (h : i ≠ j) : R i j ≠ 0 := by
      intro hz
      have := hprod i j h
      rw [hz, abs_zero, zero_mul] at this
      exact not_le_of_gt zero_lt_one this
    have independent : ∃ i j, x i * y j - x j * y i ≠ 0 := by
      obtain ⟨i, j, h⟩ := exists_pair_ne T
      refine ⟨i, j, ?_⟩
      have id : R i i * R j j - R i j * R j i =
          (f i * g j - f j * g i) * (x i * y j - x j * y i) := by
        simp only [fac]
        ring
      intro he
      rw [he, mul_zero, hzero, zero_mul, zero_sub, neg_eq_zero] at id
      exact mul_ne_zero (nonzero i j h) (nonzero j i h.symm) id
    obtain ⟨r, s, a, b, hcoord⟩ := two_pivots x y independent
    have rep (i j : T) : R i j = a j * R i r + b j * R i s := by
      rw [fac, fac, fac, (hcoord j).2.2.1, (hcoord j).2.2.2]
      ring
    have hn (i : T) : a i ≠ 0 ∨ b i ≠ 0 := by
      obtain ⟨j, hj⟩ := exists_ne i
      by_contra! zn
      apply nonzero j i hj
      rw [rep, zn.1, zn.2, zero_mul, zero_mul, add_zero]
    let c := fun i => max |a i| |b i|
    have clo (i : T) : 0 ≤ c i := (abs_nonneg _).trans (le_max_left _ _)
    have chi (i : T) : c i ≤ 1 := max_le (hcoord i).1 (hcoord i).2.1
    have oneSide (i j : T) (hij : 1 ≤ |R i j|) :
        c i * c j ≤ (M : ℝ) * |a i * b j - b i * a j| := by
      let d := a i * b j - b i * a j
      have h0 := (rep i i).symm.trans (hzero i)
      have ca : c i ≤ (M : ℝ) * |d| := by
        apply max_le
        · have e : a i * R i j = R i s * d := by
            rw [rep i j]
            dsimp [d]
            linear_combination a j * h0
          calc |a i| ≤ |a i| * |R i j| := le_mul_of_one_le_right (abs_nonneg _) hij
            _ = |R i s| * |d| := by rw [← abs_mul, e, abs_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right (hcap i s) (abs_nonneg _)
        · have e : b i * R i j = -(R i r * d) := by
            rw [rep i j]
            dsimp [d]
            linear_combination b j * h0
          calc |b i| ≤ |b i| * |R i j| := le_mul_of_one_le_right (abs_nonneg _) hij
            _ = |R i r| * |d| := by rw [← abs_mul, e, abs_neg, abs_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right (hcap i r) (abs_nonneg _)
      exact (mul_le_of_le_one_right (clo i) (chi j)).trans ca
    refine slope_count a b M (fun i => (hcoord i).1) (fun i => (hcoord i).2.1) hn ?_
    intro i j hij
    rcases le_or_gt 1 |R i j| with h1 | h1
    · exact oneSide i j h1
    have h2 : 1 ≤ |R j i| := (hprod i j hij).trans
      (mul_le_of_le_one_left (abs_nonneg _) h1.le)
    have h3 := oneSide j i h2
    rw [mul_comm (c j), mul_comm (a j), mul_comm (b j), abs_sub_comm] at h3
    exact h3

#print axioms plane_bound

/-- Use one index per distinct right null line. The diagonal pairs the same
completion with itself. Off the diagonal at least one residual is nonzero.
The last bound uses the gap of the column index j, not that of the row i. -/
theorem completion_bound {T : Type} [Fintype T] (a b c : T → ℤ)
    (X Y Z : T → T → ℤ) (G L : ℕ)
    (hab : ∀ i, a i ≠ b i)
    (hdiv : ∀ i, Int.gcd (a i - b i) (a i - c i) ≤ G)
    (hs : ∀ i j, X i j + Y i j + Z i j = 0)
    (hw : ∀ i j, a i * X i j + b i * Y i j + c i * Z i j = 0)
    (hzero : ∀ i, Z i i = 0)
    (hne : ∀ i j, i ≠ j → X i j ≠ 0 ∨ Y i j ≠ 0 ∨ Z i j ≠ 0)
    (hplane : ∃ f g x y : T → ℝ, ∀ i j, (Z i j : ℝ) = f i * x j + g i * y j)
    (hcap : ∀ i j, |Z i j| ≤ (L : ℤ) * |a j - b j|) :
    Fintype.card T ≤ 4 * (G * L) + 2 := by
  let gap (i : T) : ℝ := |(a i : ℝ) - (b i : ℝ)|
  have hg (i : T) : 0 < gap i := by
    refine abs_pos.mpr (sub_ne_zero.mpr ?_)
    exact_mod_cast hab i
  let R (i j : T) := ((G : ℝ) * (Z i j : ℝ)) / gap j
  have absR (i j : T) : |R i j| = (G : ℝ) * |(Z i j : ℝ)| / gap j := by
    dsimp only [R]
    rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos (hg j)]
  have low (i j : T) (h : i ≠ j) : gap i / gap j ≤ |R i j| := by
    rw [absR]
    apply div_le_div_of_nonneg_right _ (hg j).le
    have t := (three_residuals _ _ _ _ _ _ (hab i) (hs i j) (hw i j) (hne i j h)).2
    have hi : |a i - b i| ≤ (G : ℤ) * |Z i j| :=
      t.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdiv i) (abs_nonneg _))
    dsimp only [gap]
    exact_mod_cast hi
  apply plane_bound R
  · obtain ⟨f, g, x, y, hf⟩ := hplane
    refine ⟨fun i => (G : ℝ) * f i, fun i => (G : ℝ) * g i,
            fun j => x j / gap j, fun j => y j / gap j, ?_⟩
    intro i j
    dsimp only [R]
    rw [hf]
    ring
  · intro i
    simp [R, hzero]
  · intro i j
    rw [absR, Nat.cast_mul, div_le_iff₀ (hg j), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg G)
    dsimp only [gap]
    exact_mod_cast hcap i j
  · intro i j h
    calc 1 = gap i / gap j * (gap j / gap i) := by
            rw [div_mul_div_comm, mul_comm, div_self (mul_ne_zero (hg j).ne' (hg i).ne')]
      _ ≤ _ := mul_le_mul (low i j h) (low j i h.symm) (div_nonneg (hg j).le (hg i).le)
        (abs_nonneg _)

#print axioms completion_bound

/-- An actual family of integer tables. Outside three rows the entries are fixed.
Each right null vector has sum zero and is not killed by any other table.
These vectors lie in a common real plane. Each table has a left relation with
constant image. The gap at the first two removed rows controls the corresponding
right vector up to a scale H. Only the third row needs the entry bound. -/
theorem triple_bound {T I J : Type} [Fintype T] [Fintype I] [Fintype J]
    (X : T → I → J → ℤ) (a : T → I → ℤ) (z : T → J → ℤ)
    (r s t : I) (G H : ℕ)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hfixed : ∀ i j l, l ≠ r → l ≠ s → l ≠ t → X i l = X j l)
    (hrows : ∀ i k, |X i t k| ≤ 1)
    (hdegree : ∀ i, ∃ d : ℤ, ∀ k, ∑ l, X i l k = d)
    (hleft : ∀ i, ∃ c : ℤ, ∀ k, ∑ l, a i l * X i l k = c)
    (hright : ∀ i l, ∑ k, X i l k * z i k = 0)
    (hsum : ∀ i, ∑ k, z i k = 0)
    (hdist : ∀ i j, i ≠ j → ∃ l, ∑ k, X i l k * z j k ≠ 0)
    (hplane : ∃ (u v : J → ℝ) (x y : T → ℝ),
      ∀ i k, (z i k : ℝ) = u k * x i + v k * y i)
    (hgap : ∀ i, a i r ≠ a i s)
    (hdiv : ∀ i, Int.gcd (a i r - a i s) (a i r - a i t) ≤ G)
    (hsize : ∀ j k, |z j k| ≤ (H : ℤ) * |a j r - a j s|) :
    Fintype.card T ≤ 4 * (G * (Fintype.card J * H)) + 2 := by
  classical
  let w (l : I) (i j : T) : ℤ := ∑ k, X i l k * z j k
  have away (l : I) (i j : T) (hr : l ≠ r) (hs : l ≠ s) (ht : l ≠ t) :
      w l i j = 0 := by
    dsimp only [w]
    rw [hfixed i j l hr hs ht]
    exact hright j l
  have weighted (i j : T) (b : I → ℤ) (p : ℤ) (hb : ∀ k, ∑ l, b l * X i l k = p) :
      b r * w r i j + b s * w s i j + b t * w t i j = 0 := by
    calc
      _ = ∑ l ∈ ({r, s, t} : Finset I), b l * w l i j := by
        simp [hrs, hrt, hst, add_assoc]
      _ = ∑ l, b l * w l i j := by
        apply sum_subset (subset_univ _)
        intro l _ hl
        simp only [mem_insert, mem_singleton, not_or] at hl
        rw [away l i j hl.1 hl.2.1 hl.2.2, mul_zero]
      _ = ∑ k, (∑ l, b l * X i l k) * z j k := by
        simp only [w, mul_sum, sum_mul, mul_assoc]
        rw [sum_comm]
      _ = 0 := by simp only [hb, ← mul_sum, hsum j, mul_zero]
  apply completion_bound (fun i => a i r) (fun i => a i s) (fun i => a i t)
    (w r) (w s) (w t) G (Fintype.card J * H) hgap hdiv
  · intro i j
    obtain ⟨d, hd⟩ := hdegree i
    simpa only [one_mul] using weighted i j (fun _ => 1) d (by simpa only [one_mul] using hd)
  · intro i j
    obtain ⟨c, hc⟩ := hleft i
    exact weighted i j (a i) c hc
  · exact fun i => hright i t
  · intro i j hij
    obtain ⟨l, hl⟩ := hdist i j hij
    change w l i j ≠ 0 at hl
    by_cases hr : l = r
    · exact .inl (hr ▸ hl)
    by_cases hs : l = s
    · exact .inr (.inl (hs ▸ hl))
    by_cases ht : l = t
    · exact .inr (.inr (ht ▸ hl))
    exact (hl (away l i j hr hs ht)).elim
  · obtain ⟨u, v, x, y, he⟩ := hplane
    refine ⟨fun i => ∑ k, (X i t k : ℝ) * u k, fun i => ∑ k, (X i t k : ℝ) * v k,
      x, y, ?_⟩
    intro i j
    dsimp only [w]
    simp only [Int.cast_sum, Int.cast_mul, he, sum_mul, mul_add, sum_add_distrib, mul_assoc]
  · intro i j
    dsimp only [w]
    calc
      _ ≤ ∑ k, |X i t k * z j k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : J, (H : ℤ) * |a j r - a j s| := by
        apply sum_le_sum
        intro k _
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hrows i k)).trans (hsize j k)
      _ = _ := by simp [mul_assoc]

#print axioms triple_bound

end FiniteMath.Verification.RegularTriples
