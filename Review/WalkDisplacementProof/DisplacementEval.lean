module

public import Review.WalkDisplacementProof.DisplacementGrid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Interpret the integer computations over the reals. The inverse change
of a row of degree d has value ∑ aᵢ xⁱ (1-x)^(d-i). Its positivity
includes x = 0 and x = 1, without an appeal to a limiting argument.
-/

namespace FiniteMath.WalkDisplacement
namespace Dense
variable {α : Type} (f : α → ℝ) (x : ℝ)
variable {plus times : α → α → α} {scale : α → α}
variable {zero one : α}

def eval : List α → ℝ
  | [] => 0
  | a :: p => f a + x * eval p

theorem eval_add (ha : ∀ a b, f (plus a b) = f a + f b) (p q : List α) :
    eval f x (add plus p q) = eval f x p + eval f x q := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons a p ih =>
    cases q with
    | nil => simp [add, eval]
    | cons b q => rw [add, eval, eval, eval, ha, ih]; ring

theorem eval_map {u : ℝ} (hs : ∀ a, f (scale a) = u * f a) (p : List α) :
    eval f x (p.map scale) = u * eval f x p := by
  induction p with
  | nil => simp [eval]
  | cons a p ih => rw [List.map_cons, eval, eval, hs, ih]; ring

theorem eval_mul (ha : ∀ a b, f (plus a b) = f a + f b)
    (hm : ∀ a b, f (times a b) = f a * f b) (p q : List α) :
    eval f x (mul plus times p q) = eval f x p * eval f x q := by
  induction p generalizing q with
  | nil => simp [mul, eval]
  | cons a p ih =>
    cases q with
    | nil => simp [mul, eval]
    | cons b q =>
      rw [mul, eval, eval_add _ _ ha, eval_map _ _ (hm a), ih, eval, eval, hm]
      ring

theorem eval_step (ha : ∀ a b, f (plus a b) = f a + f b)
    (hs : ∀ a, f (scale a) = -1 * f a) (p : List α) :
    eval f x (step plus scale p) = (1-x) * eval f x p := by
  cases p with
  | nil => simp [step, eval]
  | cons a p => rw [step, eval, eval_add _ _ ha, eval_map _ _ hs, eval]; ring

/-- A recurrence for Bernstein's basis without binomial normalization. -/
theorem inverse_pos (ha : ∀ a b, f (plus a b) = f a + f b)
    (hm : ∀ a b, f (times a b) = f a * f b)
    (hs : ∀ a, f (scale a) = -1 * f a) (hz : f zero = 0) (ho : f one = 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (p : List α) (hp : ∀ a ∈ p, 0 < f a) :
    eval f x (change plus scale zero one times p).2 = (1-x)^p.length ∧
    (p ≠ [] → 0 < eval f x (change plus scale zero one times p).1) := by
  induction p with
  | nil => simp [change, eval, ho]
  | cons a p ih =>
    obtain ⟨hw, hv⟩ := ih (fun b hb => hp b (List.mem_cons_of_mem a hb))
    have h := hp a List.mem_cons_self
    simp only [change, List.length_cons, eval_step _ _ ha hs, hw, eval_add _ _ ha,
      eval, hz, zero_add, eval_map _ _ (hm a)]
    constructor
    · rw [pow_succ']
    · intro _
      by_cases hnil : p = []
      · subst p; simpa [change, eval] using h
      have hv' := hv hnil
      rcases hx.eq_or_lt with h0 | h₀
      · subst x; simpa using h
      exact add_pos_of_pos_of_nonneg (mul_pos h₀ hv')
        (mul_nonneg h.le (pow_nonneg (sub_nonneg.mpr hx') _))

theorem eval_zero (p : List α) (h : ∀ a ∈ p, f a = 0) : eval f x p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [eval, h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
    simp

end Dense

namespace Row
def val (y : ℝ) := Dense.eval (fun a : Int => (a : ℝ)) y

theorem val_add (y : ℝ) (p q : Row) : val y (add p q) = val y p + val y q :=
  Dense.eval_add _ _ (fun _ _ => Int.cast_add ..) _ _

theorem val_mul (y : ℝ) (p q : Row) : val y (mul p q) = val y p * val y q :=
  Dense.eval_mul _ _ (fun _ _ => Int.cast_add ..) (fun _ _ => Int.cast_mul ..) _ _

theorem val_neg (y : ℝ) (p : Row) : val y (neg p) = -1 * val y p :=
  Dense.eval_map _ _ (fun a => by change ((-a : Int) : ℝ) = _; simp) _

theorem val_scale (y : ℝ) (n : Int) (p : Row) : val y (scale n p) = n * val y p :=
  Dense.eval_map _ _ (fun a => Int.cast_mul n a) _

theorem val_stretch (y : ℝ) (n : Int) (p : Row) :
    val y (stretch n p) = n * val (2*y) p := by
  induction p generalizing n with
  | nil => simp [stretch, val, Dense.eval]
  | cons a p ih =>
    simp only [stretch, val, Dense.eval, Int.cast_mul]
    unfold val at ih
    rw [ih, Int.cast_mul, Int.cast_ofNat]
    ring

theorem val_pos {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) (p : Row)
    (hp : ∀ a ∈ p, 0 < a) (hne : p ≠ []) : 0 < val y (change (-1) p) := by
  exact (Dense.inverse_pos (fun a : Int => (a : ℝ)) y
    (fun _ _ => Int.cast_add ..) (fun _ _ => Int.cast_mul ..)
    (scale := Int.mul (-1)) (fun a => by change (((-1 : Int)*a : Int) : ℝ) = _; simp)
    (zero := 0) (one := 1) (by simp) (by simp) hy hy' p
    (fun a ha => Int.cast_pos.mpr (hp a ha))).2 hne

end Row

namespace Poly
def eval (p : Poly) (x y : ℝ) : ℝ := Dense.eval (Row.val y) x p.rows

@[simp] theorem eval_add (x y : ℝ) (p q : Poly) :
    (p + q).eval x y = p.eval x y + q.eval x y :=
  Dense.eval_add _ _ (Row.val_add y) _ _

@[simp] theorem eval_mul (x y : ℝ) (p q : Poly) :
    (p * q).eval x y = p.eval x y * q.eval x y :=
  Dense.eval_mul _ _ (Row.val_add y) (Row.val_mul y) _ _

@[simp] theorem eval_sub (x y : ℝ) (p q : Poly) :
    (p - q).eval x y = p.eval x y - q.eval x y := by
  change (p + -q).eval x y = _
  rw [eval_add, show (-q).eval x y = -1 * q.eval x y from Dense.eval_map _ _ (Row.val_neg y) _]
  ring

@[simp] theorem eval_C (x y : ℝ) (a : Int) : (C a).eval x y = a := by
  simp [C, eval, Row.val, Dense.eval]

@[simp] theorem eval_ofNat (x y : ℝ) (n : Nat) :
    (OfNat.ofNat n : Poly).eval x y = n := by
  rw [show (OfNat.ofNat n : Poly) = C (.ofNat n) from rfl, eval_C]
  exact Int.cast_natCast n

@[simp] theorem eval_t (x y : ℝ) : t.eval x y = x := by
  simp [t, eval, Row.val, Dense.eval]

@[simp] theorem eval_v (x y : ℝ) : v.eval x y = y := by
  simp [v, eval, Row.val, Dense.eval]

@[simp] theorem eval_pow (x y : ℝ) (p : Poly) (n : Nat) :
    (p^n).eval x y = (p.eval x y)^n := by
  induction n with
  | zero => rw [show p^0 = 1 from rfl, eval_ofNat, pow_zero, Nat.cast_one]
  | succ n ih =>
    cases n with
    | zero => exact (pow_one _).symm
    | succ n => rw [show p^(n+1+1) = p * p^(n+1) from rfl, eval_mul, ih, pow_succ' _ (n+1)]

theorem eval_eq {p q : Poly} (h : (p-q).isZero = true) (x y : ℝ) :
    p.eval x y = q.eval x y := by
  have hz : (p-q).eval x y = 0 := by
    apply Dense.eval_zero
    intro r hr
    apply Dense.eval_zero
    intro a ha
    have := List.all_eq_true.mp (List.all_eq_true.mp h r hr) a ha
    simp [eq_of_beq this]
  rwa [eval_sub, sub_eq_zero] at hz

theorem eval_double (x y : ℝ) (p : Poly) : p.doubleV.eval x y = p.eval x (2*y) := by
  unfold doubleV eval
  induction p.rows with
  | nil => rfl
  | cons a q ih =>
    simp only [List.map_cons, Dense.eval, Row.val_stretch, Int.cast_one, one_mul] at ih ⊢
    rw [ih]

theorem inverse_pos {p : Poly} {n m : Nat} (h : p.positive n m = true)
    (hn : n ≠ 0) (hm : m ≠ 0)
    {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    0 < (p.change (-1)).eval x y := by
  simp only [positive, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  apply (Dense.inverse_pos (Row.val y) x (Row.val_add y) (Row.val_mul y)
    (scale := Row.scale (-1)) (fun a => by rw [Row.val_scale, Int.cast_neg, Int.cast_one])
    (zero := []) (one := [1]) rfl (by simp [Row.val, Dense.eval])
    hx hx' (p.rows.map (Row.change (-1))) ?_).2
  · simp [← List.length_eq_zero_iff, h.1, hn]
  · intro row hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact Row.val_pos hy hy' a (h.2 a ha).2 (by simp [← List.length_eq_zero_iff, (h.2 a ha).1, hm])

end Poly
open Poly

set_option maxRecDepth 4000 in
theorem fair_pos {t c : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    0 < (fair.cancel 0).eval t c := by
  have hp := Poly.inverse_pos fairCheck.1 (by decide) (by decide) ht ht' hc hc'
  rw [eval_eq fairCheck.2.2.2, eval_mul, eval_eq weightCheck] at hp
  apply pos_of_mul_pos_right hp
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_t,
    eval_ofNat t c 1, eval_ofNat t c 16, eval_ofNat t c 128]
  have : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  positivity

theorem biased_pos {t y : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hy : 0 ≤ y) (hy' : 2*y ≤ 1) :
    0 < (biased.cancel 2).eval t y := by
  have hp := Poly.inverse_pos biasedCheck.1 (by decide) (by decide) ht ht'
    (by positivity : 0 ≤ 2*y) hy'
  rw [← eval_double, eval_eq biasedCheck.2.2.2, eval_mul, eval_C] at hp
  exact pos_of_mul_pos_right hp (by positivity)

end FiniteMath.WalkDisplacement
