module

public import Review.BallsCornerProof.Corner
public import Review.BallsTwoEndsProof.Arc
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # The price of conflicts and of zeros outside -/

noncomputable section
namespace BallsCor
open Finset BallsMove Real
open scoped Classical

/-! ## Stirling -/

def st (n : ℕ) : ℝ := (n / exp 1) ^ n

lemma st_pos (n : ℕ) : 0 < st n := by
  unfold st
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · positivity

lemma fact_hi {n : ℕ} (hn : 1 ≤ n) : (n.factorial : ℝ) ≤ exp 1 * √n * st n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add] at h
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at h
  refine h.trans (le_of_eq ?_)
  rw [sqrt_mul zero_le_two, st]
  have : √2 ≠ (0 : ℝ) := by positivity
  field_simp

lemma fact_lo (n : ℕ) : √n * st n ≤ n.factorial := by
  refine le_trans ?_ (Stirling.le_factorial_stirling n)
  unfold st
  refine mul_le_mul_of_nonneg_right (sqrt_le_sqrt ?_) (st_pos n).le
  have := two_le_pi
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma log_st {n : ℕ} (hn : 1 ≤ n) : log (st n) = n * log n - n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [st, log_pow, log_div this.ne' (exp_pos 1).ne', log_exp]; ring

lemma st_ratio {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : st (a + b) = exp (F a b) * (st a * st b) := by
  have h : log (st (a + b)) = log (exp (F a b) * (st a * st b)) := by
    rw [log_mul (exp_pos _).ne' (mul_pos (st_pos a) (st_pos b)).ne', log_exp,
      log_mul (st_pos a).ne' (st_pos b).ne', log_st ha, log_st hb, log_st (by omega), F]
    push_cast; ring
  exact log_injOn_pos (st_pos _) (mul_pos (exp_pos _) (mul_pos (st_pos a) (st_pos b))) h

lemma choose_hi {a b : ℕ} {n : ℝ} (hn : 0 < n) (ha : n / 32 ≤ a) (hb : n / 32 ≤ b) :
    ((a + b).choose a : ℝ) ≤ exp 1 * (8 / √n) * exp (F a b) := by
  have ha0 : (0 : ℝ) < a := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have ha1 : 1 ≤ a := by exact_mod_cast ha0
  have hb1 : 1 ≤ b := by exact_mod_cast hb0
  have e : ((a + b).choose a : ℝ) * (a.factorial * b.factorial) = (a + b).factorial := by
    have := Nat.add_choose_mul_factorial_mul_factorial a b
    rw [mul_assoc, ← Nat.choose_symm_add] at this; exact_mod_cast this
  have up := fact_hi (n := a + b) (by omega)
  rw [st_ratio ha1 hb1] at up
  have la := fact_lo a
  have lb := fact_lo b
  have pa : 0 < √(a : ℝ) * st a := mul_pos (sqrt_pos.mpr ha0) (st_pos a)
  have pb : 0 < √(b : ℝ) * st b := mul_pos (sqrt_pos.mpr hb0) (st_pos b)
  have s : √((a + b : ℕ) : ℝ) ≤ 8 / √n * (√a * √b) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sqrt_pos.mpr hn), ← sqrt_mul (by positivity),
      ← sqrt_mul ha0.le, show (8 : ℝ) = √64 by
        rw [show (64 : ℝ) = 8 ^ 2 by norm_num, sqrt_sq (by norm_num)], ← sqrt_mul (by norm_num)]
    refine sqrt_le_sqrt ?_
    push_cast; nlinarith
  have q : (0 : ℝ) < a.factorial * b.factorial := by positivity
  refine le_of_mul_le_mul_right ?_ q
  rw [e]
  refine up.trans ?_
  have m := mul_le_mul la lb pb.le (by positivity)
  calc exp 1 * √((a + b : ℕ) : ℝ) * (exp (F a b) * (st a * st b))
      ≤ exp 1 * (8 / √n * (√a * √b)) * (exp (F a b) * (st a * st b)) := by
        have := st_pos a; have := st_pos b; gcongr
    _ = exp 1 * (8 / √n) * exp (F a b) * (√a * st a * (√b * st b)) := by ring
    _ ≤ _ := by gcongr

/-! ## Moving to the arc -/

/-- The tangent inequality for the concave function F. -/
lemma tangent {u v u' v' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : 0 < u') (hv' : 0 < v') :
    F u v ≤ F u' v' + (u - u') * log ((u' + v') / u') + (v - v') * log ((u' + v') / v') := by
  have p0 : 0 < u' / (u' + v') := by positivity
  have p1 : u' / (u' + v') < 1 := by rw [div_lt_one (by positivity)]; linarith
  have g := gibbs hu hv p0 p1
  have e := F_self hu' hv'
  have q : 1 - u' / (u' + v') = v' / (u' + v') := by field_simp; ring
  rw [q] at g e
  have l1 : log (u' / (u' + v')) = -log ((u' + v') / u') := by rw [← log_inv, inv_div]
  have l2 : log (v' / (u' + v')) = -log ((u' + v') / v') := by rw [← log_inv, inv_div]
  rw [l1, l2] at g e
  linarith

lemma log_lower {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : u ≤ 16 * v) :
    1 / 17 ≤ log ((u + v) / u) := by
  have h1 := one_sub_inv_le_log_of_pos (show 0 < (u + v) / u by positivity)
  refine le_trans ?_ h1
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  linarith

lemma log_upper {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : v ≤ 2 * u) :
    log ((u + v) / u) ≤ 2 := by
  have h1 := log_le_sub_one_of_pos (show 0 < (u + v) / u by positivity)
  refine h1.trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hu]; linarith

/-- G in the middle range. -/
def G (n d : ℝ) : ℝ := max (4 * (n - d - √((n - d) * (n - 2 * d)) / √2) * log 2)
  (2 * F d (n - d - √(d * (n - 2 * d))))

lemma arc {n d x y : ℝ} (h1 : n / 3 < d) (h2 : d < n / 2)
    (h : x ^ 2 + y ^ 2 = (n - d) * (n - 2 * d)) (hx : n - 2 * d ≤ x) (hy : n - 2 * d ≤ y) :
    2 * F (n - d - x) (n - d - y) ≤ G n d := by
  refine (BallsArc.two_ends n h1 h2).2 ⟨x, y, ?_, hx, hy, rfl⟩
  rw [sq_sqrt (mul_nonneg (by linarith) (by linarith))]; exact h

set_option maxHeartbeats 1600000 in
/-- The entropy bound with the two linear terms. K stands for C - E. -/
lemma entropy_price {n d x y R E C : ℝ} (h1 : n / 3 < d) (h2 : d < n / 2) (hR : 0 < R)
    (hR2 : R ^ 2 = (n - d) * (n - 2 * d)) (hx : n - 2 * d ≤ x) (hy : n - 2 * d ≤ y)
    (hu : n / 32 ≤ n - d - x) (hv : n / 32 ≤ n - d - y) (ht : x + y < 2 * (n - 2 * d) + 4 * R)
    (hE : 0 ≤ E) (hC : 0 ≤ C) (hK : C - E ≤ x ^ 2 + y ^ 2 - R ^ 2) :
    2 * F (n - d - x) (n - d - y) ≤ G n d + (10 * E / R - C / (100 * R)) := by
  set z := n - 2 * d with hz
  have z0 : 0 < z := by rw [hz]; linarith
  have e : n - d = d + z := by rw [hz]; ring
  rw [e] at hR2 hu hv ⊢
  clear_value z
  have n0 : 0 < n := by linarith
  have hzR : z < R := lt_of_pow_lt_pow_left₀ 2 hR.le (by nlinarith)
  have arc' {x y : ℝ} (h : x ^ 2 + y ^ 2 = R ^ 2) (hx : z ≤ x) (hy : z ≤ y) :
      2 * F (d + z - x) (d + z - y) ≤ G n d := by
    rw [← e]; exact arc h1 h2 (by rw [h, hR2, e, ← hz]) (by rw [← hz]; exact hx)
      (by rw [← hz]; exact hy)
  have x0 : 0 < x := by linarith
  have y0 : 0 < y := by linarith
  rcases lt_or_ge (x ^ 2 + y ^ 2) (R ^ 2) with hlt | hge
  · -- outwards
    set ρ := √(x ^ 2 + y ^ 2) with hρ
    have ρ0 : 0 < ρ := sqrt_pos.mpr (by positivity)
    have ρ2 : ρ ^ 2 = x ^ 2 + y ^ 2 := sq_sqrt (by positivity)
    have ρR : ρ < R := lt_of_pow_lt_pow_left₀ 2 hR.le (by rw [ρ2]; exact hlt)
    have s1 : 1 ≤ R / ρ := by rw [one_le_div ρ0]; exact ρR.le
    have hx' : x ≤ R / ρ * x := le_mul_of_one_le_left x0.le s1
    have hy' : y ≤ R / ρ * y := le_mul_of_one_le_left y0.le s1
    have onarc : (R / ρ * x) ^ 2 + (R / ρ * y) ^ 2 = R ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, ← ρ2, div_pow]; field_simp
    have hA := arc' onarc (hx.trans hx') (hy.trans hy')
    set x' := R / ρ * x with hx''
    set y' := R / ρ * y with hy''
    have cap {a b : ℝ} (h : a ^ 2 + b ^ 2 = R ^ 2) (ha : 0 ≤ a) (hb : z ≤ b) : a ≤ (d + z) / 2 := by
      refine le_of_sq_le_sq ?_ (by linarith)
      nlinarith [sq_nonneg (d - z)]
    have cx := cap onarc (by linarith) (hy.trans hy')
    have cy := cap (by rw [add_comm]; exact onarc) (by linarith) (hx.trans hx')
    have T := tangent (u := d + z - x) (v := d + z - y) (u' := d + z - x') (v' := d + z - y')
      (by linarith) (by linarith) (by linarith) (by linarith)
    have g1 := log_upper (u := d + z - x') (v := d + z - y') (by linarith) (by linarith) (by linarith)
    have g2 := log_upper (u := d + z - y') (v := d + z - x') (by linarith) (by linarith) (by linarith)
    rw [add_comm (d + z - y')] at g2
    have w1 := mul_le_mul_of_nonneg_left g1 (by linarith : 0 ≤ x' - x)
    have w2 := mul_le_mul_of_nonneg_left g2 (by linarith : 0 ≤ y' - y)
    have hxy : x + y ≤ 2 * ρ := le_of_sq_le_sq (by nlinarith [sq_nonneg (x - y)]) (by linarith)
    have loss : (x' - x) + (y' - y) ≤ 2 * (R - ρ) := by
      have : (x' - x) + (y' - y) = (R - ρ) * ((x + y) / ρ) := by rw [hx'', hy'']; field_simp
      rw [this]
      have : (x + y) / ρ ≤ 2 := by rw [div_le_iff₀ ρ0]; exact hxy
      nlinarith
    have : (R - ρ) * R ≤ E - C := by nlinarith
    have key : 8 * (R - ρ) ≤ 10 * E / R - C / (100 * R) := by
      have e1 : 10 * E / R - C / (100 * R) = (10 * E - C / 100) / R := by field_simp
      rw [e1, le_div_iff₀ hR]; nlinarith
    linarith
  · -- inwards
    have cont : ContinuousOn (fun s : ℝ => (z + s * (x - z)) ^ 2 + (z + s * (y - z)) ^ 2)
        (Set.Icc 0 1) := by fun_prop
    have at0 : (z + 0 * (x - z)) ^ 2 + (z + 0 * (y - z)) ^ 2 ≤ R ^ 2 := by
      rw [zero_mul, zero_mul, add_zero, hR2]; nlinarith
    have at1 : R ^ 2 ≤ (z + 1 * (x - z)) ^ 2 + (z + 1 * (y - z)) ^ 2 := by
      rw [one_mul, one_mul, add_sub_cancel, add_sub_cancel]; exact hge
    obtain ⟨s, ⟨s0, s1⟩, hs⟩ := intermediate_value_Icc zero_le_one cont ⟨at0, at1⟩
    have a1 : 0 ≤ s * (x - z) := mul_nonneg s0 (by linarith)
    have a2 : 0 ≤ s * (y - z) := mul_nonneg s0 (by linarith)
    have b1 : s * (x - z) ≤ x - z := mul_le_of_le_one_left (by linarith) s1
    have b2 : s * (y - z) ≤ y - z := mul_le_of_le_one_left (by linarith) s1
    obtain ⟨x', hx'⟩ : ∃ x', x' = z + s * (x - z) := ⟨_, rfl⟩
    obtain ⟨y', hy'⟩ : ∃ y', y' = z + s * (y - z) := ⟨_, rfl⟩
    have hs' : x' ^ 2 + y' ^ 2 = R ^ 2 := by rw [hx', hy']; exact hs
    have p1 : z ≤ x' := by linarith
    have p2 : z ≤ y' := by linarith
    have p3 : x' ≤ x := by linarith
    have p4 : y' ≤ y := by linarith
    clear hs hx' hy' a1 a2 b1 b2 s0 s1 cont at0 at1
    have hA := arc' hs' p1 p2
    have q1 : 0 < d + z - x := by linarith
    have q2 : 0 < d + z - y := by linarith
    have q3 : 0 < d + z - x' := by linarith
    have q4 : 0 < d + z - y' := by linarith
    have T := tangent q1.le q2.le q3 q4
    have g1 := log_lower (u := d + z - x') (v := d + z - y') (by linarith) (by linarith)
      (by linarith)
    have g2 := log_lower (u := d + z - y') (v := d + z - x') (by linarith) (by linarith)
      (by linarith)
    rw [add_comm (d + z - y')] at g2
    have w1 := mul_le_mul_of_nonneg_left g1 (by linarith : 0 ≤ x - x')
    have w2 := mul_le_mul_of_nonneg_left g2 (by linarith : 0 ≤ y - y')
    have gain : 2 * F (d + z - x) (d + z - y) ≤ G n d - 2 / 17 * ((x - x') + (y - y')) := by
      linarith
    have key : -(2 / 17 * ((x - x') + (y - y'))) ≤ 10 * E / R - C / (100 * R) := by
      have e1 : 10 * E / R - C / (100 * R) = (10 * E - C / 100) / R := by field_simp
      rw [e1, le_div_iff₀ hR]
      have m0 : 0 ≤ ((x - x') + (y - y')) * R := mul_nonneg (by linarith) hR.le
      have hz34 : z ≤ 3 / 4 * R := le_of_sq_le_sq (by nlinarith) (by linarith)
      have hxs : 2 * (x + y) ≤ 11 * R := by linarith
      have t1 : x ^ 2 - x' ^ 2 ≤ (x - x') * (2 * (x + y)) := by
        rw [sq_sub_sq, mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have t2 : y ^ 2 - y' ^ 2 ≤ (y - y') * (2 * (x + y)) := by
        rw [sq_sub_sq, mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have c3 : C - E ≤ ((x - x') + (y - y')) * (11 * R) := by
        calc C - E ≤ x ^ 2 + y ^ 2 - R ^ 2 := hK
          _ = (x ^ 2 - x' ^ 2) + (y ^ 2 - y' ^ 2) := by rw [← hs']; ring
          _ ≤ (x - x') * (2 * (x + y)) + (y - y') * (2 * (x + y)) := add_le_add t1 t2
          _ = ((x - x') + (y - y')) * (2 * (x + y)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hxs (by linarith)
      have c4 : ((x - x') + (y - y')) * (11 * R) = 11 * (((x - x') + (y - y')) * R) := by ring
      rw [c4] at c3
      have c5 : -(2 / 17 * ((x - x') + (y - y'))) * R = -(2 / 17) * (((x - x') + (y - y')) * R) := by
        ring
      rw [c5]
      clear c4 c5 t1 t2 gain w1 w2 g1 g2 T hA hK hge hs'
      generalize ((x - x') + (y - y')) * R = W at c3 m0 ⊢
      linarith
    linarith

theorem price {n d : ℕ} {X : Board (Fin n)} (hX : Regular X d) (h1 : (n : ℝ) / 3 < d)
    (h2 : (d : ℝ) < n / 2) {Ap Am Bp Bm : Finset (Fin n)} (hA : Disjoint Ap Am)
    (hB : Disjoint Bp Bm) (l : ∀ S ∈ ({Ap, Am, Bp, Bm} : Set (Finset (Fin n))),
      (n : ℝ) / 32 ≤ #S ∧ #S ≤ d)
    (ht : 4 * (d : ℝ) - (#Ap + #Am + #Bp + #Bm) < 8 * √((n - d) * (n - 2 * d))) :
    (((#Ap + #Am).choose #Ap * (#Bp + #Bm).choose #Bm : ℕ) : ℝ) ≤ 64 * exp 1 ^ 2 *
      (exp (G n d) / n) * exp (10 * conflicts X Ap Am Bp Bm / √((n - d) * (n - 2 * d)) -
        outside X Ap Am Bp Bm / (100 * √((n - d) * (n - 2 * d)))) := by
  have hn : (0 : ℝ) < n := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  obtain ⟨a1, a2⟩ := l Ap (by simp)
  obtain ⟨b1, b2⟩ := l Am (by simp)
  obtain ⟨c1, c2⟩ := l Bp (by simp)
  obtain ⟨d1, d2⟩ := l Bm (by simp)
  have a2 : (#Ap : ℝ) ≤ d := by exact_mod_cast a2
  have b2 : (#Am : ℝ) ≤ d := by exact_mod_cast b2
  have c2 : (#Bp : ℝ) ≤ d := by exact_mod_cast c2
  have d2 : (#Bm : ℝ) ≤ d := by exact_mod_cast d2
  have dn : d ≤ n := by have : (d : ℝ) ≤ n := by linarith
                        exact_mod_cast this
  have pos : (0 : ℝ) < (n - d) * (n - 2 * d) := mul_pos (by linarith) (by linarith)
  have hR2 := sq_sqrt pos.le
  have cor := corner hX dn hA hB
  have sb := square_bound (n - d) #Ap #Bp #Am #Bm (n - 2 * d)
  have ep := entropy_price (n := n) (d := d) (x := (n - d) - (#Ap + #Bp) / 2)
    (y := (n - d) - (#Am + #Bm) / 2) h1 h2 (sqrt_pos.mpr pos) hR2 (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (Nat.cast_nonneg (conflicts X Ap Am Bp Bm))
    (Nat.cast_nonneg (outside X Ap Am Bp Bm)) (by rw [hR2]; linarith)
  rw [sub_sub_cancel, sub_sub_cancel] at ep
  have mid := F_mid (u := #Ap) (v := #Am) (u' := #Bp) (v' := #Bm) (by positivity) (by positivity)
    (by positivity) (by positivity)
  have w1 := choose_hi hn a1 b1
  have w2 := choose_hi hn c1 d1
  rw [Nat.choose_symm_add] at w2
  push_cast
  refine (mul_le_mul w1 w2 (by positivity) (by positivity)).trans ?_
  have s : √(n : ℝ) * √n = n := mul_self_sqrt hn.le
  have e1 : exp 1 * (8 / √(n : ℝ)) * exp (F #Ap #Am) * (exp 1 * (8 / √n) * exp (F #Bp #Bm)) =
      64 * exp 1 ^ 2 / n * exp (F #Ap #Am + F #Bp #Bm) := by
    have h0 : √(n : ℝ) ≠ 0 := (sqrt_pos.mpr hn).ne'
    have s' : (8 / √(n : ℝ)) * (8 / √n) = 64 / n := by rw [div_mul_div_comm, s]; norm_num
    rw [exp_add]
    linear_combination (exp 1 ^ 2 * exp (F #Ap #Am) * exp (F #Bp #Bm)) * s'
  rw [e1]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mid.trans ep)) (by positivity)).trans
    (le_of_eq ?_)
  rw [exp_add]; ring

end BallsCor
