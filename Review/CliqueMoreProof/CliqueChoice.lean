module

public import Review.CliqueMoreProof.CliqueCodeGraph

@[expose] public section
/-!
# The choice of the parameters, and the complete program
-/
namespace CliqueMore
open Finset FiniteMath.Verification.CliqueConstruction

variable {n y N s g m z t : ℕ}

def overhead (s g : ℕ) : ℕ := 2*g + 4*2^s
def buffer (N s g : ℕ) : ℕ := N + overhead s g + 2*(N+s+2*overhead s g+g+1)+1
def reserve (N s g : ℕ) : ℕ :=
  g + N*(N+s+2*overhead s g)/(2*s) + buffer N s g + 4*2^s*g + 3

lemma overhead_mono {g' : ℕ} (h : g' ≤ g) : overhead s g' ≤ overhead s g := by unfold overhead; omega

lemma reserve_mono {N' g' : ℕ} (hN : N' ≤ N) (hg : g' ≤ g) : reserve N' s g' ≤ reserve N s g := by
  have h := overhead_mono (s := s) hg
  have h1 : N'*(N'+s+2*overhead s g')/(2*s) ≤ N*(N+s+2*overhead s g)/(2*s) :=
    Nat.div_le_div_right (Nat.mul_le_mul hN (by omega))
  have h2 := Nat.mul_le_mul_left (4*2^s) hg
  unfold reserve buffer
  omega

lemma reserve_ge : g + buffer N s g + 4*2^s*g + 3 ≤ reserve N s g := by
  have := Nat.zero_le (N*(N+s+2*overhead s g)/(2*s))
  unfold reserve; omega

lemma step_le_reserve : s ≤ reserve N s g := by
  have := reserve_ge (N := N) (s := s) (g := g)
  unfold buffer at this; omega

/-- The first admissible step s among 1, ..., k, or zero. -/
def pick (n z N g : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if pick n z N g k ≠ 0 then pick n z N g k else if z + reserve N (k+1) g ≤ n then k+1 else 0

lemma pick_le (k : ℕ) : pick n z N g k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pick]; split_ifs <;> omega

lemma pick_spec {k : ℕ} (h : pick n z N g k ≠ 0) : z + reserve N (pick n z N g k) g ≤ n := by
  induction k with
  | zero => exact absurd rfl h
  | succ k ih =>
    by_cases h1 : pick n z N g k ≠ 0
    · simp only [pick, if_pos h1]; exact ih h1
    · by_cases h2 : z + reserve N (k+1) g ≤ n
      · simp only [pick, if_neg h1, if_pos h2]; exact h2
      · simp only [pick, if_neg h1, if_neg h2] at h; exact absurd rfl h

lemma pick_ne {k : ℕ} (hs : 0 < s) (hk : s ≤ k) (h : z + reserve N s g ≤ n) : pick n z N g k ≠ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h1 : pick n z N g k ≠ 0
    · simp only [pick, if_pos h1]; exact h1
    · rcases (show s ≤ k ∨ s = k+1 by omega) with h2 | rfl
      · exact absurd (ih h2) h1
      · simp only [pick, if_neg h1, if_pos h]; omega

/-! ## The parameters fit -/

private lemma small_sum {k : ℕ} (hk : k ≤ g + N*(N+s+2*overhead s g)/(2*s)) :
    k*2^(m+(N+overhead s g)) ≤ 2^(m + buffer N s g - 1) := by
  let w := N+s+2*overhead s g+g+1
  have hm : N*(N+s+2*overhead s g)/(2*s) ≤ N*w :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (by dsimp [w]; omega))
  have hw : k ≤ w*w := calc
    k ≤ w+N*w := hk.trans (Nat.add_le_add (by dsimp [w]; omega) hm)
    _ = (N+1)*w := by ring
    _ ≤ w*w := Nat.mul_le_mul_right _ (by dsimp [w]; omega)
  have hw' := hw.trans (Nat.mul_le_mul
    (Nat.lt_two_pow_self (n := w)).le (Nat.lt_two_pow_self (n := w)).le)
  apply (Nat.mul_le_mul_right _ hw').trans
  rw [← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold buffer
  dsimp only [w]
  omega

private lemma count_small (hs : 0 < s) (hg : 0 < g) (hm : m ≤ 2^N) (hgm : g ≤ m) (w : ℕ) :
    total N s g m w ≤ 2^(m + buffer N s g - 1) := by
  refine (total_le hs (.inl hg) hgm hm w).trans ?_
  exact small_sum (Nat.add_le_add_left (before_le hs (.inl hg) hgm hm N) g)

theorem fits_big (hs : 0 < s) (hg : 0 < g) (hn : n ≤ 2^N) (hN : N < 2^g) (hr : z + reserve N s g ≤ n)
    (hz : buffer N s g + g ≤ z) (lo : 2^z ≤ y) (hi : y < 2^(z+1)) :
    Fits n y N s g (z - buffer N s g) z := by
  have hgm : g ≤ z - buffer N s g := by omega
  have hm : z - buffer N s g ≤ 2^N := by omega
  have h1 := before_le (N := N) hs (.inl hg) hgm hm N
  have h2 := left_over hs (.inl hg) hgm hm
  have hb := place_le (N := N) (s := s) hgm N
  have h3 : before N s g (z - buffer N s g) N ≤ N*(N+s+2*overhead s g)/(2*s) := h1
  refine ⟨hs, .inl hg, hgm, hN, hm, Nat.sub_le _ _, hi, ?_, ?_⟩
  · unfold reserve at hr
    omega
  · have h4 := count_small (m := z - buffer N s g) hs hg hm hgm
      (word N s g (z - buffer N s g) y (place N s g (z - buffer N s g) N))
    have h5 : 2^(z - buffer N s g) + free n N s g (z - buffer N s g) * 2^place N s g (z - buffer N s g) N ≤ 2^(z-1) := by
      calc _ ≤ 2^(z - buffer N s g) + 2^N * 2^(z - buffer N s g) :=
            Nat.add_le_add_left (Nat.mul_le_mul ((Nat.sub_le _ _).trans hn)
              (Nat.pow_le_pow_right (by decide) hb)) _
        _ ≤ 2^N * 2^(z - buffer N s g) + 2^N * 2^(z - buffer N s g) :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos N)) _
        _ = 2^(z - buffer N s g + N + 1) := by rw [pow_succ, pow_add]; ring
        _ ≤ 2^(z-1) := Nat.pow_le_pow_right (by decide) (by unfold buffer at *; omega)
    rw [show z - buffer N s g + buffer N s g - 1 = z-1 by omega] at h4
    have h6 : 2^z = 2^(z-1) + 2^(z-1) := by
      rw [← mul_two, ← pow_succ, Nat.sub_add_cancel (by unfold buffer at hz; omega)]
    omega

lemma place_zero (s h : ℕ) : place 0 s 0 0 h = 0 := Nat.le_zero.mp (place_le le_rfl h)

lemma rows_zero (s h : ℕ) : rows 0 s 0 0 h = 0 := by simp [rows, count]

theorem fits_small (hs : 0 < s) (hr : z + reserve N s g ≤ n)
    (hz : z < buffer N s g + g) (low : n < y) (hi : y < 2^(z+1)) : Fits n y 0 s 0 0 z := by
  refine ⟨hs, .inr rfl, le_rfl, by simp, by simp, Nat.zero_le _, hi, ?_, ?_⟩
  · have := reserve_ge (N := N) (s := s) (g := g)
    simp only [before, range_zero, sum_empty, place_zero]
    omega
  · simp only [place_zero, total, range_zero, sum_empty, free, before]
    omega

/-! ## The loops stay below their bounds -/

lemma whole_le {w a ℓ : ℕ} : whole w g m a ℓ t ≤ 2^(m+(ℓ+2*g+t)) := by
  unfold whole
  calc _ ≤ ∑ i ∈ range (t+1), ∑ T ∈ range (2^(ℓ+2*g)), 2^m := by
        refine sum_le_sum fun i _ => sum_le_sum fun T _ => Nat.pow_le_pow_right (by decide) ?_
        exact (card_filter_le _ _).trans (card_range m).le
    _ = (t+1)*(2^(ℓ+2*g)*2^m) := by simp
    _ ≤ 2^t*(2^(ℓ+2*g)*2^m) := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := t))
    _ = 2^(m+(ℓ+2*g+t)) := by rw [← pow_add, ← pow_add]; congr 1; ring

lemma Fits.rows_zero (H : Fits n y N s g m z) {h : ℕ} (hh : N ≤ h) : rows N s g m h = 0 := by
  by_contra hc
  have := (count_spec hc).1
  have h1 : h+1 ≤ s*(h+1) := Nat.le_mul_of_pos_left _ H.step
  omega

lemma Fits.loops (H : Fits n y N s g m z) {S : ℕ} (hS : ∀ h, 2^(wide N s h + 2*g) ≤ S)
    (ht : ∀ w, total N s g m w ≤ 2^n) : Code.Small n S N s g m := by
  refine ⟨place_le H.low, hS, ht, fun w h hc => whole_le.trans (Nat.pow_le_pow_right (by decide) ?_)⟩
  have h1 : weight N s g m h = wide N s h + 2*g + rows N s g m h := if_neg hc
  have hh : h < N := by by_contra hn; exact hc (H.rows_zero (by omega))
  have h2 := before_mono (N := N) (s := s) (g := g) (m := m) (show h+1 ≤ N from hh)
  rw [before_succ] at h2
  have := H.order
  omega

lemma Fits.words (H : Fits n y N s g m z) : ∀ p ≤ place N s g m N, word N s g m y p ≤ 2^n := by
  intro p hp
  have := H.order
  have := H.bm
  exact (word_spec H.low H.room y hp).1.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma Fits.bounded (H : Fits n y N s g m z) : Code.Bounded n N s g m (place N s g m N)
    (excess y (place N s g m N) m (total N s g m (word N s g m y (place N s g m N))) (free n N s g m)) := by
  refine ⟨place_le H.low, by have := H.order; omega, fun i => ?_⟩
  exact rest_anti H.sum_free.1 (Nat.zero_le i)

namespace Code
variable {N s g n z : Program} {e : List ℕ}

def overheadP (s g : Program) : Program := .number 2*g + .number 4*pow s
def bufferP (N s g : Program) : Program :=
  N + overheadP s g + .number 2*(N+s+.number 2*overheadP s g+g+.number 1)+.number 1
def reserveP (N s g : Program) : Program :=
  g + N*(N+s+.number 2*overheadP s g)/(.number 2*s) + bufferP N s g + .number 4*pow s*g + .number 3

lemma val_buffer : val (bufferP N s g) e = buffer (val N e) (val s e) (val g e) := by
  simp only [bufferP, overheadP, val_add, val_mul, val_number, val_pow, buffer, overhead]

lemma val_reserve : val (reserveP N s g) e = reserve (val N e) (val s e) (val g e) := by
  simp only [reserveP, overheadP, val_add, val_mul, val_div, val_number, val_pow, val_buffer, reserve, overhead]

def pickP (n z N g : Program) : Program :=
  .iterate n n (.number 0) (.choose (.var 0) (.var 0)
    (.choose (atMost (up (up z) + reserveP (up (up N)) (.var 1 + .number 1) (up (up g))) (up (up n)))
      (.var 1 + .number 1) (.number 0)))

lemma val_pick : val (pickP n z N g) e = pick (val n e) (val z e) (val N e) (val g e) (val n e) := by
  refine val_loop (pick (val n e) (val z e) (val N e) (val g e)) rfl (fun i _ => ?_)
    (fun i hi => (pick_le i).trans hi)
  rw [val_choose, val_if val_atMost]
  simp only [val_add, val_reserve, val_up, val_number, val_var_zero, val_var_succ, pick]

/-- Choose the parameters from the variables n and y, and put them in front of the list. -/
def choice (body : Program) : Program :=
  .bind (.length (.var 0 - .number 1)) (
  .bind (.length (.var 0)) (
  .bind (.min (.length (.var 3) - .number 1) (.var 2)) (
  .bind (.number 8 * .var 3 * (.length (.var 3) * .length (.var 3))) (
  .bind (pickP (.var 4) (.var 1) (.var 3) (.var 2)) (
  .bind (atMost (bufferP (.var 4) (.var 0) (.var 3) + .var 3) (.var 2)) (
  .bind (.choose (.var 0) (.var 3 - bufferP (.var 5) (.var 1) (.var 4)) (.number 0)) (
  .bind (.choose (.var 1) (.var 5) (.number 0)) (
  .bind (.choose (.var 2) (.var 7) (.number 0)) body))))))))

lemma val_choice (body : Program) (n y N0 g0 z S s0 c : ℕ) (h1 : (n-1).size = N0) (h2 : N0.size = g0)
    (h3 : min (y.size-1) n = z) (h4 : 8*n*(n.size*n.size) = S) (h5 : pick n z N0 g0 n = s0)
    (h6 : bit (buffer N0 s0 g0 + g0 ≤ z) = c) :
    val (choice body) [n, y] = val body [if c ≠ 0 then N0 else 0, if c ≠ 0 then g0 else 0,
      if c ≠ 0 then z - buffer N0 s0 g0 else 0, c, s0, S, z, g0, N0, n, y] := by
  simp only [choice, val_bind, val_length, val_sub, val_min, val_mul, val_number, val_var_zero, val_var_succ,
    val_pick, val_atMost, val_add, val_buffer, val_choose, h1, h2, h3, h4, h5, h6]

/-- The complete program. Its variables are n and y. -/
def main : Program :=
  choice (codeP (.var 9) (.var 10) (.var 0) (.var 4) (.var 1) (.var 2) (.var 5))

lemma val_body {n y N s g m z S : ℕ} (c z' g0 N0 : ℕ) (H : Fits n y N s g m z)
    (h1 : ∀ h, 2^(wide N s h + 2*g) ≤ S) (h2 : ∀ w, total N s g m w ≤ 2^n) :
    val (codeP (.var 9) (.var 10) (.var 0) (.var 4) (.var 1) (.var 2) (.var 5))
      [N, g, m, c, s, S, z', g0, N0, n, y] = ∑ p ∈ range (n*n),
        if matrix n y N s g m (p/n) (p%n) then 2^p else 0 := by
  have e : ∀ i k, [N, g, m, c, s, S, z', g0, N0, n, y].getD i 0 = k →
      val (.var i) [N, g, m, c, s, S, z', g0, N0, n, y] = k := fun _ _ h => h
  have e0 := e 0 N rfl
  have e1 := e 1 g rfl
  have e2 := e 2 m rfl
  have e4 := e 4 s rfl
  have e5 := e 5 S rfl
  have e9 := e 9 n rfl
  have e10 := e 10 y rfl
  generalize [N, g, m, c, s, S, z', g0, N0, n, y] = l at *
  rw [val_code] <;> simp only [e0, e1, e2, e4, e5, e9, e10]
  · exact H.loops h1 h2
  · exact H.words
  · rintro _ _ rfl rfl
    exact H.bounded

/-- The output is the matrix of a graph with y cliques. -/
theorem val_main {n t N g s y : ℕ} (hn : n ≤ 2^N) (hN : N < 2^g) (hs : 0 < s)
    (ht : t + reserve N s g ≤ n) (lo : n < y) (hi : y ≤ 2^t) :
    ∃ N' s' g' m' z', Fits n y N' s' g' m' z' ∧ val main [n, y] = ∑ p ∈ range (n*n),
      if matrix n y N' s' g' m' (p/n) (p%n) then 2^p else 0 := by
  have hr3 : 3 ≤ reserve N s g := by have := reserve_ge (N := N) (s := s) (g := g); omega
  set N0 := (n-1).size with hN0
  set g0 := N0.size with hg0
  set z := y.size-1 with hz0
  have N1 : N0 ≤ N := Nat.size_le.mpr (by omega)
  have g1 : g0 ≤ g := Nat.size_le.mpr (by omega)
  have N2 : 0 < N0 := Nat.size_pos.mpr (by omega)
  have g2 : 0 < g0 := Nat.size_pos.mpr N2
  have y1 : 0 < y.size := Nat.size_pos.mpr (by omega)
  have lo' : 2^z ≤ y := Nat.lt_size.mp (by omega)
  have hi' : y < 2^(z+1) := by rw [hz0, Nat.sub_add_cancel y1]; exact Nat.lt_size_self y
  have z1 : z ≤ t := by
    by_contra! hc
    exact absurd (lo'.trans hi) (not_le.mpr (Nat.pow_lt_pow_right (by decide) hc))
  have hr : z + reserve N0 s g0 ≤ n := by
    have := reserve_mono (s := s) N1 g1; omega
  have hsn : s ≤ n := by have := step_le_reserve (N := N0) (s := s) (g := g0); omega
  set s0 := pick n z N0 g0 n with hs0
  have p1 : s0 ≠ 0 := pick_ne hs hsn hr
  have p2 : z + reserve N0 s0 g0 ≤ n := pick_spec p1
  have hn0 : n ≤ 2^N0 := by have : n-1 < 2^N0 := Nat.lt_size_self (n-1); omega
  have hN' : N0 < 2^g0 := Nat.lt_size_self N0
  have hzn : min z n = z := min_eq_left (by omega)
  set S := 8*n*(n.size*n.size) with hS
  have len : N0 ≤ n.size := Nat.size_le_size (Nat.sub_le n 1)
  have pN : 2^N0 ≤ 2*n := by
    have : 2^(N0-1) ≤ n-1 := Nat.lt_size.mp (by omega)
    rw [show N0 = N0-1+1 by omega, pow_succ]; omega
  have pg : 2^g0 ≤ 2*n.size := by
    have : 2^(g0-1) ≤ N0 := Nat.lt_size.mp (by omega)
    rw [show g0 = g0-1+1 by omega, pow_succ]; omega
  have sets1 (h : ℕ) : 2^(wide N0 s0 h + 2*g0) ≤ S := by
    rw [pow_add, two_mul, pow_add]
    calc _ ≤ 2*n*((2*n.size)*(2*n.size)) := Nat.mul_le_mul
          ((Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans pN) (Nat.mul_le_mul pg pg)
      _ = S := by rw [hS]; ring
  have sets2 (h : ℕ) : 2^(wide 0 s0 h + 2*0) ≤ S := by
    have : 0 < S := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    calc 2^(wide 0 s0 h + 2*0) = 1 := by simp [wide]
      _ ≤ S := this
  let c := bit (buffer N0 s0 g0 + g0 ≤ z)
  let N' := if c ≠ 0 then N0 else 0
  let g' := if c ≠ 0 then g0 else 0
  let m' := if c ≠ 0 then z - buffer N0 s0 g0 else 0
  have run : val main [n, y] = val (codeP (.var 9) (.var 10) (.var 0) (.var 4) (.var 1) (.var 2) (.var 5))
      [N', g', m', c, s0, S, z, g0, N0, n, y] :=
    val_choice _ n y N0 g0 z S s0 c rfl rfl hzn rfl rfl rfl
  have goal (H : Fits n y N' s0 g' m' z) (h1 : ∀ h, 2^(wide N' s0 h + 2*g') ≤ S)
      (h2 : ∀ w, total N' s0 g' m' w ≤ 2^n) : ∃ N' s' g' m' z', Fits n y N' s' g' m' z' ∧
      val main [n, y] = ∑ p ∈ range (n*n), if matrix n y N' s' g' m' (p/n) (p%n) then 2^p else 0 := by
    exact ⟨N', s0, g', m', z, H, run.trans (val_body _ _ _ _ H h1 h2)⟩
  by_cases hc : buffer N0 s0 g0 + g0 ≤ z
  · have hc' : c ≠ 0 := bit_ne.mpr hc
    have H := fits_big (Nat.pos_of_ne_zero p1) g2 hn0 hN' p2 hc lo' hi'
    simp only [N', g', m', if_pos hc'] at goal
    refine goal H sets1 fun w => ?_
    refine (count_small (Nat.pos_of_ne_zero p1) g2 H.core H.low w).trans (Nat.pow_le_pow_right (by decide) ?_)
    omega
  · have hc' : ¬ c ≠ 0 := fun h => hc (bit_ne.mp h)
    have H := fits_small (Nat.pos_of_ne_zero p1) p2 (by omega) lo hi'
    simp only [N', g', m', if_neg hc'] at goal
    exact goal H sets2 fun w => by simp [total]

end Code
end CliqueMore
