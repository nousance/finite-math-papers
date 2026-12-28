module

public import Review.LostBudgetProof.Lists

@[expose] public section

/-!
# Groups of several sizes give little information at some scale
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostBudget
open LostSample LostTypes LostRisk LostStable LostMove LostFit LostSharp

variable {ι κ : Type*} [Fintype ι] {c : ι → κ}

/-- Equal weights on M nodes, changed by t in the directions of m. -/
def tilt (M : ℕ) (m : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ := 1/M + t * ((-1)^k * m k)

/-- The mixture of the first M types with these weights. -/
def tilted (F : Frame c) (M : ℕ) (m : ℕ → ℝ) (ρ : Set.Icc (0:ℝ) 1) (t : ℝ) :
    Measure (Types (LostLabels.renamings c)) :=
  mix (fun i : Fin M => tilt M m t i) fun i => F.type ρ i

/-- What is needed of the weights m. -/
structure Tilts (M : ℕ) (m : ℕ → ℝ) : Prop where
  two : 2 ≤ M
  three : M ≤ 3
  pos : ∀ k < M, 0 < m k
  one : ∀ k < M, m k ≤ 1
  zero : ∑ k ∈ range M, (-1)^k * m k = 0
  abs : ∑ k ∈ range M, |(-1)^k * m k| = 2
  cancel : ∀ g : Polynomial ℝ, g.natDegree < M-1 → ∑ k ∈ range M, (-1)^k * m k * g.eval (param k) = 0
  even : ∑ k ∈ range M, (if k = 1 then 0 else (-1)^k * m k) = 1

theorem tilts_exist {M : ℕ} (h2 : 2 ≤ M) (h3 : M ≤ 3) : ∃ m, Tilts M m := by
  obtain ⟨l, rfl⟩ : ∃ l, M = l+1 := ⟨M-1, by omega⟩
  have hl : l = 1 ∨ l = 1+1 := by omega
  obtain ⟨m, hm, h1, h1', cancel⟩ := weights one_pos hl
  have ab := weights_abs hl hm h1 h1'
  have z := cancel 1 (by rw [Polynomial.natDegree_one]; omega)
  simp only [Polynomial.eval_one, mul_one] at z
  refine ⟨m, h2, h3, hm, ?_, z, ab, cancel, ?_⟩
  · rcases hl with rfl | rfl
    · intro k hk
      simp [Finset.sum_range_succ] at h1 h1'
      interval_cases k <;> linarith
    · intro k hk
      have p0 := hm 0 (by omega)
      have p2 := hm 2 (by omega)
      simp [Finset.sum_range_succ] at h1 h1'
      interval_cases k <;> linarith
  · rcases hl with rfl | rfl <;> simp [Finset.sum_range_succ] at h1 h1' ⊢ <;> linarith

variable {M : ℕ} {m : ℕ → ℝ}

theorem Tilts.sign (W : Tilts M m) {k : ℕ} (hk : k < M) : |(-1)^k * m k| ≤ 1 := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (W.pos k hk)]
  exact W.one k hk

theorem Tilts.third (W : Tilts M m) : 1/3 ≤ 1/(M:ℝ) := by
  have h2 := W.two
  exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast W.three)

theorem Tilts.tilt_pos (W : Tilts M m) {t : ℝ} (ht : |t| ≤ 1/12) {k : ℕ} (hk : k < M) :
    0 < tilt M m t k := by
  have h1 := W.third
  have h2 : |t * ((-1)^k * m k)| ≤ 1/12*1 := by
    rw [abs_mul]; exact mul_le_mul ht (W.sign hk) (abs_nonneg _) (by norm_num)
  have := (abs_le.mp h2).1
  unfold tilt
  linarith

theorem Tilts.tilt_sum (W : Tilts M m) (t : ℝ) : ∑ i : Fin M, tilt M m t i = 1 := by
  have h2 := W.two
  have M0 : (M:ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  rw [Fin.sum_univ_eq_sum_range (fun k => tilt M m t k) M]
  simp only [tilt]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, W.zero, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one_div_cancel M0, mul_zero, add_zero]

theorem min_sq {y : ℝ} (h0 : 1/4 < y) : 1/16 ≤ min 1 (y^2) := le_min (by norm_num) (by nlinarith)

/-- Reports of one group from the two tilted mixtures. -/
theorem tilted_near (F : Frame c) [MeasurableSingletonClass (Types (LostLabels.renamings c))]
    (W : Tilts M m) (hb : 0 < LostLabels.largest c) (he : 2 ≤ LostLabels.largest c * (M-1))
    {ρ : Set.Icc (0:ℝ) 1} (r1 : (ρ:ℝ) ≤ 1/2) {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1/12) (n : ℕ) :
    1 - affinity _ n (tilted F M m ρ a) (tilted F M m ρ (-a)) ≤
      144 * a^2 * min 1 ((n * (ρ:ℝ)^2)^2) := by
  have h2 := W.two
  have M0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have M3 : (M:ℝ) ≤ 3 := by exact_mod_cast W.three
  have aa : |a| ≤ 1/12 := by rwa [abs_of_nonneg a0]
  have aa' : |-a| ≤ 1/12 := by rwa [abs_neg]
  have t1 : ∀ i : Fin M, 0 < tilt M m a i := fun i => W.tilt_pos aa i.2
  have t2 : ∀ i : Fin M, 0 < tilt M m (-a) i := fun i => W.tilt_pos aa' i.2
  have p1 : IsProbabilityMeasure (tilted F M m ρ a) := mix_probability _ t1 (W.tilt_sum a)
  have p2 : IsProbabilityMeasure (tilted F M m ρ (-a)) := mix_probability _ t2 (W.tilt_sum (-a))
  let G := LostLabels.renamings c
  let sh (x : Fin n → ι) (k : ℕ) : ℝ := LostRisk.share G x (F.type ρ k)
  have sh0 (x k) : 0 ≤ sh x k := share_nonneg _ _
  let S (x : Fin n → ι) : ℝ := ∑ k ∈ range M, sh x k
  let Q (x : Fin n → ι) : ℝ := ∑ k ∈ range M, (-1)^k * m k * sh x k
  have S0 (x) : 0 ≤ S x := Finset.sum_nonneg fun k _ => sh0 x k
  have bl (t : ℝ) (ht : ∀ i : Fin M, 0 < tilt M m t i) (x : Fin n → ι) :
      blurred (tilted F M m ρ t) x = 1/M * S x + t * Q x := by
    rw [tilted, blurred_mix ht, Fin.sum_univ_eq_sum_range (fun k => tilt M m t k * sh x k) M]
    simp only [S, Q, Finset.mul_sum, tilt]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have eA := bl a t1
  have eB := bl (-a) t2
  have QS (x) : |Q x| ≤ S x := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [abs_mul, abs_of_nonneg (sh0 x k)]
    exact mul_le_of_le_one_left (sh0 x k) (W.sign (Finset.mem_range.mp hk))
  have total : ∑ x : Fin n → ι, (blurred (tilted F M m ρ a) x + blurred (tilted F M m ρ (-a)) x -
      2*√(blurred (tilted F M m ρ a) x * blurred (tilted F M m ρ (-a)) x)) =
        2 * (1 - affinity _ n (tilted F M m ρ a) (tilted F M m ρ (-a))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, blurred_total, blurred_total,
      ← Finset.mul_sum, ← affinity_eq]
    ring
  set y := (n:ℝ) * (ρ:ℝ)^2 with hy
  have y0 : 0 ≤ y := by positivity
  rcases le_or_gt y (1/4) with small | large
  · -- the scale is small: use the second moment
    have cg : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    set g : ℝ := (Fintype.card G : ℝ) with hg
    let P (x : Fin n → ι) : ℝ := ∏ t, F.p (x t)
    have P0 (x) : 0 ≤ P x := Finset.prod_nonneg fun _ _ => F.pos _
    let D (x : Fin n → ι) : ℝ := ∑ k ∈ range M, Frame.density F ρ k x
    let R (x : Fin n → ι) : ℝ := ∑ k ∈ range M, (-1)^k * m k * Frame.density F ρ k x
    have sd (x k) : sh x k = P x / g * Frame.density F ρ k x := by
      change averageT G x (F.type ρ k) / Fintype.card G = _
      rw [F.average, ← hg]
      simp only [P, Frame.density]
      ring
    have Se (x) : S x = P x / g * D x := by simp only [S, D, sd, Finset.mul_sum]
    have Qe (x) : Q x = P x / g * R x := by
      simp only [Q, R, sd, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have dn (x : Fin n → ι) (k : ℕ) := Frame.density_nonneg F ρ k x
    have Dg (x) : g/2 ≤ D x := by
      have one : Frame.density F ρ 1 x ≤ D x :=
        Finset.single_le_sum (f := fun k => Frame.density F ρ k x) (fun k _ => dn x k)
          (Finset.mem_range.mpr (by omega))
      refine le_trans ?_ one
      rcases F.centred with hc | hc
      · exact Frame.density_ge F hc ρ.2.1 r1 small 1 x
      · have : Frame.density F ρ 1 x = g := by simp [Frame.density, hc, hg, G]
        rw [this]; linarith
    have RD (x) : |R x| ≤ D x := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [abs_mul, abs_of_nonneg (dn x k)]
      exact mul_le_of_le_one_left (dn x k) (W.sign (Finset.mem_range.mp hk))
    have th := W.third
    have mom := F.moment (N := M) (fun k => (-1)^k * m k) W.cancel hb ρ (n := n) small
    rw [W.abs, ← hy] at mom
    have pt (x : Fin n → ι) : blurred (tilted F M m ρ a) x + blurred (tilted F M m ρ (-a)) x -
        2*√(blurred (tilted F M m ρ a) x * blurred (tilted F M m ρ (-a)) x) ≤
          12*a^2/g^2 * (P x * R x^2) := by
      have Pg : 0 ≤ P x / g := div_nonneg (P0 x) cg.le
      have D0 : 0 ≤ D x := (by positivity : 0 ≤ g/2).trans (Dg x)
      have r := abs_le.mp (RD x)
      have k1 : 1/3 * D x ≤ 1/M * D x := mul_le_mul_of_nonneg_right th D0
      have A0 : 0 ≤ 1/M * D x + a * R x := by nlinarith
      have B0 : 0 ≤ 1/M * D x + -a * R x := by nlinarith
      have s := sqrt_gap A0 B0 (by positivity : 0 < g/3) (by linarith [Dg x])
      rw [eA, eB, Se, Qe]
      have e1 : 1/M * (P x / g * D x) + a * (P x / g * R x) = P x / g * (1/M * D x + a * R x) := by ring
      have e2 : 1/M * (P x / g * D x) + -a * (P x / g * R x) = P x / g * (1/M * D x + -a * R x) := by ring
      rw [e1, e2, show P x / g * (1/M * D x + a * R x) * (P x / g * (1/M * D x + -a * R x)) =
        (P x / g)^2 * ((1/M * D x + a * R x) * (1/M * D x + -a * R x)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Pg]
      calc _ = P x / g * ((1/M * D x + a * R x) + (1/M * D x + -a * R x) -
              2*√((1/M * D x + a * R x) * (1/M * D x + -a * R x))) := by ring
        _ ≤ P x / g * (((1/M * D x + a * R x) - (1/M * D x + -a * R x))^2 / (g/3)) :=
            mul_le_mul_of_nonneg_left s Pg
        _ = _ := by field_simp; ring
    have s := Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset (Fin n → ι))) => pt x
    rw [total, ← Finset.mul_sum] at s
    have mom' : ∑ x, P x * R x^2 ≤ 4/3*(g*2)^2 * y^(LostLabels.largest c * (M-1)) := mom
    have s2 := s.trans (mul_le_mul_of_nonneg_left mom' (by positivity))
    have e : 12*a^2/g^2 * (4/3*(g*2)^2 * y^(LostLabels.largest c * (M-1))) =
        64*a^2 * y^(LostLabels.largest c * (M-1)) := by field_simp; ring
    rw [e] at s2
    have y1 : y ≤ 1 := by linarith
    have ye : y^(LostLabels.largest c * (M-1)) ≤ y^2 := pow_le_pow_of_le_one y0 y1 he
    have my : min 1 (y^2) = y^2 := min_eq_right (pow_le_one₀ y0 y1)
    rw [my]
    have z := mul_le_mul_of_nonneg_left ye (by positivity : 0 ≤ 64*a^2)
    have : 0 ≤ a^2*y^2 := by positivity
    linarith
  · -- the weights alone
    have pt (x : Fin n → ι) : blurred (tilted F M m ρ a) x + blurred (tilted F M m ρ (-a)) x -
        2*√(blurred (tilted F M m ρ a) x * blurred (tilted F M m ρ (-a)) x) ≤
          9*a^2 * (blurred (tilted F M m ρ a) x + blurred (tilted F M m ρ (-a)) x) := by
      have A0 := blurred_nonneg (tilted F M m ρ a) x
      have B0 := blurred_nonneg (tilted F M m ρ (-a)) x
      have sum : blurred (tilted F M m ρ a) x + blurred (tilted F M m ρ (-a)) x = 2/M * S x := by
        rw [eA, eB]; ring
      have dif : blurred (tilted F M m ρ a) x - blurred (tilted F M m ρ (-a)) x = 2*a * Q x := by
        rw [eA, eB]; ring
      rcases (add_nonneg A0 B0).eq_or_lt with z | pos
      · have h1 : blurred (tilted F M m ρ a) x = 0 := by linarith
        have h2 : blurred (tilted F M m ρ (-a)) x = 0 := by linarith
        simp [h1, h2]
      refine (sqrt_gap A0 B0 pos le_rfl).trans ?_
      rw [div_le_iff₀ pos, sum, dif]
      have q2 : Q x^2 ≤ S x^2 := sq_le_sq' (by linarith [(abs_le.mp (QS x)).1]) (abs_le.mp (QS x)).2
      have k : 4/9 * S x^2 ≤ (2/M * S x)^2 := by
        have th := W.third
        have : 4/9 ≤ (2/(M:ℝ))^2 := by
          have : 2/3 ≤ 2/(M:ℝ) := by rw [div_eq_mul_one_div 2 (M:ℝ)]; linarith
          nlinarith
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      calc (2*a*Q x)^2 = 4*a^2*Q x^2 := by ring
        _ ≤ 4*a^2*S x^2 := mul_le_mul_of_nonneg_left q2 (by positivity)
        _ = 9*a^2*(4/9*S x^2) := by ring
        _ ≤ 9*a^2*(2/M * S x)^2 := mul_le_mul_of_nonneg_left k (by positivity)
        _ = _ := by ring
    have s := Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset (Fin n → ι))) => pt x
    rw [total, ← Finset.mul_sum, Finset.sum_add_distrib, blurred_total, blurred_total] at s
    have := mul_le_mul_of_nonneg_left (min_sq large) (by positivity : 0 ≤ 144*a^2)
    linarith

/-- One size contributes at few scales. -/
theorem scales {l : ℝ} (hl : 0 < l) (J : ℕ) :
    ∑ j ∈ range J, (4:ℝ)^(j+1) * min 1 ((l/4^(j+1))^2) ≤ 10/3*l := by
  let f (j : ℕ) : ℝ := (4:ℝ)^(j+1)/(l+4^(j+1))
  have st (j : ℕ) : (4:ℝ)^(j+1) * min 1 ((l/4^(j+1))^2) ≤ 10/3*l*(f (j+1) - f j) := by
    have e : f (j+1) - f j = 3*4^(j+1)*l/((l+4*4^(j+1))*(l+4^(j+1))) := by
      simp only [f]
      rw [show (4:ℝ)^(j+1+1) = 4*4^(j+1) by ring]
      field_simp
      ring
    rw [e]
    set y := (4:ℝ)^(j+1) with hy
    have y0 : 0 < y := by positivity
    have e2 : 10/3*l*(3*y*l/((l+4*y)*(l+y))) = 10*y*l^2/((l+4*y)*(l+y)) := by field_simp
    rw [e2, le_div_iff₀ (by positivity)]
    rcases le_total y l with h | h
    · calc _ ≤ y*1*((l+4*y)*(l+y)) := by gcongr; exact min_le_left _ _
        _ ≤ _ := by
          have : (l+4*y)*(l+y) ≤ 10*l^2 := by nlinarith
          nlinarith
    · calc _ ≤ y*(l/y)^2*((l+4*y)*(l+y)) := by gcongr; exact min_le_right _ _
        _ = l^2/y*((l+4*y)*(l+y)) := by field_simp
        _ ≤ l^2/y*(10*y^2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
        _ = _ := by field_simp
  refine (Finset.sum_le_sum fun j _ => st j).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub]
  have f1 : f J ≤ 1 := by
    simp only [f]
    rw [div_le_one (by positivity)]
    linarith
  have f0 : 0 ≤ f 0 := by simp only [f]; positivity
  have : 10/3*l*(f J - f 0) ≤ 10/3*l*1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end LostBudget
