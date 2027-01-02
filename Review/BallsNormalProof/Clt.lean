module

public import Review.BallsNormalProof.Local
public import Review.BallsNormalProof.Lattice
public import Review.BallsNormalProof.Counts
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-! # The coordinates of a random filling and independent normal variables -/

noncomputable section
namespace BallsNormal
open Finset MeasureTheory
open scoped Classical ENNReal

variable {S K : Type} [Fintype S] [Fintype K]

def linesF (K : Type) [Fintype K] (w : S → ℕ) : Finset (K → Finset S) :=
  univ.filter fun f => ∀ i, #{j | i ∈ f j} = w i

/-- The coordinates of a filling. -/
def vec (p : ℝ) (f : K → Finset S) : Free S → ℝ := fun A => (∑ j, chi p A.1 (f j)) / Real.sqrt (Fintype.card K)

/-- The coordinates as a function of the free counts. -/
def cv (p : ℝ) (k : ℕ) (w : S → ℕ) (t : Free S → ℝ) : Free S → ℝ := fun A => cc p k (fun i => (w i : ℝ)) t A

def free (f : K → Finset S) : Free S → ℤ := fun A => times f A.1

lemma sum_times (f : K → Finset S) (g : Finset S → ℝ) : ∑ x, (times f x : ℝ) * g x = ∑ j, g (f j) := by
  have : ∀ x, (times f x : ℝ) * g x = ∑ j, if f j = x then g x else 0 := by
    intro x; unfold times; rw [card_filter]; push_cast; rw [sum_mul]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  simp only [this]
  rw [sum_comm]; simp

lemma lines_times (f : K → Finset S) (i : S) :
    (#{j | i ∈ f j} : ℝ) = ∑ x, if i ∈ x then (times f x : ℝ) else 0 := by
  have := sum_times f (fun x => if i ∈ x then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [this, card_filter]; push_cast; rfl

lemma full_times {w : S → ℕ} {f : K → Finset S} (hf : f ∈ linesF K w) :
    full (Fintype.card K : ℝ) (fun i => (w i : ℝ)) (fun A => ((free f A : ℤ) : ℝ)) = fun x => (times f x : ℝ) := by
  have h := full_unique (k := (Fintype.card K : ℝ)) (w := fun i => (w i : ℝ)) (N := fun x => (times f x : ℝ))
    (by rw [← times_sum f]; push_cast; rfl)
    (fun i => by rw [← lines_times, (mem_filter.1 hf).2 i])
  rw [← h]; congr 1

lemma cv_free {p : ℝ} {w : S → ℕ} {f : K → Finset S} (hf : f ∈ linesF K w) :
    cv p (Fintype.card K) w (fun A => ((free f A : ℤ) : ℝ)) = vec p f := by
  funext A
  unfold cv cc vec coord
  rw [full_times hf]
  rw [sum_times f (fun x => chi p A x)]

lemma times_inj {w : S → ℕ} {f g : K → Finset S} (hf : f ∈ linesF K w) (hg : g ∈ linesF K w)
    (h : free f = free g) : times f = times g := by
  have h1 := full_times hf
  rw [h, full_times hg] at h1
  funext x; exact_mod_cast (congrFun h1 x).symm

/-- The linear part of the coordinates. -/
def lin (p : ℝ) (k : ℕ) : (Free S → ℝ) →ₗ[ℝ] (Free S → ℝ) where
  toFun t := fun A => coord p (full 0 0 t) A / Real.sqrt k
  map_add' t t' := by
    funext A
    have := fun x => full_add 0 0 (0 : S → ℝ) 0 t t' x
    simp only [add_zero] at this
    simp only [Pi.add_apply, coord, this, add_mul, sum_add_distrib, add_div]
  map_smul' c t := by
    funext A
    simp only [Pi.smul_apply, coord, full_smul, smul_eq_mul, RingHom.id_apply, mul_assoc, ← mul_sum, mul_div_assoc]

lemma cv_lin (p : ℝ) (k : ℕ) (w : S → ℕ) (t : Free S → ℝ) : cv p k w t = lin p k t + cv p k w 0 := by
  funext A
  have := fun x => full_add 0 (k : ℝ) (0 : S → ℝ) (fun i => (w i : ℝ)) t 0 x
  simp only [add_zero, zero_add] at this
  simp only [cv, cc, lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, coord, this, add_mul, sum_add_distrib, add_div]

lemma lin_det {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {k : ℕ} (k0 : 0 < k) :
    LinearMap.det (lin (S := S) p k) ≠ 0 := by
  intro h
  have hk := LinearMap.bot_lt_ker_of_det_eq_zero h
  refine hk.ne' ?_
  rw [LinearMap.ker_eq_bot']
  intro t ht
  have r0 : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast k0)).ne'
  have c0 : ∀ A : Finset S, coord p (full 0 0 t) A = 0 := by
    intro A
    by_cases h2 : 2 ≤ #A
    · have := congrFun ht ⟨A, h2⟩
      simp only [lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      rcases div_eq_zero_iff.1 this with h | h
      · exact h
      · exact absurd h r0
    · have : #A = 0 ∨ #A = 1 := by omega
      rcases this with h | h
      · rw [card_eq_zero.1 h, coord_empty, full_sum]
      · obtain ⟨i, rfl⟩ := card_eq_one.1 h
        rw [coord_single, full_line, full_sum]; simp
  funext A
  have := inversion p0 p1 (full 0 0 t) A
  rw [full_free] at this
  rw [this]; simp [c0]

/-- The coordinates change little inside a unit cell. -/
lemma lin_bound {η p : ℝ} (η0 : 0 < η) (p0 : η ≤ p) (p1 : p ≤ 1 - η) (k : ℕ) {t : Free S → ℝ}
    (h : ∀ A, |t A| ≤ 1) (A : Free S) :
    |lin p k t A| ≤ 2 ^ Fintype.card S * ((Fintype.card S + 1) * 2 ^ Fintype.card S) *
      (1 / η) ^ Fintype.card S / Real.sqrt k := by
  simp only [lin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  unfold coord
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _x : Finset S, ((Fintype.card S + 1) * 2 ^ Fintype.card S) * (1 / η) ^ Fintype.card S := by
        refine sum_le_sum fun x _ => ?_
        rw [abs_mul]
        have := full_bound t h zero_le_one x
        rw [mul_one] at this
        exact mul_le_mul this (chi_bound η0 p0 p1 _ _) (abs_nonneg _) (by positivity)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul]; push_cast; ring

lemma bell_close {F : Type} [Fintype F] {a b : F → ℝ} {δ R ε : ℝ} (hd : ∀ A, |a A - b A| ≤ δ)
    (ha : ∀ A, |a A| ≤ R) (hb : ∀ A, |b A| ≤ R) (hε : Fintype.card F * (δ * (2 * R)) ≤ 2 * ε) :
    bell a ≤ Real.exp ε * bell b := by
  unfold bell
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : ∑ A, b A ^ 2 - ∑ A, a A ^ 2 ≤ Fintype.card F * (δ * (2 * R)) := by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ _A : F, δ * (2 * R) := by
          refine sum_le_sum fun A _ => ?_
          have e : b A ^ 2 - a A ^ 2 = -(a A - b A) * (a A + b A) := by ring
          rw [e]
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_neg]
          refine mul_le_mul (hd A) ((abs_add_le _ _).trans (by linarith [ha A, hb A])) (abs_nonneg _)
            ((abs_nonneg _).trans (hd A))
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  linarith

/-- The integer counts belonging to a lattice point. -/
lemma exists_fill {w : S → ℕ} (v : Free S → ℤ)
    (h0 : ∀ x, 0 ≤ full (Fintype.card K : ℝ) (fun i => (w i : ℝ)) (fun A => ((v A : ℤ) : ℝ)) x) :
    ∃ f ∈ linesF K w, free f = v := by
  have hi : ∀ x, ∃ n : ℕ, (n : ℝ) = full (Fintype.card K : ℝ) (fun i => (w i : ℝ)) (fun A => ((v A : ℤ) : ℝ)) x := by
    intro x
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℝ) = full (Fintype.card K : ℝ) (fun i => (w i : ℝ)) (fun A => ((v A : ℤ) : ℝ)) x := by
      have hs : ∀ i, ∃ n : ℤ, (n : ℝ) = single (fun i => (w i : ℝ)) (fun A => ((v A : ℤ) : ℝ)) i := fun i =>
        ⟨w i - ∑ A : Free S, if i ∈ A.1 then v A else 0, by unfold single; push_cast; rfl⟩
      choose n hn using hs
      unfold full
      split_ifs
      · exact ⟨_, rfl⟩
      · exact ⟨Fintype.card K - ∑ i, n i - ∑ A, v A, by push_cast; simp only [hn]⟩
      · exact ⟨∑ i ∈ x, n i, by push_cast; simp only [hn]⟩
    have : 0 ≤ n := by have := h0 x; rw [← hn] at this; exact_mod_cast this
    exact ⟨n.toNat, by rw [← hn]; exact_mod_cast Int.toNat_of_nonneg this⟩
  choose N hN using hi
  have hsum : ∑ x, N x = Fintype.card K := by
    have : ∑ x, (N x : ℝ) = Fintype.card K := by simp only [hN]; rw [full_sum]
    exact_mod_cast this
  obtain ⟨f, hf⟩ := exists_times N hsum
  refine ⟨f, mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, funext fun A => ?_⟩
  · have h1 := lines_times f i
    simp only [hf, hN] at h1
    rw [full_line] at h1; exact_mod_cast h1
  · have h1 := hN A.1
    rw [full_free, ← hf] at h1
    unfold free; exact_mod_cast h1

/-- The number of fillings with given counts. -/
lemma count_real (f : K → Finset S) : (#{g : K → Finset S | times g = times f} : ℝ) =
    Real.exp (Real.log (Fintype.card K).factorial - ∑ x, Real.log (times f x).factorial) := by
  have h := count_lists (times f) (times_sum f)
  have p : 0 < ∏ x, ((times f x).factorial : ℝ) := prod_pos fun x _ => by exact_mod_cast Nat.factorial_pos _
  have k0 : 0 < ((Fintype.card K).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [Real.exp_sub, Real.exp_log k0, ← Real.log_prod (fun x _ => by exact_mod_cast (Nat.factorial_pos _).ne'),
    Real.exp_log p, eq_div_iff p.ne']
  exact_mod_cast h

end BallsNormal
