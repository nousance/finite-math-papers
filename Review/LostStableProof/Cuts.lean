module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A polynomial that is near 1 at some points and near 0 at others

Polynomials of degree at most j with coefficients of size at most c are described by the
linear functionals on functions: `Tame e j c F` says that every functional that is at most ε
on the products of at most j generators is at most c ε at F.
-/

noncomputable section
open Finset
open scoped Classical
namespace LostStable
set_option linter.unusedSectionVars false

variable {K : Type*} [TopologicalSpace K] {J : Type*} [Fintype J]

/-- F is a combination of products of at most j generators, with total coefficient c. -/
def Tame (e : J → C(K, ℝ)) (j : ℕ) (c : ℝ) (F : C(K, ℝ)) : Prop :=
  ∀ (Λ : C(K, ℝ) →ₗ[ℝ] ℝ) (ε : ℝ),
    (∀ w : List J, w.length ≤ j → |Λ (w.map e).prod| ≤ ε) → |Λ F| ≤ c * ε

variable {e : J → C(K, ℝ)}

theorem Tame.one (j : ℕ) : Tame e j 1 1 := fun Λ ε h => by simpa using h [] (by simp)

theorem Tame.zero (j : ℕ) {c : ℝ} (hc : 0 ≤ c) : Tame e j c 0 := fun Λ ε h => by
  have : 0 ≤ ε := (abs_nonneg _).trans (h [] (by simp))
  simpa using mul_nonneg hc this

theorem Tame.add {j : ℕ} {c c' : ℝ} {F G : C(K, ℝ)} (hF : Tame e j c F) (hG : Tame e j c' G) :
    Tame e j (c + c') (F + G) := fun Λ ε h => by
  rw [map_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hF Λ ε h) (hG Λ ε h))

theorem Tame.smul {j : ℕ} {c : ℝ} {F : C(K, ℝ)} (hF : Tame e j c F) (r : ℝ) :
    Tame e j (|r| * c) (r • F) := fun Λ ε h => by
  rw [map_smul, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hF Λ ε h) (abs_nonneg _)

theorem Tame.mono {i j : ℕ} (hij : i ≤ j) {c c' : ℝ} (hc : c ≤ c') {F : C(K, ℝ)}
    (hF : Tame e i c F) : Tame e j c' F := fun Λ ε h => by
  have : 0 ≤ ε := (abs_nonneg _).trans (h [] (by simp))
  exact (hF Λ ε fun w hw => h w (hw.trans hij)).trans (mul_le_mul_of_nonneg_right hc this)

theorem Tame.mul {j : ℕ} {c : ℝ} {F : C(K, ℝ)} (hF : Tame e j c F) (i : J) :
    Tame e (j+1) c (e i * F) := fun Λ ε h => by
  refine hF (Λ ∘ₗ LinearMap.mulLeft ℝ (e i)) ε fun w hw => ?_
  have := h (i :: w) (by simpa using hw)
  simpa using this

/-- The distance of the coordinates. -/
def far (e : J → C(K, ℝ)) (x y : K) : ℝ := dist (fun i => e i x) (fun i => e i y)

theorem far_nonneg (x y : K) : 0 ≤ far e x y := dist_nonneg
theorem far_comm (x y : K) : far e x y = far e y x := dist_comm _ _
theorem far_le (x y : K) (i : J) : |e i x - e i y| ≤ far e x y := by
  have := dist_le_pi_dist (fun i => e i x) (fun i => e i y) i
  rwa [Real.dist_eq] at this
theorem far_triangle (x y z : K) : far e x z ≤ far e x y + far e y z := dist_triangle _ _ _

theorem cut {g : ℝ} (g0 : 0 < g) (g1 : g ≤ 1) (box : ∀ i x, |e i x| ≤ 1) :
    ∀ (N : ℕ) (A B : List K), A.length + B.length = N → (∀ a ∈ A, ∀ b ∈ B, g ≤ far e a b) →
      ∃ P : C(K, ℝ), Tame e (N-1) ((5/g)^(N-1)) P ∧ ∀ y,
        |P y - 1| ≤ 2^N * ((A.map fun a => far e y a / g).prod *
          (B.map fun b => 1 + far e y b / g).prod) ∧
        |P y| ≤ 2^N * ((A.map fun a => 1 + far e y a / g).prod *
          (B.map fun b => far e y b / g).prod) := by
  have r0 (y a : K) : 0 ≤ far e y a / g := div_nonneg (far_nonneg _ _) g0.le
  have p0 (y : K) (L : List K) : 0 ≤ (L.map fun a => far e y a / g).prod :=
    List.prod_nonneg fun x hx => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact r0 y a
  have p1 (y : K) (L : List K) : 1 ≤ (L.map fun a => 1 + far e y a / g).prod := by
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.prod_cons]
      nlinarith [r0 y a]
  have c1 : 1 ≤ 5/g := by rw [le_div_iff₀ g0]; linarith
  intro N
  induction N with
  | zero =>
    intro A B h _
    have hA : A = [] := List.length_eq_zero_iff.mp (by omega)
    have hB : B = [] := List.length_eq_zero_iff.mp (by omega)
    subst hA hB
    exact ⟨1, by simpa using Tame.one 0, fun y => by simp⟩
  | succ N ih =>
    intro A B h sep
    match A, B with
    | A, [] =>
      refine ⟨1, (Tame.one _).mono le_rfl (one_le_pow₀ c1), fun y => ⟨?_, ?_⟩⟩
      · simpa using p0 y A
      · have h2 : (1:ℝ) ≤ 2^(N+1) := one_le_pow₀ (by norm_num)
        simpa using one_le_mul_of_one_le_of_one_le h2 (p1 y A)
    | [], b :: B =>
      refine ⟨0, Tame.zero _ (by positivity), fun y => ⟨?_, ?_⟩⟩
      · have h2 : (1:ℝ) ≤ 2^(N+1) := one_le_pow₀ (by norm_num)
        simpa using one_le_mul_of_one_le_of_one_le h2 (p1 y (b :: B))
      · simpa using p0 y (b :: B)
    | a :: A, b :: B =>
      simp only [List.length_cons] at h
      obtain ⟨P, tP, vP⟩ := ih A (b :: B) (by simp only [List.length_cons]; omega)
        fun x hx y hy => sep x (List.mem_cons_of_mem _ hx) y hy
      obtain ⟨Q, tQ, vQ⟩ := ih (a :: A) B (by simp only [List.length_cons]; omega)
        fun x hx y hy => sep x hx y (List.mem_cons_of_mem _ hy)
      -- a coordinate that tells a from b
      have hab := sep a List.mem_cons_self b List.mem_cons_self
      obtain ⟨i, hi⟩ : ∃ i, g ≤ |e i b - e i a| := by
        by_contra! H
        have : far e b a < g := (dist_pi_lt_iff g0).mpr fun i => by
          rw [Real.dist_eq]; exact H i
        rw [far_comm] at this
        linarith
      set q := e i b - e i a with hq
      have q0 : 0 < |q| := g0.trans_le hi
      have q0' : q ≠ 0 := abs_pos.mp q0
      have qi : |q⁻¹| ≤ 1/g := by
        rw [abs_inv, ← one_div]
        exact one_div_le_one_div_of_le g0 hi
      let u (y : K) : ℝ := q⁻¹ * (e i y - e i a)
      have u1 (y) : |u y| ≤ far e y a / g := by
        rw [abs_mul, div_eq_mul_one_div, mul_comm]
        exact mul_le_mul (far_le y a i) qi (abs_nonneg _) (far_nonneg _ _)
      have u2 (y) : |1 - u y| ≤ far e y b / g := by
        have : 1 - u y = q⁻¹ * (e i b - e i y) := by
          simp only [u, hq] at *
          field_simp
          ring
        rw [this, abs_mul, div_eq_mul_one_div, mul_comm, abs_sub_comm]
        exact mul_le_mul (far_le y b i) qi (abs_nonneg _) (far_nonneg _ _)
      let R : C(K, ℝ) := q⁻¹ • (e i * P) + (-(q⁻¹ * e i a)) • P + (Q + ((-q⁻¹) • (e i * Q) +
        (q⁻¹ * e i a) • Q))
      have vR (y) : R y = u y * P y + (1 - u y) * Q y := by
        simp only [R, u, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_mul,
          Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
        ring
      have hN : 1 ≤ N := by omega
      refine ⟨R, ?_, fun y => ⟨?_, ?_⟩⟩
      · have t1 := (tP.mul i).smul q⁻¹
        have t2 := ((tP.mono (Nat.le_succ _) le_rfl).smul (-(q⁻¹ * e i a)))
        have t3 := ((tQ.mul i).smul (-q⁻¹))
        have t4 := ((tQ.mono (Nat.le_succ _) le_rfl).smul (q⁻¹ * e i a))
        have t5 := tQ.mono (Nat.le_succ _) le_rfl
        refine ((t1.add t2).add (t5.add (t3.add t4))).mono (by omega) ?_
        have ha : |q⁻¹ * e i a| ≤ 1/g := by
          rw [abs_mul]
          exact (mul_le_mul qi (box i a) (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
        rw [abs_neg, abs_neg]
        have pw : (5/g)^(N+1-1) = (5/g) * (5/g)^(N-1) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [pw]
        set c := (5/g)^(N-1)
        have c0 : 0 ≤ c := by positivity
        have g2 : 1 ≤ 1/g := by rw [le_div_iff₀ g0]; linarith
        have e5 : 5/g = 5 * (1/g) := by ring
        rw [e5]
        nlinarith [mul_le_mul_of_nonneg_right qi c0, mul_le_mul_of_nonneg_right ha c0,
          mul_le_mul_of_nonneg_right g2 c0]
      · have e1 : R y - 1 = u y * (P y - 1) + (1 - u y) * (Q y - 1) := by rw [vR]; ring
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (u y), abs_mul (1 - u y)]
        have a1 := mul_le_mul (u1 y) (vP y).1 (abs_nonneg _) (r0 y a)
        have a2 := mul_le_mul ((u2 y).trans (le_add_of_nonneg_left zero_le_one)) (vQ y).1
          (abs_nonneg _) (add_nonneg zero_le_one (r0 y b))
        refine (add_le_add a1 a2).trans (le_of_eq ?_)
        simp only [List.map_cons, List.prod_cons]
        ring
      · rw [vR]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (u y), abs_mul (1 - u y)]
        have a1 := mul_le_mul ((u1 y).trans (le_add_of_nonneg_left zero_le_one)) (vP y).2
          (abs_nonneg _) (add_nonneg zero_le_one (r0 y a))
        have a2 := mul_le_mul (u2 y) (vQ y).2 (abs_nonneg _) (r0 y b)
        refine (add_le_add a1 a2).trans (le_of_eq ?_)
        simp only [List.map_cons, List.prod_cons]
        ring

end LostStable
