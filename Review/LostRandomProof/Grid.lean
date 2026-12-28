module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Tactic

@[expose] public section

/-!
# Double points on a grid impose independent conditions
-/

noncomputable section
open Finset
open scoped Classical
namespace FiniteMath.LostRandom

/-- Zero, or of degree at most n - s. -/
def small {r : ℕ} (n s : ℕ) (f : MvPolynomial (Fin r) ℝ) : Prop := f = 0 ∨ f.totalDegree + s ≤ n

theorem small_add {r n s : ℕ} {f g : MvPolynomial (Fin r) ℝ} (hf : small n s f) (hg : small n s g) :
    small n s (f + g) := by
  rcases hf with rfl | hf
  · rwa [zero_add]
  rcases hg with rfl | hg
  · rw [add_zero]; exact .inr hf
  right
  have := MvPolynomial.totalDegree_add f g
  omega

/-- The grid points that carry a condition: |q| + max(|q|_∞, w) ≤ n - 1. -/
def inside {r : ℕ} (n w : ℕ) (q : Fin r → ℕ) : Prop := ∑ j, q j + w < n ∧ ∀ i, ∑ j, q j + q i < n

/-- Values and derivatives at the double points and values at the simple points can be
prescribed freely by polynomials of degree n - |θ|. -/
def free {r : ℕ} (α : Fin r → ℕ → ℝ) (n w : ℕ) (θ : Fin r → ℕ) : Prop :=
  ∀ (a : (Fin r → ℕ) → ℝ) (d : (Fin r → ℕ) → Fin r → ℝ), ∃ f : MvPolynomial (Fin r) ℝ,
    small n (∑ i, θ i) f ∧
    (∀ q, inside n w q → (∀ i, θ i ≤ q i) → MvPolynomial.eval (fun i => α i (q i)) f = a q ∧
      ∀ i, MvPolynomial.eval (fun i => α i (q i)) (MvPolynomial.pderiv i f) = d q i) ∧
    ∀ q, inside n w q → (∃ i, q i < θ i ∧ ∀ j, j ≠ i → θ j ≤ q j) →
      MvPolynomial.eval (fun i => α i (q i)) f = a q

theorem free_empty {r : ℕ} (α : Fin r → ℕ → ℝ) {n w : ℕ} (θ : Fin r → ℕ) (h : n ≤ w) :
    free α n w θ := fun a d => ⟨0, .inl rfl, fun q hq => by have := hq.1; omega,
  fun q hq => by have := hq.1; omega⟩

theorem free_zero (α : Fin 0 → ℕ → ℝ) (n w : ℕ) (θ : Fin 0 → ℕ) : free α n w θ := by
  intro a d
  refine ⟨MvPolynomial.C (a Fin.elim0), .inr (by simp), fun q _ _ => ⟨?_, fun i => i.elim0⟩,
    fun q _ h => h.choose.elim0⟩
  rw [MvPolynomial.eval_C, Subsingleton.elim q Fin.elim0]

theorem pderiv_hidden {r : ℕ} (i : Fin (r+1)) (f : MvPolynomial (Fin r) ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.rename i.succAbove f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.pderiv_mul, hp, MvPolynomial.rename_X,
      MvPolynomial.pderiv_X_of_ne (Fin.succAbove_ne i j)]
    simp

/-- One step: cut by the hyperplane x_i = α_i(w). -/
theorem free_cut {r : ℕ} {α : Fin (r+1) → ℕ → ℝ} (hα : ∀ i, Function.Injective (α i)) {n w : ℕ}
    {θ : Fin (r+1) → ℕ} (i : Fin (r+1)) (hi : θ i = w) (hw : w < n)
    (H : free (fun j => α (i.succAbove j)) (n-w) w fun j => θ (i.succAbove j))
    (K : free α n w (Function.update θ i (w+1))) : free α n w θ := by
  intro a d
  obtain ⟨f, sf, f1, f2⟩ := H (fun q => a (i.insertNth w q))
    fun q j => d (i.insertNth w q) (i.succAbove j)
  let F := MvPolynomial.rename i.succAbove f
  let pt (q : Fin (r+1) → ℕ) : Fin (r+1) → ℝ := fun j => α j (q j)
  let t (q : Fin (r+1) → ℕ) : ℝ := α i (q i) - α i w
  let a' (q : Fin (r+1) → ℕ) : ℝ := if q i = w then d q i else (a q - MvPolynomial.eval (pt q) F) / t q
  let d' (q : Fin (r+1) → ℕ) (j : Fin (r+1)) : ℝ :=
    (d q j - MvPolynomial.eval (pt q) (MvPolynomial.pderiv j F) - if j = i then a' q else 0) / t q
  obtain ⟨g, sg, g1, g2⟩ := K a' d'
  let l : MvPolynomial (Fin (r+1)) ℝ := MvPolynomial.X i - MvPolynomial.C (α i w)
  have sθ : ∑ j, θ j = w + ∑ j, θ (i.succAbove j) := by rw [Fin.sum_univ_succAbove _ i, hi]
  have sθ' : ∑ j, Function.update θ i (w+1) j = w + 1 + ∑ j, θ (i.succAbove j) := by
    rw [Fin.sum_univ_succAbove _ i, Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Function.update_of_ne (Fin.succAbove_ne i j) _ _
  have el (q : Fin (r+1) → ℕ) : MvPolynomial.eval (pt q) l = t q := by simp [l, pt, t]
  have t0 (q : Fin (r+1) → ℕ) (h : q i ≠ w) : t q ≠ 0 := sub_ne_zero.mpr fun e => h (hα i e)
  have tw (q : Fin (r+1) → ℕ) (h : q i = w) : t q = 0 := by simp [t, h]
  have eF (q : Fin (r+1) → ℕ) : MvPolynomial.eval (pt q) F =
      MvPolynomial.eval (fun j => α (i.succAbove j) (q (i.succAbove j))) f :=
    MvPolynomial.eval_rename _ _ _
  have eDF (q : Fin (r+1) → ℕ) (j : Fin r) :
      MvPolynomial.eval (pt q) (MvPolynomial.pderiv (i.succAbove j) F) =
      MvPolynomial.eval (fun j => α (i.succAbove j) (q (i.succAbove j))) (MvPolynomial.pderiv j f) := by
    rw [MvPolynomial.pderiv_rename Fin.succAbove_right_injective]
    exact MvPolynomial.eval_rename _ _ _
  have ins (q : Fin (r+1) → ℕ) (h : q i = w) (hq : inside n w q) :
      inside (n-w) w fun j => q (i.succAbove j) := by
    have s := Fin.sum_univ_succAbove q i
    obtain ⟨h1, h2⟩ := hq
    refine ⟨?_, fun j => ?_⟩
    · change ∑ j, q (i.succAbove j) + w < n - w
      omega
    · have := h2 (i.succAbove j)
      change ∑ j, q (i.succAbove j) + q (i.succAbove j) < n - w
      omega
  have back (q : Fin (r+1) → ℕ) (h : q i = w) : i.insertNth w (fun j => q (i.succAbove j)) = q := by
    rw [← h]; exact Fin.insertNth_self_removeNth i q
  have val (q : Fin (r+1) → ℕ) : MvPolynomial.eval (pt q) (F + l * g) =
      MvPolynomial.eval (pt q) F + t q * MvPolynomial.eval (pt q) g := by
    rw [map_add, map_mul, el]
  have der (q : Fin (r+1) → ℕ) (j : Fin (r+1)) :
      MvPolynomial.eval (pt q) (MvPolynomial.pderiv j (F + l * g)) =
      MvPolynomial.eval (pt q) (MvPolynomial.pderiv j F) +
        ((if j = i then MvPolynomial.eval (pt q) g else 0) +
          t q * MvPolynomial.eval (pt q) (MvPolynomial.pderiv j g)) := by
    rw [map_add, map_add, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, el]
    congr 2
    by_cases k : j = i
    · subst k; simp [l]
    · simp [l, k, MvPolynomial.pderiv_X_of_ne (Ne.symm k)]
  refine ⟨F + l * g, small_add ?_ ?_, fun q hq hd => ?_, fun q hq hs => ?_⟩
  · rcases sf with rfl | sf
    · left; simp [F]
    · right
      have h1 : F.totalDegree ≤ f.totalDegree := MvPolynomial.totalDegree_rename_le i.succAbove f
      have sf : f.totalDegree + ∑ j, θ (i.succAbove j) ≤ n - w := sf
      omega
  · rcases sg with rfl | sg
    · left; simp
    · right
      have h1 := MvPolynomial.totalDegree_mul l g
      have h2 : l.totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_sub _ _).trans ?_
        simp
      omega
  · by_cases h : q i = w
    · obtain ⟨v, dv⟩ := f1 _ (ins q h hq) fun j => hd _
      rw [back q h] at v
      have vg : MvPolynomial.eval (pt q) g = d q i := by
        have := g2 q hq ⟨i, by simp [h], fun j hj => by rw [Function.update_of_ne hj]; exact hd j⟩
        rw [show MvPolynomial.eval (pt q) g = a' q from this]
        simp [a', h]
      refine ⟨by change MvPolynomial.eval (pt q) _ = _; rw [val, eF, v, tw q h]; ring, fun j => ?_⟩
      change MvPolynomial.eval (pt q) _ = _
      rw [der, tw q h]
      by_cases k : j = i
      · subst k
        simp only [F, pderiv_hidden, map_zero, if_true, vg]; ring
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq k
        have := dv j
        rw [back q h] at this
        rw [eDF, this, if_neg (Fin.succAbove_ne i j)]; ring
    · obtain ⟨v, dv⟩ := g1 q hq fun j => by
        by_cases k : j = i
        · subst k
          have := hd j
          rw [Function.update_self]; omega
        · rw [Function.update_of_ne k]; exact hd j
      have v : MvPolynomial.eval (pt q) g = a' q := v
      have tq := t0 q h
      refine ⟨?_, fun j => ?_⟩
      · change MvPolynomial.eval (pt q) _ = _
        rw [val, v]
        simp only [a', if_neg h]
        field_simp; ring
      · change MvPolynomial.eval (pt q) _ = _
        rw [der, v, show MvPolynomial.eval (pt q) (MvPolynomial.pderiv j g) = d' q j from dv j]
        simp only [d']
        field_simp; ring
  · change MvPolynomial.eval (pt q) _ = _
    obtain ⟨m, hm, ho⟩ := hs
    by_cases h : q i = w
    · have mi : m ≠ i := by rintro rfl; omega
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq mi
      have := f2 _ (ins q h hq) ⟨m, hm, fun j hj =>
        ho _ fun e => hj (Fin.succAbove_right_injective e)⟩
      rw [back q h] at this
      rw [val, tw q h, eF, this]; ring
    · have := g2 q hq ⟨m, by
          by_cases k : m = i
          · subst k; rw [Function.update_self]; omega
          · rwa [Function.update_of_ne k], fun j hj => by
          by_cases k : j = i
          · subst k
            have := ho j hj
            rw [Function.update_self]; omega
          · rw [Function.update_of_ne k]; exact ho j hj⟩
      have tq := t0 q h
      rw [val, show MvPolynomial.eval (pt q) g = a' q from this]
      simp only [a', if_neg h]
      field_simp; ring

/-- In one variable values at n - w nodes. -/
theorem free_line {α : Fin 1 → ℕ → ℝ} (hα : ∀ i, Function.Injective (α i)) {n w : ℕ}
    (hw : w < n) (hn : n ≤ 2*w+1) : free α n w fun _ => w+1 := by
  intro a d
  let q := Lagrange.interpolate (range (n-w)) (α 0) fun k => a fun _ => k
  have dq : q.natDegree ≤ n-w-1 := by
    have := Lagrange.degree_interpolate_le (s := range (n-w)) (v := α 0)
      (fun k => a fun _ => k) (hα 0).injOn
    refine Polynomial.natDegree_le_of_degree_le ?_
    rwa [card_range] at this
  let f : MvPolynomial (Fin 1) ℝ := Polynomial.aeval (MvPolynomial.X 0) q
  have ef (x : Fin 1 → ℝ) : MvPolynomial.eval x f = q.eval (x 0) := by
    simp only [f, Polynomial.aeval_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
    simp [MvPolynomial.smul_eval]
  refine ⟨f, .inr ?_, fun p hp h => ?_, fun p hp _ => ?_⟩
  · have : f.totalDegree ≤ n-w-1 := by
      simp only [f, Polynomial.aeval_eq_sum_range]
      refine MvPolynomial.totalDegree_finsetSum_le fun k hk => ?_
      refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
      rw [MvPolynomial.totalDegree_X_pow]
      have := mem_range.mp hk
      omega
    simp; omega
  · have h1 := hp.2 0
    have h2 : w+1 ≤ p 0 := h 0
    simp at h1; omega
  · have h1 := hp.1
    simp only [univ_unique, Fin.default_eq_zero, Fin.isValue, sum_singleton] at h1
    rw [ef]
    have e := Lagrange.eval_interpolate_at_node (s := range (n-w)) (v := α 0)
      (fun k => a fun _ => k) (hα 0).injOn (i := p 0) (mem_range.mpr (by omega))
    rw [e]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]

theorem free_all : ∀ (r : ℕ) (α : Fin r → ℕ → ℝ), (∀ i, Function.Injective (α i)) →
    ∀ (n w : ℕ) (θ : Fin r → ℕ), (∀ i, θ i = w ∨ θ i = w+1) → free α n w θ := by
  intro r
  induction r with
  | zero => exact fun α _ n w θ _ => free_zero α n w θ
  | succ r ih =>
    intro α hα n
    suffices ∀ k w (θ : Fin (r+1) → ℕ), (∀ i, θ i = w ∨ θ i = w+1) →
        n + (r+1)*n ≤ w + ∑ i, θ i + k → free α n w θ from
      fun w θ h => this (n + (r+1)*n) w θ h (by omega)
    intro k
    induction k with
    | zero =>
      intro w θ hθ hk
      by_cases h : n ≤ w
      · exact free_empty α θ h
      · have : ∑ i, θ i ≤ (r+1)*n := by
          refine (Finset.sum_le_card_nsmul univ θ n fun i _ => ?_).trans (by simp)
          have := hθ i; omega
        omega
    | succ k ihk =>
      intro w θ hθ hk
      by_cases h : n ≤ w
      · exact free_empty α θ h
      by_cases c : ∃ i, θ i = w
      · obtain ⟨i, hi⟩ := c
        refine free_cut hα i hi (by omega) (ih _ (fun j => hα _) _ _ _ fun j => hθ _) (ihk w _ (fun j => ?_) ?_)
        · by_cases k : j = i
          · subst k; simp
          · rw [Function.update_of_ne k]; exact hθ j
        · have h1 : ∑ j, Function.update θ i (w+1) j = ∑ j, θ j + 1 := by
            rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove θ i, Function.update_self, hi]
            rw [Finset.sum_congr rfl fun j _ => Function.update_of_ne (Fin.succAbove_ne i j) _ _]
            omega
          omega
      · have all (i : Fin (r+1)) : θ i = w+1 := (hθ i).resolve_left fun e => c ⟨i, e⟩
        by_cases line : r = 0 ∧ n ≤ 2*w+1
        · obtain ⟨rfl, hn⟩ := line
          rw [show θ = fun _ => w+1 from funext all]
          exact free_line hα (by omega) hn
        · intro a d
          obtain ⟨f, sf, f1, f2⟩ := ihk (w+1) θ (fun i => .inl (all i)) (by omega) a d
          have ins (q : Fin (r+1) → ℕ) (hq : inside n w q)
              (big : (∃ i, w+1 ≤ q i) ∨ ∃ i, r = 0 ∧ q i ≤ w ∧ ∑ j, q j = q i) :
              inside n (w+1) q := by
            refine ⟨?_, hq.2⟩
            rcases big with ⟨i, hi⟩ | ⟨i, r0, h1, h2⟩
            · have := hq.2 i; omega
            · have : ¬ n ≤ 2*w+1 := fun h => line ⟨r0, h⟩
              omega
          refine ⟨f, sf, fun q hq hd => f1 q (ins q hq (.inl ⟨0, ?_⟩)) hd, fun q hq hs => ?_⟩
          · have := hd 0; have := all 0; omega
          · refine f2 q (ins q hq ?_) hs
            obtain ⟨i, h1, h2⟩ := hs
            by_cases r0 : r = 0
            · subst r0
              refine .inr ⟨i, rfl, by have := all i; omega, ?_⟩
              rw [Fin.sum_univ_one, show i = 0 from Fin.ext (by omega)]
            · obtain ⟨j, hj⟩ : ∃ j : Fin (r+1), j ≠ i := by
                have : Nontrivial (Fin (r+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
                exact exists_ne i
              exact .inl ⟨j, by have := h2 j hj; have := all j; omega⟩

theorem grid {r : ℕ} (α : Fin r → ℕ → ℝ) (hα : ∀ i, StrictMono (α i)) (n : ℕ)
    (a : (Fin r → ℕ) → ℝ) (d : (Fin r → ℕ) → Fin r → ℝ) :
    ∃ f : MvPolynomial (Fin r) ℝ, f.totalDegree ≤ n ∧
      ∀ q : Fin r → ℕ, ∑ i, q i + univ.sup q + 1 ≤ n →
        MvPolynomial.eval (fun i => α i (q i)) f = a q ∧
        ∀ i, MvPolynomial.eval (fun i => α i (q i)) (MvPolynomial.pderiv i f) = d q i := by
  obtain ⟨f, sf, h, _⟩ := free_all r α (fun i => (hα i).injective) n 0 (fun _ => 0)
    (fun _ => .inl rfl) a d
  refine ⟨f, ?_, fun q hq => h q ⟨by omega, fun i => ?_⟩ fun _ => Nat.zero_le _⟩
  · rcases sf with rfl | sf
    · simp
    · omega
  · have := Finset.le_sup (f := q) (Finset.mem_univ i)
    omega

end FiniteMath.LostRandom
