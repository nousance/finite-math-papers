module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Division by products of affine forms
-/

noncomputable section
open Finset
open scoped Classical
namespace FiniteMath.LostFold

variable {r : ℕ} {𝕜 : Type*} [Field 𝕜]

/-- Every polynomial of degree at most d is a constant plus multiples of the l i of degree at
most d. -/
def splits (l : Fin r → MvPolynomial (Fin r) 𝕜) : Prop :=
  ∀ d (p : MvPolynomial (Fin r) 𝕜), p.totalDegree ≤ d →
    p ∈ Submodule.span 𝕜 {p | p = 1 ∨ ∃ i, ∃ q, q.totalDegree + 1 ≤ d ∧ p = l i * q}

theorem splits_mono (l : Fin r → MvPolynomial (Fin r) 𝕜) {d d' : ℕ} (h : d ≤ d') :
    Submodule.span 𝕜 {p | p = 1 ∨ ∃ i, ∃ q, q.totalDegree + 1 ≤ d ∧ p = l i * q} ≤
      Submodule.span 𝕜 {p | p = 1 ∨ ∃ i, ∃ q, q.totalDegree + 1 ≤ d' ∧ p = l i * q} :=
  Submodule.span_mono fun p hp => hp.imp id fun ⟨i, q, h1, h2⟩ => ⟨i, q, h1.trans h, h2⟩

/-- This holds for affine forms that generate the coordinates. -/
theorem splits_of {l : Fin r → MvPolynomial (Fin r) 𝕜} (c : Fin r → Fin r → 𝕜) (e : Fin r → 𝕜)
    (h : ∀ j, MvPolynomial.X j = ∑ i, c j i • l i + MvPolynomial.C (e j)) : splits l := by
  suffices mono : ∀ d (m : Fin r →₀ ℕ), m.sum (fun _ e => e) ≤ d →
      MvPolynomial.monomial m (1:𝕜) ∈
        Submodule.span 𝕜 {p | p = 1 ∨ ∃ i, ∃ q, q.totalDegree + 1 ≤ d ∧ p = l i * q} by
    intro d p hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have : MvPolynomial.monomial m (p.coeff m) = p.coeff m • MvPolynomial.monomial m (1:𝕜) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (mono d m ((MvPolynomial.le_totalDegree hm).trans hp))
  intro d
  induction d with
  | zero =>
    intro m hm
    have : m = 0 := by
      ext i
      have h1 := Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [Finsupp.sum_fintype _ _ fun _ => rfl] at hm
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    subst this
    exact Submodule.subset_span (.inl rfl)
  | succ d ih =>
    intro m hm
    by_cases m0 : m = 0
    · subst m0; exact Submodule.subset_span (.inl rfl)
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra! H
      exact m0 (Finsupp.ext H)
    let m' := m - Finsupp.single j 1
    have e1 : m = Finsupp.single j 1 + m' := by
      rw [add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))]
    have sm : m'.sum (fun _ e => e) ≤ d := by
      rw [e1, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl] at hm
      omega
    have deg : (MvPolynomial.monomial m' (1:𝕜)).totalDegree ≤ d := by
      rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]; exact sm
    have e2 : MvPolynomial.monomial m (1:𝕜) =
        ∑ i, c j i • (l i * MvPolynomial.monomial m' (1:𝕜)) + e j • MvPolynomial.monomial m' (1:𝕜) := by
      have : MvPolynomial.monomial m (1:𝕜) = MvPolynomial.X j * MvPolynomial.monomial m' (1:𝕜) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, ← e1, one_mul]
      rw [this, h j, add_mul, Finset.sum_mul, MvPolynomial.C_mul']
      simp only [smul_mul_assoc]
    rw [e2]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ (splits_mono l (Nat.le_succ d) (ih m' sm)))
    exact Submodule.subset_span (.inr ⟨i, _, by omega, rfl⟩)

/-- The product of the first a i entries of the lists. -/
def stair (L : Fin r → List (MvPolynomial (Fin r) 𝕜)) (a : Fin r → ℕ) : MvPolynomial (Fin r) 𝕜 :=
  ∏ i, ((L i).take (a i)).prod

/-- Staircase products of degree at most d, and multiples of full products. -/
def pieces (L : Fin r → List (MvPolynomial (Fin r) 𝕜)) (d : ℕ) : Submodule 𝕜 (MvPolynomial (Fin r) 𝕜) :=
  Submodule.span 𝕜 {p | (∃ a : Fin r → ℕ, (∀ i, a i < (L i).length) ∧ ∑ i, a i ≤ d ∧ p = stair L a) ∨
    ∃ i, ∃ q, q.totalDegree + (L i).length ≤ d ∧ p = (L i).prod * q}

theorem divide (N : ℕ) : ∀ (L : Fin r → List (MvPolynomial (Fin r) 𝕜)), ∑ i, (L i).length ≤ N →
    (∀ i, L i ≠ []) → (∀ i, ∀ x ∈ L i, x.totalDegree ≤ 1) →
    (∀ l : Fin r → MvPolynomial (Fin r) 𝕜, (∀ i, l i ∈ L i) → splits l) →
    ∀ d (p : MvPolynomial (Fin r) 𝕜), p.totalDegree ≤ d → p ∈ pieces L d := by
  induction N with
  | zero =>
    intro L hN ne lin spl d p hp
    have e (i : Fin r) : False := by
      have := Finset.single_le_sum (f := fun i => (L i).length) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      exact ne i (List.length_eq_zero_iff.mp (by omega))
    have := spl (fun i => (e i).elim) (fun i => (e i).elim) d p hp
    refine Submodule.span_mono ?_ this
    rintro p (rfl | ⟨i, _⟩)
    · exact .inl ⟨fun _ => 0, fun i => (e i).elim, by simp, by simp [stair]⟩
    · exact (e i).elim
  | succ N ih =>
    intro L hN ne lin spl d p hp
    by_cases one : ∀ i, (L i).length = 1
    · choose l hl using fun i => List.length_eq_one_iff.mp (one i)
      refine Submodule.span_mono ?_ (spl l (fun i => by simp [hl]) d p hp)
      rintro p (rfl | ⟨i, q, dq, rfl⟩)
      · exact .inl ⟨fun _ => 0, fun i => by simp [hl], by simp, by simp [stair]⟩
      · exact .inr ⟨i, q, by rw [one]; exact dq, by simp [hl]⟩
    push Not at one
    obtain ⟨i, hi⟩ := one
    obtain ⟨u, v, l, hl⟩ : ∃ u v l, L i = u :: v :: l := by
      match h : L i with
      | [] => exact absurd h (ne i)
      | [u] => exact absurd (by rw [h]; rfl) hi
      | u :: v :: l => exact ⟨u, v, l, rfl⟩
    let L1 := Function.update L i [u]
    let L2 := Function.update L i (v :: l)
    have off (L' : List (MvPolynomial (Fin r) 𝕜)) (j) (h : j ≠ i) : Function.update L i L' j = L j :=
      Function.update_of_ne h _ _
    have len (L' : List (MvPolynomial (Fin r) 𝕜)) (h : L'.length < (L i).length) :
        ∑ j, (Function.update L i L' j).length ≤ N := by
      have : ∑ j, (Function.update L i L' j).length < ∑ j, (L j).length := by
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, by simpa using h⟩
        by_cases c : j = i
        · subst c; simpa using h.le
        · rw [off _ _ c]
      omega
    have nel (L' : List (MvPolynomial (Fin r) 𝕜)) (h : L' ≠ []) (j) : Function.update L i L' j ≠ [] := by
      by_cases c : j = i
      · subst c; simpa using h
      · rw [off _ _ c]; exact ne j
    have inh (L' : List (MvPolynomial (Fin r) 𝕜)) (h : ∀ x ∈ L', x ∈ L i)
        (m : Fin r → MvPolynomial (Fin r) 𝕜) (hm : ∀ j, m j ∈ Function.update L i L' j) : splits m :=
      spl m fun j => by
        have := hm j
        by_cases c : j = i
        · subst c; exact h _ (by simpa using this)
        · rwa [off _ _ c] at this
    have low (L' : List (MvPolynomial (Fin r) 𝕜)) (h : ∀ x ∈ L', x ∈ L i) (j) :
        ∀ x ∈ Function.update L i L' j, x.totalDegree ≤ 1 := fun x hx => by
      by_cases c : j = i
      · subst c; exact lin _ x (h x (by simpa using hx))
      · rw [off _ _ c] at hx; exact lin j x hx
    have h1 := ih L1 (len [u] (by simp [hl])) (nel [u] (by simp)) (low [u] (by simp [hl])) (inh [u] (by simp [hl])) d p hp
    have h2 := ih L2 (len (v::l) (by simp [hl])) (nel _ (by simp))
      (low (v::l) (fun x hx => by rw [hl]; exact List.mem_cons_of_mem u hx))
      (inh (v::l) (fun x hx => by rw [hl]; exact List.mem_cons_of_mem u hx))
    refine Submodule.span_le.mpr ?_ h1
    rintro p (⟨a, ha, sa, rfl⟩ | ⟨j, q, dq, rfl⟩)
    · have a0 : a i = 0 := by have := ha i; simp [L1] at this; exact this
      refine Submodule.subset_span (.inl ⟨a, fun j => ?_, sa, ?_⟩)
      · by_cases c : j = i
        · subst c; rw [a0, hl]; simp
        · have := ha j; rwa [show L1 j = L j from off _ _ c] at this
      · refine Finset.prod_congr rfl fun j _ => ?_
        by_cases c : j = i
        · subst c; simp [a0]
        · rw [show L1 j = L j from off _ _ c]
    · by_cases c : j = i
      · subst c
        have dq' : q.totalDegree + 1 ≤ d := by simpa [L1] using dq
        have e : (L1 j).prod = u := by simp [L1]
        rw [e]
        have := h2 (d-1) q (by omega)
        let M : MvPolynomial (Fin r) 𝕜 →ₗ[𝕜] MvPolynomial (Fin r) 𝕜 := LinearMap.mulLeft 𝕜 u
        have key : pieces L2 (d-1) ≤ (pieces L d).comap M := by
          refine Submodule.span_le.mpr ?_
          rintro p (⟨a, ha, sa, rfl⟩ | ⟨i, q, dq, rfl⟩)
          · refine Submodule.subset_span (.inl ⟨Function.update a j (a j + 1), fun i => ?_, ?_, ?_⟩)
            · by_cases c : i = j
              · subst c
                have := ha i
                simp [L2] at this
                simp [hl]; omega
              · have := ha i
                rw [Function.update_of_ne c]
                rwa [show L2 i = L i from off _ _ c] at this
            · have e1 := Finset.add_sum_erase univ a (Finset.mem_univ j)
              have e2 := Finset.add_sum_erase univ (Function.update a j (a j + 1)) (Finset.mem_univ j)
              rw [Function.update_self, Finset.sum_congr rfl fun k hk =>
                Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _] at e2
              omega
            · change u * stair L2 a = _
              rw [stair, stair, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
                ← Finset.mul_prod_erase univ (fun i => ((L i).take (Function.update a j (a j+1) i)).prod)
                  (Finset.mem_univ j), ← mul_assoc]
              congr 1
              · simp [L2, hl]
              · refine Finset.prod_congr rfl fun k hk => ?_
                have c := Finset.ne_of_mem_erase hk
                rw [show L2 k = L k from off _ _ c, Function.update_of_ne c]
          · change u * ((L2 i).prod * q) ∈ pieces L d
            by_cases c : i = j
            · subst c
              refine Submodule.subset_span (.inr ⟨i, q, ?_, ?_⟩)
              · simp only [L2, Function.update_self, List.length_cons] at dq
                rw [hl]; simp only [List.length_cons]; omega
              · simp [L2, hl, mul_assoc]
            · refine Submodule.subset_span (.inr ⟨i, u*q, ?_, ?_⟩)
              · rw [show L2 i = L i from off _ _ c] at dq
                have h3 := MvPolynomial.totalDegree_mul u q
                have h4 := lin j u (by simp [hl])
                omega
              · rw [show L2 i = L i from off _ _ c]; ring
        exact key this
      · refine Submodule.subset_span (.inr ⟨j, q, ?_, ?_⟩)
        · rwa [show L1 j = L j from off _ _ c] at dq
        · rw [show L1 j = L j from off _ _ c]

/-- Combinations of staircase products with coefficients that are polynomials in the full products. -/
def combos (L : Fin r → List (MvPolynomial (Fin r) 𝕜)) (k n : ℕ) :
    Submodule 𝕜 (MvPolynomial (Fin r) 𝕜) :=
  Submodule.span 𝕜 {p | ∃ a : Fin r → ℕ, (∀ i, a i < k) ∧ ∃ m : MvPolynomial (Fin r) 𝕜,
    ∑ i, a i + k * m.totalDegree ≤ n ∧ p = stair L a * MvPolynomial.aeval (fun i => (L i).prod) m}

/-- Lemma A.6, Part 1, existence with degrees. -/
theorem generate {L : Fin r → List (MvPolynomial (Fin r) 𝕜)} {k : ℕ} (hk : 0 < k)
    (len : ∀ i, (L i).length = k) (lin : ∀ i, ∀ x ∈ L i, x.totalDegree ≤ 1)
    (spl : ∀ l : Fin r → MvPolynomial (Fin r) 𝕜, (∀ i, l i ∈ L i) → splits l) (n : ℕ) :
    ∀ p : MvPolynomial (Fin r) 𝕜, p.totalDegree ≤ n → p ∈ combos L k n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp
    refine Submodule.span_le.mpr ?_ (divide _ L le_rfl (fun i e => by
      have := len i; rw [e] at this; simp at this; omega) lin spl n p hp)
    rintro p (⟨a, ha, sa, rfl⟩ | ⟨i, q, dq, rfl⟩)
    · exact Submodule.subset_span ⟨a, fun i => len i ▸ ha i, 1, by simpa using sa, by simp⟩
    · rw [len] at dq
      have := ih (n-k) (by omega) q (by omega)
      have key : combos L k (n-k) ≤ (combos L k n).comap (LinearMap.mulLeft 𝕜 (L i).prod) := by
        refine Submodule.span_le.mpr ?_
        rintro p ⟨a, ha, m, dm, rfl⟩
        refine Submodule.subset_span ⟨a, ha, MvPolynomial.X i * m, ?_, ?_⟩
        · have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.X i) m
          rw [MvPolynomial.totalDegree_X] at h1
          have h2 := Nat.mul_le_mul_left k h1
          rw [mul_add, mul_one] at h2
          omega
        · change (L i).prod * _ = _
          rw [map_mul, MvPolynomial.aeval_X]; ring
      exact key this

end FiniteMath.LostFold
