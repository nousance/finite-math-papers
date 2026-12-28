module

public import Review.LostFoldProof.System
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

/-!
# Products of the folding polynomials minus constants
-/

noncomputable section
open Finset
open scoped Classical Matrix
namespace FiniteMath.LostBoth
open LostFold

variable {r k : ℕ} {K : Type*} [Field K]

/-- The polynomial is zero or has degree less than d. -/
def below (d : ℕ) (e : MvPolynomial (Fin r) K) : Prop := e = 0 ∨ e.totalDegree < d

theorem below_mul {n d : ℕ} {q e : MvPolynomial (Fin r) K} (hq : q.totalDegree ≤ n) (he : below d e) :
    below (n + d) (q * e) := by
  rcases he with rfl | he
  · left; simp
  · right; have := MvPolynomial.totalDegree_mul q e; omega

theorem below_add {d : ℕ} {e e' : MvPolynomial (Fin r) K} (he : below d e) (he' : below d e') :
    below d (e + e') := by
  rcases he with rfl | he
  · simpa using he'
  rcases he' with rfl | he'
  · right; simpa using he
  · right; have := MvPolynomial.totalDegree_add e e'; omega

theorem lead_prod {ι : Type*} (s : Finset ι) (p q : ι → MvPolynomial (Fin r) K) {n : ℕ} (hn : 0 < n)
    (hq : ∀ i, (q i).IsHomogeneous n) (h : ∀ i, below n (p i - q i)) :
    below (n * s.card) (∏ i ∈ s, p i - ∏ i ∈ s, q i) ∨ s = ∅ := by
  induction s using Finset.induction_on with
  | empty => right; rfl
  | insert a s ha ih =>
    left
    have dq (i) : (q i).totalDegree ≤ n := (hq i).totalDegree_le
    have dp (i) : (p i).totalDegree ≤ n := by
      have : p i = q i + (p i - q i) := by ring
      rw [this]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (dq i) ?_)
      rcases h i with e | e
      · rw [e]; simp
      · exact e.le
    have dQ : (∏ i ∈ s, q i).totalDegree ≤ n * s.card := by
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => dq i).trans ?_)
      simp [mul_comm]
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have e : p a * ∏ i ∈ s, p i - q a * ∏ i ∈ s, q i =
        p a * (∏ i ∈ s, p i - ∏ i ∈ s, q i) + (∏ i ∈ s, q i) * (p a - q a) := by ring
    rw [e]
    refine below_add ?_ ?_
    · rcases ih with ih | rfl
      · have := below_mul (dp a) ih
        rwa [show n + n * s.card = n * (s.card + 1) by ring] at this
      · left; simp
    · have := below_mul dQ (h a)
      rwa [show n * s.card + n = n * (s.card + 1) by ring] at this

theorem component_of {n : ℕ} {p q : MvPolynomial (Fin r) K} (hq : q.IsHomogeneous n) (h : below n (p - q)) :
    MvPolynomial.homogeneousComponent n p = q := by
  have e : p = q + (p - q) := by ring
  rw [e, map_add, MvPolynomial.homogeneousComponent_of_mem hq, ite_eq_left rfl]
  rcases h with h | h
  · rw [h]; simp
  · rw [MvPolynomial.homogeneousComponent_eq_zero _ _ h, add_zero]

variable (c : Fin r → Fin k → Fin r → K) (α : Fin r → ℕ → K)

abbrev F (i : Fin r) : MvPolynomial (Fin r) K := (lists c i).prod

/-- The linear part of a factor. -/
def lin (v : Fin r → K) : MvPolynomial (Fin r) K := ∑ b, MvPolynomial.C (v b) * MvPolynomial.X b

theorem lin_hom (v : Fin r → K) : (lin v).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ => by
    simpa using (MvPolynomial.isHomogeneous_C (Fin r) (v b)).mul (MvPolynomial.isHomogeneous_X K b)

theorem F_lead (k0 : 0 < k) (i : Fin r) (a : K) : below k (F c i - MvPolynomial.C a - ∏ j, lin (c i j)) := by
  have h1 : below (1 * (univ : Finset (Fin k)).card) (∏ j, aff (c i j) - ∏ j, lin (c i j)) := by
    refine (lead_prod univ (fun j => aff (c i j)) (fun j => lin (c i j)) one_pos (fun j => lin_hom _)
      fun j => ?_).resolve_right fun h => ?_
    · right; simp [aff, lin]
    · have : (univ : Finset (Fin k)).card = 0 := by rw [h]; rfl
      simp at this; omega
  rw [one_mul, Finset.card_univ, Fintype.card_fin] at h1
  have e : F c i - MvPolynomial.C a - ∏ j, lin (c i j) =
      (∏ j, aff (c i j) - ∏ j, lin (c i j)) + MvPolynomial.C (-a) := by
    rw [F, lists, List.prod_ofFn, map_neg]; ring
  rw [e]
  exact below_add h1 (.inr (by rw [MvPolynomial.totalDegree_C]; exact k0))

/-- The products of the first a i factors F i - α i j. -/
def steps (a : Fin r → ℕ) : MvPolynomial (Fin r) K :=
  ∏ x ∈ univ.sigma fun i => range (a i), (F c x.1 - MvPolynomial.C (α x.1 x.2))

theorem steps_card (a : Fin r → ℕ) : (univ.sigma fun i => range (a i)).card = ∑ i, a i := by
  simp [Finset.card_sigma]

theorem prod_hom (i : Fin r) : (∏ j, lin (c i j)).IsHomogeneous k := by
  simpa using MvPolynomial.IsHomogeneous.prod (univ : Finset (Fin k)) (fun j => lin (c i j))
    (fun _ => 1) fun j _ => lin_hom _

theorem steps_degree (k0 : 0 < k) (a : Fin r → ℕ) : (steps c α a).totalDegree ≤ k * ∑ i, a i := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => k) fun x _ => ?_).trans (by
    rw [Finset.sum_const, steps_card, smul_eq_mul, mul_comm])
  have : F c x.1 - MvPolynomial.C (α x.1 x.2) = ∏ j, lin (c x.1 j) +
      (F c x.1 - MvPolynomial.C (α x.1 x.2) - ∏ j, lin (c x.1 j)) := by ring
  rw [this]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (prod_hom c x.1).totalDegree_le ?_)
  rcases F_lead c k0 x.1 (α x.1 x.2) with h | h
  · rw [h]; simp
  · exact h.le

theorem steps_lead (k0 : 0 < k) (a : Fin r → ℕ) (ha : 0 < ∑ i, a i) :
    MvPolynomial.homogeneousComponent (k * ∑ i, a i) (steps c α a) =
      ∏ x ∈ univ.sigma fun i => range (a i), ∏ j, lin (c x.1 j) := by
  refine component_of ?_ ?_
  · have := MvPolynomial.IsHomogeneous.prod (univ.sigma fun i => range (a i))
      (fun x => ∏ j, lin (c x.1 j)) (fun _ => k) fun x _ => prod_hom c x.1
    rwa [Finset.sum_const, steps_card, smul_eq_mul, mul_comm] at this
  · rw [← steps_card]
    have key := lead_prod (univ.sigma fun i => range (a i))
      (fun x : Σ _ : Fin r, ℕ => F c x.1 - MvPolynomial.C (α x.1 x.2)) (fun x => ∏ j, lin (c x.1 j)) k0
      (fun x => prod_hom c x.1) fun x => F_lead c k0 x.1 (α x.1 x.2)
    refine key.resolve_right fun h => ?_
    rw [← steps_card, h] at ha
    simp at ha

variable {𝕜 : Type*} [Field 𝕜] (φ : K →+* 𝕜)

theorem F_eval (u : Fin r → 𝕜) (i : Fin r) : MvPolynomial.eval₂ φ u (F c i) =
    MvPolynomial.eval u (lists (fun i j b => φ (c i j b)) i).prod := by
  rw [lists_prod, F, lists, List.prod_ofFn, ← MvPolynomial.coe_eval₂Hom, map_prod]
  exact Finset.prod_congr rfl fun j _ => by simp [aff, dotProduct]

theorem steps_eval (u : Fin r → 𝕜) (a : Fin r → ℕ) : MvPolynomial.eval₂ φ u (steps c α a) =
    ∏ x ∈ univ.sigma fun i => range (a i), (MvPolynomial.eval₂ φ u (F c x.1) - φ (α x.1 x.2)) := by
  rw [steps, ← MvPolynomial.coe_eval₂Hom, map_prod]
  exact Finset.prod_congr rfl fun x _ => by simp

theorem det_over {M : Fin r → Fin r → K} (h : (Matrix.det fun i j => φ (M i j)) = 0) :
    Matrix.det (fun i => M i) = 0 :=
  φ.injective ((RingHom.map_det φ (Matrix.of M)).trans (h.trans (map_zero φ).symm))

theorem good_over (k0 : 0 < k) (dc : ∀ σ : Fin r → Fin k, (Matrix.det fun i => c i (σ i)) ≠ 0) :
    Good (lists fun i j b => φ (c i j b)) k :=
  good_lists k0 _ fun σ h => dc σ (det_over φ h)

/-- No common zero at infinity. -/
theorem no_infinity (k0 : 0 < k) (dc : ∀ σ : Fin r → Fin k, (Matrix.det fun i => c i (σ i)) ≠ 0)
    {e : ℕ} (he : 0 < e) {u : Fin r → 𝕜} (hu : ∀ a : Fin r → ℕ, ∑ i, a i = e →
      MvPolynomial.eval₂ φ u (MvPolynomial.homogeneousComponent (k * e) (steps c α a)) = 0) : u = 0 := by
  have (i : Fin r) : ∃ j, (fun b => φ (c i j b)) ⬝ᵥ u = 0 := by
    have s : ∑ l, (Pi.single i e : Fin r → ℕ) l = e := by simp
    have := hu (Pi.single i e) s
    have sl := steps_lead c α k0 (Pi.single i e) (by rw [s]; exact he)
    rw [s] at sl
    rw [sl, ← MvPolynomial.coe_eval₂Hom, map_prod] at this
    obtain ⟨x, hx, h⟩ := Finset.prod_eq_zero_iff.mp this
    have xi : x.1 = i := by
      by_contra ne
      have := (Finset.mem_sigma.mp hx).2
      rw [Pi.single_eq_of_ne ne] at this
      simp at this
    rw [map_prod, xi] at h
    obtain ⟨j, _, h⟩ := Finset.prod_eq_zero_iff.mp h
    exact ⟨j, by simpa [lin, dotProduct] using h⟩
  choose σ hσ using this
  by_contra u0
  refine dc σ (det_over φ ?_)
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, u0, funext hσ⟩

theorem reach (b : Fin r → ℕ) {d : ℕ} (hd : d ≤ ∑ i, b i) : ∃ a : Fin r → ℕ, (∀ i, a i ≤ b i) ∧ ∑ i, a i = d := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hd
  induction m generalizing b with
  | zero => exact ⟨b, fun _ => le_rfl, by simpa using hm⟩
  | succ m ih =>
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra! h
      simp [h] at hm
    have h1 := Finset.add_sum_erase univ b (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase univ (Function.update b i (b i - 1)) (Finset.mem_univ i)
    rw [Function.update_self, Finset.sum_congr rfl fun k hk =>
      Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _] at h2
    obtain ⟨a, ha, e⟩ := ih (Function.update b i (b i - 1)) (by omega) (by omega)
    refine ⟨a, fun j => (ha j).trans ?_, e⟩
    by_cases h : j = i
    · subst h; simp
    · rw [Function.update_of_ne h]

/-- Common zeros lie above the points of the staircase. -/
theorem only_stairs {d : ℕ} (hd : 1 ≤ d) {u : Fin r → 𝕜} (hu : ∀ a : Fin r → ℕ, ∑ i, a i = d →
      MvPolynomial.eval₂ φ u (steps c α a) = 0) :
    ∃ q : Fin r → ℕ, ∑ i, q i + 1 ≤ d ∧ ∀ i, MvPolynomial.eval₂ φ u (F c i) = φ (α i (q i)) := by
  let hit (i : Fin r) (j : ℕ) : Prop := j = d ∨ MvPolynomial.eval₂ φ u (F c i) = φ (α i j)
  have ex (i) : ∃ j, hit i j := ⟨d, .inl rfl⟩
  let b (i) := Nat.find (ex i)
  have small : ∑ i, b i + 1 ≤ d := by
    by_contra lt
    obtain ⟨a, ha, e⟩ := reach b (d := d) (by omega)
    have := hu a e
    rw [steps_eval, Finset.prod_eq_zero_iff] at this
    obtain ⟨x, hx, h⟩ := this
    have := Finset.mem_range.mp (Finset.mem_sigma.mp hx).2
    exact Nat.find_min (ex x.1) (this.trans_le (ha x.1)) (.inr (sub_eq_zero.mp h))
  refine ⟨b, small, fun i => (Nat.find_spec (ex i)).resolve_left fun h => ?_⟩
  have h1 : b i = d := h
  have := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Gradients at a point above the staircase. -/
theorem steps_grad (inj : ∀ i, Function.Injective (α i)) {q : Fin r → ℕ} {x : Fin r → K}
    (hx : ∀ i, MvPolynomial.eval x (F c i) = α i (q i)) {m : ℕ} (hm : 1 ≤ m)
    (jac : (Matrix.det fun i l => MvPolynomial.eval x (MvPolynomial.pderiv l (F c i))) ≠ 0) :
    (Matrix.det fun i l => MvPolynomial.eval x (MvPolynomial.pderiv l
      (steps c α (Function.update q i (q i + m))))) ≠ 0 := by
  let R (i : Fin r) : MvPolynomial (Fin r) K :=
    ∏ y ∈ (univ.sigma fun l => range (Function.update q i (q i + m) l)).erase ⟨i, q i⟩,
      (F c y.1 - MvPolynomial.C (α y.1 y.2))
  have split (i) : steps c α (Function.update q i (q i + m)) = (F c i - MvPolynomial.C (α i (q i))) * R i := by
    rw [steps, ← Finset.mul_prod_erase _ _ (a := (⟨i, q i⟩ : Σ _ : Fin r, ℕ)) (by simp; omega)]
  have R0 (i) : MvPolynomial.eval x (R i) ≠ 0 := by
    simp only [R, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun y hy => ?_
    obtain ⟨ne, hy⟩ := Finset.mem_erase.mp hy
    have hy := Finset.mem_range.mp (Finset.mem_sigma.mp hy).2
    rw [map_sub, hx, MvPolynomial.eval_C, sub_ne_zero]
    intro e
    have e := inj _ e
    by_cases h : y.1 = i
    · exact ne (Sigma.ext h (heq_of_eq (by rw [← e, h])))
    · rw [Function.update_of_ne h] at hy; omega
  have : (fun i l => MvPolynomial.eval x (MvPolynomial.pderiv l (steps c α (Function.update q i (q i + m))))) =
      Matrix.diagonal (fun i => MvPolynomial.eval x (R i)) *
        (Matrix.of fun i l => MvPolynomial.eval x (MvPolynomial.pderiv l (F c i))) := by
    ext i l
    rw [Matrix.diagonal_mul, split, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
    simp only [map_sub, hx, MvPolynomial.eval_C, sub_self, zero_mul, add_zero, MvPolynomial.pderiv_C,
      map_zero, sub_zero, Matrix.of_apply]
    ring
  change Matrix.det (fun i l => MvPolynomial.eval x (MvPolynomial.pderiv l (steps c α (Function.update q i (q i + m))))) ≠ 0
  rw [this, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => R0 i) jac

end FiniteMath.LostBoth
