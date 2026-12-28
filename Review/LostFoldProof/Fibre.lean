module

public import Review.LostFoldProof.Divide
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section

/-!
# The solutions of a system of products of affine forms
-/

noncomputable section
open Finset
open scoped Classical Matrix
namespace FiniteMath.LostFold

variable {r k : ℕ} {𝕜 : Type*} [Field 𝕜]

/-- k affine forms for each coordinate, such that every choice of one form for each coordinate
generates the polynomials. -/
structure Good (L : Fin r → List (MvPolynomial (Fin r) 𝕜)) (k : ℕ) : Prop where
  pos : 0 < k
  len : ∀ i, (L i).length = k
  lin : ∀ i, ∀ x ∈ L i, x.totalDegree ≤ 1
  spl : ∀ l : Fin r → MvPolynomial (Fin r) 𝕜, (∀ i, l i ∈ L i) → splits l

/-- The products of the first a i forms, with a i < k. -/
def piece (L : Fin r → List (MvPolynomial (Fin r) 𝕜)) (a : Fin r → Fin k) : MvPolynomial (Fin r) 𝕜 :=
  stair L fun i => a i

variable {L : Fin r → List (MvPolynomial (Fin r) 𝕜)}

theorem piece_degree (H : Good L k) (a : Fin r → Fin k) :
    (piece L a).totalDegree ≤ ∑ i, (a i : ℕ) := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have : ∀ (l : List (MvPolynomial (Fin r) 𝕜)), (∀ x ∈ l, x.totalDegree ≤ 1) →
      l.prod.totalDegree ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro h
      have h1 := MvPolynomial.totalDegree_mul x l.prod
      have h2 := h x (by simp)
      have h3 := ih fun y hy => h y (List.mem_cons_of_mem x hy)
      simp only [List.prod_cons, List.length_cons]
      omega
  refine (this _ fun x hx => H.lin i x (List.mem_of_mem_take hx)).trans ?_
  simp

/-- Every polynomial of degree at most n is a combination of the pieces with coefficients in the
full products, and the degrees fit. -/
theorem expand (H : Good L k) {n : ℕ} {p : MvPolynomial (Fin r) 𝕜} (hp : p.totalDegree ≤ n) :
    ∃ c : (Fin r → Fin k) → MvPolynomial (Fin r) 𝕜,
      p = ∑ a, piece L a * MvPolynomial.aeval (fun i => (L i).prod) (c a) ∧
      ∀ a, c a = 0 ∨ ∑ i, (a i : ℕ) + k * (c a).totalDegree ≤ n := by
  have mem := generate H.pos H.len H.lin H.spl n p hp
  clear hp
  induction mem using Submodule.span_induction with
  | mem p h =>
    obtain ⟨a, ha, m, dm, rfl⟩ := h
    refine ⟨fun b => if b = fun i => ⟨a i, ha i⟩ then m else 0, ?_, fun b => ?_⟩
    · rw [Finset.sum_eq_single fun i => ⟨a i, ha i⟩]
      · simp [piece]
      · intro b _ hb; simp [hb]
      · simp
    · by_cases h : b = fun i => ⟨a i, ha i⟩
      · subst h; right; simpa using dm
      · left; simp [h]
  | zero => exact ⟨0, by simp, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨c, rfl, hc⟩ := hp
    obtain ⟨d, rfl, hd⟩ := hq
    refine ⟨c + d, by simp [mul_add, Finset.sum_add_distrib], fun a => ?_⟩
    rcases hc a with h1 | h1
    · simpa [h1] using hd a
    rcases hd a with h2 | h2
    · right; simpa [h2] using h1
    right
    have h3 := MvPolynomial.totalDegree_add (c a) (d a)
    rcases le_max_iff.mp h3 with h | h
    · exact (Nat.add_le_add_left (Nat.mul_le_mul_left k h) _).trans h1
    · exact (Nat.add_le_add_left (Nat.mul_le_mul_left k h) _).trans h2
  | smul s p _ hp =>
    obtain ⟨c, rfl, hc⟩ := hp
    refine ⟨s • c, by simp [Finset.smul_sum], fun a => ?_⟩
    rcases hc a with h1 | h1
    · left; simp [h1]
    · right
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left k
        (MvPolynomial.totalDegree_smul_le s (c a))) _).trans h1

theorem interpolate {ι : Type*} [Fintype ι] (x : ι → Fin r → 𝕜) (inj : Function.Injective x)
    (v : ι → 𝕜) : ∃ p : MvPolynomial (Fin r) 𝕜, ∀ l, MvPolynomial.eval (x l) p = v l := by
  have sep (l m : ι) : ∃ q : MvPolynomial (Fin r) 𝕜, MvPolynomial.eval (x l) q = 1 ∧
      (m ≠ l → MvPolynomial.eval (x m) q = 0) := by
    by_cases h : m = l
    · exact ⟨1, by simp, fun k => absurd h k⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp (inj.ne h)
      refine ⟨MvPolynomial.C (x l j - x m j)⁻¹ * (MvPolynomial.X j - MvPolynomial.C (x m j)), ?_, ?_⟩
      · simp [inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hj))]
      · simp
  choose q h1 h2 using sep
  refine ⟨∑ l, MvPolynomial.C (v l) * ∏ m, q l m, fun l => ?_⟩
  rw [map_sum, Finset.sum_eq_single l]
  · simp [map_prod, h1]
  · intro l' _ ne
    rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ l) (h2 l' l ne.symm), mul_zero]
  · simp

/-- The values of the pieces at the points x l. -/
def table (L : Fin r → List (MvPolynomial (Fin r) 𝕜)) {ι : Type*} (x : ι → Fin r → 𝕜) :
    Matrix ι (Fin r → Fin k) 𝕜 := fun l a => MvPolynomial.eval (x l) (piece L a)

theorem expand_eval (c : (Fin r → Fin k) → MvPolynomial (Fin r) 𝕜) (x y : Fin r → 𝕜)
    (hx : ∀ i, MvPolynomial.eval x (L i).prod = y i) :
    MvPolynomial.eval x (∑ a, piece L a * MvPolynomial.aeval (fun i => (L i).prod) (c a)) =
      ∑ a, MvPolynomial.eval x (piece L a) * MvPolynomial.eval y (c a) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul]
  congr 1
  rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext i
  simpa [MvPolynomial.coe_aeval_eq_eval] using hx i

theorem table_onto (H : Good L k) {ι : Type*} [Fintype ι] {x : ι → Fin r → 𝕜}
    (inj : Function.Injective x) {y : Fin r → 𝕜}
    (hx : ∀ l i, MvPolynomial.eval (x l) (L i).prod = y i) :
    Function.Surjective (table (k := k) L x).mulVecLin := by
  intro v
  obtain ⟨p, hp⟩ := interpolate x inj v
  obtain ⟨c, e, _⟩ := expand H (le_refl p.totalDegree)
  refine ⟨fun a => MvPolynomial.eval y (c a), funext fun l => ?_⟩
  rw [← hp l, e, expand_eval c (x l) y (hx l)]
  rfl

/-- The system has at most k^r solutions. -/
theorem fibre_card (H : Good L k) {ι : Type*} [Fintype ι] {x : ι → Fin r → 𝕜}
    (inj : Function.Injective x) {y : Fin r → 𝕜}
    (hx : ∀ l i, MvPolynomial.eval (x l) (L i).prod = y i) : Fintype.card ι ≤ k^r := by
  have := LinearMap.finrank_le_finrank_of_surjective (table_onto H inj hx)
  simpa using this

/-- With k^r solutions the table is invertible. -/
theorem table_unit (H : Good L k) {x : (Fin r → Fin k) → Fin r → 𝕜}
    (inj : Function.Injective x) {y : Fin r → 𝕜}
    (hx : ∀ l i, MvPolynomial.eval (x l) (L i).prod = y i) :
    IsUnit (table (k := k) L x).det := by
  have s := table_onto H inj hx
  have i : Function.Injective (table (k := k) L x).mulVecLin := LinearMap.injective_iff_surjective.mpr s
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  exact v0 (i (by simpa using hv))

/-- The sum of f over the solutions as a polynomial in the right-hand side. -/
theorem trace (H : Good L k) {n : ℕ} {f : MvPolynomial (Fin r) 𝕜} (hf : f.totalDegree ≤ n) :
    ∃ T : MvPolynomial (Fin r) 𝕜, k * T.totalDegree ≤ n ∧
      ∀ (x : (Fin r → Fin k) → Fin r → 𝕜) (y : Fin r → 𝕜), Function.Injective x →
        (∀ l i, MvPolynomial.eval (x l) (L i).prod = y i) →
        MvPolynomial.eval y T = ∑ l, MvPolynomial.eval (x l) f := by
  have (b : Fin r → Fin k) := expand H (n := n + ∑ i, (b i : ℕ)) (p := f * piece L b)
    ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add hf (piece_degree H b)))
  choose c e dc using this
  refine ⟨∑ b, c b b, ?_, fun x y inj hx => ?_⟩
  · have : (∑ b, c b b).totalDegree ≤ n / k := MvPolynomial.totalDegree_finsetSum_le fun b _ => by
      rw [Nat.le_div_iff_mul_le H.pos, mul_comm]
      rcases dc b b with h | h
      · rw [h]; simp
      · omega
    calc _ ≤ k * (n/k) := Nat.mul_le_mul_left k this
      _ ≤ n := Nat.mul_div_le n k
  · let B := table (k := k) L x
    let A : Matrix (Fin r → Fin k) (Fin r → Fin k) 𝕜 := fun a b => MvPolynomial.eval y (c b a)
    let D : Matrix (Fin r → Fin k) (Fin r → Fin k) 𝕜 := Matrix.diagonal fun l => MvPolynomial.eval (x l) f
    have u : IsUnit B.det := table_unit H inj hx
    have h : B * A = D * B := by
      ext l b
      rw [Matrix.diagonal_mul, Matrix.mul_apply]
      have := congrArg (MvPolynomial.eval (x l)) (e b)
      rw [expand_eval _ (x l) y (hx l), map_mul] at this
      exact this.symm
    have t : A.trace = D.trace := by
      have : A = B⁻¹ * (D * B) := by rw [← h, ← mul_assoc, Matrix.nonsing_inv_mul _ u, one_mul]
      rw [this, Matrix.trace_mul_comm, mul_assoc, Matrix.mul_nonsing_inv _ u, mul_one]
    rw [map_sum]
    simpa [Matrix.trace, Matrix.diag, A, D] using t

end FiniteMath.LostFold
