module

public import Review.LostTypicalProof.Coordinates
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-!
# Three slots: types on a graph z = q(x)
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology
namespace FiniteMath.LostTypical
open LostTypes

/-- A polynomial that is nonnegative near its zero u has a double zero there. -/
theorem double_zero {G : Polynomial ℝ} {u : ℝ} (h0 : G.eval u = 0)
    (near : ∀ᶠ t in 𝓝 u, 0 ≤ G.eval t) : (Polynomial.X - Polynomial.C u)^2 ∣ G := by
  have lm : IsLocalMin (fun t => G.eval t) u := by
    filter_upwards [near] with t ht
    rwa [h0]
  have d := lm.hasDerivAt_eq_zero (G.hasDerivAt u)
  by_cases g0 : G = 0
  · rw [g0]; exact dvd_zero _
  · exact (Polynomial.le_rootMultiplicity_iff g0).mp
      ((Polynomial.one_lt_rootMultiplicity_iff_isRoot g0).mpr ⟨h0, d⟩)

/-- Too many double zeros. -/
theorem many_double {h : ℕ} {G : Polynomial ℝ} {u : Fin h → ℝ} (inj : Function.Injective u)
    (dG : G.natDegree < 2*h) (hG : ∀ j, (Polynomial.X - Polynomial.C (u j))^2 ∣ G) : G = 0 := by
  have d : ∏ j, (Polynomial.X - Polynomial.C (u j))^2 ∣ G := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ ne => ?_) fun j _ => hG j
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr fun e => ne (inj e)).isUnit).pow
  by_contra g0
  have := Polynomial.natDegree_le_of_dvd d g0
  rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => (Polynomial.monic_X_sub_C _).pow 2] at this
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

variable {h : ℕ}

/-- Interior types on the graph of q cannot be identified when all functions shown have degree
below 2h along the graph. -/
theorem graph_lower {n : ℕ} (hh : 1 ≤ h) (p : Fin h → Simplex (Fin 3)) {w : Fin h → ℝ}
    (hw : ∀ i, 0 < w i) (tw : ∑ i, w i = 1)
    (int : ∀ j, Function.Injective (p j).1 ∧ ∀ i, 0 < (p j).1 i)
    (inj : Function.Injective fun j => place (r := 2) (p j).1 0) (q : Polynomial ℝ)
    (hq : ∀ j, q.eval (place (r := 2) (p j).1 0) = place (r := 2) (p j).1 1)
    (deg : ∀ g ∈ low 2 n, ∃ G : Polynomial ℝ, G.natDegree < 2*h ∧
      ∀ x, g ![x, q.eval x] = G.eval x) : ¬ identifies ⊤ n (blend ⊤ p w) := by
  let u (j : Fin h) : ℝ := place (r := 2) (p j).1 0
  have pt (j : Fin h) : ![u j, q.eval (u j)] = place (r := 2) (p j).1 := by
    funext i; fin_cases i
    · rfl
    · exact hq j
  have near (j : Fin h) : ∀ᶠ t in 𝓝 (u j), ∃ z : Simplex (Fin 3),
      place (r := 2) z.1 = ![t, q.eval t] := by
    have c : Continuous fun t : ℝ => ![t, q.eval t] := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_id
      · exact (Polynomial.differentiable q).continuous
    have := c.tendsto (u j)
    rw [pt j] at this
    exact this.eventually (place_nearby (r := 2) (p j) (int j).1 (int j).2)
  let j₀ : Fin h := ⟨0, hh⟩
  obtain ⟨t, ⟨z, hz⟩, ht⟩ : ∃ t, (∃ z : Simplex (Fin 3), place (r := 2) z.1 = ![t, q.eval t]) ∧
      ∀ j, t ≠ u j := by
    have av : ∀ᶠ t in 𝓝[≠] (u j₀), ∀ j, t ≠ u j := by
      refine Filter.eventually_all.mpr fun j => ?_
      by_cases k : u j₀ = u j
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rwa [← k]
      · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds k)
    exact (((near j₀).filter_mono nhdsWithin_le_nhds).and av).exists
  refine lower (r := 2) p hw tw {z | ∃ t, place (r := 2) z.1 = ![t, q.eval t]}
    (fun j => ⟨u j, (pt j).symm⟩) ?_ (z := z) ⟨t, hz⟩ fun j k => ht j ?_
  · intro g hg h1 h2
    obtain ⟨G, dG, eG⟩ := deg g hg
    have G0 : G = 0 := by
      refine many_double (u := u) inj dG fun j => double_zero ?_ ?_
      · rw [← eG, pt, h2]
      · filter_upwards [near j] with t ⟨z, hz⟩
        rw [← eG, ← hz]
        exact h1 z ⟨t, hz⟩
    rintro z ⟨t, hz⟩
    rw [hz, eG, G0, Polynomial.eval_zero]
  · have := congrFun (hz.symm.trans k) 0
    simpa using this

/-- The degree along a graph. -/
theorem graph_degree {n d D : ℕ} (q : Polynomial ℝ) (dq : q.natDegree ≤ d)
    (hD : ∀ i j : ℕ, 2*i + 3*j ≤ n → i + d*j < D) (g : (Fin 2 → ℝ) → ℝ) (hg : g ∈ low 2 n) :
    ∃ G : Polynomial ℝ, G.natDegree < D ∧ ∀ x, g ![x, q.eval x] = G.eval x := by
  obtain ⟨Q, hQ, eQ⟩ := hg
  refine ⟨∑ m ∈ Q.support, Polynomial.C (Q.coeff m) * (Polynomial.X ^ m 0 * q ^ m 1), ?_, fun x => ?_⟩
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le (n := D-1) _ _ fun m hm => ?_) ?_
    · have k := hD (m 0) (m 1) (by
        have := hQ m hm
        simp only [mass, Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at this
        omega)
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
      rw [Polynomial.natDegree_X_pow]
      have : (q ^ m 1).natDegree ≤ d * m 1 := Polynomial.natDegree_pow_le.trans (by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ dq)
      omega
    · have := hD 0 0 (by omega)
      omega
  · rw [eQ, MvPolynomial.eval_eq', Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Fin.prod_univ_two]

/-- A continuous function of the coordinates is bounded below on the types. -/
theorem bounded_below {r : ℕ} (f : (Fin r → ℝ) → ℝ) (hf : Continuous f) :
    ∃ M : ℝ, ∀ q : Simplex (Fin (r+1)), M ≤ f (place q.1) := by
  have c : Continuous fun q : Simplex (Fin (r+1)) => f (place q.1) :=
    hf.comp (continuous_pi fun i => (eval_continuous _).comp coe_continuous)
  obtain ⟨M, hM⟩ := (isCompact_range c).bddBelow
  exact ⟨M, fun q => hM ⟨q, rfl⟩⟩

/-- Nine trials identify three types on a parabola. -/
theorem parabola_upper (p : Fin 3 → Simplex (Fin 3)) {w : Fin 3 → ℝ}
    (hw : ∀ i, 0 < w i) (tw : ∑ i, w i = 1)
    (inj : Function.Injective fun j => place (r := 2) (p j).1 0) {a β γ : ℝ} (ha : a ≠ 0)
    (hq : ∀ j, a * place (r := 2) (p j).1 0 ^ 2 + β * place (r := 2) (p j).1 0 + γ =
      place (r := 2) (p j).1 1) : identifies ⊤ 9 (blend ⊤ p w) := by
  let u (j : Fin 3) : ℝ := place (r := 2) (p j).1 0
  let A := -(u 0 + u 1 + u 2)
  let B := u 0 * u 1 + u 0 * u 2 + u 1 * u 2
  let C := -(u 0 * u 1 * u 2)
  let c (e : Fin 2 → ℝ) : ℝ := e 1 - a * e 0 ^ 2 - β * e 0 - γ
  let W (e : Fin 2 → ℝ) : ℝ := (e 1 - β * e 0 - γ) / a
  let S (e : Fin 2 → ℝ) : ℝ := A * W e + B * e 0 + C
  let l (e : Fin 2 → ℝ) : ℝ := (A^2-B) * e 0 ^ 2 + (A*B-C) * e 0 + A*C
  let rest (e : Fin 2 → ℝ) : ℝ :=
    ((e 0 + A)^2 + 2 * e 0 ^ 2 + c e / a) / a^2 - (3 * e 0 + A)^2 / (4*a^2)
  obtain ⟨m, hm⟩ := bounded_below (r := 2) rest (by
    simp only [rest, c]
    fun_prop)
  let M := 1 - m
  let F (e : Fin 2 → ℝ) : ℝ := 2 * (e 0 * W e * S e) + S e ^ 2 + W e ^ 3 - a⁻¹ * (c e * l e) + M * c e ^ 2
  have square (e : Fin 2 → ℝ) : F e = ((e 0 - u 0) * (e 0 - u 1) * (e 0 - u 2) +
      c e * (3 * e 0 + A) / (2*a))^2 + c e ^ 2 * (M + rest e) := by
    simp only [F, rest, S, W, l, c, A, B, C]
    field_simp
    ring
  have x2 : (fun e : Fin 2 → ℝ => e 0) ∈ low 2 2 := low_coord 0
  have z3 : (fun e : Fin 2 → ℝ => e 1) ∈ low 2 3 := low_coord 1
  have x3 := low_mono (show 2 ≤ 3 by norm_num) x2
  have sm {n : ℕ} {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ low 2 n) (t : ℝ) : (fun e => t * f e) ∈ low 2 n :=
    (low 2 n).smul_mem t hf
  have ad {n : ℕ} {f g : (Fin 2 → ℝ) → ℝ} (hf : f ∈ low 2 n) (hg : g ∈ low 2 n) :
      (fun e => f e + g e) ∈ low 2 n := (low 2 n).add_mem hf hg
  have sb {n : ℕ} {f g : (Fin 2 → ℝ) → ℝ} (hf : f ∈ low 2 n) (hg : g ∈ low 2 n) :
      (fun e => f e - g e) ∈ low 2 n := (low 2 n).sub_mem hf hg
  have xx : (fun e : Fin 2 → ℝ => e 0 ^ 2) ∈ low 2 4 := low_pow x2 2
  have hW : W ∈ low 2 3 := by
    have := sm (sb (sb z3 (sm x3 β)) (low_const 3 γ)) a⁻¹
    convert this using 1
    funext e
    simp only [W]; ring
  have hS : S ∈ low 2 3 := ad (ad (sm hW A) (sm x3 B)) (low_const 3 C)
  have h34 : 3 ≤ 4 := by norm_num
  have hc : c ∈ low 2 4 := sb (sb (sb (low_mono h34 z3) (sm xx a)) (sm (low_mono h34 x3) β))
    (low_const 4 γ)
  have hl : l ∈ low 2 4 := ad (ad (sm xx _) (sm (low_mono h34 x3) _)) (low_const 4 _)
  have hF : F ∈ low 2 9 := by
    refine ad (sb (ad (ad (sm (low_mono ?_ (low_mul (low_mul x2 hW) hS)) 2)
      (low_mono ?_ (low_pow hS 2))) (low_mono ?_ (low_pow hW 3)))
      (sm (low_mono ?_ (low_mul hc hl)) _)) (sm (low_mono ?_ (low_pow hc 2)) _) <;> norm_num
  have posrest (q : Simplex (Fin 3)) : 0 < M + rest (place (r := 2) q.1) := by
    have := hm q
    simp only [M]; linarith
  refine upper (r := 2) p hw tw hF (fun q => ?_) (fun q => ?_) (fun j => ?_)
  · rw [square]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (posrest q).le)
  · constructor
    · intro k
      rw [square] at k
      have h1 := mul_nonneg (sq_nonneg (c (place (r := 2) q.1))) (posrest q).le
      have h2 := sq_nonneg ((place (r := 2) q.1 0 - u 0) * (place (r := 2) q.1 0 - u 1) *
        (place (r := 2) q.1 0 - u 2) + c (place (r := 2) q.1) * (3 * place (r := 2) q.1 0 + A) / (2*a))
      have c0 : c (place (r := 2) q.1) = 0 := by
        have : c (place (r := 2) q.1) ^ 2 * (M + rest (place (r := 2) q.1)) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact pow_eq_zero_iff two_ne_zero |>.mp h
        · exact absurd h (posrest q).ne'
      rw [c0] at k
      have k' : (place (r := 2) q.1 0 - u 0) * (place (r := 2) q.1 0 - u 1) *
          (place (r := 2) q.1 0 - u 2) = 0 := by
        refine pow_eq_zero_iff two_ne_zero |>.mp ?_
        linear_combination k
      obtain ⟨j, hj⟩ : ∃ j, place (r := 2) q.1 0 = u j := by
        rcases mul_eq_zero.mp k' with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact ⟨0, sub_eq_zero.mp h⟩
          · exact ⟨1, sub_eq_zero.mp h⟩
        · exact ⟨2, sub_eq_zero.mp h⟩
      refine ⟨j, funext fun i => ?_⟩
      fin_cases i
      · exact hj
      · have := hq j
        simp only [c, hj] at c0
        simp only [Fin.mk_one]
        rw [← this]
        linear_combination c0
    · rintro ⟨j, hj⟩
      rw [square, hj]
      have c0 : c (place (r := 2) (p j).1) = 0 := by
        simp only [c]; linear_combination - hq j
      have k : (place (r := 2) (p j).1 0 - u 0) * (place (r := 2) (p j).1 0 - u 1) *
          (place (r := 2) (p j).1 0 - u 2) = 0 := by
        fin_cases j <;> simp [u]
      rw [c0, k]
      simp
  · exact separate_by (r := 2) 0 (by norm_num) (fun j => place (r := 2) (p j).1) inj j

end FiniteMath.LostTypical
