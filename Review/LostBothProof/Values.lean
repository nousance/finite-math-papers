module

public import Review.LostBothProof.Powers
public import Review.LostBothProof.Frame

@[expose] public section

/-!
# Values at the points above the staircase
-/

noncomputable section
open Finset
open scoped Classical Matrix
namespace FiniteMath.LostBoth
open LostFold LostOrbits
open LostRandom (Poly fixed)

variable {r k : ℕ}

/-- The product of the first a i factors x i - α i j. -/
def tower (α : Fin r → ℕ → ℝ) (a : Fin r → ℕ) : Poly r :=
  ∏ i, ∏ j ∈ range (a i), (MvPolynomial.X i - MvPolynomial.C (α i j))

theorem tower_degree (α : Fin r → ℕ → ℝ) (a : Fin r → ℕ) : (tower α a).totalDegree ≤ ∑ i, a i := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 1) fun j _ => ?_).trans (by simp)
  exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)

theorem tower_eval {α : Fin r → ℕ → ℝ} (inj : ∀ i, Function.Injective (α i)) (a q : Fin r → ℕ) :
    MvPolynomial.eval (fun i => α i (q i)) (tower α a) ≠ 0 ↔ ∀ i, a i ≤ q i := by
  simp only [tower, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies, Finset.mem_range, sub_ne_zero, (inj _).ne_iff]
  exact forall_congr' fun i => ⟨fun h => by by_contra lt; exact h (q i) (by omega) rfl, fun h j hj => by omega⟩

theorem interpolate_stairs {α : Fin r → ℕ → ℝ} (inj : ∀ i, Function.Injective (α i)) {d : ℕ}
    (hd : 1 ≤ d) (v : (Fin r → ℕ) → ℝ) (m : ℕ) (hm : m ≤ d) : ∃ f : Poly r, f.totalDegree ≤ d - 1 ∧
      ∀ q : Fin r → ℕ, ∑ i, q i < m → MvPolynomial.eval (fun i => α i (q i)) f = v q := by
  induction m with
  | zero => exact ⟨0, by simp, fun q h => by omega⟩
  | succ m ih =>
    obtain ⟨f, df, hf⟩ := ih (by omega)
    let e (a : Fin r → ℕ) := MvPolynomial.eval (fun i => α i (a i)) (tower α a)
    have e0 (a) : e a ≠ 0 := (tower_eval inj a a).mpr fun i => le_rfl
    let S : Finset (Fin r → ℕ) := (Finset.univ : Finset (Small r m)).image (fun a => a.1) |>.filter
      fun a => ∑ i, a i = m
    have mS (a : Fin r → ℕ) : a ∈ S ↔ ∑ i, a i = m := by
      simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨⟨⟨a, h.le⟩, rfl⟩, h⟩⟩
    refine ⟨f + ∑ a ∈ S, MvPolynomial.C ((v a - MvPolynomial.eval (fun i => α i (a i)) f) / e a) * tower α a,
      ?_, fun q hq => ?_⟩
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le df ?_)
      refine MvPolynomial.totalDegree_finsetSum_le fun a ha => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := tower_degree α a
      have h2 := (mS a).mp ha
      rw [MvPolynomial.totalDegree_C]; omega
    · have zero (a) (ha : a ∈ S) (ne : a ≠ q) : MvPolynomial.eval (fun i => α i (q i)) (tower α a) = 0 := by
        by_contra h
        have le := (tower_eval inj a q).mp h
        have h1 := (mS a).mp ha
        refine ne (funext fun i => ?_)
        by_contra lt
        have := Finset.sum_lt_sum (fun i _ => le i) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (le i) lt⟩
        omega
      rw [map_add, map_sum]
      by_cases h : ∑ i, q i = m
      · rw [Finset.sum_eq_single_of_mem q ((mS q).mpr h) fun a ha ne => by rw [map_mul, zero a ha ne, mul_zero]]
        rw [map_mul, MvPolynomial.eval_C]
        change _ + _ / e q * e q = _
        rw [div_mul_cancel₀ _ (e0 q)]; ring
      · rw [Finset.sum_eq_zero fun a ha => ?_, add_zero, hf q (by omega)]
        rw [map_mul, zero a ha fun k => h (k ▸ (mS a).mp ha), mul_zero]

variable {L : Fin r → List (MvPolynomial (Fin r) ℝ)} {G : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))}

/-- Lemma A.6, Part 3, for values. -/
theorem lift_values [Finite G] (H : Good L k) {J : Type*} [Fintype J] {y : J → Fin r → ℝ} {n : ℕ}
    (free : ∀ a : J → ℝ, ∃ Q : Poly r, Q.totalDegree ≤ n ∧ ∀ j, MvPolynomial.eval (y j) Q = a j)
    {x : J → (Fin r → Fin k) → Fin r → ℝ} (inj : ∀ j, Function.Injective (x j))
    (hx : ∀ j σ i, MvPolynomial.eval (x j σ) (full L i) = y j i)
    (inv : ∀ i, isInvariant G (full L i))
    {I : Type*} {z : I → Fin r → ℝ} (above : ∀ i, ∃ j σ, z i = x j σ)
    (dis : ∀ i i', ∀ g ∈ G, ∀ g' ∈ G, g (z i) = g' (z i') → i = i' ∧ g = g') (a : I → ℝ) :
    ∃ Q ∈ fixed G (k * n + r * (k-1)), ∀ i, MvPolynomial.eval (z i) Q = a i := by
  let W (p : Fin r → ℝ) : ℝ := if h : ∃ i, ∃ g ∈ G, p = g (z i) then a h.choose else 0
  have hW (i) (g) (hg : g ∈ G) : W (g (z i)) = a i := by
    have h : ∃ i', ∃ g' ∈ G, g (z i) = g' (z i') := ⟨i, g, hg, rfl⟩
    have e := dis i h.choose g hg h.choose_spec.choose h.choose_spec.choose_spec.1
      h.choose_spec.choose_spec.2
    simp only [W]
    rw [dite_eq_left h, ← e.1]
  let B (j : J) := table (k := k) L (x j)
  have uB (j) : IsUnit (B j).det := table_unit H (inj j) (hx j)
  let q (j : J) : (Fin r → Fin k) → ℝ := (B j)⁻¹ *ᵥ fun σ => W (x j σ)
  choose Q dQ hQ using fun a : Fin r → Fin k => free fun j => q j a
  let f : Poly r := ∑ a, piece L a * MvPolynomial.aeval (full L) (Q a)
  have df : f.totalDegree ≤ k * n + r * (k-1) := by
    refine MvPolynomial.totalDegree_finsetSum_le fun a _ => ?_
    have h1 := MvPolynomial.totalDegree_mul (piece L a) (MvPolynomial.aeval (full L) (Q a))
    have h2 := piece_degree H a
    have h3 := (comp_degree H (Q a)).trans (Nat.mul_le_mul_left k (dQ a))
    have h4 : ∑ i, (a i : ℕ) ≤ r * (k-1) := by
      refine (Finset.sum_le_card_nsmul univ (fun i => (a i : ℕ)) (k-1) fun i _ => ?_).trans (by simp)
      have := (a i).2
      omega
    omega
  have hf (j σ) : MvPolynomial.eval (x j σ) f = W (x j σ) := by
    simp only [f]
    rw [expand_eval Q (x j σ) (y j) (hx j σ)]
    simp only [hQ]
    have : B j *ᵥ q j = fun σ => W (x j σ) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (uB j), Matrix.one_mulVec]
    exact congrFun this σ
  have all (i) (g) (hg : g ∈ G) : MvPolynomial.eval (g (z i)) f = a i := by
    obtain ⟨j, σ, e⟩ := above i
    obtain ⟨τ, h⟩ := complete H (inj j) (hx j) (u := g (z i)) fun l => by
      rw [inv l g hg, e]; exact hx j σ l
    rw [h, hf, ← h, hW i g hg]
  have := Fintype.ofFinite G
  have k0 : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨(Fintype.card G : ℝ)⁻¹ • ∑ g : G, after f g.1, ⟨?_, fun g hg x => ?_⟩, fun i => ?_⟩
  · exact (MvPolynomial.totalDegree_smul_le _ _).trans
      (MvPolynomial.totalDegree_finsetSum_le fun g _ => (after_degree f g.1).trans df)
  · rw [MvPolynomial.smul_eval, MvPolynomial.smul_eval, map_sum, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight ⟨g, hg⟩) _ _ fun g' => ?_
    rw [after_eval, after_eval]; rfl
  · rw [MvPolynomial.smul_eval, map_sum]
    simp only [after_eval, all i _ (Subtype.prop _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ k0, one_mul]

end FiniteMath.LostBoth
