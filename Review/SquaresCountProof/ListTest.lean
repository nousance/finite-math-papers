module

public import Review.MarginMatchProof.Answer
public import Review.MarginGainProof.Answer
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # A test for lists of vectors -/

noncomputable section
namespace SquaresCt
open Finset MarginCost MarginLowRank MarginGood MarginGain Module
open scoped Classical

/-- Reductions of the normalized vectors orthogonal to a list. -/
def Test {n j : ℕ} (i₀ : Fin n) (w : Fin j → Fin n → ℚ) (s : ℕ) (u : Fin n → ZMod (2 ^ s)) : Prop :=
  ∃ v : Fin n → OddQ, v i₀ = 0 ∧ (∃ i₁, v i₁ = 1) ∧ (∀ l, ∑ i, w l i * (v i : ℚ) = 0) ∧ u = fun i => red s (v i)

/-- The space of vectors orthogonal to the list with two zeros. -/
def space {n j : ℕ} (i₀ i₁ : Fin n) (w : Fin j → Fin n → ℚ) : Submodule ℚ (Fin n → ℚ) :=
  LinearMap.ker (LinearMap.prod (Matrix.of w).mulVecLin (LinearMap.prod (LinearMap.proj i₀) (LinearMap.proj i₁) : (Fin n → ℚ) →ₗ[ℚ] ℚ × ℚ))

lemma mem_space {n j : ℕ} {i₀ i₁ : Fin n} {w : Fin j → Fin n → ℚ} {x : Fin n → ℚ} :
    x ∈ space i₀ i₁ w ↔ (∀ l, ∑ i, w l i * x i = 0) ∧ x i₀ = 0 ∧ x i₁ = 0 := by
  unfold space
  rw [LinearMap.mem_ker, LinearMap.prod_apply, Function.prod_apply, LinearMap.prod_apply, Function.prod_apply, Prod.mk_eq_zero, Prod.mk_eq_zero, funext_iff]
  exact Iff.rfl

lemma space_rank {n j : ℕ} {i₀ i₁ : Fin n} {w : Fin j → Fin n → ℚ} (li : LinearIndependent ℚ w) (s0 : ∀ l, ∑ i, w l i = 0)
    {v : Fin n → ℚ} (v0 : v i₀ = 0) (v1 : v i₁ = 1) (hv : ∀ l, ∑ i, w l i * v i = 0) :
    finrank ℚ (space i₀ i₁ w) ≤ n - (j + 1) - 1 := by
  let M := Matrix.of w
  let φ : (Fin n → ℚ) →ₗ[ℚ] (Fin j → ℚ) × ℚ × ℚ := LinearMap.prod M.mulVecLin (LinearMap.prod (LinearMap.proj i₀) (LinearMap.proj i₁))
  have rk : M.rank = j := by
    have : LinearIndependent ℚ M.row := li
    rw [this.rank_matrix, Fintype.card_fin]
  have top : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_range_mulVecLin, rk, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have sur : Function.Surjective φ := by
    rintro ⟨y, α, β⟩
    obtain ⟨x, hx⟩ := LinearMap.range_eq_top.1 top y
    have hx' : ∀ l, ∑ i, w l i * x i = y l := fun l => congrFun hx l
    refine ⟨fun i => x i + (α - x i₀) * 1 + (β - x i₁ - (α - x i₀)) * v i, ?_⟩
    refine Prod.ext (funext fun l => ?_) (Prod.ext ?_ ?_)
    · show ∑ i, w l i * (x i + (α - x i₀) * 1 + (β - x i₁ - (α - x i₀)) * v i) = y l
      calc _ = ∑ i, w l i * x i + (α - x i₀) * ∑ i, w l i + (β - x i₁ - (α - x i₀)) * ∑ i, w l i * v i := by
            rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
        _ = _ := by rw [hx', s0, hv]; ring
    · show x i₀ + (α - x i₀) * 1 + (β - x i₁ - (α - x i₀)) * v i₀ = α
      rw [v0]; ring
    · show x i₁ + (α - x i₀) * 1 + (β - x i₁ - (α - x i₀)) * v i₁ = β
      rw [v1]; ring
  have e := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 sur, finrank_top, Module.finrank_prod, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Module.finrank_self, Fintype.card_fin, Fintype.card_fin] at e
  show finrank ℚ (LinearMap.ker φ) ≤ _
  omega

lemma test_count {n j : ℕ} (i₀ : Fin n) {w : Fin j → Fin n → ℚ} (li : LinearIndependent ℚ w) (s0 : ∀ l, ∑ i, w l i = 0) (s : ℕ) :
    #{u : Fin n → ZMod (2 ^ s) | Test i₀ w s u} ≤ n ^ 2 * (2 ^ s) ^ (n - (j + 1) - 1) := by
  let S : Fin n → Finset (Fin n → ZMod (2 ^ s)) := fun i₁ => univ.filter fun u =>
    ∃ v : Fin n → OddQ, v i₀ = 0 ∧ v i₁ = 1 ∧ (∀ l, ∑ i, w l i * (v i : ℚ) = 0) ∧ u = fun i => red s (v i)
  have each : ∀ i₁, #(S i₁) ≤ (2 ^ s) ^ (n - (j + 1) - 1) := by
    intro i₁
    rcases (S i₁).eq_empty_or_nonempty with h | ⟨u, hu⟩
    · rw [h, card_empty]; exact Nat.zero_le _
    obtain ⟨-, v, v0, v1, hv, -⟩ := mem_filter.1 hu
    refine le_trans ?_ (points_card s _ (space i₀ i₁ w) (space_rank li s0 (v := fun i => (v i : ℚ)) (by simp [v0]) (by simp [v1]) hv))
    apply card_le_card_of_injOn (fun u i => u i - red s (v i))
    · intro u hu
      obtain ⟨-, v', v0', v1', hv', rfl⟩ := mem_filter.1 (mem_coe.1 hu)
      refine mem_coe.2 (mem_points.2 ⟨fun i => v' i - v i, mem_space.2 ⟨fun l => ?_, by simp [v0, v0'], by simp [v1, v1']⟩, funext fun i => (map_sub _ _ _).symm⟩)
      push_cast
      simp only [mul_sub, sum_sub_distrib, hv, hv', sub_self]
    · intro u _ u' _ e
      funext i; exact sub_left_injective (congrFun e i)
  calc _ ≤ #((univ : Finset (Fin n)).biUnion S) := card_le_card fun u hu => by
        obtain ⟨-, v, h1, ⟨i₁, h2⟩, h3, h4⟩ := mem_filter.1 hu
        exact mem_biUnion.2 ⟨i₁, mem_univ _, mem_filter.2 ⟨mem_univ _, v, h1, h2, h3, h4⟩⟩
    _ ≤ ∑ i, #(S i) := card_biUnion_le
    _ ≤ ∑ _i : Fin n, (2 ^ s) ^ (n - (j + 1) - 1) := sum_le_sum fun i _ => each i
    _ = n * (2 ^ s) ^ (n - (j + 1) - 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_self n)

/-- Tables with a long relation whose centered columns span a whole list. -/
def Hit {n j : ℕ} (p : ℝ) (L : Finset (Fin j → Fin n → ℚ)) (X : Table n n) : Prop :=
  ∃ w ∈ L, ∀ l, ∃ y : Fin n → ℝ, ∀ i, ∑ k, ((if X i k then 1 else 0) - p) * y k = (w l i : ℝ)

theorem list_count {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) (j : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      ∀ L : Finset (Fin j → Fin n → ℚ), (#L : ℝ) ≤ Real.exp ((j * Real.binEntropy p - ε) * n) →
        (∀ w ∈ L, LinearIndependent ℚ w ∧ ∀ l, ∑ i, w l i = 0) →
          (#{X : Table n n | Reg a a X ∧ n - (tab ℚ X).rank ≤ 1 ∧ LongRel 1 (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ + 1) X ∧ Hit p L X} : ℝ) ≤
            (#{X : Table n n | Reg a a X} : ℝ) * Real.exp (-(n * Real.binEntropy p) - ε / 2 * n) := by
  obtain ⟨δ, hδ'⟩ : ∃ δ, δ = min (1 / 4) (ε / (4 * (j + 1))) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδ']; positivity
  have hδ1 : δ < 1 / 2 := by rw [hδ']; exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ2 : δ * (j + 1) ≤ ε / 4 := by
    have : δ ≤ ε / (4 * (j + 1)) := by rw [hδ']; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨n₁, H⟩ := square_use hη hη1 hδ hδ1 (show 0 < ε / 4 by positivity) (j + 1)
  refine ⟨max n₁ 1, ?_⟩
  intro n hn p p1 p2 a ha L hL good
  have n0 : 0 < n := by omega
  have n0r : (0 : ℝ) < n := by exact_mod_cast n0
  obtain ⟨h, hh⟩ : ∃ x, x = Real.binEntropy p := ⟨_, rfl⟩
  have h1 : h ≤ 1 := hh ▸ entropy_le_one p
  have hp0 : 0 ≤ h := by rw [hh]; linarith [entropy_lower hη p1 p2]
  obtain ⟨Tt, hT⟩ : ∃ x, x = (#{X : Table n n | Reg a a X} : ℝ) := ⟨_, rfl⟩
  have Tt0 : 0 ≤ Tt := by rw [hT]; positivity
  obtain ⟨B, hB⟩ : ∃ x, x = Tt * Real.exp (-((1 - δ) * (j + 1 : ℕ) * n * h) + ε / 4 * n) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  let i₀ : Fin n := ⟨0, n0⟩
  let G : (Fin j → Fin n → ℚ) → Finset (Table n n) := fun w => univ.filter fun X => Reg a a X ∧ OneRel (Test i₀ w) X
  have each : ∀ w ∈ L, (#(G w) : ℝ) ≤ B := by
    intro w hw
    have := H n (j + 1) (by omega) le_rfl p p1 p2 a ha (Test i₀ w) (fun s _ => test_count i₀ (good w hw).1 (good w hw).2 s)
    rw [← hT, ← hh, ← hB] at this
    exact this
  have sub : ({X : Table n n | Reg a a X ∧ n - (tab ℚ X).rank ≤ 1 ∧ LongRel 1 (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ + 1) X ∧ Hit p L X} : Finset _) ⊆ L.biUnion G := by
    intro X hX
    obtain ⟨-, reg, hD, long, w, hw, hy⟩ := mem_filter.1 hX
    obtain ⟨v, vz, v1, vb, q, vq⟩ := prescribed_zeros le_rfl X reg hD long {i₀} (card_singleton _)
    have v0 := vz i₀ (mem_singleton_self _)
    refine mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨mem_univ _, reg, v, ⟨i₀, v0⟩, v1, vb, ⟨q, vq⟩, fun s _ => ⟨v, v0, v1, fun l => ?_, rfl⟩⟩⟩
    obtain ⟨y, wy⟩ := hy l
    have o := col_orth n0 ha reg wy (v := fun i => (((v i : OddQ) : ℚ) : ℝ)) (q := ((q : ℚ) : ℝ)) (by
      intro j; rw [← vq j]; push_cast; apply sum_congr rfl; intro i _; split_ifs <;> simp)
    exact_mod_cast o
  calc _ ≤ ∑ w ∈ L, (#(G w) : ℝ) := by exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _w ∈ L, B := sum_le_sum each
    _ = #L * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Real.exp ((j * h - ε) * n) * B := by rw [hh]; gcongr
    _ = Tt * Real.exp ((j * h - ε) * n + (-((1 - δ) * (j + 1 : ℕ) * n * h) + ε / 4 * n)) := by
        rw [hB, Real.exp_add ((j * h - ε) * n)]; ring
    _ ≤ _ := by
        rw [← hT, ← hh]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) Tt0
        push_cast
        have a1 : δ * (j + 1) * h ≤ ε / 4 * 1 := by gcongr
        have a2 : δ * (j + 1) * h * n ≤ ε / 4 * 1 * n := by gcongr
        linarith

end SquaresCt
