module

public import Review.SquaresPatternsProof.Rows

@[expose] public section

/-! # Different subsets have different sums -/

noncomputable section
namespace SquaresCt
open Finset MarginCost MarginLowRank MarginGood MarginGain Module MarginMatch
open scoped Classical

/-- A vector orthogonal to the constants and to a lies in the column space. -/
lemma col_space {n a : ℕ} {p : ℝ} (hn : 2 ≤ n) (ha : (a : ℝ) = p * n) {X : Table n n} (reg : MarginLowRank.Answer.Regular a a X) (hX : Core p X)
    {u : Fin n → ℤ} (hu : SquaresLn.Rel X u) {w : Fin n → ℝ} (w1 : ∑ i, w i = 0) (w2 : ∑ i, w i * u i = 0) :
    w ∈ Submodule.span ℝ (Set.range fun k i => (if X i k then (1 : ℝ) else 0) - p) := by
  by_contra hw
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_notMem hw
  obtain ⟨x, hx⟩ : ∃ x : Fin n → ℝ, ∀ v, f v = ∑ j, v j * x j := by
    refine ⟨fun j => f (Pi.single j 1), fun v => ?_⟩
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have nr : (n : ℝ) ≠ 0 := by have : 0 < n := by omega
                              positivity
  have hp : (a : ℝ) / n = p := by rw [ha]; field_simp
  have k : SquaresLn.Ker a X x := by
    intro k
    have : f (fun i => (if X i k then (1 : ℝ) else 0) - p) = 0 := hf (Submodule.subset_span ⟨k, rfl⟩)
    rw [hx] at this
    rw [← this, hp]
    exact sum_congr rfl fun l _ => mul_comm _ _
  obtain ⟨s, t, hst⟩ := (SquaresLn.ker_span hn reg (core_good (by omega) ha hX) hu x).1 k
  apply f0
  rw [hx]
  calc ∑ j, w j * x j = s * ∑ j, w j + t * ∑ j, w j * u j := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by rw [hst]; ring
    _ = 0 := by rw [w1, w2]; ring

/-- Two different subsets of the first k entries with the same size and the same sum. -/
def Clash {n : ℕ} (k : ℕ) (u : Fin n → ℤ) : Prop :=
  ∃ S S' : Finset (Fin n), (∀ i ∈ S, (i : ℕ) < k) ∧ (∀ i ∈ S', (i : ℕ) < k) ∧ #S = #S' ∧ S ≠ S' ∧ ∑ i ∈ S, u i = ∑ i ∈ S', u i

theorem sums_rare {η α : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hα : 0 < α) (hα1 : α * Real.log 3 < Real.binEntropy η) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      prob n a (fun X => Core p X ∧ ∃ u, SquaresLn.Rel X u ∧ Clash ⌊α * n⌋₊ u) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) := by
  obtain ⟨c, c0, n₁, H⟩ := list_columns hη hη1 (show 0 < Real.binEntropy η - α * Real.log 3 by linarith) 1
  refine ⟨c, c0, max n₁ 2, fun n hn p p1 p2 a ha => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊α * n⌋₊ := ⟨_, rfl⟩
  rw [← hk]
  have k1 : (k : ℝ) ≤ α * n := hk ▸ Nat.floor_le (by positivity)
  let g : (Fin k → SignType) → (Fin 1 → Fin n → ℚ) := fun s _ i => if h : (i : ℕ) < k then ((s ⟨i, h⟩ : ℤ) : ℚ) else 0
  let L : Finset (Fin 1 → Fin n → ℚ) := (univ.image g).filter fun w => LinearIndependent ℚ w ∧ ∀ l, ∑ i, w l i = 0
  have l3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have cL : (#L : ℝ) ≤ Real.exp ((((1 : ℕ) : ℝ) * Real.binEntropy p - (Real.binEntropy η - α * Real.log 3)) * n) := by
    calc (#L : ℝ) ≤ ((3 ^ k : ℕ) : ℝ) := by
          refine Nat.cast_le.2 ((card_filter_le _ _).trans (card_image_le.trans (le_of_eq ?_)))
          rw [card_univ, Fintype.card_fun, Fintype.card_fin]; rfl
      _ = Real.exp (k * Real.log 3) := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]; push_cast; rfl
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          have h1 := entropy_mono hη hη1 p1 p2
          have h2 : (k : ℝ) * Real.log 3 ≤ α * n * Real.log 3 := by gcongr
          have h3 : Real.binEntropy η * n ≤ Real.binEntropy p * n := by gcongr
          push_cast; linarith
  refine le_trans (MarginPairs.pr_mono fun X reg hX => ?_) (H n (by omega) p p1 p2 a ha L cL fun w hw => (mem_filter.1 hw).2)
  obtain ⟨core, u, hu, S, S', h1, h2, h3, h4, h5⟩ := hX
  let s : Fin k → SignType := fun j => if ∃ i ∈ S \ S', (i : ℕ) = j then 1 else if ∃ i ∈ S' \ S, (i : ℕ) = j then -1 else 0
  have val : ∀ i : Fin n, g s 0 i = (if i ∈ S then (1 : ℚ) else 0) - if i ∈ S' then 1 else 0 := by
    intro i
    have ex : ∀ A : Finset (Fin n), (∃ i' ∈ A, (i' : ℕ) = i) ↔ i ∈ A := fun A =>
      ⟨fun ⟨i', h, e⟩ => by rwa [← Fin.ext e], fun h => ⟨i, h, rfl⟩⟩
    by_cases hi : (i : ℕ) < k
    · have : g s 0 i = ((s ⟨i, hi⟩ : ℤ) : ℚ) := dite_eq_left hi
      rw [this]
      simp only [s, ex]
      simp only [mem_sdiff]
      by_cases a1 : i ∈ S <;> by_cases a2 : i ∈ S' <;> simp [a1, a2]
    · have : g s 0 i = 0 := dite_eq_right hi
      rw [this, ite_eq_right fun h => hi (h1 i h), ite_eq_right fun h => hi (h2 i h), sub_zero]
  have sum0 : ∑ i, g s 0 i = 0 := by
    simp only [val, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one, h3, sub_self]
  have ne : g s 0 ≠ 0 := by
    intro h
    apply h4; ext i
    have := congrFun h i
    rw [val] at this
    by_cases a1 : i ∈ S <;> by_cases a2 : i ∈ S' <;> simp [a1, a2] at this ⊢
  refine ⟨core, g s, mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), ?_, fun l => by rw [Subsingleton.elim l 0]; exact sum0⟩, fun l => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc l
    rw [Subsingleton.elim l 0]
    rw [Fin.sum_univ_one] at hc
    exact (smul_eq_zero.1 hc).resolve_right ne
  · rw [Subsingleton.elim l 0]
    refine col_space (by omega) ha reg core hu ?_ ?_
    · exact_mod_cast sum0
    · have r : ∀ A : Finset (Fin n), ∑ i, (((if i ∈ A then (1 : ℚ) else 0) : ℚ) : ℝ) * u i = ((∑ i ∈ A, u i : ℤ) : ℝ) := by
        intro A
        simp only [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
        push_cast; rfl
      simp only [val, Rat.cast_sub, sub_mul, sum_sub_distrib, r, h5, sub_self]

end SquaresCt
