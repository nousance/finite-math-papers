module

public import Review.BallsSpectrumProof.Rules

@[expose] public section

/-! # Every limit is a marked probability -/

noncomputable section
namespace BallsSpec
open Finset BallsRect BallsConc Filter Topology
open scoped Classical
open BallsSigns (Table signs errors Minimizing)
open BallsWeights (ball center Half)

variable {r n : ℕ}

def quot (r : ℕ) (X : Table n) : ℝ := (#(ball r X) : ℝ) / #(ball r (center n))

lemma PP_empty (hr : 1 ≤ r) {a b : ℕ} (G : Finset (Fin a × Fin b)) : PP r G ∅ ∅ = P r G := by
  rw [PP_price hr]
  have : rest G ∅ ∅ = G := by ext ⟨i, j⟩; rw [mem_rest]; simp
  rw [this]; simp [P]

lemma minimizer (X : Table n) : ∃ σ τ, Minimizing X σ τ := by
  let S : Set (Fin n → ℝ) := {σ | BallsSigns.Signs σ}
  have ne : ∃ m, ∃ σ τ, BallsSigns.Signs σ ∧ BallsSigns.Signs τ ∧ #(errors X σ τ) = m :=
    ⟨_, fun _ => 1, fun _ => 1, fun _ => .inl rfl, fun _ => .inl rfl, rfl⟩
  obtain ⟨σ, τ, h1, h2, h3⟩ := Nat.find_spec ne
  exact ⟨σ, τ, h1, h2, fun σ' τ' h1' h2' => by rw [h3]; exact Nat.find_min' ne ⟨σ', τ', h1', h2', rfl⟩⟩

lemma close (hr : 1 ≤ r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → Even n → ∀ X : Table n, Half X →
    ∀ σ τ, Minimizing X σ τ → |quot r X - P r (errors X σ τ)| ≤ C / n := by
  obtain ⟨C, c, c0, h⟩ := (BallsWeights.answer hr).1
  refine ⟨|C|, abs_nonneg _, fun n n1 ev X hX σ τ m => (h n n1 ev X hX σ τ m).trans ?_⟩
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have e1 : Real.exp (-(c * BallsWeights.matching (errors X σ τ))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]; positivity
  calc _ ≤ |C| * Real.exp (-(c * BallsWeights.matching (errors X σ τ))) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) e1

/-- The set S of possible limits. -/
def Lim (r : ℕ) (x : ℝ) : Prop := ∃ (n : ℕ → ℕ) (X : ∀ k, Table (n k)), Tendsto n atTop atTop ∧
  (∀ k, Even (n k)) ∧ (∀ k, Half (X k)) ∧ Tendsto (fun k => quot r (X k)) atTop (𝓝 x)

theorem upper (hr : 1 ≤ r) {x : ℝ} (x0 : 0 < x) (h : Lim r x) : Rep r 0 x := by
  obtain ⟨n, X, hn, ev, hX, lim⟩ := h
  choose σ τ m using fun k => minimizer (X k)
  obtain ⟨C, C0, hC⟩ := close hr
  have big (N : ℕ) : ∀ᶠ k in atTop, N ≤ n k := hn.eventually_ge_atTop N
  have l2 : Tendsto (fun k => P r (errors (X k) (σ k) (τ k))) atTop (𝓝 x) := by
    have d0 : Tendsto (fun k => quot r (X k) - P r (errors (X k) (σ k) (τ k))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_const_div_atTop_nhds_zero_nat C).comp hn)
      filter_upwards [big 1] with k hk
      exact hC _ hk (ev k) _ (hX k) _ _ (m k)
    simpa using lim.sub d0
  obtain ⟨R, K, E, h1, -, h3⟩ := compact hr (hyperfilter ℕ) (fun k => errors (X k) (σ k) (τ k)) (fun _ => ∅) (fun _ => ∅) x0
    (by simp_rw [PP_empty hr]; exact l2.mono_left Nat.hyperfilter_le_atTop)
  obtain ⟨k, ⟨p1, p2, p3, p4⟩, ⟨p6, p7⟩, p5⟩ := (h1.and ((h3 (2 * E + 1)).and
    ((big (4 * E + 1)).filter_mono Nat.hyperfilter_le_atTop))).exists
  simp only [empty_union] at p1 p2 p3 p4
  have r0 : ∀ G : Finset (Fin (n k) × Fin (n k)), rest G ∅ ∅ = G := fun G => by ext ⟨i, j⟩; rw [mem_rest]; simp
  rw [r0] at p6 p7
  have mT : Minimizing (flipT (X k)) (τ k) (σ k) := ⟨(m k).2.1, (m k).1, fun s t h1 h2 => by
    rw [errors_swp, errors_swp, swp, swp, card_map, card_map]; exact (m k).2.2 t s h2 h1⟩
  obtain ⟨σ', s1, s2, s3, s4⟩ := rebalance (hX k) (m k) p3 p4 p6 (by omega)
  obtain ⟨τ', t1, t2, t3, t4⟩ := rebalance (half_flip (hX k)) mT (R := K k) (C := R k) p2
    (by rw [errors_swp, ← swp_rest, swp, card_map]; exact p4) (by rw [errors_swp]; simp_rw [swp_dR]; exact p7) (by omega)
  have same : rest (errors (X k) σ' τ') (R k) (K k) = rest (errors (X k) (σ k) (τ k)) (R k) (K k) := by
    ext ⟨i, j⟩; rw [mem_rest, mem_rest]
    refine and_congr_left fun ⟨h1, h2⟩ => ?_
    unfold errors; rw [mem_filter, mem_filter]; simp only [s2 i h1, t2 j h2]
  refine ⟨n k, n k, errors (X k) σ' τ', σ', τ', R k, K k, s1, t1, ⟨fun i => ?_, fun j => ?_⟩, s4, t4, Nat.zero_le _, ?_⟩
  · have := err_col (half_flip (hX k)) t1 s1 i
    rw [errors_swp, t3, zero_div] at this; simp_rw [mem_swp] at this; exact this
  · rw [err_col (hX k) s1 t1, s3, zero_div]
  · rw [← p1, PP_price hr, PP_price hr, same]

end BallsSpec
