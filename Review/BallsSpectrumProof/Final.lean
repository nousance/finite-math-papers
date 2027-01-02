module

public import Review.BallsSpectrumProof.Release

@[expose] public section

/-! # The derived sets -/

noncomputable section
namespace BallsSpec
open Finset BallsRect BallsConc Filter Topology
open scoped Classical

variable {r a b : ℕ}

/-- S₀ = S, and S_{j+1} is the set of limits of sequences of distinct elements of S_j. -/
def SS (r : ℕ) : ℕ → Set ℝ
  | 0 => {x | Lim r x}
  | j + 1 => {x | ∃ u : ℕ → ℝ, Function.Injective u ∧ (∀ k, u k ∈ SS r j) ∧ Tendsto u atTop (𝓝 x)}

/-- m marks on one side and no edges. -/
def top (r m : ℕ) : ℝ := ((1 / ((r : ℝ) + 1)) ^ m + (1 / 2 ^ r) ^ m) / 2

lemma top_rep (hr : 1 ≤ r) {m : ℕ} (hm : 2 ≤ m) : RepE r (m - 1) (top r m) := by
  refine ⟨m, 0, ∅, fun i => if i.val = 0 then 1 else -1, fun _ => 1, univ, ∅, fun i => ?_, fun _ => .inl rfl,
    ⟨fun i => by simp, fun j => j.elim0⟩, .inr ⟨⟨⟨0, by omega⟩, mem_univ _, by simp⟩, ⟨1, by omega⟩, mem_univ _, by simp⟩, .inl rfl, by simp, ?_⟩
  · dsimp only; split_ifs <;> simp
  · rw [PP_price hr]
    have e : rest (∅ : Finset (Fin m × Fin 0)) univ ∅ = ∅ := rfl
    have one {S T : Finset (Fin r → ℕ)} (h : Alph S T) : compatible S T (∅ : Finset (Fin m × Fin 0)) = 1 := by
      have hS0 : (0 : ℝ) < #S := by exact_mod_cast card_pos.mpr ⟨0, h.s0⟩
      unfold compatible
      rw [filter_true_of_mem (by simp), card_product, Fintype.card_piFinset_const, Fintype.card_piFinset_const]
      push_cast; exact div_self (by positivity)
    rw [e, one (alph_A hr), one (alph_Q hr), card_A, card_Q]
    simp [top]

lemma ratios (hr : 1 ≤ r) : 0 < 1 / ((r : ℝ) + 1) ∧ 1 / ((r : ℝ) + 1) < 1 ∧ 0 < (1 : ℝ) / 2 ^ r ∧ (1 : ℝ) / 2 ^ r < 1 := by
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 : (1 : ℝ) < 2 ^ r := one_lt_pow₀ (by norm_num) (by omega)
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  · rw [div_lt_one (by positivity)]; exact h2

lemma top_anti (hr : 1 ≤ r) : StrictAnti (top r) := by
  obtain ⟨a0, a1, b0, b1⟩ := ratios hr
  intro m m' h
  unfold top
  have := pow_lt_pow_right_of_lt_one₀ a0 a1 h
  have := pow_lt_pow_right_of_lt_one₀ b0 b1 h
  linarith

lemma top_lim (hr : 1 ≤ r) : Tendsto (top r) atTop (𝓝 0) := by
  obtain ⟨a0, a1, b0, b1⟩ := ratios hr
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one a0.le a1).add (tendsto_pow_atTop_nhds_zero_of_lt_one b0.le b1)).div_const 2
  rw [add_zero, zero_div] at this; exact this

lemma distinct {x : ℝ} {v : ℕ → ℝ} (h : ∀ t, x < v t) (ht : Tendsto v atTop (𝓝 x)) :
    ∃ φ : ℕ → ℕ, Function.Injective (v ∘ φ) ∧ Tendsto (v ∘ φ) atTop (𝓝 x) := by
  have d : Tendsto (fun t => v t - x) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using ht.sub_const x, Eventually.of_forall fun t => sub_pos.mpr (h t)⟩
  obtain ⟨φ, h1, h2⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_inv_nhdsGT_zero.comp d)
  refine ⟨φ, fun s t hst => h2.injective ?_, ht.comp h1.tendsto_atTop⟩
  simp only [Function.comp] at hst ⊢; rw [hst]

lemma lim_nonneg {x : ℝ} (h : Lim r x) : 0 ≤ x := by
  obtain ⟨n, X, -, -, -, h4⟩ := h
  exact ge_of_tendsto' h4 fun k => by unfold quot; positivity

theorem spectrum (hr : 1 ≤ r) : ∀ (j : ℕ) (x : ℝ), x ∈ SS r j ↔ x = 0 ∨ Rep r j x := by
  have zero : Lim r 0 := lim_closed (fun k => rep_lim hr _ _ (top_rep hr (m := k + 2) (by omega)))
    ((top_lim hr).comp (tendsto_add_atTop_nat 2))
  have down {j : ℕ} {x : ℝ} : Rep r j x → Lim r x := fun h => by
    obtain ⟨h, -, h'⟩ := rep_iff.mp h; exact rep_lim hr _ _ h'
  intro j
  induction j with
  | zero =>
    intro x
    constructor
    · intro h
      rcases (lim_nonneg h).eq_or_lt with h0 | h0
      · exact .inl h0.symm
      · exact .inr (upper hr h0 h)
    · rintro (rfl | h)
      · exact zero
      · exact down h
  | succ j ih =>
    intro x
    constructor
    · rintro ⟨u, inj, h1, h2⟩
      have nn k : 0 ≤ u k := by
        rcases (ih _).mp (h1 k) with h | h
        · exact h.ge
        · exact lim_nonneg (down h)
      rcases (ge_of_tendsto' h2 nn).eq_or_lt with h0 | h0
      · exact .inl h0.symm
      · right
        obtain ⟨K, hK⟩ := eventually_atTop.mp (h2.eventually (lt_mem_nhds h0))
        exact adding hr (u := fun k => u (k + K)) (fun s t h => by simpa using inj h)
          (fun k => ((ih _).mp (h1 _)).resolve_left (hK _ (by omega)).ne') h0 (h2.comp (tendsto_add_atTop_nat K))
    · rintro (rfl | h)
      · exact ⟨fun k => top r (k + (j + 2)), fun s t h => by simpa using (top_anti hr).injective h,
          fun k => (ih _).mpr (.inr (rep_iff.mpr ⟨_, by omega, top_rep hr (by omega)⟩)), (top_lim hr).comp (tendsto_add_atTop_nat _)⟩
      · obtain ⟨h, h1, h2⟩ := rep_iff.mp h
        obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ h by omega)
        obtain ⟨v, v1, v2, v3⟩ := release hr h2
        obtain ⟨φ, p1, p2⟩ := distinct v2 v3
        exact ⟨v ∘ φ, p1, fun k => (ih _).mpr (.inr (rep_iff.mpr ⟨h, by omega, v1 _⟩)), p2⟩

theorem rational (hr : 1 ≤ r) {x : ℝ} (h : Lim r x) : ∃ q : ℚ, (q : ℝ) = x := by
  rcases (spectrum hr 0 x).mp h with rfl | ⟨a, b, G, σ, τ, R, C, -, -, -, -, -, -, rfl⟩
  · exact ⟨0, by simp⟩
  · unfold PP mc
    exact ⟨((_ / ((#(A r) : ℚ) ^ a * (#(Q r) : ℚ) ^ b)) + (_ / ((#(Q r) : ℚ) ^ a * (#(A r) : ℚ) ^ b))) / 2, by push_cast; rfl⟩

lemma rep_le (hr : 1 ≤ r) {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (h : Rep r j x) : x ≤ top r (j + 1) := by
  obtain ⟨a, b, G, σ, τ, R, C, -, -, -, b1, b2, h6, rfl⟩ := h
  have cards : j + 1 ≤ #R + #C := by omega
  obtain ⟨a0, a1, b0, b1⟩ := ratios hr
  rw [PP_price hr, card_A, card_Q]
  push_cast
  set p := 1 / ((r : ℝ) + 1)
  set q := (1 : ℝ) / 2 ^ r
  have c1 := compat_one (A r) (Q r) (rest G R C)
  have c2 := compat_one (Q r) (A r) (rest G R C)
  have e1 : p ^ #R * q ^ #C * compatible (A r) (Q r) (rest G R C) ≤ p ^ #R * q ^ #C := mul_le_of_le_one_right (by positivity) c1
  have e2 : q ^ #R * p ^ #C * compatible (Q r) (A r) (rest G R C) ≤ q ^ #R * p ^ #C := mul_le_of_le_one_right (by positivity) c2
  have e3 : 0 ≤ (p ^ #R - q ^ #R) * (p ^ #C - q ^ #C) := by
    rcases le_total p q with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ a0.le h _)) (sub_nonpos.mpr (pow_le_pow_left₀ a0.le h _))
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ b0.le h _)) (sub_nonneg.mpr (pow_le_pow_left₀ b0.le h _))
  have e4 : p ^ (#R + #C) ≤ p ^ (j + 1) := pow_le_pow_of_le_one a0.le a1.le cards
  have e5 : q ^ (#R + #C) ≤ q ^ (j + 1) := pow_le_pow_of_le_one b0.le b1.le cards
  rw [pow_add] at e4 e5
  unfold top
  nlinarith

theorem largest_left (hr : 1 ≤ r) {j : ℕ} (hj : 1 ≤ j) : IsGreatest (SS r j) (top r (j + 1)) := by
  refine ⟨(spectrum hr _ _).mpr (.inr (rep_iff.mpr ⟨_, le_rfl, by simpa using top_rep hr (m := j + 1) (by omega)⟩)), fun x hx => ?_⟩
  rcases (spectrum hr _ _).mp hx with rfl | h
  · obtain ⟨a0, a1, b0, b1⟩ := ratios hr
    unfold top; positivity
  · exact rep_le hr hj h

end BallsSpec
