module

public import Review.MarginGainProof.SparseGain

@[expose] public section

/-! # Changing two rows -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood Module
open scoped Classical

variable {n : ℕ}

/-- The transposed table. -/
def flip (X : Table n n) : Table n n := fun i j => X j i

/-- The value of an entry. -/
def ent (X : Table n n) (i j : Fin n) : ℝ := if X i j then 1 else 0

lemma ent_row {a c : ℕ} {X : Table n n} (reg : Reg a c X) (i : Fin n) : ∑ j, ent X i j = a := by
  rw [← reg.1 i]; push_cast; apply sum_congr rfl; intro j _; unfold ent; cases X i j <;> simp

lemma ent_col {a c : ℕ} {X : Table n n} (reg : Reg a c X) (j : Fin n) : ∑ i, ent X i j = c := by
  rw [← reg.2 j]; push_cast; apply sum_congr rfl; intro i _; unfold ent; cases X i j <;> simp

/-- Two tables of the same rank that differ in two rows by opposite sparse vectors. -/
theorem two_originals {a : ℕ} {p τ : ℝ} (hn : 0 < n) (a0 : 0 < a) (ha : (a : ℝ) = p * n) {X Y : Table n n}
    (rX : Reg a a X) (rY : Reg a a Y) (rk : (tab ℝ X).rank = (tab ℝ Y).rank) {i i' : Fin n} (ne : i ≠ i') {w : Fin n → ℝ}
    (hd : ∀ r j, ent X r j = ent Y r j + (if r = i then 1 else if r = i' then -1 else 0) * w j) (w0 : w ≠ 0)
    (wt : ∀ j, w j = -1 ∨ w j = 0 ∨ w j = 1) (wc : (#{j | w j ≠ 0} : ℝ) ≤ τ * n) (two : 2 ≤ τ * n) :
    SparseCol τ p Y ∨ SparseCol τ p (flip Y) := by
  have a0r : (0 : ℝ) < a := by exact_mod_cast a0
  obtain ⟨u, hu⟩ : ∃ u : Fin n → ℝ, u = fun r => if r = i then 1 else if r = i' then -1 else 0 := ⟨_, rfl⟩
  have hd' : ∀ r j, ent X r j = ent Y r j + u r * w j := by rw [hu]; exact hd
  by_cases hc : ∃ y : Fin n → ℝ, ∀ r, ∑ j, (ent Y r j - p) * y j = u r
  · left
    obtain ⟨y, hy⟩ := hc
    refine ⟨u, y, ?_, ?_, ?_, hy⟩
    · intro h; have := congrFun h i; rw [hu] at this; simp at this
    · intro r; rw [hu]; dsimp only; split_ifs <;> simp
    · refine le_trans ?_ two
      have : (univ.filter fun r => u r ≠ 0) ⊆ {i, i'} := by
        intro r hr
        have := (mem_filter.1 hr).2
        rw [hu] at this
        by_contra h
        simp only [mem_insert, mem_singleton, not_or] at h
        simp [h.1, h.2] at this
      have := (card_le_card this).trans card_le_two
      exact_mod_cast this
  right
  have mul : ∀ (Z : Table n n) (x : Fin n → ℝ) r, ((tab ℝ Z).mulVecLin x) r = ∑ j, ent Z r j * x j := fun Z x r => rfl
  have sum0 : ∀ {Z : Table n n}, Reg a a Z → ∀ x : Fin n → ℝ, (∀ r, ∑ j, ent Z r j * x j = 0) → ∑ j, x j = 0 := by
    intro Z rZ x hx
    have : (a : ℝ) * ∑ j, x j = 0 := by
      calc _ = ∑ j, ∑ r, ent Z r j * x j := by rw [mul_sum]; apply sum_congr rfl; intro j _; rw [← sum_mul, ent_col rZ]
        _ = 0 := by rw [sum_comm]; exact sum_eq_zero fun r _ => hx r
    exact (mul_eq_zero.1 this).resolve_left a0r.ne'
  have inc : ∀ x : Fin n → ℝ, (∀ r, ∑ j, ent X r j * x j = 0) → ∑ j, w j * x j = 0 ∧ ∀ r, ∑ j, ent Y r j * x j = 0 := by
    intro x hx
    have s0 := sum0 rX x hx
    have e : ∀ r, ∑ j, ent Y r j * x j + u r * ∑ j, w j * x j = 0 := by
      intro r; rw [← hx r, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro j _; rw [hd']; ring
    have z : ∑ j, w j * x j = 0 := by
      by_contra h
      apply hc
      obtain ⟨t, ht⟩ : ∃ t, t = ∑ j, w j * x j := ⟨_, rfl⟩
      rw [← ht] at h e
      refine ⟨fun j => -(t⁻¹ * x j), fun r => ?_⟩
      have e1 : ∑ j, (ent Y r j - p) * -(t⁻¹ * x j) = -t⁻¹ * (∑ j, ent Y r j * x j) + t⁻¹ * p * ∑ j, x j := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro j _; ring
      rw [e1, s0, mul_zero, add_zero]
      have := e r
      have h2 : ∑ j, ent Y r j * x j = -(u r * t) := by linarith
      rw [h2]; field_simp
    refine ⟨z, fun r => ?_⟩
    have := e r; rw [z, mul_zero, add_zero] at this; exact this
  have kle : LinearMap.ker (tab ℝ X).mulVecLin ≤ LinearMap.ker (tab ℝ Y).mulVecLin := by
    intro x hx
    have h := (inc x fun r => congrFun (LinearMap.mem_ker.1 hx) r).2
    exact LinearMap.mem_ker.2 (funext h)
  have keq : LinearMap.ker (tab ℝ X).mulVecLin = LinearMap.ker (tab ℝ Y).mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq kle
    have h1 := (tab ℝ X).mulVecLin.finrank_range_add_finrank_ker
    have h2 := (tab ℝ Y).mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin] at h1 h2
    omega
  -- w is a combination of the rows of Y
  let L : Fin n → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun r => ∑ j, ent Y r j • LinearMap.proj j
  let W : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ j, w j • LinearMap.proj j
  have Lv : ∀ r x, L r x = ∑ j, ent Y r j * x j := by intro r x; simp [L, LinearMap.sum_apply]
  have Wv : ∀ x, W x = ∑ j, w j * x j := by intro x; simp [W, LinearMap.sum_apply]
  have sp : W ∈ Submodule.span ℝ (Set.range L) := by
    apply mem_span_of_iInf_ker_le_ker
    intro x hx
    rw [Submodule.mem_iInf] at hx
    have h1 : x ∈ LinearMap.ker (tab ℝ X).mulVecLin := by
      rw [keq]; apply LinearMap.mem_ker.2; funext r
      have := LinearMap.mem_ker.1 (hx r); rw [Lv] at this; exact this
    rw [LinearMap.mem_ker, Wv]
    exact (inc x fun r => congrFun (LinearMap.mem_ker.1 h1) r).1
  obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 sp
  have cw : ∀ j, ∑ r, c r * ent Y r j = w j := by
    intro j
    have := congrArg (fun f => f (Pi.single j 1)) hc'
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Lv, Wv, smul_eq_mul] at this
    simpa [Pi.single_apply] using this
  have ws : ∑ j, w j = 0 := by
    have h1 := ent_row rX i
    simp only [hd'] at h1
    rw [sum_add_distrib, ent_row rY, ← mul_sum] at h1
    have : u i = 1 := by rw [hu]; simp
    rw [this] at h1; linarith
  have cs : ∑ r, c r = 0 := by
    have : (∑ r, c r) * a = 0 := by
      rw [← ws, sum_mul]
      simp only [← cw]
      rw [sum_comm]; apply sum_congr rfl; intro r _; rw [← mul_sum, ent_row rY]
    exact (mul_eq_zero.1 this).resolve_right a0r.ne'
  refine ⟨w, c, w0, wt, wc, fun j => ?_⟩
  show ∑ r, (ent Y r j - p) * c r = w j
  calc _ = ∑ r, c r * ent Y r j - p * ∑ r, c r := by rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro r _; ring
    _ = _ := by rw [cs, mul_zero, sub_zero, cw]

end MarginGain
