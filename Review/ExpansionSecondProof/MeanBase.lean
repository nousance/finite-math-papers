module

public import Review.ExpansionSecondProof.ExtraMain
public import Mathlib.Algebra.Module.LinearMap.DivisionRing

@[expose] public section

/-! # Sign words in the span of the rows: counting and rank -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function Matrix Filter Topology
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight exchange)

variable {m n r : ℕ}

/-! ## Means and fresh rows -/

/-- The mean of a function. -/
def mean {Ω : Type} [Fintype Ω] (p f : Ω → ℝ) : ℝ := ∑ x, p x * f x

/-- A joint event on one coordinate and the others. -/
theorem mass_insert {R : Type} [Fintype R] (p : R → ℝ) (i : Fin (m+1)) (G : (Fin m → R) → R → Prop) :
    mass (weight fun _ : Fin (m+1) => p) (fun A => G (fun a => A (i.succAbove a)) (A i)) =
      ∑ B, weight (fun _ : Fin m => p) B * mass p (G B) := by
  unfold mass
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => R) i)
    (fun A => if G (fun a => A (i.succAbove a)) (A i) then weight (fun _ : Fin (m+1) => p) A else 0),
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have h₁ : (fun a => Fin.insertNthEquiv (fun _ => R) i (r, B) (i.succAbove a)) = B := by
    funext a; simp [Fin.insertNthEquiv]
  have h₀ : Fin.insertNthEquiv (fun _ => R) i (r, B) i = r := by simp [Fin.insertNthEquiv]
  have h₂ : weight (fun _ : Fin (m+1) => p) (Fin.insertNthEquiv (fun _ => R) i (r, B)) =
      p r * weight (fun _ : Fin m => p) B := by
    unfold weight
    rw [Fin.prod_univ_succAbove _ i]
    simp [Fin.insertNthEquiv]
  rw [h₁, h₀, h₂]
  split
  · ring
  · rw [mul_zero]

theorem card_le_mass {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {c : ℝ} (E : Ω → Prop)
    (h : ∀ x, E x → c ≤ p x) : c * ((univ.filter E).card : ℝ) ≤ mass p E := by
  have h₁ : mass p E = ∑ x ∈ univ.filter E, p x := by unfold mass; rw [sum_filter]
  rw [h₁, mul_comm, ← nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun x hx => h x (mem_filter.mp hx).2

/-- The rows other than the last. -/
def ini (M : Fin (m+1) → Fin n → Fin 3) : Fin m → Fin n → Fin 3 :=
  fun a => M ((Fin.last m).succAbove a)

/-- The mean number of allowed words, tested by a fresh last row. -/
theorem mean_count {l : Fin 3 → ℝ} (hl : Law l) {c : ℝ}
    (G : (Fin m → Fin n → Fin 3) → (Fin n → Fin 3) → Prop)
    (h : ∀ A y, G A y → c ≤ weight (fun _ : Fin n => l) y) :
    c * mean (weight fun _ : Fin m => weight fun _ : Fin n => l)
      (fun A => ((univ.filter (G A)).card : ℝ)) ≤
      mass (weight fun _ : Fin (m+1) => weight fun _ : Fin n => l)
        (fun M => G (ini M) (M (Fin.last m))) := by
  have hlaw := Law.weight (ι := Fin m) fun _ => Law.weight (ι := Fin n) fun _ => hl
  refine le_trans ?_ (le_of_eq (mass_insert (weight fun _ : Fin n => l) (Fin.last m) G).symm)
  unfold mean
  rw [mul_sum]
  refine sum_le_sum fun A _ => ?_
  calc _ = weight (fun _ : Fin m => weight fun _ : Fin n => l) A *
        (c * ((univ.filter (G A)).card : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (card_le_mass (G A) (h A)) (hlaw.nonneg A)

/-- The least mass of a sign word. -/
theorem weight_sign_ge {ρ δ w : ℝ} (hW : Win w ρ δ) (hw : w ≤ 1/1000) {y : Fin n → Fin 3}
    (hy : ∀ j, y j ≠ 0) : (1/2 - 2*w)^n ≤ weight (fun _ : Fin n => entry3 ρ δ) y := by
  have hlow (a : Fin 3) (ha : a ≠ 0) : 1/2 - 2*w ≤ entry3 ρ δ a := by
    obtain ⟨h₁, h₂, h₃⟩ := hW
    have h₄ := abs_le.mp h₃
    fin_cases a
    · exact absurd rfl ha
    · change _ ≤ (1-ρ)*(1/2+δ); nlinarith
    · change _ ≤ (1-ρ)*(1/2-δ); nlinarith
  unfold weight
  calc (1/2 - 2*w)^n = ∏ _j : Fin n, (1/2 - 2*w) := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by linarith) fun j _ => hlow _ (hy j)

/-! ## Rank -/

theorem inSpan_mem {A : Fin r → Fin n → Fin 3} {y : Fin n → Fin 3} : InSpan A y ↔
    (fun j => (letter3 (y j) : ℝ)) ∈
      Submodule.span ℝ (Set.range ((rowMat A).map (Int.castRingHom ℝ)).row) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun c => ?_
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  rw [Finset.sum_apply]
  rfl

theorem rk_span (A : Fin r → Fin n → Fin 3) : rk A =
    Module.finrank ℝ (Submodule.span ℝ (Set.range ((rowMat A).map (Int.castRingHom ℝ)).row)) := by
  unfold rk
  exact rank_eq_finrank_span_row _

/-- A row in the span of the others does not raise the rank. -/
theorem rk_ini {M : Fin (m+1) → Fin n → Fin 3} (h : InSpan (ini M) (M (Fin.last m))) :
    rk M ≤ rk (ini M) := by
  rw [rk_span, rk_span]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  rcases Fin.eq_self_or_eq_succAbove (Fin.last m) k with rfl | ⟨a, rfl⟩
  · exact inSpan_mem.mp h
  · exact Submodule.subset_span ⟨a, rfl⟩

theorem rk_lt_rows {A : Fin r → Fin n → Fin 3} : rk A < r ↔ ∃ z, z ≠ 0 ∧ Rel (flip3 A) z := by
  rw [← rk_flip]; exact rk_lt_iff

theorem rk_le_rows (A : Fin r → Fin n → Fin 3) : rk A ≤ r :=
  (rank_le_card_height _).trans_eq (by simp)

/-- At full row rank a column relation determines the span. -/
theorem inSpan_iff_of_rel {A : Fin m → Fin (m+1) → Fin 3} (hA : ¬ rk A < m) {z : Fin (m+1) → ℤ}
    (hz : z ≠ 0) (h : Rel A z) (y : Fin (m+1) → Fin 3) : InSpan A y ↔ dot3 z y = 0 := by
  let φ : (Fin (m+1) → ℝ) →ₗ[ℝ] ℝ := ∑ j, (z j : ℝ) • LinearMap.proj j
  have hφ (v : Fin (m+1) → ℝ) : φ v = ∑ j, (z j : ℝ) * v j := by
    simp [φ, LinearMap.sum_apply]
  have hφy (y : Fin (m+1) → Fin 3) : φ (fun j => (letter3 (y j) : ℝ)) = (dot3 z y : ℤ) := by
    rw [hφ]; unfold dot3; push_cast; rfl
  set U := Submodule.span ℝ (Set.range ((rowMat A).map (Int.castRingHom ℝ)).row) with hU
  have hUφ : U ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine LinearMap.mem_ker.mpr ?_
    have := hφy (A i)
    rw [h i, Int.cast_zero] at this
    exact this
  have hker : Module.finrank ℝ (LinearMap.ker φ) = m := by
    have h₁ := LinearMap.finrank_range_add_finrank_ker φ
    have h₂ : LinearMap.range φ = ⊤ := by
      refine LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr fun h0 => hz (funext fun j => ?_))
      have h₃ := congrArg (fun f => f (Pi.single j 1)) h0
      simp only [LinearMap.zero_apply] at h₃
      rw [hφ, sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, mul_zero])
        (fun h => absurd (mem_univ _) h), Pi.single_eq_same, mul_one] at h₃
      exact_mod_cast h₃
    rw [h₂, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h₁
    omega
  have hfin : Module.finrank ℝ U = m := by
    have h₁ : rk A = m := le_antisymm (rk_le_rows A) (not_lt.mp hA)
    exact (rk_span A).symm.trans h₁
  have hEq : U = LinearMap.ker φ := Submodule.eq_of_le_of_finrank_eq hUφ (hfin.trans hker.symm)
  rw [inSpan_mem, ← hU, hEq, LinearMap.mem_ker, hφy]
  exact Int.cast_eq_zero

/-! ## Sign words -/

theorem card_sign (E : (Fin n → Fin 3) → Prop) :
    ((univ.filter fun y : Fin n → Fin 3 => (∀ j, y j ≠ 0) ∧ E y).card : ℝ) =
      2^n * mass (weight fun _ : Fin n => entry3 0 0) E := by
  rw [fair_mass, Fintype.card_fin]
  have h : (univ.filter fun b : Fin n → Bool => E fun i => sg (b i)).card =
      (univ.filter fun y : Fin n → Fin 3 => (∀ j, y j ≠ 0) ∧ E y).card := by
    refine card_bij (fun b _ i => sg (b i)) (fun b hb => ?_) (fun b _ b' _ h => ?_) fun y hy => ?_
    · refine mem_filter.mpr ⟨mem_univ _, fun j => ?_, (mem_filter.mp hb).2⟩
      exact (by decide : ∀ b, sg b ≠ 0) (b j)
    · funext i
      exact (by decide : Injective sg) (congrFun h i)
    · obtain ⟨h₁, h₂⟩ := (mem_filter.mp hy).2
      have h₃ : (fun i => sg (decide (y i = 1))) = y := by
        funext i
        have := h₁ i
        revert this
        generalize y i = a
        fin_cases a <;> simp [sg]
      exact ⟨fun i => decide (y i = 1), mem_filter.mpr ⟨mem_univ _, by rw [h₃]; exact h₂⟩, h₃⟩
  rw [← h]
  have : (2:ℝ)^n * (1/2)^n = 1 := by rw [← mul_pow]; norm_num
  linear_combination -(((univ.filter fun b : Fin n → Bool => E fun i => sg (b i)).card : ℝ)) * this

/-- The sign words in the span. -/
def signs (A : Fin r → Fin n → Fin 3) : Finset (Fin n → Fin 3) :=
  univ.filter fun y => (∀ j, y j ≠ 0) ∧ InSpan A y

theorem card_signs_le (A : Fin r → Fin n → Fin 3) : ((signs A).card : ℝ) ≤ 2^n := by
  unfold signs
  rw [card_sign]
  exact mul_le_of_le_one_right (by positivity)
    (mass_le_one (Law.weight fun _ => law3 le_rfl (by norm_num) (by norm_num)) _)

/-- The share of the sign words that satisfy a pair or a signed four. -/
def share (q : Lab n) : ℝ := if q.1.card = 2 then 1/2 else 3/8

theorem share_nonneg (q : Lab n) : 0 ≤ share q := by unfold share; split <;> norm_num
theorem share_le (q : Lab n) : share q ≤ 1 := by unfold share; split <;> norm_num

theorem mass_share {q : Lab n} (hq : q ∈ Q n 2 ∪ Q n 4) :
    mass (weight fun _ : Fin n => entry3 0 0) (fun y => dot3 (lv q) y = 0) = share q := by
  have hl : Law (entry3 0 0) := law3 le_rfl (by norm_num) (by norm_num)
  rcases mem_union.mp hq with hq | hq
  · have h2 := (mem_Q.mp hq).1
    have hT : q.2.card ≤ 2 := h2 ▸ card_le_card (Q_sub hq)
    unfold lv share
    rw [mass_sv hl (Q_sub hq), h2, ite_eq_left rfl, vk_fair]
    generalize q.2.card = j at hT
    have : (univ.filter fun b : Fin 2 → Bool =>
        ∑ i : Fin 2, (if (i:ℕ) < j then -1 else 1) * bv (b i) = 0).card = 2 := by
      interval_cases j <;> decide
    rw [this]; norm_num
  · have h4 := (mem_Q.mp hq).1
    have hT : q.2.card ≤ 4 := h4 ▸ card_le_card (Q_sub hq)
    unfold lv share
    rw [mass_sv hl (Q_sub hq), h4, ite_eq_right (by norm_num), vk_fair]
    generalize q.2.card = j at hT
    have : (univ.filter fun b : Fin 4 → Bool =>
        ∑ i : Fin 4, (if (i:ℕ) < j then -1 else 1) * bv (b i) = 0).card = 6 := by
      interval_cases j <;> decide
    rw [this]; norm_num

theorem lv_ne_zero' {q : Lab n} (hq : q ∈ Q n 2 ∪ Q n 4) : lv q ≠ 0 := by
  rcases mem_union.mp hq with h | h
  · exact lv_ne_zero (by norm_num) h
  · exact lv_ne_zero (by norm_num) h

/-- The number of sign words in a hyperplane given by a pair or a signed four. -/
theorem card_signs_rel {A : Fin m → Fin (m+1) → Fin 3} (hA : ¬ rk A < m) {q : Lab (m+1)}
    (hq : q ∈ Q (m+1) 2 ∪ Q (m+1) 4) (h : Rel A (lv q)) :
    ((signs A).card : ℝ) = 2^(m+1) * share q := by
  unfold signs
  rw [card_sign, ← mass_share hq]
  congr 1
  exact mass_congr fun y => inSpan_iff_of_rel hA (lv_ne_zero' hq) h y

end FiniteMath.SecondTerm
end
