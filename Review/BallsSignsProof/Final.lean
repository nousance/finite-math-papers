module

public import Review.BallsSignsProof.Record
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Theorem 2.1: the sum over the records. -/

noncomputable section
namespace BallsSigns
open Finset Matrix Module
open scoped Classical

/-- Polynomial factors are absorbed. -/
theorem absorb (k : ℕ) {q : ℝ} (q0 : 0 < q) (q1 : q < 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, (n : ℝ) ^ k * q ^ (n / 32) ≤ C * Real.exp (-(c * n)) := by
  set l := -Real.log q with hl
  have l0 : 0 < l := by have := Real.log_neg q0 q1; linarith
  refine ⟨(64 / l) ^ k * k.factorial * q⁻¹, l / 64, by positivity, by positivity, fun n => ?_⟩
  have h1 : (n : ℝ) ^ k ≤ (64 / l) ^ k * k.factorial * Real.exp (l / 64 * n) := by
    have h := Real.pow_div_factorial_le_exp (l / 64 * n) (by positivity) k
    rw [div_le_iff₀ (by positivity)] at h
    calc (n : ℝ) ^ k = (64 / l) ^ k * (l / 64 * n) ^ k := by
          rw [← mul_pow]; congr 1; field_simp
      _ ≤ (64 / l) ^ k * (Real.exp (l / 64 * n) * k.factorial) := by gcongr
      _ = _ := by ring
  have h2 : q ^ (n / 32) ≤ q⁻¹ * Real.exp (-(l / 32 * n)) := by
    have e : q = Real.exp (-l) := by rw [hl, neg_neg, Real.exp_log q0]
    have e1 : q ^ (n / 32) = Real.exp (-l * (n / 32 : ℕ)) := by
      conv_lhs => rw [e]
      rw [← Real.exp_nat_mul]; congr 1; ring
    have e2 : q⁻¹ = Real.exp l := by rw [e, ← Real.exp_neg, neg_neg]
    rw [e1, e2, ← Real.exp_add, Real.exp_le_exp]
    have : (n : ℝ) ≤ 32 * (n / 32 : ℕ) + 32 := by exact_mod_cast (show n ≤ 32 * (n / 32) + 32 by omega)
    nlinarith
  calc (n : ℝ) ^ k * q ^ (n / 32) ≤ ((64 / l) ^ k * k.factorial * Real.exp (l / 64 * n)) *
        (q⁻¹ * Real.exp (-(l / 32 * n))) := by gcongr
    _ = (64 / l) ^ k * k.factorial * q⁻¹ * (Real.exp (l / 64 * n) * Real.exp (-(l / 32 * n))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem row_basis {κ ι : Type} [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ) {t : ℕ} (h : M.rank = t) :
    ∃ I : Fin t → κ, (M.submatrix I id).rank = t ∧ ∃ C : Matrix κ (Fin t) ℝ, M = C * M.submatrix I id := by
  obtain ⟨κ', a, inj, span, ind⟩ := exists_linearIndependent' ℝ M.row
  have : Fintype κ' := Fintype.ofInjective a inj
  have card : Fintype.card κ' = t := by
    rw [← finrank_span_eq_card ind, span, finrank_span_range_row, h]
  obtain ⟨e⟩ := Fintype.card_eq.mp (card.trans (Fintype.card_fin t).symm)
  have ind' : LinearIndependent ℝ (M.submatrix (a ∘ e.symm) id).row := ind.comp _ e.symm.injective
  have span' : Submodule.span ℝ (Set.range (M.submatrix (a ∘ e.symm) id).row) = Submodule.span ℝ (Set.range M.row) := by
    rw [← span]; congr 1
    exact e.symm.surjective.range_comp (M.row ∘ a)
  refine ⟨a ∘ e.symm, ?_, ?_⟩
  · have := ind'.rank_matrix; simpa using this
  · have mem : ∀ i, ∃ c : Fin t → ℝ, ∑ k, c k • (M.submatrix (a ∘ e.symm) id).row k = M.row i := by
      intro i
      rw [← Submodule.mem_span_range_iff_exists_fun, span']
      exact Submodule.subset_span ⟨i, rfl⟩
    choose c hc using mem
    refine ⟨Matrix.of c, ?_⟩
    ext i j
    have := congrFun (hc i) j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_apply] at this
    exact this.symm

theorem frame {n t : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (h : D.rank = t) :
    ∃ I J : Fin t → Fin n, IsUnit (D.submatrix I J).det ∧
      ∀ i j, D i j = (fun a => D i (J a)) ⬝ᵥ (D.submatrix I J)⁻¹ *ᵥ (fun a => D (I a) j) := by
  obtain ⟨I, hI, C, hC⟩ := row_basis D h
  obtain ⟨J, hJ, -⟩ := row_basis (D.submatrix I id)ᵀ (by rw [rank_transpose, hI])
  have unit : IsUnit (D.submatrix I J).det := by
    have li : LinearIndependent ℝ (D.submatrix I J).row := by
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
      have e : (D.submatrix I J).rank = t := by rw [← rank_transpose]; exact hJ
      exact e.symm.trans (finrank_span_range_row _).symm
    exact (isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp li)
  refine ⟨I, J, unit, fun i j => ?_⟩
  have e : D.submatrix id J = C * D.submatrix I J := by
    conv_lhs => rw [hC]
    rfl
  have f : D = D.submatrix id J * ((D.submatrix I J)⁻¹ * D.submatrix I id) := by
    rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc (D.submatrix I J), mul_nonsing_inv _ unit, Matrix.one_mul]
    exact hC
  have := congrFun (congrFun f i) j
  rw [this, Matrix.mul_apply]
  simp [dotProduct, mulVec, Matrix.mul_apply]

/-- The exceptional differences, as a finite set. -/
def exceptions {n : ℕ} (t : ℕ) (S : Fin n → Fin n → ℝ) (σ₀ τ₀ : Fin n → ℝ) : Finset (Matrix (Fin n) (Fin n) ℝ) :=
  (Fintype.piFinset fun i => Fintype.piFinset fun j => {0, S i j}).filter fun D =>
    Matrix.rank D = t ∧ ∃ i j, D i j ≠ 0 ∧ σ₀ i * τ₀ j ≠ S i j

theorem count {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) {S : Fin n → Fin n → ℝ} (hS : ∀ i j, Sgn (S i j))
    {σ₀ τ₀ : Fin n → ℝ} (hσ₀ : ∀ i, Sgn (σ₀ i)) (hτ₀ : ∀ i, Sgn (τ₀ i))
    (rowmin : ∀ i, 2 * #(disRow S σ₀ τ₀ i) ≤ n) (colmin : ∀ j, 2 * #(disCol S σ₀ τ₀ j) ≤ n)
    (least : ∀ σ τ : Fin n → ℝ, (∀ i, Sgn (σ i)) → (∀ i, Sgn (τ i)) → #(dis S σ₀ τ₀) ≤ #(dis S σ τ)) {K : ℕ}
    (hK : K = (t + 1) * 2 ^ t) :
    (#(exceptions t S σ₀ τ₀) : ℝ) ≤ (n ^ t * (n ^ t * ((3 ^ t) ^ t * (n * 2 ^ 3 ^ t))) : ℕ) *
      (4 * n * K * ((K : ℝ) ^ n * (1 - 1 / (K : ℝ)) ^ (n / 32))) := by
  set 𝒟 := exceptions t S σ₀ τ₀ with h𝒟
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have ex : ∀ D : Matrix (Fin n) (Fin n) ℝ, ∃ (I J : Fin t → Fin n) (j₀ : Fin n), D ∈ 𝒟 →
      IsUnit (D.submatrix I J).det ∧
      (∀ i j, D i j = (fun a => D i (J a)) ⬝ᵥ (D.submatrix I J)⁻¹ *ᵥ (fun a => D (I a) j)) ∧
      ∀ j, #(cols (D.submatrix I J)⁻¹ S (fun j a => S (I a) j) (fun i a => D i (J a)) j) ≤
        #(cols (D.submatrix I J)⁻¹ S (fun j a => S (I a) j) (fun i a => D i (J a)) j₀) := by
    intro D
    by_cases h : D ∈ 𝒟
    · obtain ⟨I, J, a, b⟩ := frame D (mem_filter.mp h).2.1
      obtain ⟨j₀, h₀⟩ := Finite.exists_max fun j =>
        #(cols (D.submatrix I J)⁻¹ S (fun j a => S (I a) j) (fun i a => D i (J a)) j)
      exact ⟨I, J, j₀, fun _ => ⟨a, b, h₀⟩⟩
    · exact ⟨fun _ => ⟨0, hn⟩, fun _ => ⟨0, hn⟩, ⟨0, hn⟩, fun c => (h c).elim⟩
  choose I J j₀ prop using ex
  let P : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin t) (Fin t) ℝ := fun D => D.submatrix (I D) (J D)
  let B : Matrix (Fin n) (Fin n) ℝ → Finset (Vec t) := fun D =>
    cols (P D)⁻¹ S (fun j a => S (I D a) j) (fun i a => D i (J D a)) (j₀ D)
  let tri : Finset ℝ := {0, 1, -1}
  let Box : Finset (Fin t → ℝ) := Fintype.piFinset fun _ => tri
  have boxc : #Box ≤ 3 ^ t := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left card_le_three _
  have triS : ∀ i j, S i j ∈ tri := fun i j => by rcases hS i j with h | h <;> simp [tri, h]
  let Rec : Finset ((Fin t → Fin n) × (Fin t → Fin n) × (Fin t → Fin t → ℝ) × Fin n × Finset (Vec t)) :=
    univ ×ˢ univ ×ˢ (Fintype.piFinset fun _ => Box) ×ˢ univ ×ˢ Box.powerset
  have recc : #Rec ≤ n ^ t * (n ^ t * ((3 ^ t) ^ t * (n * 2 ^ 3 ^ t))) := by
    simp only [Rec, card_product, card_univ, Fintype.card_fun, Fintype.card_fin, card_powerset,
      Fintype.card_piFinset, prod_const]
    gcongr
  let ρ : Matrix (Fin n) (Fin n) ℝ → (Fin t → Fin n) × (Fin t → Fin n) × (Fin t → Fin t → ℝ) × Fin n × Finset (Vec t) :=
    fun D => (I D, J D, P D, j₀ D, B D)
  have entries : ∀ D ∈ 𝒟, ∀ i j, D i j = 0 ∨ D i j = S i j := by
    intro D hD i j
    have := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp (mem_filter.mp hD).1 i) j
    simpa using this
  have maps : ∀ D ∈ 𝒟, ρ D ∈ Rec := by
    intro D hD
    simp only [ρ, Rec, mem_product, mem_univ, true_and]
    refine ⟨Fintype.mem_piFinset.mpr fun a => Fintype.mem_piFinset.mpr fun b => ?_, mem_powerset.mpr fun y hy => ?_⟩
    · rcases entries D hD (I D a) (J D b) with h | h
      · simp [P, h, tri]
      · simp only [P, submatrix_apply, h]; exact triS _ _
    · refine Fintype.mem_piFinset.mpr fun a => ?_
      have := Fintype.mem_piFinset.mp (mem_filter.mp hy).1 a
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      · simp [h, tri]
      · rw [h]; exact triS _ _
  rw [card_eq_sum_card_fiberwise maps]; push_cast
  have each : ∀ r ∈ Rec, ((#(𝒟.filter fun D => ρ D = r) : ℕ) : ℝ) ≤
      4 * n * K * ((K : ℝ) ^ n * (1 - 1 / (K : ℝ)) ^ (n / 32)) := by
    rintro ⟨I₁, J₁, P₁, j₁, B₁⟩ -
    set F := 𝒟.filter fun D => ρ D = (I₁, J₁, P₁, j₁, B₁) with hF
    rcases F.eq_empty_or_nonempty with h | ⟨D₀, hD₀⟩
    · rw [h, card_empty, Nat.cast_zero]
      have K1 : 1 ≤ K := by rw [hK]; exact Nat.mul_pos (by omega) (by positivity)
      have K1' : (1 : ℝ) ≤ K := by exact_mod_cast K1
      have : 0 ≤ 1 - 1 / (K : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; exact K1'
      positivity
    have facts : ∀ D ∈ F, D ∈ 𝒟 ∧ I D = I₁ ∧ J D = J₁ ∧ P D = P₁ ∧ j₀ D = j₁ ∧ B D = B₁ := by
      intro D hD
      obtain ⟨h1, h2⟩ := mem_filter.mp hD
      exact ⟨h1, congrArg (fun r => r.1) h2, congrArg (fun r => r.2.1) h2, congrArg (fun r => r.2.2.1) h2,
        congrArg (fun r => r.2.2.2.1) h2, congrArg (fun r => r.2.2.2.2) h2⟩
    let g : Matrix (Fin n) (Fin n) ℝ → (Fin n → Vec t) × (Fin n → Vec t) :=
      fun D => (fun i a => D i (J₁ a), fun j a => D (I₁ a) j)
    have fact : ∀ D ∈ F, ∀ i j, D i j = (g D).1 i ⬝ᵥ (P₁ : Matrix (Fin t) (Fin t) ℝ)⁻¹ *ᵥ (g D).2 j := by
      intro D hD i j
      obtain ⟨h1, rfl, rfl, rfl, -, -⟩ := facts D hD
      exact (prop D h1).2.1 i j
    have inj : Set.InjOn g F := by
      intro D hD D' hD' e
      ext i j
      rw [fact D hD, fact D' hD', e]
    rw [← card_image_of_injOn inj]
    refine record hn ht hS (P₁ : Matrix (Fin t) (Fin t) ℝ)⁻¹ ?_ (fun i a => S i (J₁ a)) (fun j a => S (I₁ a) j) j₁ B₁
      hσ₀ hτ₀ rowmin colmin least _ ?_ ?_ ?_ ?_ ?_ ?_ hK
    · obtain ⟨h1, -, -, h4, -, -⟩ := facts D₀ hD₀
      exact isUnit_nonsing_inv_det _ (h4 ▸ (prop D₀ h1).1)
    · intro p hp i a; obtain ⟨D, hD, rfl⟩ := mem_image.mp hp
      exact entries D (facts D hD).1 _ _
    · intro p hp i a; obtain ⟨D, hD, rfl⟩ := mem_image.mp hp
      exact entries D (facts D hD).1 _ _
    · intro p hp i j; obtain ⟨D, hD, rfl⟩ := mem_image.mp hp
      rw [← fact D hD]; exact entries D (facts D hD).1 _ _
    · intro p hp; obtain ⟨D, hD, rfl⟩ := mem_image.mp hp
      obtain ⟨h1, rfl, rfl, rfl, rfl, rfl⟩ := facts D hD; rfl
    · intro p hp j; obtain ⟨D, hD, rfl⟩ := mem_image.mp hp
      obtain ⟨h1, rfl, rfl, rfl, rfl, rfl⟩ := facts D hD
      exact (prop D h1).2.2 j
    · intro p hp; obtain ⟨D, hD, rfl⟩ := mem_image.mp hp
      obtain ⟨i, j, h1, h2⟩ := (mem_filter.mp (facts D hD).1).2.2
      exact ⟨i, j, by rw [← fact D hD]; exact h1, h2⟩
  refine (sum_le_card_nsmul _ _ _ each).trans ?_
  rw [nsmul_eq_mul]
  have K1 : 1 ≤ K := by rw [hK]; exact Nat.mul_pos (by omega) (by positivity)
  have K1' : (1 : ℝ) ≤ K := by exact_mod_cast K1
  have : 0 ≤ 1 - 1 / (K : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; exact K1'
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast recc) (by positivity)

/-- Flipping one row sign of a minimizer. -/
theorem min_row {n : ℕ} {S : Fin n → Fin n → ℝ} (hS : ∀ i j, Sgn (S i j)) {σ₀ τ₀ : Fin n → ℝ}
    (hσ₀ : ∀ i, Sgn (σ₀ i)) (hτ₀ : ∀ i, Sgn (τ₀ i))
    (least : ∀ σ τ : Fin n → ℝ, (∀ i, Sgn (σ i)) → (∀ i, Sgn (τ i)) → #(dis S σ₀ τ₀) ≤ #(dis S σ τ)) (i : Fin n) :
    2 * #(disRow S σ₀ τ₀ i) ≤ n := by
  set σ : Fin n → ℝ := Function.update σ₀ i (-σ₀ i) with hσd
  have hσ : ∀ i, Sgn (σ i) := by
    intro i'; by_cases h : i' = i
    · subst h; simpa [hσd] using (hσ₀ i').neg
    · simpa [hσd, h] using hσ₀ i'
  have h := least σ τ₀ hσ hτ₀
  set O : Finset (Fin n × Fin n) := (dis S σ₀ τ₀).filter fun p => p.1 ≠ i with hO
  have e1 : dis S σ₀ τ₀ = O ∪ (disRow S σ₀ τ₀ i).image (fun j => (i, j)) := by
    ext ⟨a, b⟩
    simp only [hO, mem_union, mem_filter, dis, disRow, mem_image, mem_univ, true_and, Prod.mk.injEq]
    by_cases h : a = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have e2 : dis S σ τ₀ = O ∪ (disRow S σ₀ τ₀ i)ᶜ.image (fun j => (i, j)) := by
    ext ⟨a, b⟩
    simp only [hO, mem_union, mem_filter, dis, disRow, mem_image, mem_univ, true_and, Prod.mk.injEq,
      mem_compl, not_not]
    by_cases h : a = i
    · subst h
      have key : (σ a * τ₀ b ≠ S a b) ↔ σ₀ a * τ₀ b = S a b := by
        have : σ a = -σ₀ a := by simp [hσd]
        rw [this]
        rcases hσ₀ a with e | e <;> rcases hτ₀ b with f | f <;> rcases hS a b with g | g <;>
          rw [e, f, g] <;> norm_num
      simp [key]
    · have : σ a = σ₀ a := by simp [hσd, h]
      simp [h, Ne.symm h, this]
  have dj (V : Finset (Fin n)) : Disjoint O (V.image fun j => (i, j)) := by
    rw [disjoint_left]; rintro p hp hp'
    obtain ⟨j, -, rfl⟩ := mem_image.mp hp'
    exact (mem_filter.mp hp).2 rfl
  have inj : Function.Injective (fun j : Fin n => (i, j)) := fun a b h => (Prod.mk.inj h).2
  rw [e1, e2, card_union_of_disjoint (dj _), card_union_of_disjoint (dj _), card_image_of_injective _ inj,
    card_image_of_injective _ inj, card_compl, Fintype.card_fin] at h
  have : #(disRow S σ₀ τ₀ i) ≤ n := by simpa using card_le_univ (disRow S σ₀ τ₀ i)
  omega

theorem dis_swap {n : ℕ} (S : Fin n → Fin n → ℝ) (σ τ : Fin n → ℝ) :
    #(dis (fun j i => S i j) τ σ) = #(dis S σ τ) := by
  apply card_nbij' Prod.swap Prod.swap
  · rintro ⟨a, b⟩ h; simpa [dis, mul_comm] using h
  · rintro ⟨a, b⟩ h; simpa [dis, mul_comm] using h
  · intro _ _; rfl
  · intro _ _; rfl

theorem one_pattern {t : ℕ} (ht : 1 ≤ t) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (S : Fin n → Fin n → ℝ),
    (∀ i j, Sgn (S i j)) → ∀ σ₀ τ₀ : Fin n → ℝ, (∀ i, Sgn (σ₀ i)) → (∀ i, Sgn (τ₀ i)) →
    (∀ σ τ : Fin n → ℝ, (∀ i, Sgn (σ i)) → (∀ i, Sgn (τ i)) → #(dis S σ₀ τ₀) ≤ #(dis S σ τ)) →
    (#(exceptions t S σ₀ τ₀) : ℝ) ≤ C * ((((t + 1) * 2 ^ t : ℕ) : ℝ) ^ n * Real.exp (-(c * n))) := by
  set K : ℕ := (t + 1) * 2 ^ t with hK
  have K2 : 2 ≤ K := by
    have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    calc 2 ≤ (t + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ this
  have K2' : (2 : ℝ) ≤ K := by exact_mod_cast K2
  have q0 : 0 < 1 - 1 / (K : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have q1 : 1 - 1 / (K : ℝ) < 1 := by linarith [show 0 < 1 / (K : ℝ) by positivity]
  obtain ⟨C, c, C0, c0, h⟩ := absorb (2 * t + 2) q0 q1
  refine ⟨4 * K * ((3 ^ t) ^ t * 2 ^ 3 ^ t) * C, c, by positivity, c0, ?_⟩
  intro n S hS σ₀ τ₀ hσ₀ hτ₀ least
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : exceptions t S σ₀ τ₀ = ∅ := filter_eq_empty_iff.mpr fun D _ h => h.2.elim fun i _ => i.elim0
    rw [this, card_empty, Nat.cast_zero]; positivity
  have key := count hn ht hS hσ₀ hτ₀ (min_row hS hσ₀ hτ₀ least) (fun j => by
    have := min_row (S := fun j i => S i j) (fun j i => hS i j) hτ₀ hσ₀ (fun σ τ a b => by
      have e1 := dis_swap S σ₀ τ₀
      have e2 := dis_swap S τ σ
      exact e1.le.trans ((least τ σ b a).trans e2.ge)) j
    simpa only [disRow, disCol, mul_comm] using this) least hK
  refine key.trans ?_
  have := mul_le_mul_of_nonneg_left (h n)
    (show 0 ≤ 4 * (K : ℝ) * ((3 ^ t) ^ t * 2 ^ 3 ^ t) * (K : ℝ) ^ n by positivity)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · push_cast; ring
  · ring

end BallsSigns
