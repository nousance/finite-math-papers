module

public import Review.MarginGoodProof.PieceBound
public import Review.MarginSingleProof.Answer

@[expose] public section

/-! # Exposing a few rows of a regular table

An event about the rows of a small set U costs its probability under independent rows of the
right weight. A bound for the other rows, given those in U, multiplies this. -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood MarginSingle
open scoped Classical

variable {m n M : ℕ}

/-- The rows of U. -/
def inner (U : Finset (Fin m)) (X : Table m n) : {i // i ∈ U} → Fin n → Bool := fun i => X i

/-- The other rows, stored by columns. -/
def outer {U : Finset (Fin m)} (σ : Fin M ≃ {i // i ∉ U}) (X : Table m n) : Fin n → Fin M → Bool := fun j i => X (σ i) j

lemma split_sum {A : Type*} [AddCommMonoid A] (U : Finset (Fin m)) (σ : Fin M ≃ {i // i ∉ U}) (f : Fin m → A) :
    ∑ i, f i = ∑ i : {i // i ∈ U}, f i + ∑ i, f (σ i) := by
  rw [σ.sum_comp fun i : {i // i ∉ U} => f i]
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ U) f]
  congr 1
  exact sum_congr (by ext; simp) fun _ _ => rfl

/-- The column sums left for the other rows. -/
def left (c : Fin n → ℕ) {U : Finset (Fin m)} (A : {i // i ∈ U} → Fin n → Bool) (j : Fin n) : ℕ := c j - ∑ i, (A i j).toNat

/-- Equal row sums and prescribed column sums. -/
def Sums (a : ℕ) (c : Fin n → ℕ) (X : Table m n) : Prop :=
  (∀ i, ∑ j, (X i j).toNat = a) ∧ ∀ j, ∑ i, (X i j).toNat = c j

lemma outer_margins {a : ℕ} {c : Fin n → ℕ} {U : Finset (Fin m)} (σ : Fin M ≃ {i // i ∉ U}) {X : Table m n} (h : Sums a c X) :
    margins a (left c (inner U X)) (outer σ X) := by
  refine ⟨fun i => h.1 _, fun j => ?_⟩
  have h1 := h.2 j
  rw [split_sum U σ] at h1
  unfold left inner outer
  omega

lemma expose_count {a : ℕ} {c : Fin n → ℕ} (U : Finset (Fin m)) (σ : Fin M ≃ {i // i ∉ U}) (Ev : Finset ({i // i ∈ U} → Fin n → Bool))
    (R : ({i // i ∈ U} → Fin n → Bool) → (Fin n → Fin M → Bool) → Prop) {B : ℝ}
    (hB : ∀ A ∈ Ev, (∀ j, ∑ i, (A i j).toNat ≤ c j) →
      (#{Z : Fin n → Fin M → Bool | margins a (left c A) Z ∧ R A Z} : ℝ) ≤ B) (B0 : 0 ≤ B) :
    (#{X : Table m n | Sums a c X ∧ inner U X ∈ Ev ∧ R (inner U X) (outer σ X)} : ℝ) ≤ #Ev * B := by
  let F : ({i // i ∈ U} → Fin n → Bool) → Finset (Fin n → Fin M → Bool) := fun A =>
    if ∀ j, ∑ i, (A i j).toNat ≤ c j then univ.filter (fun Z => margins a (left c A) Z ∧ R A Z) else ∅
  have inj : #{X : Table m n | Sums a c X ∧ inner U X ∈ Ev ∧ R (inner U X) (outer σ X)} ≤ #(Ev.sigma F) := by
    apply card_le_card_of_injOn (fun X => ⟨inner U X, outer σ X⟩)
    · intro X hX
      obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 (mem_coe.1 hX)
      refine mem_coe.2 (mem_sigma.2 ⟨h2, ?_⟩)
      have le : ∀ j, ∑ i, (inner U X i j).toNat ≤ c j := by
        intro j
        rw [← h1.2 j, split_sum U σ]
        exact Nat.le_add_right _ _
      simp only [F]
      rw [ite_eq_left le]
      exact mem_filter.2 ⟨mem_univ _, outer_margins σ h1, h3⟩
    · intro X _ X' _ e
      simp only [Sigma.mk.injEq, heq_eq_eq] at e
      funext i j
      by_cases hi : i ∈ U
      · exact congrFun (congrFun e.1 ⟨i, hi⟩) j
      · have := congrFun (congrFun e.2 j) (σ.symm ⟨i, hi⟩)
        simpa [outer] using this
  calc _ ≤ (#(Ev.sigma F) : ℝ) := by exact_mod_cast inj
    _ = ∑ A ∈ Ev, (#(F A) : ℝ) := by rw [card_sigma]; push_cast; rfl
    _ ≤ ∑ _A ∈ Ev, B := by
        apply sum_le_sum; intro A hA
        simp only [F]
        split_ifs with h
        · exact hB A hA h
        · simpa using B0
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- The comparison with all regular tables. -/
theorem expose {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ m M s n : ℕ, M + s = m → M₀ ≤ M → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
      ∀ (U : Finset (Fin m)) (σ : Fin M ≃ {i // i ∉ U}) (Ev : Finset ({i // i ∈ U} → Fin n → Bool))
        (R : ({i // i ∈ U} → Fin n → Bool) → (Fin n → Fin M → Bool) → Prop) (β : ℝ), 0 ≤ β →
      (∀ A ∈ Ev, (∀ j, ∑ i, (A i j).toNat ≤ c) →
        (#{Z : Fin n → Fin M → Bool | margins a (left (fun _ => c) A) Z ∧ R A Z} : ℝ) * MarginLower.rowWeight p n a ^ M ≤
          norma p M n * β) →
      (#{X : Table m n | Reg a c X ∧ inner U X ∈ Ev ∧ R (inner U X) (outer σ X)} : ℝ) ≤
        (#{X : Table m n | Reg a c X} : ℝ) * (#Ev * MarginLower.rowWeight p n a ^ s * β *
          (Real.exp (ε * n) * (Real.exp (n * (s / M : ℝ)) * (n : ℝ) ^ s))) := by
  obtain ⟨M₂, h2⟩ := regular_lower hη hε
  refine ⟨max M₂ 2, ?_⟩
  intro m M s n hm hM hn p p1 p2 a c ha hc U σ Ev R β β0 hR
  subst hm
  have p0 : 0 < p := by linarith
  have p1' : p < 1 := by linarith
  obtain ⟨ω, hω⟩ : ∃ x, x = MarginLower.rowWeight p n a := ⟨_, rfl⟩
  have q0 : 0 < 1 - p := sub_pos.2 p1'
  have ω0 : 0 < ω := by rw [hω]; unfold MarginLower.rowWeight; positivity
  rw [← hω] at hR ⊢
  have N0 : 0 ≤ norma p M n := norma_nonneg _ _ _
  have cnt := expose_count (a := a) (c := fun _ => c) U σ Ev R (B := norma p M n * β / ω ^ M) (fun A hA hc => by
    rw [le_div_iff₀ (by positivity)]; exact hR A hA hc) (by positivity)
  have low := h2 (M + s) n (by omega) hn p p1 p2 a c ha hc
  rw [← hω, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at low
  have sh := norma_shift p0 p1' (M := M) (s := s) (n := n) (by omega) (by omega)
  obtain ⟨Y, hY⟩ : ∃ x, x = Real.exp (n * (s / M : ℝ)) * (n : ℝ) ^ s := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  rw [← hY] at sh ⊢
  obtain ⟨Tt, hT⟩ : ∃ x, x = (#{X : Table (M + s) n | Reg a c X} : ℝ) := ⟨_, rfl⟩
  rw [← hT] at low ⊢
  refine cnt.trans ?_
  calc _ ≤ #Ev * ((Y * (Tt * ω ^ (M + s) * Real.exp (ε * n))) * β / ω ^ M) := by
        gcongr
        exact sh.trans (by gcongr)
    _ = _ := by rw [pow_add]; field_simp

/-- No condition on the other rows. -/
lemma rest_all {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M n : ℕ, M₀ ≤ M → M ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ (a : ℕ) (t : Fin n → ℕ),
      (#{Z : Fin n → Fin M → Bool | margins a t Z ∧ True} : ℝ) * MarginLower.rowWeight p n a ^ M ≤
        norma p M n * Real.exp (ε * n) := by
  obtain ⟨M₀, h⟩ := MarginCost.Answer.cost_upper hη hε
  refine ⟨M₀, fun M n h1 h2 p p1 p2 a t => ?_⟩
  have := h M n h1 h2 p p1 p2 (fun _ => a) t
  rw [MarginCost.Answer.B_eq p M n (by linarith) (by linarith)] at this
  refine le_trans (le_of_eq ?_) this
  have e := MarginSingle.prob_count (M := M) (n := n) (a := a) p t fun _ => True
  refine Eq.trans ?_ (e.symm.trans ?_)
  · congr!
  unfold MarginSingle.prob MarginCost.Answer.prob
  apply sum_congr rfl
  intro Y _
  simp only [and_true]
  exact if_congr (Iff.rfl) rfl rfl

/-- The same for any event. -/
lemma rest_any {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M n : ℕ, M₀ ≤ M → M ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ (a : ℕ) (t : Fin n → ℕ)
      (R : (Fin n → Fin M → Bool) → Prop),
      (#{Z : Fin n → Fin M → Bool | margins a t Z ∧ R Z} : ℝ) * MarginLower.rowWeight p n a ^ M ≤
        norma p M n * Real.exp (ε * n) := by
  obtain ⟨M₀, h⟩ := rest_all hη hε
  refine ⟨M₀, fun M n h1 h2 p p1 p2 a t R => le_trans ?_ (h M n h1 h2 p p1 p2 a t)⟩
  have p0 : 0 ≤ p := by linarith
  have q0 : 0 ≤ 1 - p := by linarith
  have ω0 : 0 ≤ MarginLower.rowWeight p n a := by unfold MarginLower.rowWeight; positivity
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Nat.cast_le.2 (card_le_card fun Z hZ => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hZ).2.1, trivial⟩)

end MarginGain

