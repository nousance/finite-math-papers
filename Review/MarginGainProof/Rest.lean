module

public import Review.MarginGainProof.Expose
public import Review.MarginGainProof.Outside

@[expose] public section

/-! # Counting the rows of U and the other rows -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood MarginSingle
open scoped Classical

/-- Pivot rows are determined by the others and the values of the relations. -/
lemma pivots_det {ι : Type*} [Fintype ι] {n k : ℕ} (P : Fin k ↪ ι) (w : Fin k → ι → ZMod 2)
    (hw : ∀ a b, w a (P b) = if a = b then 1 else 0) (q : Fin k → Fin n → ZMod 2) {X X' : ι → Fin n → Bool}
    (h : ∀ a j, ∑ i, (if X i j then w a i else 0) = q a j) (h' : ∀ a j, ∑ i, (if X' i j then w a i else 0) = q a j)
    (same : ∀ i, (∀ a, i ≠ P a) → X i = X' i) : X = X' := by
  funext i j
  by_cases hi : ∃ a, i = P a
  · obtain ⟨a, rfl⟩ := hi
    have e := (h a j).trans (h' a j).symm
    rw [← add_sum_erase _ _ (mem_univ (P a)), ← add_sum_erase (a := P a) univ
      (fun i => if X' i j then w a i else 0) (mem_univ _)] at e
    have rest : ∑ x ∈ univ.erase (P a), (if X x j then w a x else 0) =
        ∑ x ∈ univ.erase (P a), (if X' x j then w a x else 0) := by
      apply sum_congr rfl
      intro x hx
      by_cases hb : ∃ b, x = P b
      · obtain ⟨b, rfl⟩ := hb
        have : a ≠ b := by rintro rfl; exact (ne_of_mem_erase hx) rfl
        rw [hw, ite_eq_right this]; simp
      · push Not at hb
        rw [same x hb]
    rw [rest, add_left_inj, hw, ite_eq_left rfl] at e
    cases hx : X (P a) j <;> cases hx' : X' (P a) j <;> simp [hx, hx'] at e ⊢
  · push Not at hi
    rw [same i hi]

/-- Tables with rows of weight a that are determined by the rows off the pivots. -/
lemma free_count {ι : Type*} [Fintype ι] {n k a : ℕ} (P : Fin k ↪ ι) (Q : (ι → Fin n → Bool) → Prop)
    (det : ∀ X X', Q X → Q X' → (∀ i, (∀ b, i ≠ P b) → X i = X' i) → X = X') :
    #{A : ι → Fin n → Bool | (∀ i, ∑ j, (A i j).toNat = a) ∧ Q A} ≤ n.choose a ^ (Fintype.card ι - k) := by
  let E := {i : ι // ∀ b, i ≠ P b}
  have cE : Fintype.card E = Fintype.card ι - k := by
    rw [Fintype.card_subtype]
    have : univ.filter (fun i => ∀ b, i ≠ P b) = univ \ univ.map P := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_map, not_exists, ne_eq, eq_comm]
    rw [this, card_sdiff_of_subset (subset_univ _), card_map, card_univ, card_univ, Fintype.card_fin]
  have : #{A : ι → Fin n → Bool | (∀ i, ∑ j, (A i j).toNat = a) ∧ Q A} ≤
      #(Fintype.piFinset fun _ : E => ({x | ∑ j, (x j).toNat = a} : Finset (Fin n → Bool))) := by
    apply card_le_card_of_injOn (fun A (i : E) => A i)
    · intro A hA
      obtain ⟨-, h1, -⟩ := mem_filter.1 (mem_coe.1 hA)
      refine mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, h1 i⟩)
    · intro A hA A' hA' e
      exact det A A' (mem_filter.1 (mem_coe.1 hA)).2.2 (mem_filter.1 (mem_coe.1 hA')).2.2 fun i hi => congrFun e ⟨i, hi⟩
  refine this.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  simp only [card_row, prod_const, card_univ, cE]

lemma par_count {ι : Type*} [Fintype ι] {n k a : ℕ} (P : Fin k ↪ ι) (w : Fin k → ι → ZMod 2)
    (hw : ∀ a b, w a (P b) = if a = b then 1 else 0) (q : Fin k → Fin n → ZMod 2) :
    #{A : ι → Fin n → Bool | (∀ i, ∑ j, (A i j).toNat = a) ∧ ∀ b j, ∑ i, (if A i j then w b i else 0) = q b j} ≤
      n.choose a ^ (Fintype.card ι - k) :=
  le_trans (le_of_eq (by congr!)) (free_count (a := a) P (fun A => ∀ b j, ∑ i, (if A i j then w b i else 0) = q b j)
    fun _ _ h h' s => pivots_det P w hw q h h' s)

lemma par_set {ι : Type*} [Fintype ι] {n k : ℕ} (a : ℕ) (P : Fin k ↪ ι) (w : Fin k → ι → ZMod 2)
    (hw : ∀ a b, w a (P b) = if a = b then 1 else 0) (q : Fin k → Fin n → ZMod 2) :
    ∃ Ev : Finset (ι → Fin n → Bool), (∀ A, A ∈ Ev ↔ (∀ i, ∑ j, (A i j).toNat = a) ∧
      ∀ b j, ∑ i, (if A i j then w b i else 0) = q b j) ∧ #Ev ≤ n.choose a ^ (Fintype.card ι - k) :=
  ⟨_, fun A => by rw [mem_filter]; simp only [mem_univ, true_and], par_count P w hw q⟩

/-- No condition. -/
def Always {α : Type*} (_ : α) : Prop := True

/-- A prescribed sum modulo two of a few rows costs one row. -/
theorem parity_row {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M M' f n : ℕ, M' + f = M → M₀ ≤ M' → M ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ (a : ℕ) (t : Fin n → ℕ) (S : Finset (Fin M)), #S = f → S.Nonempty → ∀ τ : Fin n → ZMod 2,
        (#{Z : Fin n → Fin M → Bool | margins a t Z ∧ ∀ j, ∑ i ∈ S, (if Z j i then 1 else 0) = τ j} : ℝ) *
            MarginLower.rowWeight p n a ^ M ≤
          norma p M n * (MarginLower.rowWeight p n a * (Real.exp (ε * n) * (Real.exp (n * (f / M' : ℝ)) * (n : ℝ) ^ f))) := by
  obtain ⟨M₀, H⟩ := rest_any hη hε
  refine ⟨max M₀ 2, ?_⟩
  intro M M' f n hM hM' hn p p1 p2 a t S cS neS τ
  subst hM
  have p0 : 0 < p := by linarith
  have p1' : p < 1 := by linarith
  have q0 : 0 < 1 - p := sub_pos.2 p1'
  have rt := row_total p0.le p1'.le n a
  obtain ⟨ω, hω⟩ : ∃ x, x = MarginLower.rowWeight p n a := ⟨_, rfl⟩
  have ω0 : 0 < ω := by rw [hω]; unfold MarginLower.rowWeight; positivity
  have H' := fun t => H M' n (by omega) (by omega) p p1 p2 a t Always
  rw [← hω] at rt ⊢
  simp only [← hω] at H'
  have cσ : Fintype.card {i : Fin (M' + f) // i ∉ S} = M' := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, cS]; omega
  let σ : Fin M' ≃ {i // i ∉ S} := (Fintype.equivFinOfCardEq cσ).symm
  obtain ⟨i₀, hi₀⟩ := neS
  let P : Fin 1 ↪ {i // i ∈ S} := ⟨fun _ => ⟨i₀, hi₀⟩, fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨Ev, mEv, cEv⟩ := par_set (n := n) a P (fun _ _ => 1)
    (by intro a b; rw [ite_eq_left (Subsingleton.elim a b)]) fun _ j => τ j
  rw [Fintype.card_coe, cS] at cEv
  have cEv : (#Ev : ℝ) ≤ (n.choose a : ℝ) ^ (f - 1) := by exact_mod_cast cEv
  have B0 : 0 ≤ norma p M' n * Real.exp (ε * n) / ω ^ M' := by have := norma_nonneg p M' n; positivity
  have cnt := expose_count (a := a) (c := t) S σ Ev (fun _ => Always) (B := norma p M' n * Real.exp (ε * n) / ω ^ M') (fun A _ _ => by
    rw [le_div_iff₀ (by positivity)]; exact H' _) B0
  have same : (#{Z : Fin n → Fin (M' + f) → Bool | margins a t Z ∧ ∀ j, ∑ i ∈ S, (if Z j i then 1 else 0) = τ j} : ℝ) ≤
      #Ev * (norma p M' n * Real.exp (ε * n) / ω ^ M') := by
    refine le_trans (Nat.cast_le.2 ?_) cnt
    apply card_le_card_of_injOn (fun Z i j => Z j i)
    · intro Z hZ
      obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 hZ)
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, h1, (mEv _).2 ⟨fun i => h1.1 i, fun _ j => ?_⟩, trivial⟩)
      exact (sum_coe_sort S fun i => if Z j i then (1 : ZMod 2) else 0).trans (h2 j)
    · intro Z _ Z' _ e
      funext j i; exact congrFun (congrFun e i) j
  have sh := norma_shift p0 p1' (M := M') (s := f) (n := n) (by omega) (by omega)
  obtain ⟨Y, hY⟩ : ∃ x, x = Real.exp (n * (f / M' : ℝ)) * (n : ℝ) ^ f := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  rw [← hY] at sh ⊢
  have f1 : 1 ≤ f := by rw [← cS]; exact card_pos.2 ⟨i₀, hi₀⟩
  have e1 : ω ^ (M' + f) = ω ^ M' * (ω ^ (f - 1) * ω) := by rw [← pow_succ, ← pow_add]; congr 1; omega
  have cw : (n.choose a : ℝ) ^ (f - 1) * ω ^ (f - 1) ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) rt
  have N0 : 0 ≤ norma p (M' + f) n := norma_nonneg _ _ _
  have N1 : 0 ≤ norma p M' n := norma_nonneg _ _ _
  calc _ ≤ ((n.choose a : ℝ) ^ (f - 1) * (norma p M' n * Real.exp (ε * n) / ω ^ M')) * ω ^ (M' + f) := by
        refine mul_le_mul_of_nonneg_right (same.trans ?_) (by positivity)
        gcongr
    _ = ((n.choose a : ℝ) ^ (f - 1) * ω ^ (f - 1)) * (norma p M' n * Real.exp (ε * n) * ω) := by
        rw [e1]; field_simp
    _ ≤ 1 * ((Y * norma p (M' + f) n) * Real.exp (ε * n) * ω) := by gcongr
    _ = _ := by ring

end MarginGain
