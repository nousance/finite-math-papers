module

public import Review.SymmGridProof.Complex
public import Review.SymmTextAttainProof.Final
public import Review.SymmTextAttainProof.Remarks

@[expose] public section

/-! # Counting matrices with a bounded number of choices at each position -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset Matrix FiniteMath.SymmCount
open scoped Classical

theorem choices_upper (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) (P : Finset ℂ) (a₁ a₂ : ℝ)
    (h₁ : 1 < a₁) :
    ∃ K : ℝ, ∀ a : ℝ, a₁ ≤ a → a ≤ a₂ → ∀ ε : ℂ, ε = 1 ∨ ε = -1 → ∀ (n t : ℕ) (A : Fin n → Fin n → Finset ℂ)
      (D : Fin n → Finset ℂ), (∀ i j, i < j → A i j ⊆ P ∧ ((A i j).card : ℝ) ≤ a) →
      (∀ i, D i ⊆ insert 0 P) → 2 ≤ t → t ≤ n →
      ({M ∈ Admissible ε A D | M.rank ≤ t}.ncard : ℝ) ≤ a^(lead n t + K*((n:ℝ)*t*omega t)) := by
  obtain ⟨K, hK⟩ := weighted_upper p Cf hFR P a₁ a₂ h₁
  refine ⟨K, fun a ha ha' ε hε n t A D hA hD ht htn => ?_⟩
  let w : Fin n → Fin n → ℂ → ℝ := fun i j x => if x ∈ A i j then 1 else 0
  have hw : ∀ i j, i < j → (∀ x ∈ P, 0 ≤ w i j x ∧ w i j x ≤ 1) ∧ ∑ x ∈ P, w i j x ≤ a := by
    intro i j h
    refine ⟨fun x _ => ?_, le_trans (le_of_eq ?_) (hA i j h).2⟩
    · simp only [w]; split <;> norm_num
    · simp only [w]
      rw [sum_ite_mem, inter_eq_right.2 (hA i j h).1, sum_const, nsmul_eq_mul, mul_one]
  obtain ⟨fin, h, -⟩ := hK a ha ha' ε hε n t w D hw hD htn
  refine le_trans ?_ (h ht)
  have sub : {M ∈ Admissible ε A D | M.rank ≤ t} ⊆ {M ∈ Admissible ε (fun _ _ => P) D | M.rank ≤ t} := by
    rintro M ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨h1, fun i j hij => (hA i j hij).1 (h2 i j hij), h3⟩, h4⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, Set.ncard_eq_toFinset_card _ (fin.subset sub), ← nsmul_one, ← sum_const]
  calc ∑ _M ∈ (fin.subset sub).toFinset, (1:ℝ) = ∑ M ∈ (fin.subset sub).toFinset, weight w M := by
        refine sum_congr rfl fun M hM => ?_
        rw [Set.Finite.mem_toFinset] at hM
        exact (prod_eq_one fun q hq => if_pos (hM.1.2.1 _ _ (mem_filter.1 hq).2)).symm
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_subset_toFinset.2 sub) fun M _ _ => ?_
        refine Finset.prod_nonneg fun q _ => ?_
        simp only [w]; split <;> norm_num

/-- Between two powers. -/
theorem logb_close {a N : ℕ} (ha : 2 ≤ a) {x E E' : ℝ} (lo : (a:ℝ)^(x - E) ≤ N) (up : (N:ℝ) ≤ (a:ℝ)^(x + E')) :
    0 < N ∧ |Real.logb a N - x| ≤ max E E' := by
  have a1 : (1:ℝ) < a := by exact_mod_cast (by omega : 1 < a)
  have N0 : (0:ℝ) < N := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) lo
  have h1 := (Real.le_logb_iff_rpow_le a1 N0).2 lo
  have h2 := (Real.logb_le_iff_le_rpow a1 N0).2 up
  refine ⟨by exact_mod_cast N0, abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [le_max_left E E']
  · linarith [le_max_right E E']

theorem choices_exact (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) (P : Finset ℂ) :
    ∃ K : ℝ, ∀ (n t a : ℕ) (ε : ℂ) (A : Fin n → Fin n → Finset ℂ) (D : Fin n → Finset ℂ),
      2 ≤ t → t ≤ n → 2 ≤ a → ε = 1 ∨ ε = -1 → (∀ i j, i < j → A i j ⊆ P ∧ (A i j).card = a ∧ 0 ∈ A i j) →
      (∀ i, D i ⊆ insert 0 P ∧ 0 ∈ D i) →
      (0 < {M ∈ Admissible ε A D | M.rank ≤ t}.ncard ∧
        |Real.logb a {M ∈ Admissible ε A D | M.rank ≤ t}.ncard - lead n t| ≤ K*((n:ℝ)*t*omega t)) ∧
      (ε = 1 ∨ Even t →
        0 < {M ∈ Admissible ε A D | M.rank = t}.ncard ∧
        |Real.logb a {M ∈ Admissible ε A D | M.rank = t}.ncard - lead n t| ≤ K*((n:ℝ)*t*omega t)) := by
  obtain ⟨K, hK⟩ := choices_upper p Cf hFR P 2 P.card one_lt_two
  refine ⟨max 8 K, fun n t a ε A D ht htn ha hε hA hD => ?_⟩
  have aP : a ≤ P.card := by
    have h : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
    obtain ⟨h1, h2, -⟩ := hA _ _ h
    rw [← h2]; exact card_le_card h1
  have up := hK a (by exact_mod_cast ha) (by exact_mod_cast aP) ε hε n t A D
    (fun i j h => ⟨(hA i j h).1, by rw [(hA i j h).2.1]⟩) (fun i => (hD i).1) ht htn
  obtain ⟨lo1, lo2⟩ := SymmText.attained ha ht htn ε hε A D (fun i j h => (hA i j h).2) fun i => (hD i).2
  have loss := SymmText.loss (n := n) ht
  have εε : ε*ε = 1 := by rcases hε with rfl | rfl <;> simp
  have fin := (admissible_finite ε εε A D).subset (fun _ h => h.1 : {M ∈ Admissible ε A D | M.rank ≤ t} ⊆ _)
  have V0 : 0 ≤ (n:ℝ)*t*omega t := by have : 0 ≤ omega t := Real.sqrt_nonneg _; positivity
  have cl : max (4*(n:ℝ)) (K*((n:ℝ)*t*omega t)) ≤ max 8 K*((n:ℝ)*t*omega t) := by
    refine max_le ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) V0)
    calc 4*(n:ℝ) ≤ 8*((n:ℝ)*t*omega t) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) V0
  constructor
  · obtain ⟨h1, h2⟩ := logb_close ha lo2 up
    exact ⟨h1, h2.trans cl⟩
  · intro h
    have mono : ({M ∈ Admissible ε A D | M.rank = t}.ncard : ℝ) ≤ {M ∈ Admissible ε A D | M.rank ≤ t}.ncard :=
      Nat.cast_le.2 (Set.ncard_le_ncard (fun M hM => ⟨hM.1, hM.2.le⟩) fin)
    obtain ⟨h1, h2⟩ := logb_close ha (lo1 h) (mono.trans up)
    exact ⟨h1, h2.trans cl⟩

theorem ternary_count (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) :
    ∃ K : ℝ, ∀ n t : ℕ, 2 ≤ t → t ≤ n →
      0 < {M : Matrix (Fin n) (Fin n) ℂ | Mᵀ = -M ∧ (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧ M.rank ≤ t}.ncard ∧
      |Real.logb 3 {M : Matrix (Fin n) (Fin n) ℂ | Mᵀ = -M ∧ (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧
        M.rank ≤ t}.ncard - lead n t| ≤ K*((n:ℝ)*t*omega t) := by
  obtain ⟨K, hK⟩ := choices_exact p Cf hFR {-1, 0, 1}
  refine ⟨K, fun n t ht htn => ?_⟩
  have c3 : ({-1, 0, 1} : Finset ℂ).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp
    · simp only [mem_insert, mem_singleton, not_or]; norm_num
  have h := (hK n t 3 (-1) (fun _ _ => {-1, 0, 1}) (fun _ => {0}) ht htn (by norm_num) (Or.inr rfl)
    (fun i j _ => ⟨Subset.rfl, c3, by simp⟩) (fun i => ⟨by simp, by simp⟩)).1
  have e : {M ∈ Admissible (-1) (fun _ _ : Fin n => ({-1, 0, 1} : Finset ℂ)) (fun _ => {0}) | M.rank ≤ t} =
      {M : Matrix (Fin n) (Fin n) ℂ | Mᵀ = -M ∧ (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧ M.rank ≤ t} := by
    ext M
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      rw [neg_smul, one_smul] at h1
      refine ⟨h1, fun i j => ?_, h4⟩
      rcases lt_trichotomy i j with h | rfl | h
      · simpa using h2 i j h
      · right; left; simpa using h3 i
      · have h5 := h2 j i h
        have h6 : M i j = -M j i := congrFun (congrFun h1 j) i
        simp only [mem_insert, mem_singleton] at h5
        rcases h5 with h5 | h5 | h5 <;> rw [h6, h5] <;> simp
    · rintro ⟨h1, h2, h4⟩
      refine ⟨⟨by rw [neg_smul, one_smul]; exact h1, fun i j _ => by simpa using h2 i j, fun i => ?_⟩, h4⟩
      have h6 : M i i = -M i i := congrFun (congrFun h1 i) i
      rw [mem_singleton]; exact self_eq_neg.1 h6
  rw [e] at h
  exact_mod_cast h

end FiniteMath.SymmGrid
