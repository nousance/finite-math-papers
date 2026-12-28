module

public import Review.MarginGainProof.Zeros

@[expose] public section

/-! # Squares with a sparse vector in the centered column space -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood Module
open scoped Classical

/-- A set of words determined by their values off R. -/
lemma det_count {α : Type} [Fintype α] {n : ℕ} (S : Finset (Fin n → α)) (R : Finset (Fin n))
    (h : ∀ u ∈ S, ∀ u' ∈ S, (∀ i ∉ R, u i = u' i) → u = u') : #S ≤ Fintype.card α ^ (n - #R) := by
  have : #S ≤ #(univ : Finset ({i // i ∉ R} → α)) := by
    apply card_le_card_of_injOn (fun u (i : {i // i ∉ R}) => u i) (fun u _ => mem_coe.2 (mem_univ _))
    intro u hu u' hu' e
    exact h u hu u' hu' fun i hi => congrFun e ⟨i, hi⟩
  refine this.trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- Prescribed zeros, an entry 1 and orthogonality to a vector w. -/
def Orth {n : ℕ} (K₀ : Finset (Fin n)) (w : Fin n → SignType) (s : ℕ) (u : Fin n → ZMod (2 ^ s)) : Prop :=
  (∀ i ∈ K₀, u i = 0) ∧ (∃ i, u i = 1) ∧ ∑ i, ((w i : ℤ) : ZMod (2 ^ s)) * u i = 0

lemma orth_count {n k : ℕ} (K₀ : Finset (Fin n)) (cK : #K₀ = k) (w : Fin n → SignType) (dis : ∀ i ∈ K₀, w i = 0)
    (two : ∀ i₁, ∃ i₂, i₂ ≠ i₁ ∧ w i₂ ≠ 0) (s : ℕ) (hs : 1 ≤ s) :
    #{u : Fin n → ZMod (2 ^ s) | Orth K₀ w s u} ≤ n ^ 2 * (2 ^ s) ^ (n - (k + 1) - 1) := by
  have ne : (0 : ZMod (2 ^ s)) ≠ 1 := by
    have : Fact (1 < 2 ^ s) := ⟨Nat.one_lt_two_pow (by omega)⟩
    exact zero_ne_one
  let S : Fin n → Finset (Fin n → ZMod (2 ^ s)) := fun i₁ => univ.filter fun u => Orth K₀ w s u ∧ u i₁ = 1
  have each : ∀ i₁, #(S i₁) ≤ (2 ^ s) ^ (n - (k + 1) - 1) := by
    intro i₁
    by_cases h : i₁ ∈ K₀
    · have : S i₁ = ∅ := by
        rw [filter_eq_empty_iff]
        rintro u - ⟨h1, h2⟩
        exact ne ((h1.1 i₁ h).symm.trans h2)
      rw [this, card_empty]; exact Nat.zero_le _
    · obtain ⟨i₂, h2, w2⟩ := two i₁
      have h2K : i₂ ∉ K₀ := fun h => w2 (dis i₂ h)
      have cR : #(insert i₂ (insert i₁ K₀)) = k + 2 := by
        rw [card_insert_of_notMem, card_insert_of_notMem h, cK]
        rw [mem_insert, not_or]; exact ⟨h2, h2K⟩
      have := det_count (S i₁) (insert i₂ (insert i₁ K₀)) (by
        intro u hu u' hu' e
        obtain ⟨-, ⟨a1, -, a3⟩, a4⟩ := mem_filter.1 hu
        obtain ⟨-, ⟨b1, -, b3⟩, b4⟩ := mem_filter.1 hu'
        have off : ∀ i, i ≠ i₂ → u i = u' i := by
          intro i hi
          by_cases h1 : i = i₁
          · rw [h1, a4, b4]
          · by_cases hK : i ∈ K₀
            · rw [a1 i hK, b1 i hK]
            · exact e i (by simp [hi, h1, hK])
        funext i
        by_cases hi : i = i₂
        · subst hi
          have c := a3.trans b3.symm
          rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase (a := i) univ (fun i => ((w i : ℤ) : ZMod (2 ^ s)) * u' i) (mem_univ i),
            sum_congr rfl fun j hj => by rw [off j (ne_of_mem_erase hj)]] at c
          have c := add_right_cancel c
          cases hw : w i with
          | zero => exact absurd hw w2
          | neg => rw [hw] at c; simpa using c
          | pos => rw [hw] at c; simpa using c
        · exact off i hi)
      rw [cR, ZMod.card] at this
      exact this
  calc _ ≤ #((univ : Finset (Fin n)).biUnion S) := card_le_card fun u hu => by
        have h := (mem_filter.1 hu).2
        obtain ⟨i, hi⟩ := h.2.1
        exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, h, hi⟩⟩
    _ ≤ ∑ i, #(S i) := card_biUnion_le
    _ ≤ ∑ _i : Fin n, (2 ^ s) ^ (n - (k + 1) - 1) := sum_le_sum fun i _ => each i
    _ = n * (2 ^ s) ^ (n - (k + 1) - 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_self n)

/-- The number of sets of at most τn elements. -/
lemma small_sets {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1 / 2) (n : ℕ) :
    (#{s : Finset (Fin n) | (#s : ℝ) ≤ τ * n} : ℝ) ≤ Real.exp (n * Real.binEntropy τ) := by
  have q0 : 0 < 1 - τ := by linarith
  have key : ∀ x ∈ (univ.filter fun x : Fin n → Bool => (ones x : ℝ) ≤ τ * n), Real.exp (-(n * Real.binEntropy τ)) ≤ bt τ x := by
    intro x hx
    have := (mem_filter.1 hx).2
    rw [bt_log h0 (by linarith), Fintype.card_fin, entropy_eq]
    apply Real.exp_le_exp.2
    have l : Real.log τ ≤ Real.log (1 - τ) := Real.log_le_log h0 (by linarith)
    have := mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 l)
    linarith
  have tot : (#(univ.filter fun x : Fin n → Bool => (ones x : ℝ) ≤ τ * n) : ℝ) * Real.exp (-(n * Real.binEntropy τ)) ≤ 1 := by
    rw [← nsmul_eq_mul, ← sum_const, ← bt_sum (J := Fin n) τ]
    refine (sum_le_sum key).trans ?_
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => bt_nonneg h0.le (by linarith) x) (le_of_eq ?_)
    exact sum_inst fun x => rfl
  have cc : #{s : Finset (Fin n) | (#s : ℝ) ≤ τ * n} ≤ #(univ.filter fun x : Fin n → Bool => (ones x : ℝ) ≤ τ * n) := by
    apply card_le_card_of_injOn (fun s i => decide (i ∈ s))
    · intro s hs
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, le_trans (le_of_eq ?_) (mem_filter.1 (mem_coe.1 hs)).2⟩)
      unfold ones; simp
    · intro s _ s' _ e
      ext i; simpa using congrFun e i
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at tot
  exact le_trans (by exact_mod_cast cc) tot

/-- The number of sparse sign vectors. -/
lemma sparse_card {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1 / 2) (n : ℕ) :
    (#{w : Fin n → SignType | (#{i | w i ≠ 0} : ℝ) ≤ τ * n} : ℝ) ≤ Real.exp (n * (Real.binEntropy τ + τ * Real.log 2)) := by
  have inj : #{w : Fin n → SignType | (#{i | w i ≠ 0} : ℝ) ≤ τ * n} ≤
      #(({s : Finset (Fin n) | (#s : ℝ) ≤ τ * n} : Finset _).sigma fun s => s.powerset) := by
    apply card_le_card_of_injOn (fun w => ⟨univ.filter fun i => w i ≠ 0, univ.filter fun i => w i = 1⟩)
    · intro w hw
      refine mem_coe.2 (mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hw)).2⟩, mem_powerset.2 fun i hi => ?_⟩)
      have := (mem_filter.1 hi).2
      exact mem_filter.2 ⟨mem_univ _, by rw [this]; decide⟩
    · intro w _ w' _ e
      simp only [Sigma.mk.injEq, heq_eq_eq] at e
      funext i
      have a := Finset.ext_iff.1 e.1 i
      have b := Finset.ext_iff.1 e.2 i
      simp only [mem_filter, mem_univ, true_and] at a b
      revert a b; generalize w i = x; generalize w' i = y; revert x y; decide
  calc _ ≤ ∑ s ∈ ({s : Finset (Fin n) | (#s : ℝ) ≤ τ * n} : Finset _), (#s.powerset : ℝ) := by
        rw [← Nat.cast_sum, ← card_sigma]; exact_mod_cast inj
    _ ≤ ∑ _s ∈ ({s : Finset (Fin n) | (#s : ℝ) ≤ τ * n} : Finset _), Real.exp (τ * n * Real.log 2) := by
        apply sum_le_sum; intro s hs
        rw [card_powerset]; push_cast
        calc (2 : ℝ) ^ #s = Real.exp (#s * Real.log 2) := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
          _ ≤ _ := by
            have := (mem_filter.1 hs).2
            have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            gcongr
    _ = #{s : Finset (Fin n) | (#s : ℝ) ≤ τ * n} * Real.exp (τ * n * Real.log 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (n * Real.binEntropy τ) * Real.exp (τ * n * Real.log 2) := by gcongr; exact small_sets h0 h1 n
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end MarginGain
