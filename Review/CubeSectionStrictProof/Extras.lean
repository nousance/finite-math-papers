module

public import Review.CubeSectionStrictProof.Bound
public import Review.CubeSectionStrictProof.Circ
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
/-! # The other statements of Appendix C -/

noncomputable section
namespace CubeStrict
open Finset FiniteMath.Verification.CubeSectionThresholds
open scoped Classical

lemma rpow_half {c K h : ℝ} (_hc : 0 ≤ c) (hK : 0 < K) (hh : 0 ≤ h) (h1 : c^2 * (4+h) ≤ 4 * K^2) :
    c / K ≤ (1 + h/4)^(-(1/2) : ℝ) := by
  have h2 : (0:ℝ) < 1 + h/4 := by positivity
  rw [Real.rpow_neg h2.le, ← Real.sqrt_eq_rpow, ← one_div, le_div_iff₀ (Real.sqrt_pos.mpr h2)]
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [mul_pow, Real.sq_sqrt h2.le, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem fresh_inputs {m : ℕ} (hm : 2 ≤ m) (c₀ : ℝ) (c : Fin m → ℝ) (hc : ∀ i, c i ≠ 0) :
    (passCount c₀ c : ℝ) / 2^m ≤ ((m+1).choose ((m+1)/2) : ℝ) / 2^m ∧
    ((m+1).choose ((m+1)/2) : ℝ) / 2^m ≤ (1 + (m:ℝ)/4)^(-(1/2) : ℝ) := by
  constructor
  · have h := pass_card c hc c₀
    rw [Fintype.card_fin] at h
    have h3 := systemCount_sols (fun _ : Fin 1 => c) (fun _ => c₀) {0}
    have h4 : passCount c₀ c = systemCount (fun _ : Fin 1 => c) (fun _ => c₀) {0} := by
      unfold passCount systemCount; congr 1; ext x; simp
    have h5 : #(sols (fun _ : Fin 1 => c) (fun _ => c₀) {0}) ≤ (m+1).choose ((m+1)/2) := by
      refine le_trans (card_le_card fun x hx => ?_) h
      exact mem_filter.mpr ⟨mem_univ _, mem_sols.mp hx 0 (mem_singleton_self 0)⟩
    gcongr
    rw [h4, h3]; exact_mod_cast h5
  · refine rpow_half (by positivity) (by positivity) (by positivity) ?_
    have h := choose_sq m hm
    have h2 : ((2:ℝ)^m)^2 = 4^m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h2]; exact_mod_cast h

/-- The selected tests in order form a stage. -/
lemma ordered_stage {ι : Type*} [Fintype ι] {m : ℕ} (a : Fin m → ι → ℝ) (b : Fin m → ℝ)
    (h : ∀ j, 2 ≤ #(univ.filter fun i => a j i ≠ 0 ∧ ∀ l < j, a l i = 0)) (t : ℕ) (ht : t ≤ m) :
    Stage a b (univ.filter fun i => ∃ j : Fin m, (j:ℕ) < t ∧ a j i ≠ 0) (univ.filter fun j : Fin m => (j:ℕ) < t) := by
  induction t with
  | zero => convert Stage.zero a b <;> simp
  | succ t ih =>
    let j : Fin m := ⟨t, by omega⟩
    have h1 := (ih (by omega)).step (j := j) (by
      refine (h j).trans (card_le_card fun i hi => ?_)
      obtain ⟨h1, h2⟩ := (mem_filter.mp hi).2
      refine mem_sdiff.mpr ⟨mem_supp.mpr h1, fun h3 => ?_⟩
      obtain ⟨l, hl, hl'⟩ := (mem_filter.mp h3).2
      exact hl' (h2 l hl))
    convert h1.1 using 1
    · ext i
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_supp]
      constructor
      · rintro ⟨l, hl, hl'⟩
        by_cases h3 : (l:ℕ) < t
        · exact Or.inl ⟨l, h3, hl'⟩
        · right; have : l = j := Fin.ext (by simp [j]; omega)
          rwa [← this]
      · rintro (⟨l, hl, hl'⟩ | h3)
        · exact ⟨l, by omega, hl'⟩
        · exact ⟨j, by simp [j], h3⟩
    · ext l
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, j]
      omega

theorem selected {k m : ℕ} (a : Fin m → Fin k → ℝ) (b : Fin m → ℝ)
    (h : ∀ j, 2 ≤ #(univ.filter fun i => a j i ≠ 0 ∧ ∀ l < j, a l i = 0)) :
    (systemCount a b univ : ℝ) / 2^k ≤
      (1 + (#(univ.filter fun i => ∃ j, a j i ≠ 0) : ℝ)/4)^(-(1/2) : ℝ) := by
  have h1 := (ordered_stage a b h m le_rfl).dens
  have e1 : (univ.filter fun j : Fin m => (j:ℕ) < m) = univ := by ext j; simp
  have e2 : (univ.filter fun i => ∃ j : Fin m, (j:ℕ) < m ∧ a j i ≠ 0) = univ.filter fun i => ∃ j, a j i ≠ 0 := by
    ext j; simp
  rw [e1, e2, ← systemCount_sols, Fintype.card_fin] at h1
  refine rpow_half (by positivity) (by positivity) (by positivity) ?_
  exact_mod_cast h1

theorem carries (T E : ℕ) (l : List ℕ) (hl : l.length ≤ T) :
    ⌊(l.map fun e => (1/2 : ℝ)^e).sum * 2^E⌋₊ =
      ⌊((l.filter fun e => e ≤ E + T).map fun e => (1/2 : ℝ)^e).sum * 2^E⌋₊ := by
  -- both sums over the positions of the list
  let X : Finset (Fin l.length) := univ
  let e : Fin l.length → ℕ := fun i => l.get i
  have h1 : (l.map fun e => (1/2 : ℝ)^e).sum = ∑ x ∈ X, (1/2:ℝ)^e x :=
    (Fin.sum_univ_fun_getElem l fun e => (1/2 : ℝ)^e).symm
  have h2 : ∀ l : List ℕ, ((l.filter fun e => e ≤ E + T).map fun e => (1/2 : ℝ)^e).sum =
      (l.map fun e => if e ≤ E+T then (1/2 : ℝ)^e else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => by_cases hx : x ≤ E+T <;> simp only [hx, List.filter_cons, List.map_cons, List.sum_cons,
        decide_true, decide_false, ite_true, ite_false, ih, zero_add, Bool.false_eq_true]
  have h3 : ((l.filter fun e => e ≤ E + T).map fun e => (1/2 : ℝ)^e).sum =
      ∑ x ∈ X.filter (e · ≤ E+T), (1/2:ℝ)^e x := by
    rw [h2, sum_filter]
    exact (Fin.sum_univ_fun_getElem l fun e => if e ≤ E+T then (1/2 : ℝ)^e else 0).symm
  rw [h1, h3]
  have hX : #X ≤ T := by simpa [X] using hl
  set p := ∑ x ∈ X, (1/2:ℝ)^e x
  set s := ∑ x ∈ X.filter (e · ≤ E+T), (1/2:ℝ)^e x
  have hsp : s ≤ p := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  have hs0 : 0 ≤ s := sum_nonneg fun _ _ => by positivity
  refine le_antisymm ?_ (Nat.floor_le_floor (by gcongr))
  set n := ⌊p * 2^E⌋₊
  have hn : (n:ℝ) ≤ p * 2^E := Nat.floor_le (by positivity)
  by_contra hcon
  push Not at hcon
  have hlt : s * 2^E < n := (Nat.floor_lt (by positivity)).mp hcon
  have hc : Cut ((n:ℝ)/2^E) E T := Or.inr ⟨n, by field_simp⟩
  have g1 := (compare_sum hc X e hX).1
  have g2 := (compare_sum hc (X.filter (e · ≤ E+T)) e ((card_le_card (filter_subset _ _)).trans hX)).1
  rw [filter_filter] at g2
  simp only [and_self] at g2
  have h5 : p < (n:ℝ)/2^E := g1.mpr (g2.mp (by rw [lt_div_iff₀ (by positivity)]; exact hlt))
  rw [lt_div_iff₀ (by positivity)] at h5
  linarith

theorem dyadic {α₀ : ℝ} (h₀ : 0 < α₀) : ∃ C : ℕ, ∀ α : ℝ, α₀ ≤ α → α ≤ 1 →
    ∀ e : ℕ, (∃ n : ℕ, α * 2^e = n) →
      controls α + 2^controls α * (stop α + 2^controls α) ≤ C * (1 + e) := by
  refine ⟨controls α₀ + 2^controls α₀ * (1 + 2^controls α₀), fun α h1 h2 e he => ?_⟩
  have h3 : controls α ≤ controls α₀ := by
    refine Nat.floor_le_floor ?_
    have : α⁻¹ ≤ α₀⁻¹ := inv_anti₀ h₀ h1
    have h4 : 0 ≤ α⁻¹ := inv_nonneg.mpr (h₀.le.trans h1)
    gcongr
  have h4 : stop α ≤ e := stop_le_of_cut (h₀.trans_le h1) h2 (Or.inr he)
  have h5 : 2^controls α ≤ 2^controls α₀ := Nat.pow_le_pow_right (by norm_num) h3
  calc _ ≤ controls α₀ + 2^controls α₀ * (e + 2^controls α₀) := by gcongr
    _ ≤ _ := by
      set c := controls α₀; set t := 2^c
      nlinarith [Nat.zero_le (c*e), Nat.zero_le (t*t*e)]

end CubeStrict
