module

public import Review.ExpansionSecondProof.Entry3
public import Mathlib.Combinatorics.SetFamily.LYM

@[expose] public section

/-! # The probability of a zero sum with few or many signs -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight exchange)

/-- A sign as a letter. -/
def sg (b : Bool) : Fin 3 := if b then 1 else 2
def bv (b : Bool) : ℤ := if b then 1 else -1

theorem letter3_sg (b : Bool) : letter3 (sg b) = bv b := by cases b <;> rfl

/-- The sign words with a given value. -/
def solutions {k : ℕ} (z : Fin k → ℤ) (t : ℤ) : Finset (Fin k → Bool) :=
  univ.filter fun b => ∑ i, z i * bv (b i) = t

theorem card_solutions_abs {k : ℕ} (z : Fin k → ℤ) (t : ℤ) :
    (solutions z t).card ≤ (solutions (fun i => |z i|) t).card := by
  refine card_le_card_of_injOn (fun b i => if 0 ≤ z i then b i else !b i) ?_ ?_
  · intro b hb
    have hb := (mem_filter.mp hb).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← hb]
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    split
    · next h => rw [abs_of_nonneg h]
    · next h => rw [abs_of_neg (not_le.mp h)]; cases b i <;> simp [bv]
  · intro b _ b' _ h
    funext i
    have := congrFun h i
    dsimp only at this
    split at this
    · exact this
    · exact Bool.not_inj this

/-- Sperner's bound for positive coefficients. -/
theorem card_solutions_le {k : ℕ} (z : Fin k → ℤ) (hz : ∀ i, 0 < z i) (t : ℤ) :
    (solutions z t).card ≤ k.choose (k/2) := by
  let F (b : Fin k → Bool) : Finset (Fin k) := univ.filter fun i => b i = true
  have hF : Injective F := by
    intro b b' h
    funext i
    have := Finset.ext_iff.mp h i
    simp only [F, mem_filter, mem_univ, true_and] at this
    exact Bool.eq_iff_iff.mpr this
  have hanti : IsAntichain (· ⊆ ·) (((solutions z t).image F : Finset _) : Set (Finset (Fin k))) := by
    intro A hA B hB hne hAB
    obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hA)
    obtain ⟨b', hb', rfl⟩ := mem_image.mp (mem_coe.mp hB)
    have hb := (mem_filter.mp hb).2
    have hb' := (mem_filter.mp hb').2
    have hle : ∀ i, z i * bv (b i) ≤ z i * bv (b' i) := by
      intro i
      refine mul_le_mul_of_nonneg_left ?_ (hz i).le
      by_cases h : b i = true
      · have : b' i = true := (mem_filter.mp (hAB (mem_filter.mpr ⟨mem_univ i, h⟩))).2
        rw [h, this]
      · rw [Bool.not_eq_true] at h
        rw [h]; cases b' i <;> simp [bv]
    have heq := (sum_eq_sum_iff_of_le fun i _ => hle i).mp (hb.trans hb'.symm)
    refine hne (congrArg F (funext fun i => ?_))
    have := mul_left_cancel₀ (hz i).ne' (heq i (mem_univ i))
    revert this
    cases b i <;> cases b' i <;> simp [bv]
  have := hanti.sperner
  rwa [card_image_of_injective _ hF, Fintype.card_fin] at this

theorem card_solutions_five (z : Fin 5 → ℤ) (hz : ∀ i, z i ≠ 0) (t : ℤ) :
    (solutions z t).card ≤ 10 :=
  (card_solutions_abs z t).trans (card_solutions_le _ (fun i => abs_pos.mpr (hz i)) t)

theorem card_solutions_one (z : Fin 1 → ℤ) (hz : ∀ i, z i ≠ 0) : (solutions z 0).card = 0 := by
  rw [card_eq_zero, solutions, filter_eq_empty_iff]
  intro b _ h
  have := hz 0
  rw [Fin.sum_univ_one] at h
  cases hb : b 0 <;> simp [hb, bv] at h <;> omega

theorem card_solutions_two (z : Fin 2 → ℤ) (hz : |z 0| ≠ |z 1|) : (solutions z 0).card = 0 := by
  rw [card_eq_zero, solutions, filter_eq_empty_iff]
  intro b _ h
  apply hz
  rw [abs_eq_abs]
  rw [Fin.sum_univ_two] at h
  cases hb : b 0 <;> cases hb' : b 1 <;> simp [hb, hb', bv] at h <;> omega

/-- The number of sign words as a sum over the first letter. -/
theorem card_solutions_cons {k : ℕ} (z : Fin (k+1) → ℤ) (t : ℤ) :
    (solutions z t).card = (solutions (fun i => z i.succ) (t - z 0)).card +
      (solutions (fun i => z i.succ) (t + z 0)).card := by
  have h (k : ℕ) (z : Fin k → ℤ) (t : ℤ) : (solutions z t).card =
      ∑ b : Fin k → Bool, if ∑ i, z i * bv (b i) = t then 1 else 0 := by
    rw [solutions, card_filter]
  rw [h, h, h, ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k+1) => Bool), Fintype.sum_prod_type,
    Fintype.sum_bool]
  congr 1 <;> refine sum_congr rfl fun b _ => ?_ <;>
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, bv]
  · refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl <;> simp at * <;> linarith
  · refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl <;> simp at * <;> linarith

theorem card_solutions_zero (z : Fin 0 → ℤ) (t : ℤ) :
    (solutions z t).card = if t = 0 then 1 else 0 := by
  rw [solutions, card_filter]
  simp [eq_comm]

theorem three_aux (a b c : ℤ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) :
    ((((if 0 - a - b - c = 0 then 1 else 0) + if 0 - a - b + c = 0 then 1 else 0) +
    ((if 0 - a + b - c = 0 then 1 else 0) + if 0 - a + b + c = 0 then 1 else 0)) +
    (((if 0 + a - b - c = 0 then 1 else 0) + if 0 + a - b + c = 0 then 1 else 0) +
    ((if 0 + a + b - c = 0 then 1 else 0) + if 0 + a + b + c = 0 then 1 else 0)) : ℕ) ≤ 2 := by
  repeat' (first | (exfalso; omega) | omega | split)

theorem card_solutions_three (z : Fin 3 → ℤ) (hz : ∀ i, z i ≠ 0) : (solutions z 0).card ≤ 2 := by
  refine (card_solutions_abs z 0).trans ?_
  have h := three_aux _ _ _ (abs_pos.mpr (hz 0)) (abs_pos.mpr (hz 1)) (abs_pos.mpr (hz 2))
  rw [card_solutions_cons]
  simp_rw [card_solutions_cons, card_solutions_zero]
  exact h

theorem four_aux (a b c d : ℤ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d)
    (hne : ¬ (a = b ∧ a = c ∧ a = d)) :
    ((((if 0 + a - b - c - d = 0 then 1 else 0) + if 0 + a - b - c + d = 0 then 1 else 0) +
    ((if 0 + a - b + c - d = 0 then 1 else 0) + if 0 + a - b + c + d = 0 then 1 else 0)) +
    (((if 0 + a + b - c - d = 0 then 1 else 0) + if 0 + a + b - c + d = 0 then 1 else 0) +
    ((if 0 + a + b + c - d = 0 then 1 else 0) + if 0 + a + b + c + d = 0 then 1 else 0)) : ℕ) ≤ 2 := by
  repeat' (first | (exfalso; omega) | omega | split)

theorem four_aux' (a b c d : ℤ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d)
    (hne : ¬ (a = b ∧ a = c ∧ a = d)) :
    ((((if 0 - a - b - c - d = 0 then 1 else 0) + if 0 - a - b - c + d = 0 then 1 else 0) +
    ((if 0 - a - b + c - d = 0 then 1 else 0) + if 0 - a - b + c + d = 0 then 1 else 0)) +
    (((if 0 - a + b - c - d = 0 then 1 else 0) + if 0 - a + b - c + d = 0 then 1 else 0) +
    ((if 0 - a + b + c - d = 0 then 1 else 0) + if 0 - a + b + c + d = 0 then 1 else 0)) : ℕ) ≤ 2 := by
  repeat' (first | (exfalso; omega) | omega | split)

theorem card_solutions_four (z : Fin 4 → ℤ) (hz : ∀ i, z i ≠ 0)
    (hne : ¬ (|z 0| = |z 1| ∧ |z 0| = |z 2| ∧ |z 0| = |z 3|)) : (solutions z 0).card ≤ 5 := by
  refine (card_solutions_abs z 0).trans ?_
  have h := four_aux _ _ _ _ (abs_pos.mpr (hz 0)) (abs_pos.mpr (hz 1)) (abs_pos.mpr (hz 2))
    (abs_pos.mpr (hz 3)) hne
  have h' := four_aux' _ _ _ _ (abs_pos.mpr (hz 0)) (abs_pos.mpr (hz 1)) (abs_pos.mpr (hz 2))
    (abs_pos.mpr (hz 3)) hne
  rw [card_solutions_cons]
  simp_rw [card_solutions_cons, card_solutions_zero]
  exact (Nat.add_le_add h' h).trans (by norm_num)

theorem mass_card_le {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {E : Ω → Prop} {c : ℝ}
    (h : ∀ x, E x → p x ≤ c) : mass p E ≤ (univ.filter E).card * c := by
  unfold mass
  rw [← sum_filter, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ c fun x hx => h x (mem_filter.mp hx).2

/-- Sign words give all but a small part of the mass of a short word. -/
theorem mass_word_le {k K : ℕ} {l : Fin 3 → ℝ} (hl : Law l) {w : ℝ} (hw : l 0 ≤ w)
    (hw' : ∀ a, l a ≤ 1/2 + w) (E : (Fin k → Fin 3) → Prop)
    (hK : ∀ s : Finset (Fin k → Bool), (∀ b ∈ s, E fun i => sg (b i)) → s.card ≤ K) :
    mass (weight fun _ : Fin k => l) E ≤ K * (1/2 + w)^k + k * w := by
  have hlaw := Law.weight (ι := Fin k) fun _ => hl
  have hw₀ : 0 ≤ w := (hl.nonneg 0).trans hw
  have h₁ : mass (weight fun _ : Fin k => l) (fun x => ∃ i ∈ (univ : Finset (Fin k)), x i = 0) ≤
      k * w := by
    refine (mass_exists_mem_le_card hlaw.nonneg _ _ (c := w) fun i _ => ?_).trans_eq (by simp)
    have := mass_fresh (fun _ : Fin k => hl) i (fun _ => True) (fun _ a => a = 0)
      (fun _ _ => Iff.rfl) (fun _ _ => rfl) (c := w) fun _ _ => by
        refine le_trans (le_of_eq ?_) hw
        unfold mass
        refine (sum_eq_single 0 (fun a _ ha => ite_eq_right ha) fun h => absurd (mem_univ _) h).trans ?_
        exact ite_eq_left rfl
    simp only [true_and] at this
    refine this.trans ?_
    have := mass_le_one hlaw fun _ => True
    nlinarith
  have h₂ : mass (weight fun _ : Fin k => l) (fun x => E x ∧ ∀ i, x i ≠ 0) ≤ K * (1/2+w)^k := by
    refine (mass_card_le (c := (1/2+w)^k) fun x _ => ?_).trans ?_
    · unfold weight
      refine (prod_le_prod₀ (fun i _ => hl.nonneg _) fun i _ => hw' (x i)).trans_eq ?_
      simp
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := hK ((univ.filter fun x : Fin k → Fin 3 => E x ∧ ∀ i, x i ≠ 0).image
        fun x i => decide (x i = 1)) ?_
      · rw [card_image_of_injOn] at this
        · exact_mod_cast this
        · intro x hx y hy h
          have hx := (mem_filter.mp hx).2.2
          have hy := (mem_filter.mp hy).2.2
          funext i
          have h₁ := congrFun h i
          have h₂ := hx i
          have h₃ := hy i
          dsimp only at h₁
          revert h₁ h₂ h₃
          generalize x i = a
          generalize y i = b
          fin_cases a <;> fin_cases b <;> simp
      · intro b hb
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
        obtain ⟨hE, h₀⟩ := (mem_filter.mp hx).2
        have hs : (fun i => sg (decide (x i = 1))) = x := by
          funext i
          have := h₀ i
          revert this
          generalize x i = a
          fin_cases a <;> simp [sg]
        rw [hs]; exact hE
  refine (mass_mono hlaw.nonneg (F := fun x => (E x ∧ ∀ i, x i ≠ 0) ∨
    ∃ i ∈ (univ : Finset (Fin k)), x i = 0) fun x hx => ?_).trans
    ((mass_or_le hlaw.nonneg _ _).trans (add_le_add h₂ h₁))
  by_cases h : ∃ i ∈ (univ : Finset (Fin k)), x i = 0
  · exact Or.inr h
  · push Not at h
    exact Or.inl ⟨hx, fun i => h i (mem_univ i)⟩

/-- The test on a few coordinates bounds the whole test. -/
theorem mass_dot3_le_block {m k : ℕ} {l : Fin 3 → ℝ} (hl : Law l) (e : Fin k ↪ Fin m)
    (z : Fin m → ℤ) {c : ℝ}
    (h : ∀ t : ℤ, ((∀ i, z i ≠ 0 → i ∈ Set.range e) → t = 0) →
      mass (weight fun _ : Fin k => l) (fun x => ∑ i, z (e i) * letter3 (x i) = t) ≤ c) :
    mass (weight fun _ : Fin m => l) (fun y => dot3 z y = 0) ≤ c := by
  refine mass_block (fun _ => hl) (univ.map e) _ fun y => ?_
  let f : Fin k ≃ {i // i ∈ univ.map e} :=
    Equiv.ofBijective (fun i => ⟨e i, mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩) ⟨
      fun a b hab => e.injective (congrArg Subtype.val hab), fun ⟨i, hi⟩ => by
        obtain ⟨a, _, ha⟩ := mem_map.mp hi
        exact ⟨a, Subtype.ext ha⟩⟩
  rw [← mass_reindex f]
  let o (i : Fin m) : Fin 3 := if hi : i ∉ univ.map e then y ⟨i, hi⟩ else 0
  have key (x : Fin k → Fin 3) (g : Fin m → Fin 3) (hx : ∀ i, g (e i) = x i)
      (hy : ∀ i ∉ univ.map e, g i = o i) : dot3 z g = 0 ↔
        ∑ i, z (e i) * letter3 (x i) = -∑ i ∈ (univ.map e)ᶜ, z i * letter3 (o i) := by
    unfold dot3
    rw [← sum_add_sum_compl (univ.map e), sum_map]
    have h₁ : ∑ i, z (e i) * letter3 (g (e i)) = ∑ i, z (e i) * letter3 (x i) :=
      sum_congr rfl fun i _ => by rw [hx]
    have h₂ : ∑ i ∈ (univ.map e)ᶜ, z i * letter3 (g i) =
        ∑ i ∈ (univ.map e)ᶜ, z i * letter3 (o i) :=
      sum_congr rfl fun i hi => by rw [hy i (mem_compl.mp hi)]
    rw [h₁, h₂]
    constructor <;> intro h <;> linear_combination h
  refine le_trans (le_of_eq (mass_congr fun x => key x _ (fun i => ?_) fun i hi => ?_))
    (h (-∑ i ∈ (univ.map e)ᶜ, z i * letter3 (o i)) fun hz => ?_)
  · have hi : e i ∈ univ.map e := mem_map.mpr ⟨i, mem_univ _, rfl⟩
    rw [dite_eq_left hi]
    exact congrArg x (f.symm_apply_apply i)
  · rw [dite_eq_right hi]
    simp only [o]
    rw [dite_eq_left hi]
  · rw [neg_eq_zero]
    refine sum_eq_zero fun i hi => ?_
    by_cases h₀ : z i = 0
    · rw [h₀, zero_mul]
    · obtain ⟨a, ha⟩ := hz i h₀
      exact absurd (mem_map.mpr ⟨a, mem_univ _, ha⟩) (mem_compl.mp hi)

/-- Two or four nonzero coordinates of one magnitude. -/
def Paired {m : ℕ} (z : Fin m → ℤ) : Prop :=
  ((univ.filter fun i => z i ≠ 0).card = 2 ∨ (univ.filter fun i => z i ≠ 0).card = 4) ∧
    ∃ c : ℤ, 0 < c ∧ ∀ i, z i ≠ 0 → |z i| = c

/-- The bound on a point probability outside pairs and fours. -/
def atomMax (w : ℝ) : ℝ := 5/16 * (1 + 2*w)^5 + 5*w

theorem mass_unpaired_le {m : ℕ} {l : Fin 3 → ℝ} (hl : Law l) {w : ℝ} (hw : l 0 ≤ w)
    (hw' : ∀ a, l a ≤ 1/2 + w) (z : Fin m → ℤ) (hz : z ≠ 0) (hP : ¬ Paired z) :
    mass (weight fun _ : Fin m => l) (fun y => dot3 z y = 0) ≤ atomMax w := by
  have hw₀ : 0 ≤ w := (hl.nonneg 0).trans hw
  have num {k K : ℕ} (hk : k ≤ 5) (hK : (K:ℝ) ≤ 5/16 * 2^k) :
      (K:ℝ) * (1/2+w)^k + k*w ≤ atomMax w := by
    unfold atomMax
    have h₁ : (K:ℝ) * (1/2+w)^k ≤ 5/16 * (1+2*w)^k := by
      calc _ ≤ 5/16 * 2^k * (1/2+w)^k := mul_le_mul_of_nonneg_right hK (by positivity)
        _ = 5/16 * (1+2*w)^k := by rw [mul_assoc, ← mul_pow]; ring_nf
    have h₂ : (1+2*w)^k ≤ (1+2*w)^5 := pow_le_pow_right₀ (by linarith) hk
    have h₃ : (k:ℝ) ≤ 5 := by exact_mod_cast hk
    nlinarith
  have sol {k K : ℕ} (e : Fin k ↪ Fin m) (t : ℤ) (h : (solutions (fun i => z (e i)) t).card ≤ K)
      (s : Finset (Fin k → Bool))
      (hs : ∀ b ∈ s, ∑ i, z (e i) * letter3 (sg (b i)) = t) : s.card ≤ K := by
    refine (card_le_card fun b hb => ?_).trans h
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa only [letter3_sg] using hs b hb
  set S := univ.filter fun i => z i ≠ 0 with hS
  by_cases h5 : 5 ≤ S.card
  · obtain ⟨S', hS', hc⟩ := exists_subset_card_eq h5
    let e := (S'.orderEmbOfFin hc).toEmbedding
    have he (i) : z (e i) ≠ 0 := (mem_filter.mp (hS' (S'.orderEmbOfFin_mem hc i))).2
    refine mass_dot3_le_block hl e z fun t _ => (mass_word_le (K := 10) hl hw hw' _ ?_).trans
      (num le_rfl (by norm_num))
    exact sol e t (card_solutions_five _ he t)
  · obtain ⟨k, hk⟩ : ∃ k, S.card = k := ⟨_, rfl⟩
    let e := (S.orderEmbOfFin hk).toEmbedding
    have he (i) : z (e i) ≠ 0 := (mem_filter.mp (S.orderEmbOfFin_mem hk i)).2
    have hr (i) (hi : z i ≠ 0) : i ∈ Set.range e := by
      have := S.range_orderEmbOfFin hk
      change i ∈ Set.range (S.orderEmbOfFin hk)
      rw [this]; exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hi⟩)
    have hPn (h24 : k = 2 ∨ k = 4) (c : ℤ) (hc : 0 < c) : ¬ ∀ i, |z (e i)| = c := by
      intro h
      refine hP ⟨by rw [← hS, hk]; exact h24, c, hc, fun i hi => ?_⟩
      obtain ⟨a, rfl⟩ := hr i hi
      exact h a
    have main (K : ℕ) (hK : (K:ℝ) ≤ 5/16 * 2^k)
        (h : (solutions (fun i => z (e i)) 0).card ≤ K) :
        mass (weight fun _ : Fin m => l) (fun y => dot3 z y = 0) ≤ atomMax w :=
      mass_dot3_le_block hl e z fun t ht => by
        rw [ht hr]
        refine (mass_word_le (K := K) hl hw hw' _ ?_).trans (num (by omega) hK)
        exact sol e 0 h
    have hk5 : k < 5 := by omega
    clear_value e
    interval_cases k
    · refine absurd (card_eq_zero.mp hk) ?_
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
      exact ne_empty_of_mem (mem_filter.mpr ⟨mem_univ j, hj⟩)
    · exact main 0 (by norm_num) (card_solutions_one _ he).le
    · refine main 0 (by norm_num) (card_solutions_two _ fun h => ?_).le
      refine hPn (Or.inl rfl) _ (abs_pos.mpr (he 0)) fun i => ?_
      fin_cases i
      · rfl
      · exact h.symm
    · exact main 2 (by norm_num) (card_solutions_three _ he)
    · refine main 5 (by norm_num) (card_solutions_four _ he fun h => ?_)
      refine hPn (Or.inr rfl) _ (abs_pos.mpr (he 0)) fun i => ?_
      fin_cases i
      · rfl
      · exact h.1.symm
      · exact h.2.1.symm
      · exact h.2.2.symm

end FiniteMath.SecondTerm
end
