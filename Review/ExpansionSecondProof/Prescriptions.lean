module

public import Review.ExpansionSecondProof.Outside

@[expose] public section

/-! # The union of the prescribed pairs and fours -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function Matrix Filter Topology
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight exchange)

variable {m n : ℕ}

/-! ## Weighted Bonferroni inequalities -/

theorem bonferroni {Ω κ : Type} [Fintype Ω] [DecidableEq κ] {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    (I : Finset κ) (E : κ → Ω → Prop) {b : ℝ} (hb₀ : 0 ≤ b)
    (hb : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → mass p (fun x => E i x ∧ E j x) ≤ b) :
    |mass p (fun x => ∃ i ∈ I, E i x) - ∑ i ∈ I, mass p (E i)| ≤ (I.card:ℝ)^2 * b := by
  have hup := mass_exists_mem_le hp I E
  have hpt (x : Ω) : ∑ i ∈ I, (if E i x then p x else 0) ≤
      (if ∃ i ∈ I, E i x then p x else 0) +
        ∑ q ∈ I.offDiag, (if E q.1 x ∧ E q.2 x then p x else 0) := by
    set F := I.filter fun i => E i x with hF
    have h₁ : ∑ i ∈ I, (if E i x then p x else 0) = F.card * p x := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h₂ : ∑ q ∈ I.offDiag, (if E q.1 x ∧ E q.2 x then p x else 0) = F.offDiag.card * p x := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 3
      ext q
      simp only [mem_filter, mem_offDiag, hF]
      tauto
    rw [h₁, h₂, offDiag_card]
    by_cases h : ∃ i ∈ I, E i x
    · rw [ite_eq_left h]
      obtain ⟨i, hi, hiE⟩ := h
      have hpos : 1 ≤ F.card := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hiE⟩⟩
      have h₃ : (F.card : ℝ) ≤ 1 + ((F.card * F.card - F.card : ℕ) : ℝ) := by
        have : F.card ≤ 1 + (F.card * F.card - F.card) := by
          obtain ⟨k, hk⟩ : ∃ k, F.card = k+1 := ⟨F.card - 1, by omega⟩
          rw [hk]
          have : (k+1)*(k+1) - (k+1) = k*(k+1) := by
            rw [Nat.sub_eq_iff_eq_add (Nat.le_mul_self _)]; ring
          rw [this]; nlinarith
        exact_mod_cast this
      nlinarith [mul_le_mul_of_nonneg_right h₃ (hp x)]
    · have : F = ∅ := by
        rw [filter_eq_empty_iff]
        intro i hi hE; exact h ⟨i, hi, hE⟩
      rw [ite_eq_right h, this]; simp
  have hlow : ∑ i ∈ I, mass p (E i) ≤ mass p (fun x => ∃ i ∈ I, E i x) + (I.card:ℝ)^2 * b := by
    have h₁ : ∑ q ∈ I.offDiag, mass p (fun x => E q.1 x ∧ E q.2 x) ≤ (I.card:ℝ)^2 * b := by
      refine (sum_le_card_nsmul _ _ b fun q hq => ?_).trans ?_
      · obtain ⟨h₁, h₂, h₃⟩ := mem_offDiag.mp hq
        exact hb _ h₁ _ h₂ h₃
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hb₀
        rw [offDiag_card]
        calc ((I.card * I.card - I.card : ℕ) : ℝ) ≤ ((I.card * I.card : ℕ) : ℝ) := by
              exact_mod_cast Nat.sub_le _ _
          _ = _ := by push_cast; ring
    refine le_trans ?_ (add_le_add le_rfl h₁)
    unfold mass
    rw [sum_comm, sum_comm (s := I.offDiag), ← sum_add_distrib]
    exact sum_le_sum fun x _ => by convert hpt x
  rw [abs_le]
  constructor
  · linarith
  · have : 0 ≤ (I.card:ℝ)^2 * b := by positivity
    linarith

/-! ## Marginals -/

theorem mass_not {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp : Law p) (E : Ω → Prop) :
    mass p (fun x => ¬ E x) = 1 - mass p E := by
  rw [← hp.sum_one]
  unfold mass
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : E x <;> simp [h]

theorem mass_marginal_le {k : ℕ} {l : Fin 3 → ℝ} (hl : Law l) (e : Fin k ↪ Fin m)
    (E : (Fin k → Fin 3) → Prop) :
    mass (weight fun _ : Fin m => l) (fun y => E fun i => y (e i)) ≤
      mass (weight fun _ : Fin k => l) E := by
  refine mass_block (fun _ => hl) (univ.map e) _ fun y => ?_
  let f : Fin k ≃ {i // i ∈ univ.map e} :=
    Equiv.ofBijective (fun i => ⟨e i, Finset.mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩) ⟨
      fun a b hab => e.injective (congrArg Subtype.val hab), fun ⟨i, hi⟩ => by
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hi
        exact ⟨a, Subtype.ext ha⟩⟩
  rw [← mass_reindex f]
  refine le_of_eq (mass_congr fun x => ?_)
  have : (fun i => (fun i => if hi : i ∈ univ.map e then (x ∘ f.symm) ⟨i, hi⟩ else y ⟨i, hi⟩) (e i)) = x := by
    funext i
    have hi : e i ∈ univ.map e := Finset.mem_map.mpr ⟨i, mem_univ _, rfl⟩
    dsimp only
    rw [dite_eq_left hi]
    exact congrArg x (f.symm_apply_apply i)
  rw [this]

theorem mass_marginal {k : ℕ} {l : Fin 3 → ℝ} (hl : Law l) (e : Fin k ↪ Fin m)
    (E : (Fin k → Fin 3) → Prop) :
    mass (weight fun _ : Fin m => l) (fun y => E fun i => y (e i)) =
      mass (weight fun _ : Fin k => l) E := by
  refine le_antisymm (mass_marginal_le hl e E) ?_
  have h := mass_marginal_le hl e fun x => ¬ E x
  rw [mass_not (Law.weight fun _ => hl), mass_not (Law.weight fun _ => hl)] at h
  linarith

/-! ## Signed sums -/

/-- The probability that a signed sum of k copies with j minus signs vanishes. -/
def vk (ρ δ : ℝ) (k j : ℕ) : ℝ := mass (weight fun _ : Fin k => entry3 ρ δ)
  (fun x => ∑ i : Fin k, (if (i:ℕ) < j then -1 else 1) * letter3 (x i) = 0)

/-- The vector on S with minus signs on T. -/
def sv (S T : Finset (Fin m)) (j : Fin m) : ℤ := if j ∈ S then if j ∈ T then -1 else 1 else 0

theorem exists_labels {S T : Finset (Fin m)} (hT : T ⊆ S) : ∃ e : Fin S.card ↪ Fin m,
    univ.map e = S ∧ ∀ i, e i ∈ T ↔ (i:ℕ) < T.card := by
  have h₁ : Fintype.card {i : Fin S.card // (i:ℕ) < T.card} = Fintype.card {j : S // (j : Fin m) ∈ T} := by
    have hTS := card_le_card hT
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have e₁ : (univ.filter fun i : Fin S.card => (i:ℕ) < T.card).card = T.card := by
      rw [Fin.card_filter_val_lt]; exact min_eq_right hTS
    have e₂ : (univ.filter fun j : S => (j : Fin m) ∈ T).card = T.card := by
      rw [← card_map (Embedding.subtype _)]
      congr 1
      ext j
      simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Embedding.subtype_apply, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩
    rw [e₂]; exact e₁
  have h₂ : Fintype.card {i : Fin S.card // ¬ (i:ℕ) < T.card} =
      Fintype.card {j : S // ¬ (j : Fin m) ∈ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h₁]
    simp
  let f : Fin S.card ≃ S := (Equiv.sumCompl fun i : Fin S.card => (i:ℕ) < T.card).symm.trans
    ((Equiv.sumCongr (Fintype.equivOfCardEq h₁) (Fintype.equivOfCardEq h₂)).trans
      (Equiv.sumCompl fun j : S => (j : Fin m) ∈ T))
  refine ⟨f.toEmbedding.trans (Embedding.subtype _), ?_, fun i => ?_⟩
  · ext j
    simp only [Finset.mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (f i).2
    · intro hj; exact ⟨f.symm ⟨j, hj⟩, by simp⟩
  · change ((f i : S) : Fin m) ∈ T ↔ _
    by_cases hi : (i:ℕ) < T.card
    · refine iff_of_true ?_ hi
      simp only [f, Equiv.trans_apply]
      rw [Equiv.sumCompl_symm_apply_of_pos (p := fun i : Fin S.card => (i:ℕ) < T.card) hi]
      exact (Fintype.equivOfCardEq h₁ ⟨i, hi⟩).2
    · refine iff_of_false ?_ hi
      simp only [f, Equiv.trans_apply]
      rw [Equiv.sumCompl_symm_apply_of_neg (p := fun i : Fin S.card => (i:ℕ) < T.card) hi]
      exact (Fintype.equivOfCardEq h₂ ⟨i, hi⟩).2

theorem mass_sv {ρ δ : ℝ} (hl : Law (entry3 ρ δ)) {S T : Finset (Fin m)} (hT : T ⊆ S) :
    mass (weight fun _ : Fin m => entry3 ρ δ) (fun y => dot3 (sv S T) y = 0) =
      vk ρ δ S.card T.card := by
  obtain ⟨e, he, heT⟩ := exists_labels hT
  unfold vk
  rw [← mass_marginal hl e]
  refine mass_congr fun y => ?_
  have : dot3 (sv S T) y =
      ∑ i : Fin S.card, (if (i:ℕ) < T.card then -1 else 1) * letter3 (y (e i)) := by
    unfold dot3
    rw [← sum_subset (subset_univ S) fun j _ hj => by rw [sv, ite_eq_right hj, zero_mul]]
    have hsum : ∑ j ∈ S, sv S T j * letter3 (y j) = ∑ j ∈ univ.map e, sv S T j * letter3 (y j) := by
      rw [he]
    rw [hsum, sum_map]
    refine sum_congr rfl fun i _ => ?_
    have h₁ : e i ∈ S := by
      have : e i ∈ univ.map e := Finset.mem_map.mpr ⟨i, mem_univ _, rfl⟩
      rwa [he] at this
    rw [sv, ite_eq_left h₁]
    by_cases h : e i ∈ T
    · rw [ite_eq_left h, ite_eq_left ((heT i).mp h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((heT i).mpr h')]
  rw [this]

/-- Exchange of all signs. -/
theorem vk_symm (ρ δ : ℝ) {k j : ℕ} (hj : j ≤ k) : vk ρ δ k (k - j) = vk ρ δ k j := by
  unfold vk
  rw [← mass_reindex (Fin.revPerm : Fin k ≃ Fin k)]
  refine mass_congr fun x => ?_
  have : ∑ i : Fin k, (if (i:ℕ) < k-j then -1 else 1) * letter3 ((x ∘ Fin.revPerm.symm) i) =
      -∑ i : Fin k, (if (i:ℕ) < j then -1 else 1) * letter3 (x i) := by
    rw [← Equiv.sum_comp (Fin.revPerm : Fin k ≃ Fin k), ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h₁ : (x ∘ Fin.revPerm.symm) (Fin.revPerm i) = x i := congrArg x (Equiv.symm_apply_apply _ _)
    rw [h₁]
    have h₂ : ((Fin.revPerm i : Fin k) : ℕ) = k - (i+1) := by simp [Fin.val_rev]
    rw [h₂]
    have := i.2
    by_cases h : (i:ℕ) < j
    · rw [ite_eq_left h, ite_eq_right (by omega)]; ring
    · rw [ite_eq_right h, ite_eq_left (by omega)]; ring
  rw [this, neg_eq_zero]

end FiniteMath.SecondTerm
end
