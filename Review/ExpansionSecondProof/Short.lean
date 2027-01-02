module

public import Review.ExpansionSecondProof.Minor

@[expose] public section

/-! # Short rational relations -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight exchange)

/-- One coordinate is tested against a condition chosen from the others. -/
theorem mass_fresh {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] {w : ι → R → ℝ}
    (hw : ∀ i, Law (w i)) (i : ι) (G : (ι → R) → Prop) (T : (ι → R) → R → Prop)
    (hG : ∀ A y, G (update A i y) ↔ G A) (hT : ∀ A y, T (update A i y) = T A) {c : ℝ}
    (h : ∀ A, G A → mass (w i) (T A) ≤ c) :
    mass (weight w) (fun A => G A ∧ T A (A i)) ≤ c * mass (weight w) G := by
  have hW := Law.weight hw
  have he := exchange w (w i) i fun A y => if G A ∧ T A y then 1 else 0
  rw [update_eq_self] at he
  have e₁ : ∀ A, ∑ x, w i x * (if G (update A i x) ∧ T (update A i x) (A i) then (1:ℝ) else 0) =
      if G A ∧ T A (A i) then 1 else 0 := by
    intro A
    simp only [hG, hT]
    rw [← sum_mul, (hw i).sum_one, one_mul]
  simp only [e₁] at he
  have e₂ : mass (weight w) (fun A => G A ∧ T A (A i)) =
      ∑ A, weight w A * if G A ∧ T A (A i) then 1 else 0 := by
    unfold mass
    exact sum_congr rfl fun A _ => by split <;> simp
  rw [e₂, ← he]
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun A _ => ?_
  by_cases hGA : G A
  · have : ∑ y, w i y * (if G A ∧ T A y then (1:ℝ) else 0) = mass (w i) (T A) := by
      unfold mass
      exact sum_congr rfl fun y _ => by simp [hGA]
    rw [this, ite_eq_left hGA, mul_comm]
    exact mul_le_mul_of_nonneg_right (h A hGA) (hW.nonneg A)
  · simp [hGA]

theorem val_injective : Injective val := by
  intro a b h
  revert h
  fin_cases a <;> fin_cases b <;> simp [val]

variable {m N : ℕ}

theorem dot_update (z : Fin N → ℤ) (y : Fin N → Fin 5) (j : Fin N) (a : Fin 5) :
    dot z (update y j a) = dot z y + z j * (val a - val (y j)) := by
  have h (i : Fin N) : z i * val (update y j a i) =
      z i * val (y i) + if i = j then z j * (val a - val (y j)) else 0 := by
    by_cases h : i = j
    · rw [h, update_self, ite_eq_left rfl]; ring
    · rw [update_of_ne h, ite_eq_right h, add_zero]
  unfold dot
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

/-- A nonzero rational test on one word costs at most one letter. -/
theorem mass_dot_le {l : Fin N → Fin 5 → ℝ} (hl : ∀ j, Law (l j)) {c : ℝ}
    (hc : ∀ j a, l j a ≤ c) (hc₀ : 0 ≤ c) (z : Fin N → ℤ) (hz : z ≠ 0) :
    mass (weight l) (fun y => dot z y = 0) ≤ c := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  have h := mass_fresh hl j (fun _ => True) (fun A a => dot z (update A j a) = 0)
    (fun _ _ => Iff.rfl) (fun A y => by funext a; rw [update_idem]) (c := c) ?_
  · simp only [true_and, update_eq_self] at h
    refine h.trans ?_
    have := mass_le_one (Law.weight hl) fun _ => True
    nlinarith
  · intro A _
    by_cases hex : ∃ a, dot z (update A j a) = 0
    · obtain ⟨a₀, h₀⟩ := hex
      refine le_trans (le_of_eq ?_) (hc j a₀)
      unfold mass
      refine (sum_eq_single a₀ (fun a _ ha => ite_eq_right fun h => ha ?_)
        (fun h => absurd (mem_univ _) h)).trans (ite_eq_left h₀)
      rw [dot_update] at h h₀
      have h₁ : z j * (val a - val a₀) = 0 := by linear_combination h - h₀
      have := (mul_eq_zero.mp h₁).resolve_left hj
      exact val_injective (sub_eq_zero.mp this)
    · refine le_trans (le_of_eq ?_) hc₀
      exact sum_eq_zero fun a _ => ite_eq_right fun h => hex ⟨a, h⟩

theorem exists_fun_superset {α : Type*} [DecidableEq α] {L : ℕ} (S : Finset α) (h : S.card ≤ L) (hα : Nonempty α) :
    ∃ f : Fin L → α, S ⊆ univ.image f := by
  obtain ⟨a₀⟩ := hα
  refine ⟨fun k => S.toList.getD k a₀, fun a ha => ?_⟩
  obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem (mem_toList.mpr ha)
  have hkL : k < L := by rw [length_toList] at hk; omega
  refine mem_image.mpr ⟨⟨k, hkL⟩, mem_univ _, ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hk', Option.getD_some]

/-- The rational test functional of one row on vectors supported in S. -/
def rowFun (S : Finset (Fin N)) (y : Fin N → Fin 5) : Module.Dual ℚ (S → ℚ) where
  toFun z := ∑ j, z j * (val (y j) : ℚ)
  map_add' a b := by simp [add_mul, sum_add_distrib]
  map_smul' a b := by simp [mul_sum, mul_assoc]

/-- A test vector for the rows in I. -/
def Tests (S : Finset (Fin N)) (I : Finset (Fin m)) (B : Fin m → Fin N → Fin 5)
    (z : Fin N → ℤ) : Prop := z ≠ 0 ∧ (∀ j ∉ S, z j = 0) ∧ ∀ i ∈ I, dot z (B i) = 0

theorem rowFun_apply (S : Finset (Fin N)) {z : Fin N → ℤ} (hz : ∀ j ∉ S, z j = 0)
    (y : Fin N → Fin 5) : rowFun S y (fun j => (z j : ℚ)) = (dot z y : ℚ) := by
  change ∑ j : S, (z j : ℚ) * (val (y j) : ℚ) = _
  unfold dot
  push_cast
  rw [← sum_subset (subset_univ S) fun j _ hj => by rw [hz j hj]; simp]
  exact (sum_coe_sort S fun j => (z j : ℚ) * (val (y j) : ℚ))

/-- Short rational relations are unlikely if no letter has mass above c. -/
theorem mass_short {l : Fin N → Fin 5 → ℝ} (hl : ∀ j, Law (l j)) {c : ℝ}
    (hc : ∀ j a, l j a ≤ c) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (L : ℕ) (hm : 0 < m) :
    mass (weight fun _ : Fin m => weight l) (fun B => ¬ NoShort L B) ≤
      N ^ L * m ^ L * c ^ (m - L) := by
  have hlaw := Law.weight (ι := Fin m) (fun _ : Fin m => Law.weight hl)
  let Ev (f : Fin L → Fin N) (g : Fin L → Fin m) (B : Fin m → Fin N → Fin 5) : Prop :=
    ∀ i, i ∉ univ.image g → ∃ h : ∃ z, Tests (univ.image f) (univ.image g) B z,
      dot h.choose (B i) = 0
  refine (mass_mono hlaw.nonneg (F := fun B => ∃ fg ∈ (univ : Finset ((Fin L → Fin N) ×
    (Fin L → Fin m))), Ev fg.1 fg.2 B) fun B hB => ?_).trans ?_
  · unfold NoShort at hB
    push Not at hB
    obtain ⟨u, hu, hu₀, hcard⟩ := hB
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu
    obtain ⟨f, hf⟩ := exists_fun_superset _ hcard ⟨j₀⟩
    have hdim : Module.finrank ℚ ({j // j ∈ univ.image f} → ℚ) ≤ L := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      exact card_image_le.trans (by simp)
    obtain ⟨I, hI, hspan⟩ := exists_spanning_functionals (fun i : Fin m => rowFun (univ.image f) (B i)) hdim
    obtain ⟨g, hg⟩ := exists_fun_superset I hI ⟨⟨0, hm⟩⟩
    have hex : ∃ z, Tests (univ.image f) (univ.image g) B z :=
      ⟨u, hu, fun j hj => by
        by_contra h
        exact hj (hf (mem_filter.mpr ⟨mem_univ _, h⟩)), fun i _ => hu₀ i⟩
    refine ⟨(f, g), mem_univ _, fun i _ => ⟨hex, ?_⟩⟩
    obtain ⟨h₁, h₂, h₃⟩ := hex.choose_spec
    have := hspan (fun j => (hex.choose j : ℚ)) (fun i hi => by
      rw [rowFun_apply _ h₂, h₃ i (hg hi)]; simp) i
    rw [rowFun_apply _ h₂] at this
    exact_mod_cast this
  · refine (mass_exists_mem_le_card hlaw.nonneg _ _ (c := c ^ (m - L)) fun fg _ => ?_).trans_eq ?_
    · have h := expose_tests (fun _ : Fin m => weight l) (fun _ => Law.weight hl)
        (univ.image fg.2) (fun B _ y => ∃ h : ∃ z, Tests (univ.image fg.1) (univ.image fg.2) B z,
          dot h.choose y = 0) (fun A B hAB => by
            have : Tests (univ.image fg.1) (univ.image fg.2) A =
                Tests (univ.image fg.1) (univ.image fg.2) B := by
              funext z
              unfold Tests
              have e : (∀ i ∈ univ.image fg.2, dot z (A i) = 0) ↔
                  ∀ i ∈ univ.image fg.2, dot z (B i) = 0 :=
                forall₂_congr fun i hi => by rw [hAB i hi]
              rw [e]
            rw [this]) hc₀ (fun B i _ => by
              by_cases hex : ∃ z, Tests (univ.image fg.1) (univ.image fg.2) B z
              · refine (mass_mono (Law.weight hl).nonneg fun y hy => ?_).trans
                  (mass_dot_le hl hc hc₀ hex.choose hex.choose_spec.1)
                exact hy.choose_spec
              · refine le_trans (le_of_eq ?_) hc₀
                exact sum_eq_zero fun y _ => ite_eq_right fun hy => hex hy.choose)
      refine h.trans (pow_le_pow_of_le_one hc₀ hc₁ ?_)
      rw [card_compl, Fintype.card_fin]
      have : (univ.image fg.2).card ≤ L := card_image_le.trans (by simp)
      omega
    · rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
      simp

/-! ## New words in the span of few columns -/

/-- Few words lie in a rational space of small dimension. -/
theorem card_words_le (V : Submodule ℚ (Fin m → ℚ)) {r : ℕ} (hV : Module.finrank ℚ V ≤ r) :
    (univ.filter fun y : Fin m → Fin 5 => (fun i => (val (y i) : ℚ)) ∈ V).card ≤ 5 ^ r := by
  obtain ⟨I, hI, hspan⟩ := exists_spanning_functionals
    (fun i : Fin m => (LinearMap.proj i : (Fin m → ℚ) →ₗ[ℚ] ℚ).comp V.subtype) hV
  calc _ ≤ (univ : Finset (I → Fin 5)).card := by
        refine card_le_card_of_injOn (fun y i => y i) (fun _ _ => mem_univ _) ?_
        intro y hy y' hy' he
        have hy := (mem_filter.mp hy).2
        have hy' := (mem_filter.mp hy').2
        have h := hspan ⟨_, V.sub_mem hy hy'⟩ (fun i hi => by
          have := congrFun he ⟨i, hi⟩
          dsimp only at this
          change (val (y i) : ℚ) - val (y' i) = 0
          rw [this, sub_self])
        funext i
        have h₁ : (val (y i) : ℚ) - val (y' i) = 0 := h i
        have h₂ : val (y i) = val (y' i) := by exact_mod_cast sub_eq_zero.mp h₁
        exact val_injective h₂
    _ = 5 ^ I.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hI

/-- The array with row and column labels exchanged. -/
def tr (x : Fin N → Fin m → Fin 5) : Fin m → Fin N → Fin 5 := fun i j => x j i

theorem dot_tr_update {x : Fin N → Fin m → Fin 5} {i : Fin N} {y : Fin m → Fin 5}
    (u : Fin N → ℤ) (a : Fin m) :
    dot u (tr (update x i y) a) = dot u (tr x a) + u i * (val (y a) - val (x i a)) := by
  have : tr (update x i y) a = update (tr x a) i (y a) := by
    funext j
    unfold tr
    by_cases h : j = i
    · rw [h, update_self, update_self]
    · rw [update_of_ne h, update_of_ne h]
  rw [this, dot_update]; rfl

/-- The loss caused by new short relations after one replacement. -/
theorem mass_new_short {ν : (Fin m → Fin 5) → ℝ} (hν : ∀ y, 0 ≤ ν y) {c : ℝ}
    (hc : ∀ y, ν y ≤ c) (x : Fin N → Fin m → Fin 5) {L : ℕ} (hx : NoShort L (tr x)) (i : Fin N) :
    mass ν (fun y => ¬ NoShort L (tr (update x i y))) ≤ N ^ L * (5 ^ L * c) := by
  let V (f : Fin L → Fin N) : Submodule ℚ (Fin m → ℚ) :=
    Submodule.span ℚ (Set.range fun k : Fin L => fun a => (val (x (f k) a) : ℚ))
  refine (mass_mono hν (F := fun y => ∃ f ∈ (univ : Finset (Fin L → Fin N)),
    (fun a => (val (y a) : ℚ)) ∈ V f) fun y hy => ?_).trans ?_
  · unfold NoShort at hy
    push Not at hy
    obtain ⟨u, hu, hu₀, hcard⟩ := hy
    have hui : u i ≠ 0 := by
      intro h
      apply not_le.mpr (hx u hu fun a => ?_) hcard
      have := hu₀ a
      rwa [dot_tr_update, h, zero_mul, add_zero] at this
    obtain ⟨f, hf⟩ := exists_fun_superset ((univ.filter fun j => u j ≠ 0)) hcard ⟨i⟩
    refine ⟨f, mem_univ _, ?_⟩
    have huq : (u i : ℚ) ≠ 0 := by exact_mod_cast hui
    have h₁ : (fun a => (val (y a) : ℚ)) =
        (-(u i : ℚ)⁻¹) • ∑ j ∈ univ.erase i, (u j : ℚ) • fun a => (val (x j a) : ℚ) := by
      funext a
      have h₂ := hu₀ a
      unfold dot at h₂
      rw [← add_sum_erase _ _ (mem_univ i)] at h₂
      have h₃ : ∑ j ∈ univ.erase i, u j * val (tr (update x i y) a j) =
          ∑ j ∈ univ.erase i, u j * val (x j a) :=
        sum_congr rfl fun j hj => by
          unfold tr; rw [update_of_ne (ne_of_mem_erase hj)]
      rw [h₃] at h₂
      have h₄ : tr (update x i y) a i = y a := by unfold tr; rw [update_self]
      rw [h₄] at h₂
      have h₅ : (u i : ℚ) * val (y a) + ∑ j ∈ univ.erase i, (u j : ℚ) * val (x j a) = 0 := by
        exact_mod_cast h₂
      rw [Pi.smul_apply, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h₅
    rw [h₁]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
    by_cases hj : u j = 0
    · rw [hj]; simp
    · obtain ⟨k, _, hk⟩ := mem_image.mp (hf (mem_filter.mpr ⟨mem_univ _, hj⟩))
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, by dsimp only; rw [hk]⟩)
  · refine (mass_exists_mem_le_card hν _ _ (c := 5 ^ L * c) fun f _ => ?_).trans_eq (by simp)
    have hdim : Module.finrank ℚ (V f) ≤ L := by
      refine (finrank_range_le_card _).trans ?_
      simp
    unfold mass
    rw [← sum_filter]
    refine (sum_le_card_nsmul _ _ c fun y _ => hc y).trans ?_
    rw [nsmul_eq_mul]
    have hc₀ : 0 ≤ c := (hν fun _ => 0).trans (hc _)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_words_le (V f) hdim) hc₀

end FiniteMath.SecondTerm
end
