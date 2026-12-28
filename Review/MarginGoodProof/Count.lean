module

public import Review.MarginGoodProof.Window

@[expose] public section

/-! # Counting arrays that are not good

The three blocks are sets of rows. The entries on the other rows are fixed. -/

noncomputable section
namespace MarginGood
open Finset MarginCost Smooth
open scoped Real Classical

variable {r : ℕ} {t : Fin r → ℕ} {J J' : Type} [Fintype J] [Fintype J'] {M : ℕ}

omit [Fintype J'] in
lemma sum_columns {R : Type*} [AddCommMonoid R] {inst : Fintype (J' → Bool)} (σ : J ≃ J') (g : (J' → Bool) → R) :
    (@Finset.sum _ _ _ (@univ _ inst) g) = ∑ c : J → Bool, g (fun i => c (σ.symm i)) :=
  Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) _ _ fun c => by
    congr 1; funext i; simp [Equiv.arrowCongr]

/-- Renaming the rows. -/
lemma fn_rename (σ : J ≃ J') (p : ℝ) (E : (J' → Bool) → Prop) (v : J' → Grp t) (y : J' → T) (ω : Grp t) :
    fn p E v y ω = fn p (fun c => E fun i => c (σ.symm i)) (fun i => v (σ i)) (fun i => y (σ i)) ω := by
  unfold fn
  rw [sum_columns σ]
  congr 1
  apply sum_congr rfl
  intro c _
  have e1 : pk v (fun i => c (σ.symm i)) = pk (fun i => v (σ i)) c := by
    unfold pk
    rw [← σ.sum_comp]
    simp
  have e2 : bt p (fun i => c (σ.symm i)) = bt p c := by
    unfold bt
    exact σ.symm.prod_comp fun i => if c i then p else 1 - p
  have e3 : ph y (fun i => c (σ.symm i)) = ph (fun i => y (σ i)) c := by
    unfold ph
    rw [← σ.prod_comp]
    simp
  rw [e1, e2, e3]

lemma fine_rename (σ : J ≃ J') {p b : ℝ} {E : (J' → Bool) → Prop} {v : J' → Grp t}
    (h : Fine p (fun c => E fun i => c (σ.symm i)) b (fun i => v (σ i))) : Fine p E b v := by
  intro y ω
  obtain ⟨z, hz⟩ := h (fun i => y (σ i)) ω
  refine ⟨z, ?_⟩
  rw [fn_rename σ]
  refine hz.trans (le_of_eq ?_)
  rw [σ.prod_comp fun i => K p (y i + pairing (v i) z)]

lemma sum_inst {X R : Type*} [AddCommMonoid R] {i i' : Fintype X} {f g : X → R} (h : ∀ x, f x = g x) :
    (@Finset.sum _ _ _ (@univ _ i) f) = @Finset.sum _ _ _ (@univ _ i') g := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  exact sum_congr rfl fun x _ => h x

lemma good_of_fine {p b : ℝ} {E : (Fin M → Bool) → Prop} {v : Fin M → Grp t} (h : Fine p E b v) :
    Good p E b v := by
  intro y ω
  obtain ⟨z, hz⟩ := h y ω
  refine ⟨z, le_trans (le_of_eq ?_) hz⟩
  unfold fn transform law
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg gr_pos.le]
  congr 2
  refine sum_inst fun c => ?_
  have : pick v c = pk v c := rfl
  rw [this]
  split_ifs
  · rfl
  · simp

lemma count_of_pr {X : Type*} {inst inst' : Fintype X} (P : X → Prop) {dec : DecidablePred P} {β N : ℝ}
    (h : @pr X inst P ≤ β) (e : (@Fintype.card X inst' : ℝ) = N) (hN : 0 < N) :
    (#(@Finset.filter X P dec (@univ X inst')) : ℝ) ≤ β * N := by
  obtain rfl : inst = inst' := Subsingleton.elim _ _
  rw [pr_card, e, div_le_iff₀ hN] at h
  convert h

/-- The central window for the ones on a set of rows. -/
def window (p d : ℝ) (I : Finset (Fin M)) (c : Fin M → Bool) : Prop :=
  |∑ i ∈ I, (if c i then (1 : ℝ) else 0) - p * #I| ≤ d

/-- The map from three blocks to the rows. -/
def rowMap (I₁ I₃ : Finset (Fin M)) :
    ({i // i ∈ I₁} ⊕ {i // i ∉ I₁ ∧ i ∉ I₃}) ⊕ {i // i ∈ I₃} → Fin M :=
  Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val

lemma rowMap_bijective {I₁ I₃ : Finset (Fin M)} (h : Disjoint I₁ I₃) : Function.Bijective (rowMap I₁ I₃) := by
  constructor
  · rintro ((⟨a, ha⟩ | ⟨a, ha⟩) | ⟨a, ha⟩) ((⟨b, hb⟩ | ⟨b, hb⟩) | ⟨b, hb⟩) e
    all_goals simp only [rowMap, Sum.elim_inl, Sum.elim_inr] at e; subst e
    · rfl
    · exact absurd ha hb.1
    · exact absurd hb (disjoint_left.1 h ha)
    · exact absurd hb ha.1
    · rfl
    · exact absurd hb ha.2
    · exact absurd ha (disjoint_left.1 h hb)
    · exact absurd ha hb.2
    · rfl
  · intro i
    by_cases h1 : i ∈ I₁
    · exact ⟨.inl (.inl ⟨i, h1⟩), rfl⟩
    · by_cases h3 : i ∈ I₃
      · exact ⟨.inr ⟨i, h3⟩, rfl⟩
      · exact ⟨.inl (.inr ⟨i, h1, h3⟩), rfl⟩

/-- The error in the finite count. -/
def mostError (g b U c : ℝ) (s q M : ℕ) : ℝ :=
  g * (2 / U) ^ s + (2 ^ q) ^ M * (g * (2 * (b ^ 2 * U / c ^ 2) / (c / (U + 1))) ^ s)

theorem fine_most_card {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {p b S U c ν₀ ν₁ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hU : 0 < U)
    (hc : 0 < c) (E : (A → Bool) → Prop) (atomsA : ∀ c, E c → bt p c ≤ ν₁) (h1 : 0 ≤ ν₁) {s : ℕ}
    (largeA : 2 ^ (s + 1) * ν₁ ≤ U / gr t) {vB : B → Grp t}
    (sep : ∀ z : Grp t, z ≠ 0 → ∀ u : T, S ≤ ∑ i, ‖pairing (vB i) z + u‖ ^ 2)
    (big : -Real.log b * 4 < 8 * (p * (1 - p)) * S)
    (atoms : ∀ x : C → Bool, bt p x ≤ ν₀) (large : 2 ^ (s + 1) * ν₀ ≤ c / (U + 1))
    (rare : ms p E ≤ c) (q : ℕ) (cardM : Fintype.card ((A ⊕ B) ⊕ C) = M)
    (mesh : M * (2 * π * (1 / 2 / 2 ^ q)) * (U + 1) ≤ c) {a a' : ℕ} (cA : Fintype.card A = a)
    (cC : Fintype.card C = a') {inst : Fintype ((A → Grp t) × (C → Grp t))} :
    (#(@Finset.filter _ (fun v : (A → Grp t) × (C → Grp t) =>
        ¬ Fine p (firstE E) (4 * c) (Sum.elim (Sum.elim v.1 vB) v.2)) (Classical.decPred _) (@univ _ inst)) : ℝ) ≤
      mostError (gr t) b U c s q M * gr t ^ (a + a') := by
  have h := fine_most (t := t) hp hp1 hb hU hc E atomsA h1 largeA sep big
    atoms large rare q (by rw [cardM]; exact mesh)
  rw [cardM] at h
  refine count_of_pr _ h ?_ (pow_pos gr_pos _)
  obtain rfl : inst = instFintypeProd _ _ := Subsingleton.elim _ _
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, cA, cC, ← pow_add]
  unfold gr; push_cast; rfl

/-- Few separated arrays are not good. The entries outside the three blocks are fixed. -/
theorem most_count {p b S U c d ν₀ ν₁ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hU : 0 < U)
    (hc : 0 < c) {I₁ I₂ I₃ : Finset (Fin M)} (h12 : Disjoint I₁ I₂) (h13 : Disjoint I₁ I₃)
    (h23 : Disjoint I₂ I₃) (v₀ : Fin M → Grp t)
    (atomsA : ∀ c : {i // i ∈ I₁} → Bool, |ones c - p * Fintype.card {i // i ∈ I₁}| ≤ d → bt p c ≤ ν₁)
    (h1 : 0 ≤ ν₁) {s : ℕ} (largeA : 2 ^ (s + 1) * ν₁ ≤ U / gr t)
    (big : -Real.log b * 4 < 8 * (p * (1 - p)) * S)
    (atoms : ∀ x : {i // i ∈ I₃} → Bool, bt p x ≤ ν₀) (large : 2 ^ (s + 1) * ν₀ ≤ c / (U + 1))
    (rare : ms p (fun c : {i // i ∈ I₁} → Bool => |ones c - p * Fintype.card {i // i ∈ I₁}| ≤ d) ≤ c)
    (q : ℕ) (mesh : M * (2 * π * (1 / 2 / 2 ^ q)) * (U + 1) ≤ c) :
    (#{v : Fin M → Grp t | (∀ i, i ∉ I₁ → i ∉ I₂ → i ∉ I₃ → v i = v₀ i) ∧ Separated I₂ S v ∧
        ¬ Good p (window p d I₁) (4 * c) v} : ℝ) ≤
      mostError (gr t) b U c s q M * gr t ^ (#I₁ + #I₂ + #I₃) := by
  let A := {i // i ∈ I₁}
  let B := {i // i ∉ I₁ ∧ i ∉ I₃}
  let C := {i // i ∈ I₃}
  let σ : (A ⊕ B) ⊕ C ≃ Fin M := Equiv.ofBijective _ (rowMap_bijective h13)
  let E : (A → Bool) → Prop := fun c => |ones c - p * Fintype.card A| ≤ d
  have cardM : Fintype.card ((A ⊕ B) ⊕ C) = M := (Fintype.card_congr σ).trans (Fintype.card_fin M)
  have cA : Fintype.card A = #I₁ := Fintype.card_coe I₁
  have cC : Fintype.card C = #I₃ := Fintype.card_coe I₃
  set X := mostError (gr t) b U c s q M with hX
  -- the middle blocks
  let 𝓑 : Finset (B → Grp t) := {w | (∀ i : B, i.1 ∉ I₂ → w i = v₀ i.1) ∧
    ∀ z : Grp t, z ≠ 0 → ∀ u : T, S ≤ ∑ i, ‖pairing (w i) z + u‖ ^ 2}
  have cB : (#𝓑 : ℝ) ≤ gr t ^ #I₂ := by
    have : #𝓑 ≤ Fintype.card ({i // i ∈ I₂} → Grp t) := by
      rw [← card_univ]
      have inB : ∀ i ∈ I₂, i ∉ I₁ ∧ i ∉ I₃ := fun i h =>
        ⟨fun h' => disjoint_left.1 h12 h' h, fun h' => disjoint_left.1 h23 h h'⟩
      apply card_le_card_of_injOn (fun w (i : {i // i ∈ I₂}) => w ⟨i.1, inB i.1 i.2⟩)
      · intro _ _; exact mem_coe.2 (mem_univ _)
      · intro w hw w' hw' e
        funext i
        by_cases h : i.1 ∈ I₂
        · exact congrFun e ⟨i.1, h⟩
        · rw [(mem_filter.1 hw).2.1 i h, (mem_filter.1 hw').2.1 i h]
    rw [Fintype.card_fun, Fintype.card_coe] at this
    unfold gr; exact_mod_cast this
  -- one middle block
  let bad : (B → Grp t) → Finset ((A → Grp t) × (C → Grp t)) := fun w =>
    @Finset.filter _ (fun v => ¬ Fine p (firstE E) (4 * c) (Sum.elim (Sum.elim v.1 w) v.2)) (Classical.decPred _) univ
  have one : ∀ w ∈ 𝓑, (#(bad w) : ℝ) ≤ X * gr t ^ (#I₁ + #I₃) := by
    intro w hw
    exact fine_most_card (t := t) hp hp1 hb hU hc E atomsA h1 largeA (mem_filter.1 hw).2.2 big
      atoms large rare q cardM mesh cA cC
  have X0 : 0 ≤ X := by
    have := gr_pos (t := t)
    rw [hX, mostError]; positivity
  have inj : #{v : Fin M → Grp t | (∀ i, i ∉ I₁ → i ∉ I₂ → i ∉ I₃ → v i = v₀ i) ∧ Separated I₂ S v ∧
        ¬ Good p (window p d I₁) (4 * c) v} ≤ #(𝓑.sigma bad) := by
    apply card_le_card_of_injOn (fun v => ⟨fun i => v i.1, (fun i => v i.1, fun i => v i.1)⟩)
    · intro v hv
      obtain ⟨-, fix, sep, ng⟩ := mem_filter.1 hv
      refine mem_coe.2 (mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, (@mem_filter _ _ (Classical.decPred _) _ _).2 ⟨mem_univ _, ?_⟩⟩)
      · intro i hi; exact fix i.1 i.2.1 hi i.2.2
      · intro z hz u
        refine (sep z hz u).trans ?_
        have : ∑ i : B, ‖pairing (v i.1) z + u‖ ^ 2 =
            ∑ i ∈ univ.filter (fun i => i ∉ I₁ ∧ i ∉ I₃), ‖pairing (v i) z + u‖ ^ 2 := by
          rw [← sum_subtype_eq_sum_filter]
          apply sum_congr _ fun _ _ => rfl
          ext; simp
        rw [this]
        apply sum_le_sum_of_subset_of_nonneg _ fun _ _ _ => sq_nonneg _
        intro i hi
        exact mem_filter.2 ⟨mem_univ _, fun h' => disjoint_left.1 h12 h' hi, fun h' => disjoint_left.1 h23 hi h'⟩
      · intro hf
        apply ng
        apply good_of_fine
        apply fine_rename σ
        have e1 : (fun i => v (σ i)) = Sum.elim (Sum.elim (fun i : A => v i.1) fun i : B => v i.1) fun i : C => v i.1 := by
          funext i
          rcases i with (i | i) | i <;> rfl
        have e2 : (fun c : (A ⊕ B) ⊕ C → Bool => window p d I₁ fun i => c (σ.symm i)) = firstE E := by
          funext c
          unfold window firstE
          simp only [E, ones, cA]
          have : ∑ i ∈ I₁, (if c (σ.symm i) then (1 : ℝ) else 0) =
              ∑ i : A, if c (.inl (.inl i)) then (1 : ℝ) else 0 := by
            rw [← sum_coe_sort I₁]
            apply sum_congr rfl
            intro i _
            have : σ.symm i.1 = .inl (.inl i) := by
              rw [Equiv.symm_apply_eq]; rfl
            rw [this]
          rw [this]
        rw [e1, e2]
        exact hf
    · intro v _ v' _ e
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at e
      obtain ⟨eB, eA, eC⟩ := e
      funext i
      by_cases h1 : i ∈ I₁
      · exact congrFun eA ⟨i, h1⟩
      · by_cases h3 : i ∈ I₃
        · exact congrFun eC ⟨i, h3⟩
        · exact congrFun eB ⟨i, h1, h3⟩
  calc _ ≤ (#(𝓑.sigma bad) : ℝ) := by exact_mod_cast inj
    _ = ∑ w ∈ 𝓑, (#(bad w) : ℝ) := by rw [card_sigma]; push_cast; rfl
    _ ≤ ∑ _w ∈ 𝓑, X * gr t ^ (#I₁ + #I₃) := sum_le_sum one
    _ = #𝓑 * (X * gr t ^ (#I₁ + #I₃)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ gr t ^ #I₂ * (X * gr t ^ (#I₁ + #I₃)) := by
        have := gr_pos (t := t); gcongr
    _ = _ := by rw [pow_add, pow_add, pow_add]; ring

end MarginGood
