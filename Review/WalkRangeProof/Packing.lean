module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Disjoint independent sets of columns

Take m disjoint independent sets of columns with the largest total size. Exchanging an
uncovered column with a covered one shows that some subspace U is spanned by the part
of each set inside U, while every uncovered column lies in U. This is the decomposition
in Edmonds' proof of the matroid partition theorem, for columns of a matrix.
-/

noncomputable section
namespace LazyWalk.Range

open Finset Submodule
open scoped Classical

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] {v : I → V} {m : ℕ}

/-- Disjoint independent sets of columns inside J. -/
structure Packing (K : Type*) [Field K] [Module K V] (v : I → V) (J : Finset I)
    (D : Fin m → Finset I) : Prop where
  sub : ∀ a, D a ⊆ J
  disj : ∀ a b, a ≠ b → Disjoint (D a) (D b)
  indep : ∀ a, LinearIndepOn K v (D a : Set I)

/-- Put e into the set of colour a in place of f. -/
def swap (D : Fin m → Finset I) (a : Fin m) (e f : I) : Fin m → Finset I :=
  Function.update D a (insert e ((D a).erase f))

private def total (D : Fin m → Finset I) : ℕ := ∑ a, (D a).card

/-- Packings obtained by successive exchanges. -/
private inductive Reach (K : Type*) [Field K] [Module K V] (v : I → V) (J : Finset I)
    (D₀ : Fin m → Finset I) : (Fin m → Finset I) → Prop
  | refl : Reach K v J D₀ D₀
  | step {D : Fin m → Finset I} (a : Fin m) (e f : I) : Reach K v J D₀ D → e ∈ J →
      (∀ b, e ∉ D b) → f ∈ D a → Packing K v J (swap D a e f) → Reach K v J D₀ (swap D a e f)

private lemma swap_self (D : Fin m → Finset I) (a : Fin m) (e f : I) :
    swap D a e f a = insert e ((D a).erase f) := Function.update_self ..

private lemma swap_ne (D : Fin m → Finset I) {a b : Fin m} (h : b ≠ a) (e f : I) :
    swap D a e f b = D b := Function.update_of_ne h ..

private lemma total_swap (D : Fin m → Finset I) (a : Fin m) (e f : I) (he : ∀ b, e ∉ D b)
    (hf : f ∈ D a) : total (swap D a e f) = total D := by
  refine sum_congr rfl fun b _ => ?_
  by_cases h : b = a
  · subst h
    rw [swap_self, card_insert_of_notMem fun h' => he b (mem_of_mem_erase h'),
      card_erase_add_one hf]
  · rw [swap_ne D h]

/-- Adding an uncovered element to one set keeps disjointness. -/
private lemma packing_swap {J : Finset I} {D : Fin m → Finset I} (hD : Packing K v J D)
    {a : Fin m} {e f : I} (heJ : e ∈ J) (he : ∀ b, e ∉ D b)
    (hi : LinearIndepOn K v (insert e ((D a).erase f) : Finset I)) :
    Packing K v J (swap D a e f) := by
  have hsub (b) : swap D a e f b ⊆ insert e (D b) := by
    by_cases h : b = a
    · subst h; rw [swap_self]; exact insert_subset_insert _ (erase_subset _ _)
    · rw [swap_ne D h]; exact subset_insert _ _
  refine ⟨fun b => (hsub b).trans (insert_subset heJ (hD.sub b)), ?_, ?_⟩
  · intro b c hbc
    by_cases hb : b = a
    · have hc : c ≠ a := fun h => hbc (hb.trans h.symm)
      rw [swap_ne D hc, disjoint_left]
      intro x hx hx'
      rcases mem_insert.mp (hsub b hx) with rfl | h
      · exact he c hx'
      · exact disjoint_left.mp (hD.disj b c hbc) h hx'
    · rw [swap_ne D hb, disjoint_left]
      intro x hx hx'
      rcases mem_insert.mp (hsub c hx') with rfl | h
      · exact he b hx
      · exact disjoint_left.mp (hD.disj b c hbc) hx h
  · intro b
    by_cases hb : b = a
    · subst hb; rw [swap_self]; exact hi
    · rw [swap_ne D hb]; exact hD.indep b

theorem exists_packing (v : I → V) (J : Finset I) :
    ∃ (D : Fin m → Finset I) (U : Submodule K V), Packing K v J D ∧
      (∀ a, U ≤ span K (v '' {i | i ∈ D a ∧ v i ∈ U})) ∧
      (∀ i ∈ J, (∀ a, i ∉ D a) → v i ∈ U) ∧ U ≤ span K (v '' J) := by
  let good := fun n => ∃ D : Fin m → Finset I, Packing K v J D ∧ total D = n
  have hbound : ∀ n, good n → n ≤ m * J.card := by
    rintro n ⟨D, hD, rfl⟩
    refine (sum_le_sum fun a _ => card_le_card (hD.sub a)).trans ?_
    simp
  have h0 : good 0 := ⟨fun _ => ∅, ⟨fun _ => empty_subset _, fun _ _ _ => disjoint_empty_left _,
    fun _ => by simp⟩, by simp [total]⟩
  obtain ⟨D₀, hD₀, hmax⟩ : ∃ D : Fin m → Finset I, Packing K v J D ∧
      ∀ D', Packing K v J D' → total D' ≤ total D := by
    obtain ⟨D, hD, ht⟩ := Nat.findGreatest_spec (P := good) (Nat.zero_le (m * J.card)) h0
    refine ⟨D, hD, fun D' hD' => ?_⟩
    rw [ht]
    exact Nat.le_findGreatest (hbound _ ⟨D', hD', rfl⟩) ⟨D', hD', rfl⟩
  have hR {D} (h : Reach K v J D₀ D) : Packing K v J D ∧ total D = total D₀ := by
    induction h with
    | refl => exact ⟨hD₀, rfl⟩
    | step a e f _ _ he hf hP ih => exact ⟨hP, (total_swap _ a e f he hf).trans ih.2⟩
  let E : Set I := {i | i ∈ J ∧ ∃ D, Reach K v J D₀ D ∧ ∀ a, i ∉ D a}
  let W := fun (D : Fin m → Finset I) (a : Fin m) => span K (v '' {i | i ∈ D a ∧ i ∈ E})
  -- an uncovered column lies in the span of the exchangeable part of each set
  have hA {D} (h : Reach K v J D₀ D) {e : I} (heJ : e ∈ J) (he : ∀ a, e ∉ D a) (a : Fin m) :
      v e ∈ W D a := by
    obtain ⟨hD, ht⟩ := hR h
    have hmem : v e ∈ span K (v '' (D a : Set I)) := by
      by_contra hn
      have hi : LinearIndepOn K v (insert e (D a) : Finset I) := by
        rw [coe_insert]; exact (hD.indep a).insert hn
      let D' := Function.update D a (insert e (D a))
      have hsub (b) : D' b ⊆ insert e (D b) := by
        by_cases hb : b = a
        · subst hb; simp [D']
        · simp [D', Function.update_of_ne hb]
      have hP : Packing K v J D' := by
        refine ⟨fun b => (hsub b).trans (insert_subset heJ (hD.sub b)), ?_, ?_⟩
        · intro b c hbc
          rw [disjoint_left]
          intro x hx hx'
          rcases mem_insert.mp (hsub b hx) with rfl | hb
          · rcases mem_insert.mp (hsub c hx') with _ | hc
            · by_cases hb : b = a
              · have : D' c = D c := Function.update_of_ne (fun h => hbc (hb.trans h.symm)) ..
                exact he c (this ▸ hx')
              · have : D' b = D b := Function.update_of_ne hb ..
                exact he b (this ▸ hx)
            · exact he c hc
          · rcases mem_insert.mp (hsub c hx') with rfl | hc
            · exact he b hb
            · exact disjoint_left.mp (hD.disj b c hbc) hb hc
        · intro b
          by_cases hb : b = a
          · subst hb
            rw [show D' b = insert e (D b) from Function.update_self ..]
            exact hi
          · rw [show D' b = D b from Function.update_of_ne hb ..]; exact hD.indep b
      have hlt : total D < total D' := by
        refine sum_lt_sum (fun b _ => ?_) ⟨a, mem_univ a, ?_⟩
        · by_cases hb : b = a
          · subst hb
            rw [show D' b = insert e (D b) from Function.update_self ..]
            exact card_le_card (subset_insert _ _)
          · rw [show D' b = D b from Function.update_of_ne hb ..]
        · rw [show D' a = insert e (D a) from Function.update_self .., card_insert_of_notMem (he a)]
          exact Nat.lt_succ_self _
      have := hmax D' hP
      omega
    obtain ⟨g, hg⟩ := (mem_span_image_finset_iff_exists_fun' K).mp hmem
    rw [← hg]
    refine sum_mem fun f hf => ?_
    by_cases hgf : g f = 0
    · rw [hgf, zero_smul]; exact zero_mem _
    refine smul_mem _ _ (subset_span ⟨f, ⟨hf, ?_⟩, rfl⟩)
    have hn : v e ∉ span K (v '' ((D a).erase f : Set I)) := by
      intro hc
      have h₁ : g f • v f ∈ span K (v '' ((D a).erase f : Set I)) := by
        have h₂ : g f • v f = v e - ∑ i ∈ (D a).erase f, g i • v i := by
          rw [← hg, ← add_sum_erase _ _ hf, add_sub_cancel_right]
        rw [h₂]
        exact sub_mem hc (sum_mem fun i hi => smul_mem _ _ (subset_span ⟨i, hi, rfl⟩))
      have h₃ := (smul_mem_iff _ hgf).mp h₁
      rw [coe_erase] at h₃
      exact (hD.indep a).notMem_span hf h₃
    have hi : LinearIndepOn K v (insert e ((D a).erase f) : Finset I) := by
      rw [coe_insert]
      exact ((hD.indep a).mono (coe_subset.mpr (erase_subset _ _))).insert hn
    have hs := packing_swap hD heJ he hi
    refine ⟨hD.sub a hf, _, Reach.step a e f h heJ he hf hs, ?_⟩
    intro b hb
    by_cases hba : b = a
    · subst hba
      rw [swap_self, mem_insert] at hb
      rcases hb with rfl | hb
      · exact he b hf
      · exact notMem_erase _ _ hb
    · rw [swap_ne D hba] at hb
      exact disjoint_left.mp (hD.disj b a hba) hb hf
  -- the span of the exchangeable part does not change
  have hW {D} (h : Reach K v J D₀ D) : ∀ a, W D a = W D₀ a := by
    induction h with
    | refl => exact fun _ => rfl
    | @step D a e f h heJ he hf hP ih =>
      intro b
      by_cases hb : b = a
      swap
      · simp only [W, swap_ne D hb]
        exact ih b
      subst hb
      rw [← ih b]
      have hs := Reach.step b e f h heJ he hf hP
      have heE : e ∈ E := ⟨heJ, D, h, he⟩
      have hle : W (swap D b e f) b ≤ W D b := by
        refine span_le.mpr ?_
        rintro _ ⟨i, ⟨hi, hiE⟩, rfl⟩
        rw [swap_self, mem_insert] at hi
        rcases hi with rfl | hi
        · exact hA h heJ he b
        · exact subset_span ⟨i, ⟨mem_of_mem_erase hi, hiE⟩, rfl⟩
      have hfE : f ∈ E := by
        refine ⟨(hR h).1.sub b hf, _, hs, ?_⟩
        intro c hc
        by_cases hcb : c = b
        · subst hcb
          rw [swap_self, mem_insert] at hc
          rcases hc with rfl | hc
          · exact he c hf
          · exact notMem_erase _ _ hc
        · rw [swap_ne D hcb] at hc
          exact disjoint_left.mp ((hR h).1.disj c b hcb) hc hf
      let S := (D b).filter (· ∈ E)
      let S' := (swap D b e f b).filter (· ∈ E)
      have hS (F : Finset I) : {i | i ∈ F ∧ i ∈ E} = (F.filter (· ∈ E) : Set I) := by
        ext i; simp
      have hS' : S' = insert e (S.erase f) := by
        ext i
        simp only [S', S, swap_self, mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨h1, h2⟩, h3⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, h2, h3⟩
        · rintro (rfl | ⟨h1, h2, h3⟩)
          · exact ⟨Or.inl rfl, heE⟩
          · exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
      have hcard : S'.card = S.card := by
        rw [hS', card_insert_of_notMem, card_erase_add_one (mem_filter.mpr ⟨hf, hfE⟩)]
        exact fun h' => he b (mem_filter.mp (mem_of_mem_erase h')).1
      have hfin (F : Finset I) (hF : LinearIndepOn K v (F : Set I)) :
          Module.finrank K (span K (v '' (F : Set I))) = F.card := by
        rw [Set.image_eq_range]
        exact (finrank_span_eq_card hF).trans (Fintype.card_coe F)
      have hi₁ : LinearIndepOn K v (S : Set I) :=
        ((hR h).1.indep b).mono (coe_subset.mpr (filter_subset _ _))
      have hi₂ : LinearIndepOn K v (S' : Set I) :=
        (hP.indep b).mono (coe_subset.mpr (filter_subset _ _))
      simp only [W, hS] at hle ⊢
      have : FiniteDimensional K (span K (v '' (S : Set I))) :=
        FiniteDimensional.span_of_finite K (S.finite_toSet.image v)
      refine eq_of_le_of_finrank_eq hle ?_
      exact (hfin _ hi₂).trans (hcard.trans (hfin _ hi₁).symm)
  let U := span K (v '' E)
  refine ⟨D₀, U, hD₀, ?_, ?_, ?_⟩
  · intro a
    refine span_le.mpr ?_
    rintro _ ⟨i, ⟨hiJ, D, hD, hi⟩, rfl⟩
    have h₁ := hA hD hiJ hi a
    rw [hW hD a] at h₁
    refine span_mono ?_ h₁
    rintro _ ⟨j, ⟨hj, hjE⟩, rfl⟩
    exact ⟨j, ⟨hj, subset_span ⟨j, hjE, rfl⟩⟩, rfl⟩
  · intro i hi hc
    exact subset_span ⟨i, ⟨hi, D₀, Reach.refl, hc⟩, rfl⟩
  · exact span_mono (Set.image_mono fun i hi => hi.1)

/-- Dimension of the span of the columns in J. -/
def rk (K : Type*) [Field K] [Module K V] (v : I → V) (J : Finset I) : ℕ :=
  Module.finrank K (span K (v '' (J : Set I)))

/-- J contains three disjoint bases of its span. -/
def Full (K : Type*) [Field K] [Module K V] (v : I → V) (J : Finset I) : Prop :=
  ∃ D : Fin 3 → Finset I, Packing K v J D ∧
    ∀ a, span K (v '' (J : Set I)) ≤ span K (v '' (D a : Set I))

instance finite_span (J : Finset I) : FiniteDimensional K (span K (v '' (J : Set I))) :=
  FiniteDimensional.span_of_finite K (J.finite_toSet.image v)

lemma rk_indep {D : Finset I} (h : LinearIndepOn K v (D : Set I)) : rk K v D = D.card := by
  unfold rk
  rw [Set.image_eq_range]
  exact (finrank_span_eq_card h).trans (Fintype.card_coe D)

lemma rk_mono {D J : Finset I} (h : D ⊆ J) : rk K v D ≤ rk K v J :=
  finrank_mono (span_mono (Set.image_mono (coe_subset.mpr h)))

lemma span_eq_of_rk {D J : Finset I} (h : D ⊆ J) (hr : rk K v J ≤ rk K v D) :
    span K (v '' (D : Set I)) = span K (v '' (J : Set I)) :=
  eq_of_le_of_finrank_le (span_mono (Set.image_mono (coe_subset.mpr h))) hr

/-- If deleting some column destroys the property, three equal blocks of columns outside a
smaller full set H are bases of the quotient by the span of H. -/
theorem tight {J : Finset I} (hJ : Full K v J) {i₀ : I} (hn : ¬ Full K v (J.erase i₀)) :
    ∃ (H : Finset I) (B : Fin 3 → Finset I) (r : ℕ), Full K v H ∧ 0 < r ∧
      rk K v H + r = rk K v J ∧ (∀ a, (B a).card = r) ∧
      (∀ a b, a ≠ b → Disjoint (B a) (B b)) ∧ (∀ a, Disjoint H (B a)) ∧
      J = H ∪ univ.biUnion B ∧
      ∀ a, ∀ d ∈ B a, v d ∉ span K (v '' (H ∪ (B a).erase d : Finset I)) := by
  obtain ⟨D, hD, hspan⟩ := hJ
  obtain ⟨D', U, hD', hU, hout, -⟩ := exists_packing (K := K) (m := 3) v (J.erase i₀)
  let H := J.filter fun i => v i ∈ U
  have hset (F : Finset I) (hF : F ⊆ J) :
      ((F.filter fun i => v i ∈ U : Finset I) : Set I) = {i | i ∈ F ∧ v i ∈ U} := by
    ext i; simp
  have hle (F : Finset I) : span K (v '' ((F.filter fun i => v i ∈ U : Finset I) : Set I)) ≤ U := by
    refine span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    exact (mem_filter.mp hi).2
  have hsub' (a) : D' a ⊆ J := (hD'.sub a).trans (erase_subset _ _)
  have hD'U (a) : span K (v '' (((D' a).filter fun i => v i ∈ U : Finset I) : Set I)) = U := by
    refine le_antisymm (hle _) ?_
    rw [hset _ (hsub' a)]
    exact hU a
  have hHU : span K (v '' (H : Set I)) = U := by
    refine le_antisymm (hle _) ((hD'U 0).symm.le.trans (span_mono (Set.image_mono ?_)))
    exact coe_subset.mpr (filter_subset_filter _ (hsub' 0))
  have : FiniteDimensional K U := hHU ▸ finite_span H
  have hu : Module.finrank K U = rk K v H := by unfold rk; rw [hHU]
  have hk (a) : (D a).card = rk K v J := by
    rw [← rk_indep (hD.indep a)]
    exact le_antisymm (rk_mono (hD.sub a)) (finrank_mono (hspan a))
  have hin (F : Finset I) (hF : LinearIndepOn K v (F : Set I)) :
      (F.filter fun i => v i ∈ U).card ≤ rk K v H := by
    rw [← rk_indep (hF.mono (coe_subset.mpr (filter_subset _ _))), ← hu]
    exact finrank_mono (hle F)
  have hin' (a) : ((D' a).filter fun i => v i ∈ U).card = rk K v H := by
    rw [← rk_indep ((hD'.indep a).mono (coe_subset.mpr (filter_subset _ _)))]
    unfold rk
    rw [hD'U a, hHU]
  have hcard' (a) : (D' a).card ≤ rk K v J := by
    rw [← rk_indep (hD'.indep a)]; exact rk_mono (hsub' a)
  -- the new packing covers fewer columns
  have hlt : ∑ a, (D' a).card < 3 * rk K v J := by
    have h₁ : ∑ a, (D' a).card ≤ ∑ _a : Fin 3, rk K v J := sum_le_sum fun a _ => hcard' a
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h₁
    refine lt_of_le_of_ne h₁ fun he => hn ⟨D', hD', fun a => ?_⟩
    have h₂ : ∀ a ∈ univ, (D' a).card = rk K v J := by
      refine (sum_eq_sum_iff_of_le fun a _ => hcard' a).mp ?_
      simpa using he
    have h₃ := span_eq_of_rk (hsub' a) (by rw [rk_indep (hD'.indep a), h₂ a (mem_univ a)])
    rw [h₃]
    exact span_mono (Set.image_mono (coe_subset.mpr (erase_subset _ _)))
  let B := fun a => (D a).filter fun i => v i ∉ U
  have hsplit (F : Finset I) := card_filter_add_card_filter_not (s := F) (fun i => v i ∈ U)
  have hout' : (J.erase i₀).filter (fun i => v i ∉ U) ⊆
      univ.biUnion fun a => (D' a).filter fun i => v i ∉ U := by
    intro i hi
    obtain ⟨hi, hiU⟩ := mem_filter.mp hi
    by_contra hc
    refine hiU (hout i hi fun a ha => hc ?_)
    exact mem_biUnion.mpr ⟨a, mem_univ a, mem_filter.mpr ⟨ha, hiU⟩⟩
  have hc₁ : ((J.erase i₀).filter fun i => v i ∉ U).card + 3 * rk K v H < 3 * rk K v J := by
    have h₁ := (card_le_card hout').trans card_biUnion_le
    have h₂ : ∑ a, ((D' a).filter fun i => v i ∉ U).card + 3 * rk K v H = ∑ a, (D' a).card := by
      have h₃ : (3 * rk K v H) = ∑ a, ((D' a).filter fun i => v i ∈ U).card := by
        simp only [hin', sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      rw [h₃, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by rw [add_comm]; exact hsplit (D' a)
    omega
  have hc₂ : (J.filter fun i => v i ∉ U).card ≤ ((J.erase i₀).filter fun i => v i ∉ U).card + 1 := by
    have : J.filter (fun i => v i ∉ U) ⊆ insert i₀ ((J.erase i₀).filter fun i => v i ∉ U) := by
      intro i hi
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hi
      by_cases h : i = i₀
      · exact h ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨h, h₁⟩, h₂⟩)
    exact (card_le_card this).trans (card_insert_le _ _)
  have hdisj (a b) (hab : a ≠ b) : Disjoint (B a) (B b) :=
    (hD.disj a b hab).mono (filter_subset _ _) (filter_subset _ _)
  have hBJ : univ.biUnion B ⊆ J.filter fun i => v i ∉ U := by
    intro i hi
    obtain ⟨a, -, ha⟩ := mem_biUnion.mp hi
    obtain ⟨h₁, h₂⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hD.sub a h₁, h₂⟩
  have hBcard (a) : rk K v J ≤ (B a).card + rk K v H := by
    have h₁ := hsplit (D a)
    have h₂ := hin (D a) (hD.indep a)
    rw [hk a] at h₁
    change _ ≤ ((D a).filter fun i => v i ∉ U).card + _
    omega
  have hsumB : (univ.biUnion B).card = ∑ a, (B a).card :=
    card_biUnion fun a _ b _ hab => hdisj a b hab
  have h3 : ∑ a, (B a).card = (B 0).card + (B 1).card + (B 2).card := Fin.sum_univ_three _
  have hcB := card_le_card hBJ
  have e0 := hBcard 0
  have e1 := hBcard 1
  have e2 := hBcard 2
  have hr : ∀ a, (B a).card = rk K v J - rk K v H := by
    intro a
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  have hunion : univ.biUnion B = J.filter fun i => v i ∉ U := by
    refine eq_of_subset_of_card_le hBJ ?_
    rw [hsumB, h3]
    omega
  have hDU (a) : span K (v '' (((D a).filter fun i => v i ∈ U : Finset I) : Set I)) = U := by
    have : FiniteDimensional K U := inferInstance
    refine eq_of_le_of_finrank_le (hle _) ?_
    rw [hu]
    change _ ≤ rk K v _
    rw [rk_indep ((hD.indep a).mono (coe_subset.mpr (filter_subset _ _)))]
    have h₁ := hsplit (D a)
    have h₂ : ((D a).filter fun i => v i ∉ U).card = _ := hr a
    rw [hk a] at h₁
    omega
  refine ⟨H, B, rk K v J - rk K v H, ⟨fun a => (D a).filter fun i => v i ∈ U, ⟨?_, ?_, ?_⟩, ?_⟩,
    by omega, by omega, hr, hdisj, ?_, ?_, ?_⟩
  · exact fun a => filter_subset_filter _ (hD.sub a)
  · exact fun a b hab => (hD.disj a b hab).mono (filter_subset _ _) (filter_subset _ _)
  · exact fun a => (hD.indep a).mono (coe_subset.mpr (filter_subset _ _))
  · intro a
    rw [hHU]
    exact (hDU a).symm.le
  · intro a
    exact disjoint_left.mpr fun i h₁ h₂ => (mem_filter.mp h₂).2 (mem_filter.mp h₁).2
  · rw [hunion]
    exact (filter_union_filter_not_eq _ _).symm
  · intro a d hd hmem
    obtain ⟨hd₁, hd₂⟩ := mem_filter.mp hd
    refine (hD.indep a).notMem_span hd₁ (?_ : v d ∈ span K (v '' ((D a : Set I) \ {d})))
    refine span_le.mpr ?_ hmem
    rintro _ ⟨i, hi, rfl⟩
    rcases mem_union.mp hi with hi | hi
    · have h₁ : v i ∈ U := (mem_filter.mp hi).2
      rw [← hDU a] at h₁
      refine span_mono (Set.image_mono ?_) h₁
      intro j hj
      obtain ⟨h₂, h₃⟩ := mem_filter.mp hj
      exact ⟨h₂, fun h => hd₂ (h ▸ h₃)⟩
    · obtain ⟨h₁, h₂⟩ := mem_erase.mp hi
      exact subset_span ⟨i, ⟨mem_of_mem_filter i h₂, h₁⟩, rfl⟩

/-- Deleting a column of a full set keeps the rank. -/
lemma Full.rk_erase {J : Finset I} (hJ : Full K v J) (i₀ : I) : rk K v (J.erase i₀) = rk K v J := by
  obtain ⟨D, hD, hspan⟩ := hJ
  obtain ⟨a, ha⟩ : ∃ a, i₀ ∉ D a := by
    by_contra! h
    exact disjoint_left.mp (hD.disj 0 1 (by decide)) (h 0) (h 1)
  refine le_antisymm (rk_mono (erase_subset _ _)) ?_
  refine finrank_mono ((hspan a).trans (span_mono (Set.image_mono (coe_subset.mpr ?_))))
  exact fun i hi => mem_erase.mpr ⟨fun h => ha (h ▸ hi), hD.sub a hi⟩

end LazyWalk.Range
