module

public import Review.CubeSectionRateProof.Core

@[expose] public section
/-! # From tests to the normal form -/

noncomputable section
namespace CubeRate
open Finset Module
open scoped Classical
set_option linter.unusedSectionVars false

variable {ι J : Type*} [Fintype ι]

/-- The linear part of the shift of `p.1` in the test `p.2`, cut off to `H`. -/
def lamH (a : J → ι → ℚ) (H : Finset ι) (p : ι × J) (i : ι) : ℚ :=
  if i ∈ H then (if a p.2 p.1 = 1 then a p.2 i else - a p.2 i) else 0

def bet (a : J → ι → ℚ) (b : J → ℚ) (p : ι × J) : ℚ :=
  if a p.2 p.1 = 1 then b p.2 else 1 - b p.2

def fsh (a : J → ι → ℚ) (b : J → ℚ) (H : Finset ι) (p : ι × J) (X : Finset ι) : ℚ :=
  bet a b p + ∑ i ∈ X, lamH a H p i

lemma pass_iff {a : J → ι → ℚ} {b : J → ℚ} {H : Finset ι} {j : J} (hb : ¬ Bad a H j) {l : ι}
    (hl : l ∉ H) (hal : a j l ≠ 0) (X : Finset ι) :
    pass a b j X ↔ (if l ∈ X then 1 else 0) + fsh a b H (l, j) X = 0 ∨
      (if l ∈ X then 1 else 0) + fsh a b H (l, j) X = 1 := by
  have h1 : ∀ i ∉ H, i ≠ l → a j i = 0 := by
    intro i hi hil
    by_contra h0
    exact hb ⟨l, hl, hal, Or.inr ⟨i, hi, hil, h0⟩⟩
  have h2 : a j l = 1 ∨ a j l = -1 := by
    by_contra h0
    push Not at h0
    exact hb ⟨l, hl, hal, Or.inl h0⟩
  have h3 : ∑ i ∈ X, a j i = (if l ∈ X then a j l else 0) + ∑ i ∈ X, if i ∈ H then a j i else 0 := by
    rw [← sum_filter]
    have : ∀ i, a j i = (if i = l then a j l else 0) + (if i ∈ H then a j i else 0) := by
      intro i
      by_cases hil : i = l
      · subst hil; simp [hl]
      · by_cases hi : i ∈ H
        · simp [hil, hi]
        · simp [hil, hi, h1 i hi hil]
    rw [sum_congr rfl fun i _ => this i, sum_add_distrib, sum_ite_eq', sum_filter]
  unfold pass fsh bet lamH
  dsimp only
  rw [h3]
  rcases h2 with h2 | h2
  · simp only [h2, ite_true]
    split_ifs
    · constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith)
    · constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith)
  · have h4 : ¬ ((-1:ℚ) = 1) := by norm_num
    simp only [h2, h4, ite_false]
    have h5 : ∑ x ∈ X, (if x ∈ H then - a j x else 0) = - ∑ x ∈ X, (if x ∈ H then a j x else 0) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [h5]
    split_ifs
    · constructor
      · rintro (h | h)
        · right; linarith
        · left; linarith
      · rintro (h | h)
        · right; linarith
        · left; linarith
    · constructor
      · rintro (h | h)
        · right; linarith
        · left; linarith
      · rintro (h | h)
        · right; linarith
        · left; linarith

/-- Admissible lists of shifts on distinct fresh bits. -/
def Adm (a : J → ι → ℚ) (H : Finset ι) (T : Finset (ι × J)) : Prop :=
  (∀ p ∈ T, p.1 ∉ H ∧ a p.2 p.1 ≠ 0) ∧ Set.InjOn Prod.fst (T : Set (ι × J)) ∧ Full (lamH a H) T H

lemma exists_max_adm [Fintype J] (a : J → ι → ℚ) (H : Finset ι) :
    ∃ T, Adm a H T ∧ ∀ l ∉ H, l ∉ T.image Prod.fst → ∀ j, a j l ≠ 0 →
      ∃ c : ι × J → ℚ, ∀ i, lamH a H (l, j) i = ∑ t ∈ T, c t * lamH a H t i := by
  have hne : ((univ : Finset (Finset (ι × J))).filter (Adm a H)).Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩⟩
    · intro p hp; simp at hp
    · simp
    · intro c _ t ht; simp at ht
  obtain ⟨T, hT, hmax⟩ := exists_max_image _ card hne
  replace hT := (mem_filter.mp hT).2
  refine ⟨T, hT, fun l hl hlT j hj => ?_⟩
  have hnot : (l, j) ∉ T := fun h => hlT (mem_image.mpr ⟨_, h, rfl⟩)
  have hn : ¬ Full (lamH a H) (insert (l, j) T) H := by
    intro hf
    have h1 : Adm a H (insert (l, j) T) := by
      refine ⟨?_, ?_, hf⟩
      · intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · exact ⟨hl, hj⟩
        · exact hT.1 p hp
      · rw [coe_insert, Set.injOn_insert (by simpa using hnot)]
        refine ⟨hT.2.1, ?_⟩
        rintro ⟨p, hp, hpl⟩
        exact hlT (mem_image.mpr ⟨p, hp, hpl⟩)
    have h2 := hmax _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
    rw [card_insert_of_notMem hnot] at h2
    omega
  obtain ⟨c, hc⟩ := hT.2.2.comb hnot (by convert hn)
  refine ⟨c, fun i => ?_⟩
  by_cases hi : i ∈ H
  · exact hc i hi
  · simp [lamH, hi]

lemma sum_powerset_map {κ M : Type*} [Fintype κ] [AddCommMonoid M] (g : κ ↪ ι) (f : Finset ι → M) :
    ∑ z ∈ (univ.map g).powerset, f z = ∑ x : Finset κ, f (x.map g) := by
  refine (sum_nbij (fun x : Finset κ => x.map g) ?_ ?_ ?_ ?_).symm
  · intro x _
    exact mem_powerset.mpr (map_subset_map.mpr (subset_univ x))
  · intro x _ y _ h
    exact map_injective g h
  · intro z hz
    refine ⟨univ.filter fun i => g i ∈ z, by simp, ?_⟩
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hi
      obtain ⟨x, _, rfl⟩ := mem_map.mp (mem_powerset.mp hz hi)
      exact ⟨x, hi, rfl⟩
  · intro x _; rfl

lemma sum_split_emb {κ μ M : Type*} [Fintype κ] [Fintype μ] [AddCommMonoid M] (g : κ ↪ ι)
    (g' : μ ↪ ι) {H : Finset ι} (h : univ.map g = H) (h' : univ.map g' = Hᶜ) (f : Finset ι → M) :
    ∑ X : Finset ι, f X = ∑ x : Finset κ, ∑ y : Finset μ, f (x.map g ∪ y.map g') := by
  rw [sum_split_univ Hᶜ, compl_compl, ← h', ← h, sum_powerset_map g]
  exact sum_congr rfl fun x _ => by rw [sum_powerset_map g']

/-- The tests on the controls and the exterior bits give a normal form. -/
theorem make_core [Fintype J] {s : ℕ} (a : J → ι → ℚ) (b : J → ℚ) (W : ι → Fin s → ℚ)
    (W₀ : Fin s → ℚ) (H : Finset ι) (hb : ∀ j, ¬ Bad a H j) :
    ∃ (h r n : ℕ) (D : Core s h r n), h = #H + r ∧ h + n = Fintype.card ι ∧
      D.count = #((univ : Finset (Finset ι)).filter fun X =>
        (∀ j, pass a b j X) ∧ W₀ + ∑ i ∈ X, W i = 0) ∧
      D.count * 4^r ≤ 3^r * 2^h * maxHits D.w := by
  obtain ⟨T, hT, hTm⟩ := exists_max_adm a H
  let R := T.image Prod.fst
  have hRc : #R = #T := card_image_of_injOn hT.2.1
  have hRH : Disjoint H R := by
    rw [disjoint_left]
    intro i hi hiR
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hiR
    exact (hT.1 p hp).1 hi
  let H' := H ∪ R
  have hH'c : #H' = #H + #T := by rw [card_union_of_disjoint hRH, hRc]
  let gH : Fin #H' ↪ ι := H'.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let gN : Fin #H'ᶜ ↪ ι := (H'ᶜ).equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hgH : (univ : Finset (Fin #H')).map gH = H' := by
    ext i
    simp only [mem_map, mem_univ, true_and, gH]
    constructor
    · rintro ⟨x, rfl⟩; exact (H'.equivFin.symm x).2
    · intro hi; exact ⟨H'.equivFin ⟨i, hi⟩, by simp⟩
  have hgN : (univ : Finset (Fin #H'ᶜ)).map gN = H'ᶜ := by
    ext i
    simp only [mem_map, mem_univ, true_and, gN]
    constructor
    · rintro ⟨x, rfl⟩; exact ((H'ᶜ).equivFin.symm x).2
    · intro hi; exact ⟨(H'ᶜ).equivFin ⟨i, hi⟩, by simp⟩
  have hgHm : ∀ i, gH i ∈ H' := fun i => (H'.equivFin.symm i).2
  have hgNm : ∀ i, gN i ∉ H' := fun i => mem_compl.mp ((H'ᶜ).equivFin.symm i).2
  have hgNH : ∀ i, gN i ∉ H := fun i hi => hgNm i (mem_union_left _ hi)
  let eT : Fin #T ≃ T := T.equivFin.symm
  let sfn : ι × J → Fn #H' := fun p x => fsh a b H p (x.map gH)
  have hsfn : ∀ p, sfn p = fun x => bet a b p + ∑ i ∈ x, lamH a H p (gH i) := by
    intro p; funext x; simp [sfn, fsh]
  have hsW : ∀ p, sfn p ∈ W1 #H' := fun p => by rw [hsfn]; exact affine_mem_W1 _ _
  let u : Fin #T → Fn #H' := fun i => sfn (eT i)
  let Sh : Fin #H'ᶜ → Set (Fn #H') := fun e => {g | ∃ j, a j (gN e) ≠ 0 ∧ g = sfn (gN e, j)}
  let F : Finset (Finset (Fin #H')) := univ.filter fun x =>
    (∀ j, supp a j ⊆ H' → pass a b j (x.map gH)) ∧
    ∀ e, ∀ f ∈ insert 0 (Sh e), ∀ g ∈ insert 0 (Sh e),
      (f x - g x = 0 ∨ f x - g x = 1 ∨ f x - g x = -1)
  have hShW : ∀ e, ∀ f ∈ insert 0 (Sh e), f ∈ W1 #H' := by
    rintro e f (rfl | ⟨j, _, rfl⟩)
    · exact zero_mem _
    · exact hsW _
  have hF1 : ∀ e, ∀ f ∈ Sh e, ∀ x ∈ F, f x = 0 ∨ f x = 1 ∨ f x = -1 := by
    intro e f hf x hx
    simpa using (mem_filter.mp hx).2.2 e f (Set.mem_insert_of_mem _ hf) 0 (Set.mem_insert _ _)
  have hu1 : ∀ j, ∀ x ∈ F, u j x = 0 ∨ u j x = 1 ∨ u j x = -1 := by
    intro i x hx
    have hp := hT.1 _ (eT i).2
    have hs : supp a (eT i : ι × J).2 ⊆ H' := by
      intro l hl
      by_contra hlH
      have hl1 : l ∉ H := fun h => hlH (mem_union_left _ h)
      have hl2 : l ≠ (eT i : ι × J).1 := fun h =>
        hlH (mem_union_right _ (mem_image.mpr ⟨_, (eT i).2, h.symm⟩))
      exact hb _ ⟨_, hp.1, hp.2, Or.inr ⟨l, hl1, hl2, (mem_filter.mp hl).2⟩⟩
    have h1 := (pass_iff (b := b) (hb _) hp.1 hp.2 (x.map gH)).mp ((mem_filter.mp hx).2.1 _ hs)
    change (if _ then (1:ℚ) else 0) + u i x = 0 ∨ (if _ then (1:ℚ) else 0) + u i x = 1 at h1
    split_ifs at h1
    · rcases h1 with h1 | h1
      · right; right; linarith
      · left; linarith
    · rcases h1 with h1 | h1
      · left; linarith
      · right; left; linarith
  let D : Core s #H' #T #H'ᶜ :=
    { F := F
      hF := by
        refine ⟨{f | (∃ j, supp a j ⊆ H' ∧ f = fun x => (b j + ∑ i ∈ x, a j (gH i)) *
            (b j + ∑ i ∈ x, a j (gH i) - 1) * 1) ∨
          ∃ e, ∃ f₁ ∈ insert 0 (Sh e), ∃ f₂ ∈ insert 0 (Sh e), f = (f₁ - f₂) * (f₁ - f₂ - 1) *
            (f₁ - f₂ + 1)}, ?_, ?_⟩
        · rintro f (⟨j, _, rfl⟩ | ⟨e, f₁, h₁, f₂, h₂, rfl⟩)
          · have h1 := affine_mem_W1 (b j) (fun i => a j (gH i))
            exact Submodule.mul_mem_mul (Submodule.mul_mem_mul h1
              (sub_mem h1 (one_mem_W1 _))) (one_mem_W1 _)
          · have h1 := sub_mem (hShW e f₁ h₁) (hShW e f₂ h₂)
            exact Submodule.mul_mem_mul (Submodule.mul_mem_mul h1
              (sub_mem h1 (one_mem_W1 _))) (add_mem h1 (one_mem_W1 _))
        · intro x
          simp only [F, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩ f (⟨j, hj, rfl⟩ | ⟨e, f₁, h₁, f₂, h₂, rfl⟩)
            · have h3 := h1 j hj
              simp only [pass, sum_map] at h3
              beta_reduce
              rcases h3 with h3 | h3 <;> rw [h3] <;> ring
            · have h3 := h2 e f₁ h₁ f₂ h₂
              simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.one_apply]
              rcases h3 with h3 | h3 | h3 <;> rw [h3] <;> ring
          · intro h
            refine ⟨fun j hj => ?_, fun e f₁ h₁ f₂ h₂ => ?_⟩
            · have h3 := h _ (Or.inl ⟨j, hj, rfl⟩)
              rw [mul_one, mul_eq_zero, sub_eq_zero] at h3
              simpa only [pass, sum_map] using h3
            · have h3 := h _ (Or.inr ⟨e, f₁, h₁, f₂, h₂, rfl⟩)
              simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.one_apply] at h3
              rw [mul_eq_zero, mul_eq_zero] at h3
              rcases h3 with (h3 | h3) | h3
              · exact Or.inl h3
              · exact Or.inr (Or.inl (by linarith))
              · exact Or.inr (Or.inr (by linarith))
      u := u
      hu := fun j => hsW _
      hu1 := hu1
      Sh := Sh
      hSh := by
        rintro e f ⟨j, hj, rfl⟩
        have hnT : gN e ∉ T.image Prod.fst := fun h => hgNm e (mem_union_right _ h)
        obtain ⟨c, hc⟩ := hTm (gN e) (hgNH e) hnT j hj
        have h1 : sfn (gN e, j) = (bet a b (gN e, j) - ∑ i, c (eT i) * bet a b (eT i)) • (1 : Fn #H') +
            ∑ i, c (eT i) • u i := by
          funext x
          simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.one_apply, smul_eq_mul, mul_one]
          simp only [u, hsfn]
          simp_rw [hc, mul_add, sum_add_distrib]
          have h2 : ∑ i ∈ x, ∑ t ∈ T, c t * lamH a H t (gH i) =
              ∑ t : Fin #T, c (eT t) * ∑ i ∈ x, lamH a H (eT t) (gH i) := by
            rw [sum_comm, ← sum_coe_sort T, ← eT.sum_comp]
            exact sum_congr rfl fun t _ => by rw [mul_sum]
          rw [h2]; ring
        rw [h1]
        refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (sum_mem fun i _ => Submodule.smul_mem _ _
            (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
      hSh1 := hF1
      hSh2 := by
        intro e f hf g hg x hx h1 h2
        have h3 := (mem_filter.mp hx).2.2 e f (Set.mem_insert_of_mem _ hf) g
          (Set.mem_insert_of_mem _ hg)
        rw [h1, h2] at h3
        norm_num at h3
      w := fun e => W (gN e)
      c₀ := W₀
      c := fun i => W (gH i) }
  have hdis : ∀ (x : Finset (Fin #H')) (y : Finset (Fin #H'ᶜ)), Disjoint (x.map gH) (y.map gN) := by
    intro x y
    rw [disjoint_left]
    intro i hi hi'
    obtain ⟨p, _, rfl⟩ := mem_map.mp hi
    obtain ⟨q, _, hq⟩ := mem_map.mp hi'
    exact hgNm q (hq ▸ hgHm p)
  have hfshU : ∀ (p : ι × J) (x : Finset (Fin #H')) (y : Finset (Fin #H'ᶜ)), fsh a b H p (x.map gH ∪ y.map gN) = sfn p x := by
    intro p x y
    simp only [fsh, sfn]
    rw [sum_union (hdis x y)]
    have : ∑ i ∈ y.map gN, lamH a H p i = 0 := by
      rw [sum_map]
      exact sum_eq_zero fun i _ => by simp [lamH, hgNH i]
    rw [this, add_zero]
  have hmemN : ∀ (x : Finset (Fin #H')) (y : Finset (Fin #H'ᶜ)) (e : Fin #H'ᶜ), gN e ∈ x.map gH ∪ y.map gN ↔ e ∈ y := by
    intro x y e
    rw [mem_union]
    constructor
    · rintro (h | h)
      · obtain ⟨p, _, hp⟩ := mem_map.mp h
        exact absurd (hp ▸ hgHm p) (hgNm e)
      · exact (mem_map' gN).mp h
    · exact fun h => Or.inr ((mem_map' gN).mpr h)
  have hall : ∀ (x : Finset (Fin #H')) (y : Finset (Fin #H'ᶜ)),
      (∀ j, pass a b j (x.map gH ∪ y.map gN)) ↔ x ∈ F ∧
        ∀ e, ∀ f ∈ Sh e, (f x = 1 → e ∉ y) ∧ (f x = -1 → e ∈ y) := by
    intro x y
    have hloc : ∀ j, supp a j ⊆ H' → (pass a b j (x.map gH ∪ y.map gN) ↔ pass a b j (x.map gH)) := by
      intro j hj
      apply pass_local a b hj
      rw [union_inter_distrib_right]
      have : y.map gN ∩ H' = ∅ := by
        rw [← disjoint_iff_inter_eq_empty, disjoint_left]
        intro i hi
        obtain ⟨q, _, rfl⟩ := mem_map.mp hi
        exact hgNm q
      rw [this, union_empty]
    have hpe : ∀ e j, a j (gN e) ≠ 0 → (pass a b j (x.map gH ∪ y.map gN) ↔
        ((if e ∈ y then 1 else 0) + sfn (gN e, j) x = 0 ∨
          (if e ∈ y then 1 else 0) + sfn (gN e, j) x = 1)) := by
      intro e j hj
      rw [pass_iff (hb j) (hgNH e) hj, hfshU]
      simp only [hmemN]
    constructor
    · intro hp
      have hv : ∀ e, ∀ f ∈ Sh e, ((if e ∈ y then 1 else 0) + f x = 0 ∨
          (if e ∈ y then 1 else 0) + f x = 1) := by
        rintro e f ⟨j, hj, rfl⟩
        exact (hpe e j hj).mp (hp j)
      refine ⟨mem_filter.mpr ⟨mem_univ _, fun j hj => (hloc j hj).mp (hp j), ?_⟩, ?_⟩
      · intro e f hf g hg
        have hv' : ∀ f ∈ insert 0 (Sh e), ((e ∈ y ∧ (f x = 0 ∨ f x = -1)) ∨
            (e ∉ y ∧ (f x = 0 ∨ f x = 1))) := by
          rintro f (rfl | hf)
          · by_cases h : e ∈ y <;> simp [h]
          · have := hv e f hf
            by_cases h : e ∈ y
            · simp only [h, ite_true] at this
              refine Or.inl ⟨h, ?_⟩
              rcases this with h1 | h1
              · right; linarith
              · left; linarith
            · simp only [h, ite_false] at this
              refine Or.inr ⟨h, ?_⟩
              rcases this with h1 | h1
              · left; linarith
              · right; linarith
        rcases hv' f hf with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
          rcases hv' g hg with ⟨h3, h4 | h4⟩ | ⟨h3, h4 | h4⟩ <;>
          first | exact absurd h1 h3 | exact absurd h3 h1 | (rw [h2, h4]; norm_num)
      · intro e f hf
        have := hv e f hf
        refine ⟨fun h1 h2 => ?_, fun h1 => ?_⟩
        · rw [h1] at this; simp only [h2, ite_true] at this; norm_num at this
        · by_contra h2
          rw [h1] at this; simp only [h2, ite_false] at this; norm_num at this
    · rintro ⟨hx, hy⟩ j
      by_cases hj : supp a j ⊆ H'
      · exact (hloc j hj).mpr ((mem_filter.mp hx).2.1 j hj)
      · obtain ⟨l, hl, hlH⟩ := not_subset.mp hj
        obtain ⟨e, _, rfl⟩ := mem_map.mp (hgN.symm ▸ mem_compl.mpr hlH)
        have hal := (mem_filter.mp hl).2
        rw [hpe e j hal]
        have h1 := hF1 e _ ⟨j, hal, rfl⟩ x hx
        have h2 := hy e _ ⟨j, hal, rfl⟩
        rcases h1 with h1 | h1 | h1
        · rw [h1]; split_ifs <;> simp
        · rw [h1]; simp [h2.1 h1]
        · rw [h1]; simp [h2.2 h1]
  have hcount : D.count = #((univ : Finset (Finset ι)).filter fun X =>
        (∀ j, pass a b j X) ∧ W₀ + ∑ i ∈ X, W i = 0) := by
    rw [card_filter, sum_split_emb gH gN hgH hgN]
    unfold Core.count
    rw [← sum_subset (subset_univ F)]
    · refine sum_congr rfl fun x hx => ?_
      rw [Core.fibre, card_filter]
      refine sum_congr rfl fun y _ => ?_
      refine if_congr ?_ rfl rfl
      rw [hall x y, sum_union (hdis x y), sum_map, sum_map, add_assoc]
      exact and_congr_left fun _ => (and_iff_right hx).symm
    · intro x _ hx
      refine sum_eq_zero fun y _ => ?_
      rw [if_neg]
      rintro ⟨h, _⟩
      exact hx ((hall x y).mp h).1
  refine ⟨#H', #T, #H'ᶜ, D, hH'c, by rw [card_compl]; have := card_le_univ H'; omega, hcount, ?_⟩
  -- the product bound
  let good : Finset ι → Prop := fun z => ∀ p ∈ T, (if p.1 ∈ z then (1:ℚ) else 0) + fsh a b H p z = 0 ∨
    (if p.1 ∈ z then 1 else 0) + fsh a b H p z = 1
  have hF2 : ∀ x ∈ F, good (x.map gH) := by
    intro x hx p hp
    have hp' := hT.1 _ hp
    have hs : supp a p.2 ⊆ H' := by
      intro l hl
      by_contra hlH
      have hl1 : l ∉ H := fun h => hlH (mem_union_left _ h)
      have hl2 : l ≠ p.1 := fun h =>
        hlH (mem_union_right _ (mem_image.mpr ⟨_, hp, h.symm⟩))
      exact hb _ ⟨_, hp'.1, hp'.2, Or.inr ⟨l, hl1, hl2, (mem_filter.mp hl).2⟩⟩
    exact (pass_iff (hb _) hp'.1 hp'.2 (x.map gH)).mp ((mem_filter.mp hx).2.1 _ hs)
  have hF3 : #F ≤ #(H'.powerset.filter good) := by
    refine card_le_card_of_injOn (fun x => x.map gH) ?_ ?_
    · intro x hx
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, hF2 x hx⟩
      exact (map_subset_map.mpr (subset_univ x)).trans hgH.le
    · intro x _ y _ h; exact map_injective gH h
  have hF4 : #(H'.powerset.filter good) * 2^#T ≤ 3^#T * 2^#H := by
    refine le_trans (le_of_eq ?_) (chosen_count Prod.fst (bet a b) (lamH a H) T H hT.2.2)
    congr 1
    simp only [card_filter]
    rw [sum_split (D := R) subset_union_right]
    have : H' \ R = H := by
      simp only [H']; rw [union_sdiff_right]; exact sdiff_eq_self_of_disjoint hRH
    rw [this]
    refine sum_congr rfl fun x hx => ?_
    refine sum_congr rfl fun y hy => ?_
    have key : good (x ∪ y) ↔ ∀ p ∈ T,
        (if p.1 ∈ y then (1:ℚ) else 0) + (bet a b p + ∑ i ∈ x, lamH a H p i) = 0 ∨
        (if p.1 ∈ y then 1 else 0) + (bet a b p + ∑ i ∈ x, lamH a H p i) = 1 := by
     refine forall_congr' fun p => forall_congr' fun hp => ?_
     have h1 : p.1 ∈ x ∪ y ↔ p.1 ∈ y := by
       rw [mem_union]
       exact ⟨fun h => h.resolve_left fun h => (hT.1 p hp).1 (mem_powerset.mp hx h), Or.inr⟩
     have h2 : fsh a b H p (x ∪ y) = bet a b p + ∑ i ∈ x, lamH a H p i := by
       unfold fsh
       rw [sum_union (hRH.mono (mem_powerset.mp hx) (mem_powerset.mp hy))]
       rw [sum_eq_zero (s := y) fun i hi => ?_, add_zero]
       have : i ∉ H := disjoint_right.mp hRH (mem_powerset.mp hy hi)
       simp [lamH, this]
     simp only [h1, h2]
    by_cases hg : good (x ∪ y)
    · rw [ite_eq_left hg, ite_eq_left (key.mp hg)]
    · rw [ite_eq_right hg, ite_eq_right (mt key.mpr hg)]
  have hD : D.count ≤ #F * maxHits D.w := D.count_le
  calc D.count * 4^#T ≤ #F * maxHits D.w * 4^#T := Nat.mul_le_mul_right _ hD
    _ = (#F * 2^#T) * 2^#T * maxHits D.w := by
        rw [show (4:ℕ) = 2*2 by norm_num, mul_pow]; ring
    _ ≤ (3^#T * 2^#H) * 2^#T * maxHits D.w := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
        exact (Nat.mul_le_mul_right _ hF3).trans hF4
    _ = _ := by
        have h9 : 2^#H' = 2^#H * 2^#T := by rw [hH'c, pow_add]
        rw [mul_assoc (3^#T), h9]

end CubeRate
