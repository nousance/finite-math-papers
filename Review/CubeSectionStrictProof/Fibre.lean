module

public import Review.CubeSectionStrictProof.Greedy

@[expose] public section
/-! # The control settings when every test has at most one fresh input -/

noncomputable section
namespace CubeStrict
open Finset
open scoped Classical

variable {ι J : Type*} [Fintype ι]

/-- The extensions of the setting `x` of the controls `H` that pass the tests `T`. -/
def fib (a : J → ι → ℝ) (b : J → ℝ) (H : Finset ι) (T : Finset J) (x : Finset ι) : Finset (Finset ι) :=
  Hᶜ.powerset.filter fun y => ∀ j ∈ T, pass a b j (x ∪ y)

/-- The bits that `T` forces at `x`. -/
def forced (a : J → ι → ℝ) (b : J → ℝ) (H : Finset ι) (T : Finset J) (x : Finset ι) : Finset ι :=
  Hᶜ.filter fun i => ∃ j ∈ T, a j i ≠ 0 ∧ (¬ pass a b j x ∨ ¬ pass a b j (insert i x))

section
variable {a : J → ι → ℝ} {b : J → ℝ} {H : Finset ι}

lemma mem_fib {T : Finset J} {x y : Finset ι} :
    y ∈ fib a b H T x ↔ y ⊆ Hᶜ ∧ ∀ j ∈ T, pass a b j (x ∪ y) := by simp [fib]

lemma mem_forced {T : Finset J} {x : Finset ι} {i : ι} :
    i ∈ forced a b H T x ↔ i ∉ H ∧ ∃ j ∈ T, a j i ≠ 0 ∧ (¬ pass a b j x ∨ ¬ pass a b j (insert i x)) := by
  simp [forced]

lemma card_sols (T : Finset J) : #(sols a b T) = ∑ x ∈ H.powerset, #(fib a b H T x) := by
  unfold sols
  rw [card_filter, CubeRate.sum_split_univ Hᶜ, compl_compl]
  exact sum_congr rfl fun x _ => by rw [fib, card_filter]

lemma fib_anti {S T : Finset J} (h : S ⊆ T) (x : Finset ι) : fib a b H T x ⊆ fib a b H S x :=
  fun _ hy => mem_fib.mpr ⟨(mem_fib.mp hy).1, fun j hj => (mem_fib.mp hy).2 j (h hj)⟩

lemma forced_mono {S T : Finset J} (h : S ⊆ T) (x : Finset ι) :
    forced a b H S x ⊆ forced a b H T x := by
  intro i hi
  obtain ⟨h1, j, hj, h2⟩ := mem_forced.mp hi
  exact mem_forced.mpr ⟨h1, j, h hj, h2⟩

/-- A test sees at most one fresh input. -/
lemma pass_fresh {j : J} (hj : #(supp a j \ H) ≤ 1) {i : ι} (hi : i ∉ H) (hij : a j i ≠ 0)
    {x y : Finset ι} (hx : x ⊆ H) (hy : y ⊆ Hᶜ) :
    pass a b j (x ∪ y) ↔ pass a b j (if i ∈ y then insert i x else x) := by
  have hs : supp a j ⊆ insert i H := by
    intro l hl
    by_contra h
    rw [mem_insert, not_or] at h
    exact h.1 (card_le_one.mp hj l (mem_sdiff.mpr ⟨hl, h.2⟩) i (mem_sdiff.mpr ⟨mem_supp.mpr hij, hi⟩))
  apply pass_local a b hs
  have hix : i ∉ x := fun h => hi (hx h)
  ext l
  have h1 : l ∈ y → l ∉ H := fun h => mem_compl.mp (hy h)
  have h2 : l ∈ x → l ∈ H := fun h => hx h
  by_cases hl : l = i
  · subst hl; split_ifs with h <;> simp [h, hix]
  · split_ifs <;> simp only [mem_inter, mem_union, mem_insert, hl, false_or] <;> tauto

lemma pass_none {j : J} (hj : supp a j ⊆ H) {x y : Finset ι} (hy : y ⊆ Hᶜ) :
    pass a b j (x ∪ y) ↔ pass a b j x := by
  apply pass_local a b hj
  ext l
  have h1 : l ∈ y → l ∉ H := fun h => mem_compl.mp (hy h)
  simp only [mem_inter, mem_union]; tauto

lemma fresh_or {j : J} : (∃ i, i ∉ H ∧ a j i ≠ 0) ∨ supp a j ⊆ H := by
  by_cases h : supp a j ⊆ H
  · exact Or.inr h
  · obtain ⟨i, hi, hi'⟩ := not_subset.mp h
    exact Or.inl ⟨i, hi', mem_supp.mp hi⟩

/-- A nonempty fibre consists of the sets that agree with a member on the forced bits. -/
lemma fib_eq (h1 : ∀ j, #(supp a j \ H) ≤ 1) {T : Finset J} {x y₀ : Finset ι} (hx : x ⊆ H)
    (h₀ : y₀ ∈ fib a b H T x) (y : Finset ι) :
    y ∈ fib a b H T x ↔ y ⊆ Hᶜ ∧ y ∩ forced a b H T x = y₀ ∩ forced a b H T x := by
  obtain ⟨hy₀, hp₀⟩ := mem_fib.mp h₀
  rw [mem_fib]
  refine and_congr_right fun hy => ⟨fun h => ?_, fun h j hj => ?_⟩
  · ext i
    simp only [mem_inter]
    refine and_congr_left fun hi => ?_
    obtain ⟨hiH, j, hj, hij, hf⟩ := mem_forced.mp hi
    have g1 := (pass_fresh (h1 j) hiH hij hx hy).mp (h j hj)
    have g2 := (pass_fresh (h1 j) hiH hij hx hy₀).mp (hp₀ j hj)
    by_cases h3 : i ∈ y <;> by_cases h4 : i ∈ y₀ <;> simp only [h3, h4, ite_true, ite_false] at g1 g2 ⊢
    · tauto
    · tauto
  · have g2 := hp₀ j hj
    rcases fresh_or (a := a) (j := j) (H := H) with ⟨i, hiH, hij⟩ | hs
    · rw [pass_fresh (h1 j) hiH hij hx hy₀] at g2
      rw [pass_fresh (h1 j) hiH hij hx hy]
      by_cases hf : i ∈ forced a b H T x
      · have := congrArg (i ∈ ·) h
        simp only [mem_inter, hf, and_true, eq_iff_iff] at this
        simp only [this]; exact g2
      · rw [mem_forced] at hf
        push Not at hf
        obtain ⟨h5, h6⟩ := hf hiH j hj hij
        split_ifs <;> assumption
    · rw [pass_none hs hy₀] at g2
      rwa [pass_none hs hy]

lemma forced_sub (T : Finset J) (x : Finset ι) : forced a b H T x ⊆ Hᶜ := filter_subset _ _

lemma fib_card (h1 : ∀ j, #(supp a j \ H) ≤ 1) {T : Finset J} {x : Finset ι} (hx : x ⊆ H)
    (h₀ : (fib a b H T x).Nonempty) :
    #(fib a b H T x) * 2^(#H + #(forced a b H T x)) = 2^Fintype.card ι := by
  obtain ⟨y₀, h₀⟩ := h₀
  set F := forced a b H T x with hF
  have hFH : F ⊆ Hᶜ := forced_sub T x
  have hc : #(fib a b H T x) = #(Hᶜ \ F).powerset := by
    refine card_nbij' (fun y => y \ F) (fun z => z ∪ (y₀ ∩ F)) ?_ ?_ ?_ ?_
    · intro y hy
      have := ((fib_eq h1 hx h₀ y).mp hy).1
      exact mem_powerset.mpr (sdiff_subset_sdiff this le_rfl)
    · intro z hz
      replace hz := mem_powerset.mp hz
      refine (fib_eq h1 hx h₀ _).mpr ⟨union_subset (hz.trans sdiff_subset) (inter_subset_right.trans hFH), ?_⟩
      rw [← hF, union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp
        (disjoint_of_subset_left hz sdiff_disjoint), empty_union, inter_assoc, inter_self]
    · intro y hy
      have := ((fib_eq h1 hx h₀ y).mp hy).2
      dsimp only
      rw [← this, sdiff_union_inter]
    · intro z hz
      replace hz := mem_powerset.mp hz
      dsimp only
      rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint (disjoint_of_subset_left hz sdiff_disjoint),
        sdiff_eq_empty_iff_subset.mpr inter_subset_right, union_empty]
  rw [hc, card_powerset, ← pow_add]
  congr 1
  have h2 := card_sdiff_add_card_eq_card hFH
  have h3 := card_add_card_compl H
  omega

/-- An infeasible setting has at most two tests that show it. -/
lemma infeasible (h1 : ∀ j, #(supp a j \ H) ≤ 1) {T : Finset J} {x : Finset ι} (hx : x ⊆ H)
    (h₀ : fib a b H T x = ∅) : ∃ S ⊆ T, #S ≤ 2 ∧ fib a b H S x = ∅ := by
  by_contra hcon
  push Not at hcon
  have hpair : ∀ j ∈ T, ∀ l ∈ T, ∃ y ⊆ Hᶜ, pass a b j (x ∪ y) ∧ pass a b l (x ∪ y) := by
    intro j hj l hl
    obtain ⟨y, hy⟩ := hcon {j, l} (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption) card_le_two
    obtain ⟨hy, h⟩ := mem_fib.mp hy
    exact ⟨y, hy, h j (by simp), h l (by simp)⟩
  let y : Finset ι := Hᶜ.filter fun i => ∃ j ∈ T, a j i ≠ 0 ∧ ¬ pass a b j x
  have hyH : y ⊆ Hᶜ := filter_subset _ _
  have hmem : y ∈ fib a b H T x := by
    refine mem_fib.mpr ⟨hyH, fun j hj => ?_⟩
    obtain ⟨z, hz, hz1, -⟩ := hpair j hj j hj
    rcases fresh_or (a := a) (j := j) (H := H) with ⟨i, hiH, hij⟩ | hs
    · rw [pass_fresh (h1 j) hiH hij hx hyH]
      rw [pass_fresh (h1 j) hiH hij hx hz] at hz1
      by_cases hiy : i ∈ y
      · rw [ite_eq_left hiy]
        obtain ⟨-, l, hl, hli, hlp⟩ := mem_filter.mp hiy
        obtain ⟨u, hu, hu1, hu2⟩ := hpair j hj l hl
        rw [pass_fresh (h1 j) hiH hij hx hu] at hu1
        rw [pass_fresh (h1 l) hiH hli hx hu] at hu2
        by_cases hiu : i ∈ u
        · rwa [ite_eq_left hiu] at hu1
        · rw [ite_eq_right hiu] at hu2; exact absurd hu2 hlp
      · rw [ite_eq_right hiy]
        by_contra h
        exact hiy (mem_filter.mpr ⟨mem_compl.mpr hiH, j, hj, hij, h⟩)
    · rw [pass_none hs hyH]; rwa [pass_none hs hz] at hz1
  rw [h₀] at hmem
  simp at hmem

/-- A feasible setting has at most `M` tests that force as many bits as `T`, up to `M`. -/
lemma feasible (T : Finset J) (x : Finset ι) (M : ℕ) :
    ∃ S ⊆ T, #S ≤ M ∧ min M #(forced a b H T x) ≤ #(forced a b H S x) := by
  obtain ⟨F, hF, hFc⟩ := exists_subset_card_eq (min_le_right M #(forced a b H T x))
  have : ∀ i ∈ F, ∃ j ∈ T, a j i ≠ 0 ∧ (¬ pass a b j x ∨ ¬ pass a b j (insert i x)) :=
    fun i hi => (mem_forced.mp (hF hi)).2
  choose g hg hg' using this
  refine ⟨F.attach.image fun i => g i.1 i.2, image_subset_iff.mpr fun i _ => hg _ _,
    card_image_le.trans (by rw [card_attach]; omega), ?_⟩
  rw [← hFc]
  refine card_le_card fun i hi => mem_forced.mpr ⟨(mem_forced.mp (hF hi)).1, g i hi,
    mem_image.mpr ⟨⟨i, hi⟩, mem_attach _ _, rfl⟩, hg' i hi⟩

/-- The subsystem: the same feasible settings and the same capped numbers of forced bits. -/
lemma subsystem_fibres (h1 : ∀ j, #(supp a j \ H) ≤ 1) (T : Finset J) {M : ℕ} (hM : 2 ≤ M) :
    ∃ S ⊆ T, #S ≤ 2^#H * M ∧ ∀ x ⊆ H, ((fib a b H S x).Nonempty ↔ (fib a b H T x).Nonempty) ∧
      ((fib a b H T x).Nonempty →
        #(forced a b H S x) ≤ #(forced a b H T x) ∧ min M #(forced a b H T x) ≤ #(forced a b H S x)) := by
  have : ∀ x : Finset ι, ∃ S ⊆ T, #S ≤ M ∧ (x ⊆ H →
      (fib a b H T x = ∅ → fib a b H S x = ∅) ∧
      ((fib a b H T x).Nonempty → min M #(forced a b H T x) ≤ #(forced a b H S x))) := by
    intro x
    by_cases h : fib a b H T x = ∅
    · by_cases hx : x ⊆ H
      · obtain ⟨S, hS, hc, he⟩ := infeasible h1 hx h
        exact ⟨S, hS, hc.trans hM, fun _ => ⟨fun _ => he, fun h' => absurd h h'.ne_empty⟩⟩
      · exact ⟨∅, empty_subset _, by simp, fun h => absurd h hx⟩
    · obtain ⟨S, hS, hc, he⟩ := feasible (a := a) (b := b) (H := H) T x M
      exact ⟨S, hS, hc, fun _ => ⟨fun h' => absurd h' h, fun _ => he⟩⟩
  choose S hS hc hp using this
  have hbig : ∀ x ∈ H.powerset, S x ⊆ H.powerset.biUnion S := fun x hx => subset_biUnion_of_mem S hx
  have hsub : H.powerset.biUnion S ⊆ T := biUnion_subset.mpr fun x _ => hS x
  refine ⟨H.powerset.biUnion S, hsub, ?_, fun x hx => ⟨⟨fun h => ?_, fun h => h.mono (fib_anti hsub x)⟩, fun h => ⟨?_, ?_⟩⟩⟩
  · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ M fun x _ => hc x).trans ?_)
    rw [card_powerset, smul_eq_mul]
  · rw [← ne_empty_iff_nonempty]
    intro h'
    have := (hp x hx).1 h'
    have h2 := h.mono (fib_anti (hbig x (mem_powerset.mpr hx)) x)
    exact h2.ne_empty this
  · exact card_le_card (forced_mono hsub x)
  · exact ((hp x hx).2 h).trans (card_le_card (forced_mono (hbig x (mem_powerset.mpr hx)) x))

end
end CubeStrict
