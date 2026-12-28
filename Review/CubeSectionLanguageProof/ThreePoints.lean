module

public import Review.CubeSectionLanguageProof.LangFrame

@[expose] public section

/-! # Lemma 11.4: a minimal set that is not affine has three elements

A shorter argument than the paper's. Let `S` contain `x + y + z` whenever `x`, `y`, `z` in `S` agree at some
coordinate, and let `x`, `y`, `z` in `S` have `o = x + y + z` outside `S`. Then at every coordinate exactly
one of the three differs from the other two. Another element `w` of `S` differs from `o` somewhere, say at
a coordinate where `x`, `y` and `w` agree. It differs from `x` somewhere and from `y` somewhere, and
the possible values there give `o ∈ S` in a few steps. The sets lie in a cylinder of `E`, and only the
coordinates outside `E` are used, so that Theorem 11.5 can take the restrictions directly. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLanguages.Lang

open Finset
open scoped Classical

variable {Y : Type}

/-- `S` contains `a + b + c` whenever `a`, `b`, `c` in `S` agree at a coordinate outside `E`. -/
def AgreeClosed (S : Set (Y → ZMod 2)) (E : Finset Y) : Prop :=
  ∀ i ∉ E, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a i = b i → b i = c i → a + b + c ∈ S

/-- The types of a coordinate `i₁` with `w ≠ x`: `y` or `x` is odd among `x, y, z`, or `x = y ≠ z = w`. -/
theorem types (x y z w : ZMod 2) (h : w ≠ x) (ho : ¬ (x = y ∧ y = z)) :
    (y = w ∧ z = x) ∨ (y = w ∧ z = w) ∨ (x = y ∧ z = w) := by
  revert x y z w; decide

theorem three_core {S : Set (Y → ZMod 2)} {E : Finset Y} {γ : Y → ZMod 2} (hE : S ⊆ cyl E γ)
    (hP : AgreeClosed S E) {x y z w : Y → ZMod 2} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (ho : x + y + z ∉ S) {i₀ : Y} (hi₀ : i₀ ∉ E) (h0 : x i₀ = y i₀) (h0' : w i₀ = x i₀) :
    w = x ∨ w = y := by
  by_contra hne
  push Not at hne
  obtain ⟨i₁, h1⟩ := Function.ne_iff.1 hne.1
  obtain ⟨i₂, h2⟩ := Function.ne_iff.1 hne.2
  have out : ∀ {a b : Y → ZMod 2} {i : Y}, a ∈ S → b ∈ S → a i ≠ b i → i ∉ E :=
    fun ha hb h hi => h ((hE ha _ hi).trans (hE hb _ hi).symm)
  have e1 := out hw hx h1
  have e2 := out hw hy h2
  have ho' : ∀ i ∉ E, ¬ (x i = y i ∧ y i = z i) := fun i hi h => ho (hP i hi x hx y hy z hz h.1 h.2)
  have ho'' : ∀ i ∉ E, ¬ (y i = x i ∧ x i = z i) := fun i hi h => ho' i hi ⟨h.1.symm, h.1.trans h.2⟩
  have hw2 : w + x + y ∈ S := hP i₀ hi₀ w hw x hx y hy h0' h0
  -- equal sums, coordinate by coordinate
  have s1 : z + w + (w + x + y) = x + y + z := by
    funext i; simp only [Pi.add_apply]; generalize x i = a; generalize y i = b; generalize z i = c
    generalize w i = d; revert a b c d; decide
  have s2 : (y + z + (w + x + y)) + (x + z + (w + x + y)) + z = x + y + z := by
    funext i; simp only [Pi.add_apply]; generalize x i = a; generalize y i = b; generalize z i = c
    generalize w i = d; revert a b c d; decide
  have s3 : y + w + (x + z + w) = x + y + z := by
    funext i; simp only [Pi.add_apply]; generalize x i = a; generalize y i = b; generalize z i = c
    generalize w i = d; revert a b c d; decide
  have s4 : x + w + (y + z + w) = x + y + z := by
    funext i; simp only [Pi.add_apply]; generalize x i = a; generalize y i = b; generalize z i = c
    generalize w i = d; revert a b c d; decide
  have s5 : (y + z + w) + (x + z + w) + z = x + y + z := by
    funext i; simp only [Pi.add_apply]; generalize x i = a; generalize y i = b; generalize z i = c
    generalize w i = d; revert a b c d; decide
  -- a coordinate with `x = y ≠ z = w` is impossible
  have hZ : ∀ i ∉ E, x i = y i → z i = w i → False := by
    intro i hi hxy hzw
    refine ho (s1 ▸ hP i hi z hz w hw _ hw2 hzw ?_)
    simp only [Pi.add_apply]; rw [hxy]; generalize y i = b; generalize w i = d; revert b d; decide
  rcases types (x i₁) (y i₁) (z i₁) (w i₁) h1 (ho' i₁ e1) with ⟨a1, b1⟩ | ⟨a1, b1⟩ | ⟨a1, b1⟩
  · rcases types (y i₂) (x i₂) (z i₂) (w i₂) h2 (ho'' i₂ e2) with ⟨a2, b2⟩ | ⟨a2, b2⟩ | ⟨a2, b2⟩
    · have ha : y + z + (w + x + y) ∈ S := by
        refine hP i₂ e2 y hy z hz _ hw2 b2.symm ?_
        simp only [Pi.add_apply]; rw [b2, a2]; generalize y i₂ = b; generalize w i₂ = d; revert b d; decide
      have hb : x + z + (w + x + y) ∈ S := by
        refine hP i₁ e1 x hx z hz _ hw2 b1.symm ?_
        simp only [Pi.add_apply]; rw [b1, a1]; generalize x i₁ = b; generalize w i₁ = d; revert b d; decide
      refine ho (s2 ▸ hP i₀ hi₀ _ ha _ hb z hz ?_ ?_)
      · simp only [Pi.add_apply]; rw [h0]
      · simp only [Pi.add_apply]; rw [h0', ← h0]; generalize x i₀ = b; generalize z i₀ = d; revert b d; decide
    · have hv : x + z + w ∈ S := hP i₂ e2 x hx z hz w hw (a2.trans b2.symm) b2
      refine ho (s3 ▸ hP i₁ e1 y hy w hw _ hv a1 ?_)
      simp only [Pi.add_apply]; rw [b1]; generalize x i₁ = b; generalize w i₁ = d; revert b d; decide
    · exact hZ i₂ e2 a2.symm b2
  · rcases types (y i₂) (x i₂) (z i₂) (w i₂) h2 (ho'' i₂ e2) with ⟨a2, b2⟩ | ⟨a2, b2⟩ | ⟨a2, b2⟩
    · have hv : y + z + w ∈ S := hP i₁ e1 y hy z hz w hw (a1.trans b1.symm) b1
      refine ho (s4 ▸ hP i₂ e2 x hx w hw _ hv a2 ?_)
      simp only [Pi.add_apply]; rw [b2]; generalize y i₂ = b; generalize w i₂ = d; revert b d; decide
    · have ha : y + z + w ∈ S := hP i₁ e1 y hy z hz w hw (a1.trans b1.symm) b1
      have hb : x + z + w ∈ S := hP i₂ e2 x hx z hz w hw (a2.trans b2.symm) b2
      refine ho (s5 ▸ hP i₀ hi₀ _ ha _ hb z hz ?_ ?_)
      · simp only [Pi.add_apply]; rw [h0]
      · simp only [Pi.add_apply]; rw [h0']; generalize x i₀ = b; generalize z i₀ = d; revert b d; decide
    · exact hZ i₂ e2 a2.symm b2
  · exact hZ i₁ e1 a1 b1

/-- A set in a cylinder of `E` that is closed under `a + b + c` for triples that agree somewhere outside `E`,
but not for all triples, has three elements. -/
theorem three_of_agree {S : Set (Y → ZMod 2)} {E : Finset Y} {γ : Y → ZMod 2} (hE : S ⊆ cyl E γ)
    (hP : AgreeClosed S E) (hS : ¬ Closed3 S) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ S = {x, y, z} := by
  unfold Closed3 at hS
  push Not at hS
  obtain ⟨x, hx, y, hy, z, hz, ho⟩ := hS
  have r1 : y + z + x = x + y + z := by abel
  have r2 : x + z + y = x + y + z := by abel
  have two : ∀ a b : Y → ZMod 2, a + a + b = b := by
    intro a b; funext i; simp only [Pi.add_apply]; generalize a i = p; generalize b i = q; revert p q; decide
  refine ⟨x, y, z, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact ho (by rw [two]; exact hz)
  · rintro rfl; exact ho (by rw [← r2, two]; exact hy)
  · rintro rfl; exact ho (by rw [← r1, two]; exact hx)
  · apply Set.Subset.antisymm
    · intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ (x + y + z) i := Function.ne_iff.1 (fun h => ho (h ▸ hw))
      have hiE : i ∉ E := by
        intro h
        refine hi ?_
        simp only [Pi.add_apply]
        rw [hE hw i h, hE hx i h, hE hy i h, hE hz i h, add_three]
      have cases3 : (x i = y i ∧ w i = x i) ∨ (y i = z i ∧ w i = y i) ∨ (x i = z i ∧ w i = x i) := by
        have hne : ¬ (x i = y i ∧ y i = z i) := fun h => ho (hP i hiE x hx y hy z hz h.1 h.2)
        revert hi hne; simp only [Pi.add_apply]
        generalize x i = a; generalize y i = b; generalize z i = c
        generalize w i = d; revert a b c d; decide
      rcases cases3 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · rcases three_core hE hP hx hy hz hw ho hiE a b with h | h <;> simp [h]
      · rcases three_core hE hP hy hz hx hw (r1 ▸ ho) hiE a b with h | h <;> simp [h]
      · rcases three_core hE hP hx hz hy hw (r2 ▸ ho) hiE a b with h | h <;> simp [h]
    · rintro w (rfl | rfl | rfl) <;> assumption

/-- Affine on every cylinder of one more coordinate gives the closure of `AgreeClosed`. -/
theorem agreeClosed_of_cyl [DecidableEq Y] {Q : Set (Y → ZMod 2)} {E : Finset Y} {γ : Y → ZMod 2}
    (h : ∀ i ∉ E, ∀ v, Closed3 (Q ∩ cyl (insert i E) (Function.update γ i v))) :
    AgreeClosed (Q ∩ cyl E γ) E := by
  intro i hi a ha b hb c hc hab hbc
  have ha' := mem_cyl_insert (i := i) ha.2
  have hb' := mem_cyl_insert (i := i) hb.2
  have hc' := mem_cyl_insert (i := i) hc.2
  rw [hab] at ha'
  rw [← hbc] at hc'
  have := h i hi _ a ⟨ha.1, ha'⟩ b ⟨hb.1, hb'⟩ c ⟨hc.1, hc'⟩
  exact ⟨this.1, cyl_insert_sub hi γ _ this.2⟩

/-- Lemma 11.4 in the form of the statement. The hypothesis `2 ≤ s` is not needed. -/
theorem three_points_proof {s : ℕ} (Q : Set (Fin s → ZMod 2)) (hQ : ¬ IsAffine Q)
    (h : ∀ (i : Fin s) (β : ({i} : Finset (Fin s)) → ZMod 2), IsAffine (restrict Q {i} β)) :
    Q.ncard = 3 := by
  rw [isAffine_iff] at hQ
  have hu : cyl (∅ : Finset (Fin s)) 0 = Set.univ := by ext x; simp [cyl]
  have hP : AgreeClosed (Q ∩ cyl ∅ 0) ∅ := by
    refine agreeClosed_of_cyl fun i _ v => ?_
    have := (restrict_affine Q {i} (fun _ => v)).1 (h i _)
    have e : cyl ({i} : Finset (Fin s)) (ext {i} fun _ => v) =
        cyl (insert i ∅) (Function.update 0 i v) := by
      ext x; simp [cyl, ext]
    rwa [e] at this
  rw [hu, Set.inter_univ] at hP
  obtain ⟨x, y, z, h1, h2, h3, rfl⟩ := three_of_agree (γ := 0) (by rw [hu]; exact Set.subset_univ _) hP hQ
  rw [Set.ncard_insert_of_notMem (by simp [h1, h2]), Set.ncard_pair h3]

end FiniteMath.Verification.CubeSectionLanguages.Lang
