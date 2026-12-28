module

public import Review.CubeSectionLanguageProof.ThreePoints

@[expose] public section

/-! # Theorem 11.5, Steps 1 and 2: the choice of the relation

If (CA) fails, there are a minor `Q` of a relation of `L`, a set `B` of its coordinates that leaves at least
two free, and two assignments of `B`, one with a full restriction and one whose restriction is not affine. With
the number of free coordinates as small as possible, every restriction that fixes one more coordinate `j`
is affine. So for every assignment `γ` of `B` the two parts `Q ∩ cyl (insert j B) (γ, v)` have zero or a
power of two elements, and either both together have three elements, or they are equal in number when none is
empty. The paper chooses `j` so that the three elements do not all agree there. This is not needed: two
numbers that are zero or powers of two with sum three are one and two. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLanguages.Lang

open Finset
open scoped Classical

/-- Number of elements of `Q` with the values `γ` on `B` and `v` at `j`. -/
def parts {s : ℕ} (Q : Set (Fin s → ZMod 2)) (B : Finset (Fin s)) (j : Fin s) (γ : Fin s → ZMod 2)
    (v : ZMod 2) : ℕ := (Q ∩ cyl (insert j B) (Function.update γ j v)).ncard

/-- A failure of (CA) with `n` free coordinates. -/
def Fails (L : Set Relation) (n : ℕ) : Prop :=
  ∃ R ∈ L, ∃ (s : ℕ) (p : Fin R.arity → Fin s) (B : Finset (Fin s)), Function.Surjective p ∧ 2 ≤ n ∧
    s - #B = n ∧ (∃ γ, cyl B γ ⊆ minor R p) ∧ ∃ γ, ¬ Closed3 (minor R p ∩ cyl B γ)

theorem exists_fails {L : Set Relation} (h : ¬ CA L) : ∃ n, Fails L n := by
  unfold CA at h
  push Not at h
  obtain ⟨R, hR, s, p, hp, B, hB, ⟨β, hβ⟩, β', hβ'⟩ := h
  rw [restrict_full] at hβ
  rw [restrict_affine] at hβ'
  exact ⟨_, R, hR, s, p, B, hp, hB, rfl, ⟨_, hβ⟩, ⟨_, hβ'⟩⟩

/-- Two parts of an affine set that differ in one coordinate are translates of each other. -/
theorem parts_le {Y : Type} [Fintype Y] {A C D : Set (Y → ZMod 2)} (hA : Closed3 A) (hC : C ⊆ A)
    (hD : ∀ x ∈ C, ∀ c ∈ C, ∀ d ∈ A ∩ D, x + c + d ∈ D) (hCne : C.Nonempty) (hDne : (A ∩ D).Nonempty) :
    C.ncard ≤ (A ∩ D).ncard := by
  obtain ⟨c, hc⟩ := hCne
  obtain ⟨d, hd⟩ := hDne
  refine Set.ncard_le_ncard_of_injOn (fun x => x + c + d) ?_ ?_
  · intro x hx
    exact ⟨hA x (hC hx) c (hC hc) d hd.1, hD x hx c hc d hd⟩
  · intro x _ y _ hxy
    simpa using hxy

theorem parts_eq {s : ℕ} {Q : Set (Fin s → ZMod 2)} {B : Finset (Fin s)} {j : Fin s} (hj : j ∉ B)
    {γ : Fin s → ZMod 2} (hA : Closed3 (Q ∩ cyl B γ)) (v v' : ZMod 2) (h0 : parts Q B j γ v ≠ 0)
    (h1 : parts Q B j γ v' ≠ 0) : parts Q B j γ v ≤ parts Q B j γ v' := by
  have e : ∀ v, Q ∩ cyl (insert j B) (Function.update γ j v) =
      (Q ∩ cyl B γ) ∩ cyl (insert j B) (Function.update γ j v) := by
    intro v
    rw [Set.inter_assoc, Set.inter_eq_right.2 (cyl_insert_sub hj γ v)]
  unfold parts at h0 h1 ⊢
  have n0 := Set.nonempty_of_ncard_ne_zero h0
  have n1 := Set.nonempty_of_ncard_ne_zero h1
  rw [e v'] at n1 ⊢
  refine parts_le hA ?_ ?_ n0 n1
  · rw [e v]; exact Set.inter_subset_left
  · intro x hx c hc d hd i hi
    show x i + c i + d i = _
    rw [hx.2 i hi, hc.2 i hi, hd.2 i hi]
    generalize Function.update γ j v i = a
    generalize Function.update γ j v' i = b
    revert a b; decide

/-- Steps 1 and 2 of the proof of Theorem 11.5. -/
theorem exists_choice {L : Set Relation} (h : ¬ CA L) :
    ∃ R ∈ L, ∃ (s : ℕ) (p : Fin R.arity → Fin s) (B : Finset (Fin s)) (j : Fin s),
      Function.Surjective p ∧ j ∉ B ∧ B.Nonempty ∧ 2 ≤ s - #B ∧
      (∃ γ, cyl B γ ⊆ minor R p) ∧
      (∃ γ, parts (minor R p) B j γ 0 + parts (minor R p) B j γ 1 = 3) ∧
      (∀ γ v, parts (minor R p) B j γ v = 0 ∨ ∃ e, parts (minor R p) B j γ v = 2^e) ∧
      ∀ γ, parts (minor R p) B j γ 0 + parts (minor R p) B j γ 1 = 3 ∨
        (parts (minor R p) B j γ 0 ≠ 0 → parts (minor R p) B j γ 1 ≠ 0 →
          parts (minor R p) B j γ 0 = parts (minor R p) B j γ 1) := by
  obtain ⟨R, hR, s, p, B, hp, h2, hn, ⟨γ₀, h₀⟩, γ₁, h₁⟩ := Nat.find_spec (exists_fails h)
  set n := Nat.find (exists_fails h) with hndef
  have hmin : ∀ m < n, ¬ Fails L m := fun m hm => Nat.find_min (exists_fails h) hm
  set Q := minor R p with hQ
  -- Step 1
  have step1 : ∀ i ∉ B, ∀ γ, Closed3 (Q ∩ cyl (insert i B) γ) := by
    intro i hi γ
    have hc : #(insert i B) = #B + 1 := card_insert_of_notMem hi
    have hle : #(insert i B) ≤ s := by simpa using card_le_univ (insert i B)
    by_cases h3 : 3 ≤ n
    · by_contra hcon
      refine hmin (n - 1) (by omega) ⟨R, hR, s, p, insert i B, hp, by omega, by omega, ⟨γ₀, ?_⟩, γ, hcon⟩
      exact fun x hx => h₀ fun a ha => hx a (mem_insert_of_mem ha)
    · refine closed3_small (V := univ) (fun x y hxy hx => ?_) ?_ γ
      · have : x = y := funext fun a => hxy a (mem_univ a)
        exact this ▸ hx
      · rw [← compl_eq_univ_sdiff, card_compl, Fintype.card_fin]; omega
  -- Step 2
  have hthree : ∀ γ, ¬ Closed3 (Q ∩ cyl B γ) → (Q ∩ cyl B γ).ncard = 3 := by
    intro γ hγ
    obtain ⟨x, y, z, a, b, c, e⟩ := three_of_agree Set.inter_subset_right
      (agreeClosed_of_cyl fun i hi v => step1 i hi _) hγ
    rw [e, Set.ncard_insert_of_notMem (by simp [a, b]), Set.ncard_pair c]
  obtain ⟨j, hj⟩ : ∃ j, j ∉ B := by
    by_contra hcon
    push Not at hcon
    have : B = univ := eq_univ_of_forall hcon
    rw [this, card_univ, Fintype.card_fin] at hn
    omega
  have hsum : ∀ γ, (Q ∩ cyl B γ).ncard = parts Q B j γ 0 + parts Q B j γ 1 := fun γ =>
    ncard_split Q hj γ
  refine ⟨R, hR, s, p, B, j, hp, hj, ?_, by omega, ⟨γ₀, h₀⟩, ⟨γ₁, ?_⟩, ?_, ?_⟩
  · rw [← ne_empty_iff_nonempty]
    rintro rfl
    have hu : ∀ γ : Fin s → ZMod 2, cyl ∅ γ = Set.univ := fun γ => by ext x; simp [cyl]
    rw [hu] at h₀ h₁
    rw [Set.inter_univ, Set.univ_subset_iff.1 h₀] at h₁
    exact h₁ closed3_univ
  · rw [← hsum]; exact hthree γ₁ h₁
  · intro γ v
    rcases Set.eq_empty_or_nonempty (Q ∩ cyl (insert j B) (Function.update γ j v)) with he | hne
    · left; unfold parts; rw [he, Set.ncard_empty]
    · right; exact closed3_card (step1 j hj _) hne
  · intro γ
    by_cases hγ : Closed3 (Q ∩ cyl B γ)
    · right
      intro a b
      exact le_antisymm (parts_eq hj hγ 0 1 a b) (parts_eq hj hγ 1 0 b a)
    · left; rw [← hsum]; exact hthree γ hγ

end FiniteMath.Verification.CubeSectionLanguages.Lang
