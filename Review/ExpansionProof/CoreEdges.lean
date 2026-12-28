module
public import Review.ExpansionProof.CoreCopies

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Core

open Module Finset Function
open scoped Classical

variable {m k : ℕ}

/-!
# Saturation of a single equation

At a nonternary coefficient an output cannot succeed at both ends
of any edge parallel to that input. Half the cube therefore exhausts
the successful inputs. The other coefficients make at most four values.
-/

abbrev Form (k : ℕ) := (Fin k → ℝ) →ₗ[ℝ] ℝ

def coeff (f : Form k) (j : Fin k) := f (Pi.single j 1)

def support (f : Form k) : Finset (Fin k) := univ.filter (fun j => coeff f j ≠ 0)

@[simp] theorem mem_support {f : Form k} {j : Fin k} :
    j ∈ support f ↔ coeff f j ≠ 0 := by simp [support]

def ternary (a : ℝ) := a = 0 ∨ a = 1 ∨ a = -1

def valid (f : Form k) : Finset (Fin k → Bool) :=
  univ.filter (fun x => ∃ b, f (signs x) = sign b)

@[simp] theorem mem_valid {f : Form k} {x : Fin k → Bool} :
    x ∈ valid f ↔ ∃ b, f (signs x) = sign b := by simp [valid]

abbrev flipAt := @FiniteMath.Review.ExpansionGeometry.switchAt

@[simp] theorem flip_flip (j : Fin k) (x : Fin k → Bool) :
    flipAt j (flipAt j x) = x := by
  funext i
  by_cases he : i = j <;>
    simp [flipAt, FiniteMath.Review.ExpansionGeometry.switchAt,he]

theorem form_flip (f : Form k) (j : Fin k) (x : Fin k → Bool) :
    f (signs (flipAt j x)) = f (signs x) - 2 * sign (x j) * coeff f j := by
  have he : signs (flipAt j x) =
      signs x - (2 * sign (x j)) • Pi.single j (1 : ℝ) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp only [signs, comp_apply, flipAt, FiniteMath.Review.ExpansionGeometry.switchAt, ite_true,
        Pi.sub_apply,Pi.smul_apply, Pi.single_eq_same,smul_eq_mul]
      cases x j <;> norm_num [sign,FiniteMath.Review.ExpansionGeometry.sign]
    · simp [signs, flipAt, FiniteMath.Review.ExpansionGeometry.switchAt,hi]
  rw [he,map_sub,map_smul]
  rfl

theorem valid_edge {f : Form k} {j : Fin k} {x : Fin k → Bool}
    (hx : x ∈ valid f) (hf : flipAt j x ∈ valid f) (hn : coeff f j ≠ 0) :
    (coeff f j = 1 ∨ coeff f j = -1) ∧ f (signs x) = coeff f j * sign (x j) := by
  obtain ⟨u,hu⟩ := mem_valid.mp hx
  obtain ⟨v,hv⟩ := mem_valid.mp hf
  rw [form_flip,hu] at hv
  rw [hu]
  rcases sign_cases (x j) with h|h <;> rcases sign_cases u with h'|h' <;>
    rcases sign_cases v with h''|h'' <;> grind

theorem no_edge {f : Form k} {j : Fin k} (h : ¬ ternary (coeff f j))
    {x : Fin k → Bool} (hx : x ∈ valid f) : flipAt j x ∉ valid f := by
  intro hf
  exact h (Or.inr (valid_edge hx hf (fun he => h (Or.inl he))).1)

theorem saturation {f : Form k} {j : Fin k} (h : ¬ ternary (coeff f j))
    {S : Finset (Fin k → Bool)} (hs : 2 ^ k ≤ 2 * S.card) (hv : S ⊆ valid f) :
    S = valid f ∧ ∀ x, x ∈ S ∨ flipAt j x ∈ S := by
  have hd : Disjoint S (S.image (flipAt j)) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
    exact no_edge h (hv hy) (hv hx)
  let T := S ∪ S.image (flipAt j)
  have hc : T.card = 2 * S.card := by
    rw [show T = _ from rfl, card_union_of_disjoint hd, card_image_of_injective _
      (FiniteMath.Review.ExpansionGeometry.switch_injective j),two_mul]
  have hfull : T = univ := by
    apply eq_univ_of_card
    refine le_antisymm (card_le_univ _) ?_
    rwa [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,hc]
  have he (x : Fin k → Bool) : x ∈ S ∨ flipAt j x ∈ S := by
    have hx : x ∈ T := by simp [hfull]
    rcases mem_union.mp hx with hx|hx
    · exact Or.inl hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact Or.inr (by simpa)
  exact ⟨Subset.antisymm hv (fun x hx => (he x).resolve_right
    (fun h' => no_edge h hx (hv h'))),he⟩

/-- Vary signs on a specified set of coordinates, with all others fixed to plus. -/
def values (f : Form k) (S : Finset (Fin k)) : Finset ℝ :=
  (univ.filter (fun x : Fin k → Bool => ∀ i ∉ S, x i = true)).image
    (fun x => f (signs x))

theorem mem_values {f : Form k} {S : Finset (Fin k)} {a : ℝ} :
    a ∈ values f S ↔ ∃ x, (∀ i ∉ S, x i = true) ∧ f (signs x) = a := by simp [values]

theorem values_nonempty (f : Form k) (S : Finset (Fin k)) : (values f S).Nonempty :=
  ⟨_,mem_values.mpr ⟨fun _ => true,fun _ _ => rfl,rfl⟩⟩

theorem values_grow {f : Form k} {S : Finset (Fin k)} {j : Fin k}
    (hj : j ∉ S) (hn : coeff f j ≠ 0) :
    values f S ⊂ values f (insert j S) := by
  have hs : values f S ⊆ values f (insert j S) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_values.mp ha
    exact mem_values.mpr ⟨x,fun i hi => hx i (fun he => hi (mem_insert_of_mem he)),rfl⟩
  have ht (a : ℝ) (ha : a ∈ values f S) : a - 2 * coeff f j ∈ values f (insert j S) := by
    obtain ⟨x,hx,rfl⟩ := mem_values.mp ha
    refine mem_values.mpr ⟨flipAt j x, ?_, ?_⟩
    · intro i hi
      rw [mem_insert,not_or] at hi
      simpa [flipAt,FiniteMath.Review.ExpansionGeometry.switchAt,hi.1] using hx i hi.2
    · rw [form_flip,hx j hj,show sign true = (1:ℝ) from rfl,mul_one]
  apply (ssubset_iff_of_subset hs).mpr
  have he := values_nonempty f S
  rcases lt_or_gt_of_ne hn with h|h
  · refine ⟨_, ht _ (max'_mem _ he), fun hm => ?_⟩
    linarith [le_max' _ _ hm]
  · refine ⟨_, ht _ (min'_mem _ he), fun hm => ?_⟩
    linarith [min'_le _ _ hm]

theorem values_lower {f : Form k} {S : Finset (Fin k)} (hs : S ⊆ support f) :
    S.card + 1 ≤ (values f S).card := by
  induction S using Finset.induction_on with
  | empty => simpa using (card_pos.mpr (values_nonempty f ∅))
  | @insert j S hj ih =>
    have h := card_lt_card (values_grow hj (mem_support.mp (hs (mem_insert_self ..))))
    have := ih (Subset.trans (subset_insert _ _) hs)
    rw [card_insert_of_notMem hj]
    omega

theorem support_le_four {f : Form k} {j : Fin k}
    (h : ¬ ternary (coeff f j)) (hf : ∀ x, x ∈ valid f ∨ flipAt j x ∈ valid f) :
    (support f).card ≤ 4 := by
  let S := (support f).erase j
  let T : Finset ℝ := {1,-1,1 + 2 * coeff f j,-1 + 2 * coeff f j}
  have ht : values f S ⊆ T := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_values.mp ha
    rcases hf x with h'|h'
    · obtain ⟨b,hb⟩ := mem_valid.mp h'
      exact (show _ ∈ T by simp [T]; grind [sign_cases])
    · obtain ⟨b,hb⟩ := mem_valid.mp h'
      rw [form_flip,hx j (by simp [S]),show sign true = (1:ℝ) from rfl,mul_one] at hb
      simp only [T,mem_insert,mem_singleton]
      rcases sign_cases b with he|he <;> grind
  have hl := values_lower (f := f) (S := S) (erase_subset ..)
  have hn : j ∈ support f := mem_support.mpr (fun he => h (Or.inl he))
  have hc : S.card + 1 = (support f).card := card_erase_add_one hn
  have hu : T.card ≤ 4 := by
    unfold T
    exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))))
  exact hc ▸ hl.trans ((card_le_card ht).trans hu)

end FiniteMath.Boundary.Core
end
