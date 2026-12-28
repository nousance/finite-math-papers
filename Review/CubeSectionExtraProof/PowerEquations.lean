module

public import Review.CubeSectionExtraProof.ModuleCount
public import Review.CubeSectionProof.BinaryWeight
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public section
/-!
# Equations between sums of powers of two are semilinear in the exponents
-/
noncomputable section
namespace CubeSections.Quasi
open Finset
open scoped Classical Pointwise

variable {ι κ : Type} [Finite ι]

lemma equal_semilinear (a b : ℕ) (f g : Vec ι →+ ℕ) : IsSemilinearSet {z | a + f z = b + g z} :=
  isSemilinearSet_setOfPred_eq a b f g

omit [Finite ι] in
/-- A coordinate as a homomorphism. -/
def coord (i : ι) : Vec ι →+ ℕ := Pi.evalAddMonoidHom (fun _ => ℕ) i

omit [Finite ι] in
@[simp] lemma coord_apply (i : ι) (z : Vec ι) : coord i z = z i := rfl

omit [Finite ι] in
/-- Restriction to some of the coordinates. -/
def pull (s : κ → ι) : Vec ι →+ Vec κ := (LinearMap.funLeft ℕ ℕ s).toAddMonoidHom

omit [Finite ι] in
@[simp] lemma pull_apply (s : κ → ι) (z : Vec ι) (j : κ) : pull s z j = z (s j) := rfl

lemma less_semilinear (a b : ℕ) (f g : Vec ι →+ ℕ) : IsSemilinearSet {z | a + f z ≤ b + g z} := by
  have h := equal_semilinear (ι := ι ⊕ Unit) a b (f.comp (pull Sum.inl) + coord (.inr ()))
    (g.comp (pull Sum.inl))
  have h' := IsSemilinearSet.proj' (p := fun (z : Vec ι) (y : Unit → ℕ) =>
    a + (f z + y ()) = b + g z) h
  convert h' using 1
  ext z
  constructor
  · intro hz
    refine ⟨fun _ => b + g z - (a + f z),?_⟩
    simp only [Set.mem_ofPred_eq] at hz ⊢
    omega
  · rintro ⟨y,hy⟩
    simp only [Set.mem_ofPred_eq]
    omega

/-- A set closed under increasing coordinates. -/
lemma upper_semilinear {U : Set (Vec ι)} (h : ∀ x ∈ U, ∀ y, x + y ∈ U) : IsSemilinearSet U := by
  obtain ⟨F,hF,hF'⟩ := dickson U
  have e : U = ⋃ c ∈ F, c +ᵥ (Set.univ : Set (Vec ι)) := by
    ext x
    simp only [Set.mem_iUnion,exists_prop]
    constructor
    · intro hx
      obtain ⟨c,hc,le⟩ := hF' x hx
      obtain ⟨y,rfl⟩ := exists_add_of_le le
      exact ⟨c,hc,y,Set.mem_univ _,rfl⟩
    · rintro ⟨c,hc,y,_,rfl⟩
      exact h c (hF hc) y
  rw [e]
  exact .biUnion_finset fun c _ => IsSemilinearSet.univ.vadd c

omit [Finite ι] in
private lemma digits_unique {E F : Finset ℕ} (h : ∑ i ∈ E, 2^i = ∑ i ∈ F, 2^i) : E = F :=
  CliqueCounts.Digits.unique h

omit [Finite ι] in
private lemma merge {S : Finset κ} {e : κ → ℕ} {i j : κ} (hi : i ∈ S) (hj : j ∈ S) (hn : i ≠ j)
    (h : e i = e j) : ∑ l ∈ S.erase j, 2^(Function.update e i (e i+1) l) = ∑ l ∈ S, 2^(e l) := by
  have hi' : i ∈ S.erase j := mem_erase.mpr ⟨hn,hi⟩
  rw [← add_sum_erase _ _ hi',← add_sum_erase S _ hj,← add_sum_erase _ _ hi',
    Function.update_self,sum_congr rfl fun l hl => by
      rw [Function.update_of_ne (mem_erase.mp hl).1],pow_succ,h]
  ring

omit [Finite ι] in
/-- A sum of powers of two has at most as many binary ones as terms. -/
lemma few_digits (n : ℕ) : ∀ {S : Finset κ}, #S = n → ∀ e : κ → ℕ,
    ∃ F : Finset ℕ, #F ≤ n ∧ ∑ i ∈ F, 2^i = ∑ l ∈ S, 2^(e l) := by
  induction n with
  | zero =>
    intro S hS e
    exact ⟨∅,by simp,by simp [card_eq_zero.mp hS]⟩
  | succ n ih =>
    intro S hS e
    by_cases inj : Set.InjOn e S
    · exact ⟨S.image e,hS ▸ card_image_le,by rw [sum_image inj]⟩
    unfold Set.InjOn at inj
    push Not at inj
    obtain ⟨i,hi,j,hj,h,hn⟩ := inj
    obtain ⟨F,hF,hs⟩ := ih (S := S.erase j) (by rw [card_erase_of_mem hj]; omega)
      (Function.update e i (e i+1))
    exact ⟨F,by omega,by rw [hs,merge hi hj hn h]⟩

private def Eq (f : κ → (Vec ι →+ ℕ)) (S T : Finset κ) (o : κ → ℕ) : Set (Vec ι) :=
  {z | ∑ i ∈ S, 2^(o i + f i z) = ∑ j ∈ T, 2^(o j + f j z)}

/-- Cancel equal terms on different sides and merge equal terms on one side. -/
theorem powers_semilinear (f : κ → (Vec ι →+ ℕ)) (n : ℕ) : ∀ {S T : Finset κ}, #S + #T = n →
    Disjoint S T → ∀ o : κ → ℕ,
    IsSemilinearSet {z | ∑ i ∈ S, 2^(o i + f i z) = ∑ j ∈ T, 2^(o j + f j z)} := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S T hn hd o
    change IsSemilinearSet (Eq f S T o)
    by_cases h0 : n = 0
    · have hS : S = ∅ := card_eq_zero.mp (by omega)
      have hT : T = ∅ := card_eq_zero.mp (by omega)
      subst hS hT
      convert IsSemilinearSet.univ (M := Vec ι) using 1
      ext z
      simp [Eq]
    let same (i j : κ) : Set (Vec ι) := {z | o i + f i z = o j + f j z}
    let up (i : κ) := Function.update o i (o i+1)
    have upd (i : κ) (z : Vec ι) : (fun l => up i l + f l z) =
        Function.update (fun l => o l + f l z) i (o i + f i z + 1) := by
      ext l
      by_cases h : l = i
      · subst h; simp [up]; omega
      · simp [up,Function.update_of_ne h]
    have e : Eq f S T o = (⋃ i ∈ S, ⋃ j ∈ T, same i j ∩ Eq f (S.erase i) (T.erase j) o) ∪
        (⋃ i ∈ S, ⋃ j ∈ S.erase i, same i j ∩ Eq f (S.erase j) T (up i)) ∪
        (⋃ i ∈ T, ⋃ j ∈ T.erase i, same i j ∩ Eq f S (T.erase j) (up i)) := by
      ext z
      simp only [Set.mem_union,Set.mem_iUnion,exists_prop,Set.mem_inter_iff,or_assoc]
      have sS {i j} (hi : i ∈ S) (hj : j ∈ S.erase i) (h : z ∈ same i j) :
          (z ∈ Eq f (S.erase j) T (up i) ↔ z ∈ Eq f S T o) := by
        obtain ⟨hn,hj⟩ := mem_erase.mp hj
        unfold Eq
        simp only [Set.mem_ofPred_eq]
        have a := merge (e := fun l => o l + f l z) hi hj hn.symm h
        rw [← upd] at a
        rw [a]
        have : ∑ l ∈ T, 2^(up i l + f l z) = ∑ l ∈ T, 2^(o l + f l z) :=
          sum_congr rfl fun l hl => by
            unfold up
            rw [Function.update_of_ne]
            rintro rfl
            exact disjoint_left.mp hd hi hl
        rw [this]
      have sT {i j} (hi : i ∈ T) (hj : j ∈ T.erase i) (h : z ∈ same i j) :
          (z ∈ Eq f S (T.erase j) (up i) ↔ z ∈ Eq f S T o) := by
        obtain ⟨hn,hj⟩ := mem_erase.mp hj
        unfold Eq
        simp only [Set.mem_ofPred_eq]
        have a := merge (e := fun l => o l + f l z) hi hj hn.symm h
        rw [← upd] at a
        rw [a]
        have : ∑ l ∈ S, 2^(up i l + f l z) = ∑ l ∈ S, 2^(o l + f l z) :=
          sum_congr rfl fun l hl => by
            unfold up
            rw [Function.update_of_ne]
            rintro rfl
            exact disjoint_left.mp hd hl hi
        rw [this]
      constructor
      · intro hz
        by_contra! no
        obtain ⟨n1,n2,n3⟩ := no
        have iS : Set.InjOn (fun l => o l + f l z) S := by
          intro i hi j hj h
          by_contra hne
          have hj' := mem_erase.mpr ⟨Ne.symm hne,hj⟩
          exact n2 i hi j hj' h ((sS hi hj' h).mpr hz)
        have iT : Set.InjOn (fun l => o l + f l z) T := by
          intro i hi j hj h
          by_contra hne
          have hj' := mem_erase.mpr ⟨Ne.symm hne,hj⟩
          exact n3 i hi j hj' h ((sT hi hj' h).mpr hz)
        have eq : S.image (fun l => o l + f l z) = T.image (fun l => o l + f l z) := by
          apply digits_unique
          rw [sum_image iS,sum_image iT]
          exact hz
        have cancel {i j} (hi : i ∈ S) (hj : j ∈ T) (h : o i + f i z = o j + f j z) : False := by
          apply n1 i hi j hj h
          have hz : ∑ i ∈ S, 2^(o i + f i z) = ∑ j ∈ T, 2^(o j + f j z) := hz
          rw [← add_sum_erase _ _ hi,← add_sum_erase _ _ hj,h] at hz
          exact Nat.add_left_cancel hz
        rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
        · obtain ⟨j,hj⟩ : T.Nonempty := card_pos.mp (by simp at hn; omega)
          have := mem_image_of_mem (fun l => o l + f l z) hj
          rw [← eq] at this
          simp at this
        · have := mem_image_of_mem (fun l => o l + f l z) hi
          rw [eq] at this
          obtain ⟨j,hj,h⟩ := mem_image.mp this
          exact cancel hi hj h.symm
      · rintro (⟨i,hi,j,hj,h,hz⟩|⟨i,hi,j,hj,h,hz⟩|⟨i,hi,j,hj,h,hz⟩)
        · change ∑ i ∈ S, 2^(o i + f i z) = ∑ j ∈ T, 2^(o j + f j z)
          rw [← add_sum_erase _ _ hi,← add_sum_erase _ _ hj]
          rw [show o i + f i z = o j + f j z from h]
          exact congrArg _ hz
        · exact (sS hi hj h).mp hz
        · exact (sT hi hj h).mp hz
    rw [e]
    have sm (i j) : IsSemilinearSet (same i j) := equal_semilinear _ _ _ _
    refine .union (.union ?_ ?_) ?_
    · refine .biUnion_finset fun i hi => .biUnion_finset fun j hj => (sm i j).inter ?_
      have a := card_erase_add_one hi
      have b := card_erase_add_one hj
      exact ih _ (by omega) rfl (disjoint_of_subset_left (erase_subset _ _)
        (disjoint_of_subset_right (erase_subset _ _) hd)) o
    · refine .biUnion_finset fun i hi => .biUnion_finset fun j hj => (sm i j).inter ?_
      have b := card_erase_add_one (mem_of_mem_erase hj)
      exact ih _ (by omega) rfl (disjoint_of_subset_left (erase_subset _ _) hd) _
    · refine .biUnion_finset fun i hi => .biUnion_finset fun j hj => (sm i j).inter ?_
      have b := card_erase_add_one (mem_of_mem_erase hj)
      exact ih _ (by omega) rfl (disjoint_of_subset_right (erase_subset _ _) hd) _

end CubeSections.Quasi
