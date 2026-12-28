module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Forms with few values on most sign words

A form taking only the values `-2, 0, 2` on more than seven eighths of the sign words has at
most two nonzero coefficients. Strict density is essential. The coefficients `1, 1, -1, -1`
give equality at seven eighths. -/

noncomputable section
namespace SignProjection.LevelOne

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

def flip (T : Finset ι) (x : ι → Bool) (i : ι) : Bool := if i ∈ T then !x i else x i

omit [Fintype ι] in
theorem flip_flip (T : Finset ι) (x : ι → Bool) : flip T (flip T x) = x := by
  funext i
  by_cases h : i ∈ T <;> simp [flip,h]

/-- Every set of at most three coordinates has a complete good fibre. -/
theorem full_fibre (S : Finset (ι → Bool)) (density : 7 * Fintype.card (ι → Bool) < 8 * S.card)
    (T : Finset ι) (small : T.card ≤ 3) : ∃ x, ∀ M ⊆ T, flip M x ∈ S := by
  let bad := (univ : Finset (ι → Bool)) \ S
  let cover := T.powerset.biUnion (fun M => bad.image (flip M))
  have size : cover.card ≤ 8 * bad.card := by
    have hc : T.powerset.card ≤ 8 := by
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) small
    calc
      _ ≤ ∑ _M ∈ T.powerset, bad.card :=
        card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
      _ = T.powerset.card * bad.card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  have add : bad.card + S.card = Fintype.card (ι → Bool) := by
    rw [show bad = univ \ S by rfl,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  by_contra! fail
  have all : univ ⊆ cover := by
    intro x _
    obtain ⟨M,hM,exc⟩ := fail x
    exact mem_biUnion.mpr ⟨M,mem_powerset.mpr hM,
      mem_image.mpr ⟨flip M x,mem_sdiff.mpr ⟨mem_univ _,exc⟩,flip_flip M x⟩⟩
  have h := card_le_card all
  rw [card_univ] at h
  omega

def contribution (c : ι → ℝ) (x : ι → Bool) (i : ι) := if x i then c i else -c i

theorem flip_sum (c : ι → ℝ) (x : ι → Bool) (T : Finset ι) :
    ∑ i, contribution c (flip T x) i =
      (∑ i, contribution c x i) - 2 * ∑ i ∈ T, contribution c x i := by
  have h : (∑ i ∈ T, contribution c x i) =
      ∑ i, if i ∈ T then contribution c x i else 0 := by
    rw [← sum_filter]
    simp
  rw [h,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hT : i ∈ T <;> cases hx : x i <;> simp [contribution,flip,hT,hx] <;> ring

def allowed (a : ℝ) : Prop := a = -2 ∨ a = 0 ∨ a = 2

private theorem cubic {a : ℝ} (h : allowed a) : a^3 - 4*a = 0 := by
  rcases h with rfl | rfl | rfl <;> norm_num

private theorem third_difference {s a b c : ℝ}
    (h₀ : allowed s) (ha : allowed (s-2*a)) (hb : allowed (s-2*b)) (hc : allowed (s-2*c))
    (hab : allowed (s-2*(a+b))) (hac : allowed (s-2*(a+c))) (hbc : allowed (s-2*(b+c)))
    (habc : allowed (s-2*(a+(b+c)))) : a*b*c = 0 := by
  linear_combination (cubic h₀ - cubic ha - cubic hb - cubic hc +
    cubic hab + cubic hac + cubic hbc - cubic habc) / 48

theorem three (S : Finset (ι → Bool)) (density : 7 * Fintype.card (ι → Bool) < 8 * S.card)
    (c : ι → ℝ) (good : ∀ x ∈ S, allowed (∑ i, contribution c x i))
    {i j k : ι} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    c i = 0 ∨ c j = 0 ∨ c k = 0 := by
  obtain ⟨x,hx⟩ := full_fibre S density {i,j,k} (by simp [ij,ik,jk])
  have f (M : Finset ι) (h : M ⊆ {i,j,k}) := good (flip M x) (hx M h)
  simp_rw [flip_sum] at f
  have h : contribution c x i * contribution c x j * contribution c x k = 0 := by
    apply third_difference (s := ∑ t, contribution c x t)
    · simpa using f ∅ (by simp)
    · simpa using f {i} (by simp)
    · simpa using f {j} (by simp)
    · simpa using f {k} (by simp)
    · simpa [ij] using f {i,j} (by simp)
    · simpa [ik] using f {i,k} (by simp)
    · simpa [jk] using f {j,k} (by simp)
    · simpa [ij,ik,jk] using f {i,j,k} Subset.rfl
  have zero (t : ι) : contribution c x t = 0 ↔ c t = 0 := by
    cases ht : x t <;> simp [contribution,ht]
  simpa only [mul_eq_zero,zero,or_assoc] using h

/-- In the zero-sum hyperplane the nonzero forms are precisely oriented edges. -/
theorem edge (S : Finset (ι → Bool)) (density : 7 * Fintype.card (ι → Bool) < 8 * S.card)
    (c : ι → ℝ) (good : ∀ x ∈ S, allowed (∑ i, contribution c x i))
    (zero : ∑ i, c i = 0) (nz : c ≠ 0) :
    ∃ i j, i ≠ j ∧ c i = 1 ∧ c j = -1 ∧ ∀ k, k ≠ i → k ≠ j → c k = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  obtain ⟨j,ji,hj⟩ : ∃ j, j ≠ i ∧ c j ≠ 0 := by
    by_contra! h
    rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ ne => h k ne)] at zero
    exact hi zero
  have rest (k : ι) (ki : k ≠ i) (kj : k ≠ j) : c k = 0 :=
    ((three S density c good ji.symm ki.symm kj.symm).resolve_left hi).resolve_left hj
  have pair (f : ι → ℝ) (h : ∀ k, c k = 0 → f k = 0) : ∑ k, f k = f i + f j := by
    rw [← sum_subset (subset_univ ({i,j} : Finset ι)) (f := f) (by
      intro k _ hk
      simp only [mem_insert,mem_singleton,not_or] at hk
      exact h k (rest k hk.1 hk.2))]
    simp [ji.symm]
  rw [pair c (fun _ => id)] at zero
  obtain ⟨x,hx⟩ := full_fibre S density {i} (by simp)
  obtain ⟨y,hy,diff⟩ : ∃ y ∈ S, y i ≠ y j := by
    by_cases e : x i = x j
    · exact ⟨flip {i} x,hx _ Subset.rfl,by simp [flip,ji,e]⟩
    · refine ⟨x,?_,e⟩
      simpa [show flip ∅ x = x by ext; simp [flip]] using hx ∅ (empty_subset _)
  have h := good y hy
  rw [pair _ (fun k hk => by simp [contribution,hk])] at h
  have alt : c i = 1 ∨ c i = -1 := by
    cases yi : y i <;> cases yj : y j <;> simp [yi,yj,allowed,contribution] at diff h
    all_goals rcases h with h | h | h <;> first | left; linarith | right; linarith | exact (hi (by linarith)).elim
  rcases alt with plus | minus
  · exact ⟨i,j,ji.symm,plus,by linarith,rest⟩
  · exact ⟨j,i,ji,by linarith,minus,fun k kj ki => rest k ki kj⟩

omit [Fintype ι] in
/-- A family of ordered pairs sharing a position pairwise shares one globally. -/
theorem common_end {J : Type*} (f g : J → ι)
    (pairwise : ∀ a b, f a = f b ∨ g a = g b) :
    (∀ a b, f a = f b) ∨ (∀ a b, g a = g b) := by
  by_cases h : ∀ a b, f a = f b
  · exact .inl h
  push Not at h
  obtain ⟨a,b,ne⟩ := h
  have same := (pairwise a b).resolve_left ne
  have all (j : J) : g a = g j := by
    rcases pairwise a j with h | h
    · exact same.trans ((pairwise b j).resolve_left (fun r => ne (h.trans r.symm)))
    · exact h
  exact .inr (fun i j => (all i).symm.trans (all j))

/-- Apply the test both to each displacement from a fixed vertex and to
each pairwise difference. The resulting edges form one star. -/
theorem simplex {J : Type*} (S : Finset (ι → Bool))
    (density : 7 * Fintype.card (ι → Bool) < 8 * S.card)
    (c : J → ι → ℝ) (nz : ∀ j, c j ≠ 0) (inj : Function.Injective c)
    (zero : ∀ j, ∑ i, c j i = 0)
    (good : ∀ j, ∀ x ∈ S, allowed (∑ i, contribution (c j) x i))
    (diff : ∀ j k, ∀ x ∈ S, allowed (∑ i, contribution (c j - c k) x i)) :
    ∃ f g : J → ι, ((∀ a b, f a = f b) ∨ (∀ a b, g a = g b)) ∧
      ∀ j, f j ≠ g j ∧ c j (f j) = 1 ∧ c j (g j) = -1 ∧
        ∀ i, i ≠ f j → i ≠ g j → c j i = 0 := by
  choose f g e using fun j => edge S density (c j) (good j) (zero j) (nz j)
  refine ⟨f,g,common_end f g ?_,e⟩
  intro a b
  by_cases eq : a = b
  · exact .inl (congrArg f eq)
  obtain ⟨i,j,_,plus,minus,rest⟩ := edge S density (c a - c b) (diff a b)
    (by simp [Pi.sub_apply,sum_sub_distrib,zero]) (sub_ne_zero.mpr (inj.ne eq))
  simp only [Pi.sub_apply] at plus minus rest
  have unique (t : ι) (h : 0 < c a t - c b t) : t = i := by
    by_contra hi
    by_cases hj : t = j
    · subst t
      linarith
    · exact h.ne' (rest t hi hj)
  by_contra! no
  have hf : c b (f a) ≤ 0 := by
    by_cases h : f a = g b
    · rw [h,(e b).2.2.1]
      norm_num
    exact ((e b).2.2.2 _ no.1 h).le
  have hg : c a (g b) ≥ 0 := by
    by_cases h : g b = f a
    · rw [h,(e a).2.1]
      norm_num
    exact ((e a).2.2.2 _ h no.2.symm).ge
  have hi := unique (f a) (by linarith [(e a).2.1])
  have hj := unique (g b) (by linarith [(e b).2.2.1])
  have ea := (e a).2.1
  have eb := (e b).2.2.1
  rw [hi] at ea
  rw [hj] at eb
  linarith

end SignProjection.LevelOne
