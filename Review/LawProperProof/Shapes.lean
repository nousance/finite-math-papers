module

public import Review.LawProperProof.Count
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Sigma

/-! A pattern marks each index as free, as zero, or as a multiple of a free
index that comes before it. The weighted number of patterns with a prescribed
number of marked indices is the explicit sum over block sizes. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Finset
open scoped Classical

variable {α : Type} {G : Type*} [LinearOrder α] [Fintype α] [Fintype G]

/-- `none` is a free index, `some none` a zero index, and `some (some (r,g))` a copy
of the index `r` with multiplier `g`. -/
abbrev Mark (α : Type) (G : Type*) := Option (Option (α × G))

/-- Every copy refers to an earlier free index in `A`. Outside `A` all is free. -/
def Admissible (A : Finset α) (f : α → Mark α G) : Prop :=
  (∀ i ∉ A, f i = none) ∧ ∀ i r g, f i = some (some (r,g)) → r ∈ A ∧ r < i ∧ f r = none

def marked (f : α → Mark α G) : Finset α := {i | f i ≠ none}

/-- The multipliers of the copies of `r`. -/
def copies (f : α → Mark α G) (r i : α) : Option G :=
  match f i with
  | some (some (s,g)) => if s = r then some g else none
  | _ => none

theorem copies_eq_some {f : α → Mark α G} {r i : α} {g : G} :
    copies f r i = some g ↔ f i = some (some (r,g)) := by
  unfold copies
  rcases h : f i with _ | _ | ⟨s,g'⟩
  · simp
  · simp
  · by_cases e : s = r <;> simp [e]

theorem copies_congr {f f' : α → Mark α G} {r i : α} (h : f i = f' i) :
    copies f r i = copies f' r i := by
  unfold copies
  rw [h]

variable (Z : ℝ) (φ : (α → Option G) → ℝ)

/-- The factor of one index. A block is paid for at its first index. -/
def factor (f : α → Mark α G) (i : α) : ℝ :=
  match f i with
  | none => φ (copies f i)
  | some none => Z
  | some (some _) => 1

def patterns (A : Finset α) (k : ℕ) : Finset (α → Mark α G) :=
  {f | Admissible A f ∧ #(marked f) = k}

def weightSum (A : Finset α) (k : ℕ) : ℝ := ∑ f ∈ patterns A k, ∏ i ∈ A, factor Z φ f i

def support (h : α → Option G) : Finset α := {i | h i ≠ none}

theorem mem_support {h : α → Option G} {i : α} : i ∈ support h ↔ h i ≠ none := by simp [support]
theorem mem_marked {f : α → Mark α G} {i : α} : i ∈ marked f ↔ f i ≠ none := by simp [marked]
theorem mem_patterns {A : Finset α} {k : ℕ} {f : α → Mark α G} :
    f ∈ patterns A k ↔ Admissible A f ∧ #(marked f) = k := by simp [patterns]

variable {Z φ}

/-- The part with a zero mark at the least index. -/
theorem zero_part {a : α} {B : Finset α} (ha : a ∉ B) (k : ℕ) :
    ∑ f ∈ (patterns (G := G) (insert a B) k).filter (fun f => f a = some none),
        ∏ i ∈ insert a B, factor Z φ f i =
      if 1 ≤ k then Z * weightSum Z φ B (k-1) else 0 := by
  split
  · rename_i hk
    unfold weightSum
    rw [mul_sum]
    apply sum_nbij' (fun f => Function.update f a none) (fun f => Function.update f a (some none))
    · intro f hf
      obtain ⟨hf,h0⟩ := mem_filter.mp hf
      obtain ⟨⟨out,adm⟩,card⟩ := mem_patterns.mp hf
      refine mem_patterns.mpr ⟨⟨?_,?_⟩,?_⟩
      · intro i hi
        by_cases e : i = a
        · simp [e]
        · rw [Function.update_of_ne e]
          exact out i (by simp [e,hi])
      · intro i r g h
        by_cases e : i = a
        · simp [e] at h
        rw [Function.update_of_ne e] at h
        obtain ⟨h1,h2,h3⟩ := adm i r g h
        have e' : r ≠ a := fun e' => by rw [e',h0] at h3; simp at h3
        refine ⟨(mem_insert.mp h1).resolve_left e',h2,?_⟩
        rw [Function.update_of_ne e']
        exact h3
      · have e : marked (Function.update f a none) = (marked f).erase a := by
          ext i
          rw [mem_marked,mem_erase,mem_marked]
          by_cases e : i = a <;> simp [e]
        rw [e,card_erase_of_mem (mem_marked.mpr (by simp [h0])),card]
    · intro f hf
      obtain ⟨⟨out,adm⟩,card⟩ := mem_patterns.mp hf
      refine mem_filter.mpr ⟨mem_patterns.mpr ⟨⟨?_,?_⟩,?_⟩,by simp⟩
      · intro i hi
        rw [mem_insert,not_or] at hi
        rw [Function.update_of_ne hi.1]
        exact out i hi.2
      · intro i r g h
        by_cases e : i = a
        · simp [e] at h
        rw [Function.update_of_ne e] at h
        obtain ⟨h1,h2,h3⟩ := adm i r g h
        have e' : r ≠ a := fun e' => ha (e' ▸ h1)
        exact ⟨mem_insert_of_mem h1,h2,by rw [Function.update_of_ne e']; exact h3⟩
      · have e : marked (Function.update f a (some none)) = insert a (marked f) := by
          ext i
          rw [mem_marked,mem_insert,mem_marked]
          by_cases e : i = a <;> simp [e]
        rw [e,card_insert_of_notMem (by simp [mem_marked,out a ha]),card]
        omega
    · intro f hf
      rw [Function.update_idem,← (mem_filter.mp hf).2,Function.update_eq_self]
    · intro f hf
      rw [Function.update_idem,← (mem_patterns.mp hf).1.1 a ha,Function.update_eq_self]
    · intro f hf
      have h0 := (mem_filter.mp hf).2
      rw [prod_insert ha]
      congr 1
      · simp [factor,h0]
      · apply prod_congr rfl
        intro i hi
        have e : i ≠ a := fun e => ha (e ▸ hi)
        have hc : copies (Function.update f a none) i = copies f i := by
          funext l
          by_cases e : l = a
          · subst e; simp [copies,h0]
          · exact copies_congr (Function.update_of_ne e _ _)
        unfold factor
        rw [Function.update_of_ne e,hc]
  · rename_i hk
    apply sum_eq_zero
    intro f hf
    obtain ⟨hf,h0⟩ := mem_filter.mp hf
    have : 0 < #(marked f) := card_pos.mpr ⟨a,mem_marked.mpr (by simp [h0])⟩
    have := (mem_patterns.mp hf).2
    omega

/-- Attach the copies of the least index. -/
def attach (a : α) (h : α → Option G) (f : α → Mark α G) (i : α) : Mark α G :=
  match h i with
  | some g => some (some (a,g))
  | none => f i

/-- The part with a free least index, split by the multipliers of its copies. -/
theorem free_part {a : α} {B : Finset α} (ha : ∀ b ∈ B, a < b) (k : ℕ) :
    ∑ f ∈ (patterns (G := G) (insert a B) k).filter (fun f => f a = none),
        ∏ i ∈ insert a B, factor Z φ f i =
      ∑ h ∈ {h : α → Option G | support h ⊆ B ∧ #(support h) ≤ k},
        φ h * weightSum Z φ (B \ support h) (k - #(support h)) := by
  have hab : a ∉ B := fun h => lt_irrefl _ (ha a h)
  unfold weightSum
  simp_rw [mul_sum]
  rw [sum_sigma']
  apply sum_nbij' (fun f => ⟨copies f a, fun i => if copies f a i = none then f i else none⟩)
    (fun p => attach a p.1 p.2)
  · intro f hf
    obtain ⟨hf,h0⟩ := mem_filter.mp hf
    obtain ⟨⟨out,adm⟩,card⟩ := mem_patterns.mp hf
    have sub : support (copies f a) ⊆ marked f := by
      intro i hi
      obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp (mem_support.mp hi)
      rw [mem_marked,copies_eq_some.mp hg]
      simp
    have subB : support (copies f a) ⊆ B := by
      intro i hi
      obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp (mem_support.mp hi)
      have hfi := copies_eq_some.mp hg
      by_contra hn
      by_cases e : i = a
      · rw [e,h0] at hfi; simp at hfi
      · rw [out i (by simp [e,hn])] at hfi; simp at hfi
    have hm : marked (fun i => if copies f a i = none then f i else none) =
        marked f \ support (copies f a) := by
      ext i
      rw [mem_sdiff,mem_marked,mem_marked,mem_support]
      by_cases h : copies f a i = none <;> simp [h]
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,subB,card ▸ card_le_card sub⟩,
      mem_patterns.mpr ⟨⟨?_,?_⟩,?_⟩⟩
    · intro i hi
      dsimp only
      split
      · rename_i h
        by_cases e : i = a
        · rw [e,h0]
        · apply out
          intro h'
          exact hi (mem_sdiff.mpr ⟨(mem_insert.mp h').resolve_left e,by simp [mem_support,h]⟩)
      · rfl
    · intro i r g h
      dsimp only at h ⊢
      split at h
      · rename_i hc
        obtain ⟨h1,h2,h3⟩ := adm i r g h
        have e : r ≠ a := by
          rintro rfl
          rw [copies_eq_some.mpr h] at hc
          simp at hc
        have hr : copies f a r = none := by simp [copies,h3]
        exact ⟨mem_sdiff.mpr ⟨(mem_insert.mp h1).resolve_left e,by simp [mem_support,hr]⟩,h2,
          by rw [ite_eq_left hr]; exact h3⟩
      · simp at h
    · dsimp only
      rw [hm,card_sdiff_of_subset sub,card]
  · rintro ⟨h,f⟩ hp
    obtain ⟨hh,hf⟩ := mem_sigma.mp hp
    obtain ⟨_,sub,le⟩ := mem_filter.mp hh
    obtain ⟨⟨out,adm⟩,card⟩ := mem_patterns.mp hf
    dsimp only at sub le out adm card ⊢
    have ha0 : h a = none := by
      by_contra hn
      exact hab (sub (mem_support.mpr hn))
    have hfa : f a = none := out a (fun h => hab (mem_sdiff.mp h).1)
    have disj : Disjoint (support h) (marked f) := by
      rw [disjoint_left]
      intro i hi hm
      exact mem_marked.mp hm (out i (fun h' => (mem_sdiff.mp h').2 hi))
    have hm : marked (attach a h f) = support h ∪ marked f := by
      ext i
      rw [mem_union,mem_marked,mem_marked,mem_support]
      unfold attach
      cases h i <;> simp
    refine mem_filter.mpr ⟨mem_patterns.mpr ⟨⟨?_,?_⟩,?_⟩,by simp [attach,ha0,hfa]⟩
    · intro i hi
      rw [mem_insert,not_or] at hi
      have hi' : h i = none := by
        by_contra hn
        exact hi.2 (sub (mem_support.mpr hn))
      simp only [attach,hi']
      exact out i (fun h => hi.2 (mem_sdiff.mp h).1)
    · intro i r g hr
      unfold attach at hr
      rcases hi : h i with _ | g'
      · simp only [hi] at hr
        obtain ⟨h1,h2,h3⟩ := adm i r g hr
        obtain ⟨h4,h5⟩ := mem_sdiff.mp h1
        refine ⟨mem_insert_of_mem h4,h2,?_⟩
        have : h r = none := by simpa [mem_support] using h5
        simp only [attach,this,h3]
      · simp only [hi,Option.some.injEq,Prod.mk.injEq] at hr
        obtain ⟨rfl,rfl⟩ := hr
        exact ⟨mem_insert_self _ _,ha i (sub (mem_support.mpr (by simp [hi]))),
          by simp [attach,ha0,hfa]⟩
    · rw [hm,card_union_of_disjoint disj,card]
      omega
  · intro f hf
    funext i
    dsimp only [attach]
    rcases h : copies f a i with _ | g
    · simp
    · simp [copies_eq_some.mp h]
  · rintro ⟨h,f⟩ hp
    obtain ⟨hh,hf⟩ := mem_sigma.mp hp
    obtain ⟨⟨out,adm⟩,card⟩ := mem_patterns.mp hf
    dsimp only at out adm ⊢
    have hc : copies (attach a h f) a = h := by
      funext i
      rcases hi : h i with _ | g
      · rw [Option.eq_none_iff_forall_ne_some]
        intro g hg
        have := copies_eq_some.mp hg
        simp only [attach,hi] at this
        obtain ⟨h1,_,_⟩ := adm i a g this
        exact hab (mem_sdiff.mp h1).1
      · rw [copies_eq_some]
        simp [attach,hi]
    have he : (fun i => if copies (attach a h f) a i = none then attach a h f i else none) = f := by
      funext i
      rw [hc]
      rcases hi : h i with _ | g
      · simp [attach,hi]
      · simp only [reduceCtorEq,ite_false]
        exact (out i (fun h' => (mem_sdiff.mp h').2 (mem_support.mpr (by simp [hi])))).symm
    rw [he,hc]
  · intro f hf
    obtain ⟨hf,h0⟩ := mem_filter.mp hf
    obtain ⟨⟨out,adm⟩,card⟩ := mem_patterns.mp hf
    dsimp only
    rw [prod_insert hab]
    congr 1
    · simp [factor,h0]
    have hsub : B \ support (copies f a) ⊆ B := sdiff_subset
    rw [← prod_subset hsub]
    · apply prod_congr rfl
      intro i hi
      have hi' : copies f a i = none := by
        have := (mem_sdiff.mp hi).2
        simpa [mem_support] using this
      have hia : i ≠ a := fun e => hab (e ▸ (mem_sdiff.mp hi).1)
      have hc : copies (fun i => if copies f a i = none then f i else none) i = copies f i := by
        funext l
        by_cases hl : copies f a l = none
        · exact copies_congr (by simp [hl])
        · obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp hl
          have := copies_eq_some.mp hg
          simp [copies,this,hia.symm]
      unfold factor
      rw [hc]
      simp [hi']
    · intro i hi hn
      have : copies f a i ≠ none := by
        by_contra h
        exact hn (mem_sdiff.mpr ⟨hi,by simp [mem_support,h]⟩)
      obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp this
      simp [factor,copies_eq_some.mp hg]

/-- The size, the number of marked indices and the weight of each kind of block.
The kind `none` is a zero index. The kind `some j` is a block of size `j+2`. -/
def blockSize (K : ℕ) (u : Option (Fin K)) : ℕ := u.elim 1 (fun j => j+2)
def blockLoss (K : ℕ) (u : Option (Fin K)) : ℕ := u.elim 1 (fun j => j+1)
def blockWeight (K : ℕ) (Z : ℝ) (W : ℕ → ℝ) (u : Option (Fin K)) : ℝ := u.elim Z (fun j => W (j+1))

theorem weight_split {a : α} {B : Finset α} (ha : ∀ b ∈ B, a < b) (k : ℕ) :
    weightSum Z φ (insert a B) k = (∑ h ∈ {h : α → Option G | support h ⊆ B ∧ #(support h) ≤ k},
        φ h * weightSum Z φ (B \ support h) (k - #(support h))) +
      if 1 ≤ k then Z * weightSum Z φ B (k-1) else 0 := by
  have hab : a ∉ B := fun h => lt_irrefl _ (ha a h)
  rw [← free_part ha k,← zero_part hab k]
  unfold weightSum
  rw [← sum_filter_add_sum_filter_not (patterns (insert a B) k) (fun f => f a = none)]
  congr 1
  apply sum_congr _ (fun _ _ => rfl)
  ext f
  rw [mem_filter,mem_filter]
  refine and_congr_right fun hf => ?_
  obtain ⟨⟨out,adm⟩,_⟩ := mem_patterns.mp hf
  constructor
  · intro h
    rcases e : f a with _ | _ | ⟨r,g⟩
    · exact (h e).elim
    · rfl
    · obtain ⟨h1,h2,_⟩ := adm a r g e
      rcases mem_insert.mp h1 with rfl | h1
      · exact (lt_irrefl _ h2).elim
      · exact (lt_asymm h2 (ha r h1)).elim
  · intro h
    simp [h]

theorem weightSum_eq {W : ℕ → ℝ} (hW : W 0 = 1)
    (hφ : ∀ J : Finset α, ∑ h ∈ {h : α → Option G | support h = J}, φ h = W #J)
    (K : ℕ) (A : Finset α) : ∀ k ≤ K, weightSum Z φ A k =
      Count.total (blockSize K) (blockLoss K) (blockWeight K Z W) #A k := by
  have hs : ∀ u, 1 ≤ blockSize K u := by rintro (_|j) <;> simp [blockSize]
  have hd : ∀ u, 1 ≤ blockLoss K u := by rintro (_|j) <;> simp [blockLoss]
  induction A using Finset.strongInduction with
  | H A ih =>
    intro k hk
    rcases A.eq_empty_or_nonempty with rfl | hA
    · rw [card_empty,Count.total_zero hs hd]
      have hp : patterns (G := G) (∅ : Finset α) k = if k = 0 then {fun _ => none} else ∅ := by
        ext f
        rw [mem_patterns]
        constructor
        · rintro ⟨⟨out,_⟩,card⟩
          have e : f = fun _ => none := funext fun i => out i (notMem_empty i)
          subst e
          have : k = 0 := by rw [← card]; simp [marked]
          simp [this]
        · split
          · rename_i h
            intro hf
            rw [mem_singleton.mp hf]
            exact ⟨⟨fun _ _ => rfl,fun _ _ _ h => by simp at h⟩,by simp [marked,h]⟩
          · simp
      unfold weightSum
      rw [hp]
      split <;> simp
    let a := A.min' hA
    let B := A.erase a
    have hAB : A = insert a B := (insert_erase (A.min'_mem hA)).symm
    have haB : a ∉ B := notMem_erase a A
    have ha : ∀ b ∈ B, a < b := fun b hb =>
      lt_of_le_of_ne (A.min'_le b (mem_of_mem_erase hb)) (ne_of_mem_erase hb).symm
    have hBA : B ⊂ A := erase_ssubset (A.min'_mem hA)
    have hcard : #A = #B + 1 := by rw [hAB,card_insert_of_notMem haB]
    rw [hcard,Count.total_succ hs hd,hAB,weight_split ha]
    let S (m l : ℕ) := Count.total (blockSize K) (blockLoss K) (blockWeight K Z W) m l
    have free : (∑ h ∈ {h : α → Option G | support h ⊆ B ∧ #(support h) ≤ k},
        φ h * weightSum Z φ (B \ support h) (k - #(support h))) =
        ∑ j ∈ range (k+1), (#B).choose j * W j * S (#B - j) (k - j) := by
      have h1 : ∀ h ∈ ({h : α → Option G | support h ⊆ B ∧ #(support h) ≤ k} : Finset _),
          φ h * weightSum Z φ (B \ support h) (k - #(support h)) =
            φ h * S (#B - #(support h)) (k - #(support h)) := by
        intro h hh
        obtain ⟨_,sub,_⟩ := mem_filter.mp hh
        rw [ih _ (sdiff_subset.trans_ssubset hBA) _ (by omega),card_sdiff_of_subset sub]
      rw [sum_congr rfl h1]
      have h2 : ∀ h ∈ ({h : α → Option G | support h ⊆ B ∧ #(support h) ≤ k} : Finset _),
          support h ∈ B.powerset.filter (fun J => #J ≤ k) := by
        intro h hh
        obtain ⟨_,sub,le⟩ := mem_filter.mp hh
        exact mem_filter.mpr ⟨mem_powerset.mpr sub,le⟩
      rw [← sum_fiberwise_of_maps_to h2]
      have h3 : ∀ J ∈ B.powerset.filter (fun J => #J ≤ k),
          (∑ h ∈ ({h : α → Option G | support h ⊆ B ∧ #(support h) ≤ k} : Finset _).filter
            (fun h => support h = J), φ h * S (#B - #(support h)) (k - #(support h))) =
            W #J * S (#B - #J) (k - #J) := by
        intro J hJ
        obtain ⟨hJ,hJ'⟩ := mem_filter.mp hJ
        rw [← hφ J,sum_mul]
        apply sum_congr
        · ext h
          simp only [mem_filter,mem_univ,true_and]
          constructor
          · exact And.right
          · rintro rfl
            exact ⟨⟨mem_powerset.mp hJ,hJ'⟩,rfl⟩
        · intro h hh
          rw [(mem_filter.mp hh).2]
      rw [sum_congr rfl h3,sum_filter]
      rw [sum_powerset_apply_card (fun j => if j ≤ k then W j * S (#B - j) (k - j) else 0)]
      have h4 : ∀ j, (#B).choose j • (if j ≤ k then W j * S (#B - j) (k - j) else 0) =
          if j ∈ range (k+1) then ((#B).choose j : ℝ) * W j * S (#B - j) (k - j) else 0 := by
        intro j
        by_cases h : j ≤ k
        · rw [ite_eq_left h,ite_eq_left (mem_range.mpr (by omega)),nsmul_eq_mul,mul_assoc]
        · rw [ite_eq_right h,ite_eq_right (by rw [mem_range]; omega),smul_zero]
      simp_rw [h4]
      rw [sum_ite_mem,inter_comm,← sum_ite_mem]
      apply sum_congr rfl
      intro j _
      split
      · rfl
      · rename_i h
        rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at h; omega)]
        simp
    rw [free,sum_range_succ',Nat.choose_zero_right,hW,Fintype.sum_option]
    have hz : (if blockLoss K none ≤ k then
        ((#B).choose (blockSize K none - 1) : ℝ) * blockWeight K Z W none *
          S (#B - (blockSize K none - 1)) (k - blockLoss K none) else 0) =
        if 1 ≤ k then Z * weightSum Z φ B (k-1) else 0 := by
      by_cases h : 1 ≤ k
      · rw [ite_eq_left (by simpa [blockLoss] using h),ite_eq_left h,ih B hBA _ (by omega)]
        simp [blockLoss,blockSize,blockWeight,S]
      · rw [ite_eq_right (by simpa [blockLoss] using h),ite_eq_right h]
    have hj : (∑ j : Fin K, if blockLoss K (some j) ≤ k then
        ((#B).choose (blockSize K (some j) - 1) : ℝ) * blockWeight K Z W (some j) *
          S (#B - (blockSize K (some j) - 1)) (k - blockLoss K (some j)) else 0) =
        ∑ j ∈ range k, ((#B).choose (j+1) : ℝ) * W (j+1) * S (#B - (j+1)) (k - (j+1)) := by
      refine (Fin.sum_univ_eq_sum_range (fun j => if j+1 ≤ k then
        ((#B).choose (j+1) : ℝ) * W (j+1) * S (#B - (j+1)) (k - (j+1)) else 0) K).trans ?_
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext j
      simp only [mem_filter,mem_range]
      omega
    change _ = S #B k + (_ + _)
    rw [hz,hj]
    simp only [Nat.cast_one,one_mul,Nat.sub_zero]
    ring

end JSS.Proper
