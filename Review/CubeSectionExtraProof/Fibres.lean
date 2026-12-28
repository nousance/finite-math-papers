module

public import Review.CubeSectionExtraProof.Signs
public import Review.CubeSectionExtraProof.Core

@[expose] public section
/-!
# The number of sign vectors in a coset of a dense subspace

Coordinates that agree on `W` up to sign are tied. A tied set is forced at `v`
when `v` breaks one of these relations. Outside the exceptional test, the count
halves for each forced set.
-/
noncomputable section
namespace CubeSections.Signs
open Finset Module Unary
open scoped Classical

variable {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}

namespace Chart
variable (c : Chart W) {v : Fin n → ℝ}

lemma up_zero (x : Finset c.I) (j : Fin n) : c.up 0 x j = dot (c.A j) x := by simp [up,dot]

theorem zero_size : (points W 0).ncard = #(sol c.A) := by
  rw [c.size]
  congr 1
  ext x
  rw [← up_mem,mem_sol]
  simp only [points,Set.mem_ofPred_eq,and_iff_right (c.up_coset x),up_zero]

/-- Row `j` is the coordinate `i` with sign `e`. -/
def At (j : Fin n) (i : c.I) (e : ℝ) : Prop := Sign e ∧ ∀ l, c.A j l = if l = i then e else 0

lemma At.on {c : Chart W} {j : Fin n} {i : c.I} {e : ℝ} (h : c.At j i e) {w : Fin n → ℝ}
    (hw : w ∈ W) : w j = e*w (c.coord i) := by
  rw [c.rep w hw j]
  simp [h.2]

lemma At.up {c : Chart W} {j : Fin n} {i : c.I} {e : ℝ} (h : c.At j i e) (v : Fin n → ℝ)
    (x : Finset c.I) : c.up v x j = v j + e*(sgn x i - v (c.coord i)) := by
  simp [Chart.up,h.2]

/-- The free case, `S = ∅`, or the balanced case, where `S` supports the only test. -/
def Framed (S : Finset c.I) : Prop :=
  (S = ∅ ∧ ∀ j, Axis (c.A j)) ∨ ∃ t, Pure t ∧ supp t = S ∧ #S = 3 ∧ (∃ j, c.A j = t) ∧
    ∀ j, Axis (c.A j) ∨ c.A j = t ∨ c.A j = -t

/-- Indices outside `S` whose tied set is forced at `v`. -/
def Fo (S : Finset c.I) (v : Fin n → ℝ) : Finset c.I :=
  univ.filter fun i => i ∉ S ∧ ∃ j e, c.At j i e ∧ v j ≠ e*v (c.coord i)

variable {c} {S : Finset c.I}

lemma Framed.at (h : c.Framed S) {j : Fin n} {i : c.I} (hi : i ∉ S) (hj : c.A j i ≠ 0) :
    c.At j i (c.A j i) := by
  have ax (h : Axis (c.A j)) : c.At j i (c.A j i) := by
    obtain ⟨l,e,he,ha⟩ := h
    have hl : i = l := by by_contra hn; exact hj (by rw [ha,ite_eq_right hn])
    subst hl
    have : c.A j i = e := by rw [ha]; simp
    exact this ▸ ⟨he,ha⟩
  rcases h with ⟨_,h⟩|⟨t,_,ht,_,_,h⟩
  · exact ax (h j)
  have hz : t i = 0 := by by_contra hn; exact hi (ht ▸ mem_supp.mpr hn)
  rcases h j with h|h|h
  · exact ax h
  · exact (hj (by rw [h,hz])).elim
  · exact (hj (by rw [h]; simp [hz])).elim

lemma allows_iff {s t e : ℝ} (hs : Sign s) (ht : Sign t) (he : Sign e) :
    Allows ((1+s-e*(1+t))/2) e ↔ s = e*t := by
  unfold Allows bit
  constructor
  · rintro ⟨h,k⟩
    rcases he with rfl|rfl <;> rcases h with h|h <;> rcases k with k|k <;> linarith
  · intro h
    rcases he with rfl|rfl <;> rcases ht with rfl|rfl <;> subst h <;> norm_num

lemma Framed.single (h : c.Framed S) : Single (univ \ S) c.A := by
  intro j
  apply card_le_one.mpr
  intro i hi l hl
  obtain ⟨hi,ha⟩ := mem_support.mp hi
  obtain ⟨hl,hb⟩ := mem_support.mp hl
  have := (h.at (mem_sdiff.mp hi).2 ha).2 l
  by_contra hn
  rw [ite_eq_right (Ne.symm hn)] at this
  exact hb this

lemma Framed.free (h : c.Framed S) (hv : ∀ i, Sign (v i)) {x : Finset c.I} (hx : x ⊆ S) :
    free (univ \ S) c.A (shift c.A (c.off v) x) = (univ \ S) \ c.Fo S v := by
  ext i
  simp only [Unary.free,mem_filter,mem_sdiff,mem_univ,true_and,Fo,not_and,not_exists]
  apply and_congr_right
  intro hi
  have off (j e) (ha : c.At j i e) : shift c.A (c.off v) x j = (1+v j-e*(1+v (c.coord i)))/2 := by
    have : ∑ l ∈ x, c.A j l = 0 := sum_eq_zero fun l hl => by
      rw [ha.2,ite_eq_right]; rintro rfl; exact hi (hx hl)
    rw [shift,this,add_zero,Chart.off]
    simp [ha.2]
  constructor
  · intro ha _ j e hj
    have eq : c.A j i = e := by rw [hj.2]; simp
    have := ha j (by rw [eq]; exact hj.1.ne_zero)
    rw [off j e hj,eq,allows_iff (hv _) (hv _) hj.1] at this
    exact not_not.mpr this
  · intro ha j hj
    have hj := h.at hi hj
    rw [off j _ hj,allows_iff (hv _) (hv _) hj.1]
    exact not_not.mp (ha hi j _ hj)

/-- The choices on `S` that extend to a sign vector of the coset. -/
def good (S : Finset c.I) (v : Fin n → ℝ) : Finset (Finset c.I) :=
  S.powerset.filter fun x => (solutions (univ \ S) c.A (shift c.A (c.off v) x)).Nonempty

lemma good_sub (S : Finset c.I) (v : Fin n → ℝ) : good S v ⊆ S.powerset := filter_subset _ _

lemma Framed.product (h : c.Framed S) (hv : ∀ i, Sign (v i)) :
    (points W v).ncard = #(good S v)*2^(Fintype.card c.I - #S - #(c.Fo S v)) := by
  rw [c.size,split_count (subset_univ S)]
  have sub : c.Fo S v ⊆ univ \ S := fun i hi => mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
  have e : #((univ \ S) \ c.Fo S v) = Fintype.card c.I - #S - #(c.Fo S v) := by
    rw [card_sdiff_of_subset sub,card_sdiff_of_subset (subset_univ S),card_univ]
  have each (x) (hx : x ∈ S.powerset) : #(solutions (univ \ S) c.A (shift c.A (c.off v) x)) =
      if x ∈ good S v then 2^(Fintype.card c.I - #S - #(c.Fo S v)) else 0 := by
    split
    next hg =>
      rw [Unary.size h.single (mem_filter.mp hg).2,h.free hv (mem_powerset.mp hx),e]
    next hg =>
      rw [card_eq_zero,← not_nonempty_iff_eq_empty]
      exact fun hh => hg (mem_filter.mpr ⟨hx,hh⟩)
  rw [sum_congr rfl each,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (good_sub S v),sum_const,smul_eq_mul]

lemma mem_good {x : Finset c.I} (hx : x ⊆ S) :
    x ∈ good S v ↔ ∃ w ⊆ univ \ S, ∀ j, Sign (c.up v (x ∪ w) j) := by
  rw [good,mem_filter,and_iff_right (mem_powerset.mpr hx)]
  have key (w) (hw : w ⊆ univ \ S) :
      w ∈ solutions (univ \ S) c.A (shift c.A (c.off v) x) ↔ ∀ j, Sign (c.up v (x ∪ w) j) := by
    have d : Disjoint x w := disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (hw hi')).2 (hx hi)
    have m := c.up_mem (v := v) (x := x ∪ w)
    rw [mem_solutions,and_iff_right (subset_univ _),accepts_union _ _ d] at m
    rw [mem_solutions,and_iff_right hw,← m]
    exact and_iff_right (c.up_coset _)
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,(mem_solutions.mp hw).1,(key w (mem_solutions.mp hw).1).mp hw⟩
  · rintro ⟨w,hw,h⟩
    exact ⟨w,(key w hw).mpr h⟩

lemma good_pos (h : c.Framed S) (hv : ∀ i, Sign (v i)) : 0 < #(good S v) := by
  have : 0 < (points W v).ncard :=
    (Set.ncard_pos (finite_points W v)).mpr ⟨v,by simp [W.zero_mem],hv⟩
  rw [h.product hv] at this
  exact Nat.pos_of_mul_pos_right this

theorem Framed.free_size (h : c.Framed ∅) (hv : ∀ i, Sign (v i)) :
    (points W v).ncard = 2^(finrank ℝ W - #(c.Fo ∅ v)) := by
  have hg : #(good (c := c) ∅ v) = 1 := by
    have : #(good (c := c) ∅ v) ≤ 1 := (card_le_card (good_sub _ _)).trans (by simp)
    have := good_pos h hv
    omega
  rw [h.product hv,hg,one_mul,c.card]
  simp

/-- Subsets of the support with a given value of the test. -/
lemma window {I : Type*} [Fintype I] {t : I → ℝ} (ht : Pure t) {j : ℕ} :
    #((supp t).powerset.filter fun x => dot t x = 2*(j:ℝ) - #(supp t)) = (#(supp t)).choose j := by
  rw [← card_powersetCard]
  let T := (univ.filter fun i => t i = -1) ∩ supp t
  have e (x) (hx : x ⊆ supp t) :
      symmDiff x (univ.filter fun i => t i = -1) ∩ supp t = symmDiff x T := by
    ext i
    have := @hx i
    simp only [mem_inter,mem_symmDiff,T]
    tauto
  have sub (x) (hx : x ⊆ supp t) : symmDiff x T ⊆ supp t := by
    intro i hi
    rcases mem_symmDiff.mp hi with h|h
    · exact hx h.1
    · exact (mem_inter.mp h.1).2
  refine card_bij' (fun x _ => symmDiff x T) (fun x _ => symmDiff x T) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    replace hx := mem_powerset.mp hx
    rw [dot_pure ht,e x hx] at hd
    exact mem_powersetCard.mpr ⟨sub x hx,by
      exact_mod_cast (show (#(symmDiff x T) : ℝ) = j by linarith)⟩
  · intro x hx
    obtain ⟨hx,hc⟩ := mem_powersetCard.mp hx
    refine mem_filter.mpr ⟨mem_powerset.mpr (sub x hx),?_⟩
    rw [dot_pure ht,e _ (sub x hx),symmDiff_symmDiff_cancel_right,hc]
  · intro x _; simp
  · intro x _; simp

lemma dot_local {I : Type*} [Fintype I] {t : I → ℝ} {x y : Finset I}
    (h : ∀ i ∈ supp t, sgn x i = sgn y i) : dot t x = dot t y := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ supp t
  · rw [h i hi]
  · simp [show t i = 0 by simpa using hi]

theorem Framed.balanced_size (h : c.Framed S) (h3 : #S = 3) (hv : ∀ i, Sign (v i)) :
    ∃ R, (R = 1 ∨ R = 2 ∨ R = 3 ∨ R = 4 ∨ R = 6) ∧
      (points W v).ncard = R*2^(finrank ℝ W - 3 - #(c.Fo S v)) := by
  refine ⟨#(good S v),?_,by rw [h.product hv,c.card,h3]⟩
  have pos := good_pos h hv
  obtain ⟨rfl,_⟩|⟨t,ht,rfl,_,⟨j₀,hj₀⟩,row⟩ := h
  · simp at h3
  -- the value of the test at the reference vector
  let x₀ : Finset c.I := (supp t).filter fun i => v (c.coord i) = 1
  let w₀ : Finset c.I := (univ \ supp t).filter fun i => v (c.coord i) = 1
  have hx₀ (i) (hi : i ∈ supp t) : sgn x₀ i = v (c.coord i) := by
    rcases hv (c.coord i) with k|k
    · simp [sgn,x₀,hi,k]
    · simp only [sgn,x₀,mem_filter,hi,true_and,k]; norm_num
  have test (j : Fin n) (e : ℝ) (he : Sign e) (hj : ∀ l, c.A j l = e*t l) (x w : Finset c.I)
      (hx : x ⊆ supp t) (hw : w ⊆ univ \ supp t) :
      c.up v (x ∪ w) j = v j + e*(dot t x - dot t x₀) := by
    have a : dot t (x ∪ w) = dot t x := dot_local fun i hi => by
      have : i ∉ w := fun h => (mem_sdiff.mp (hw h)).2 hi
      simp [sgn,this]
    rw [← a,Chart.up,dot,dot,← sum_sub_distrib,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [hj]
    by_cases hi : i ∈ supp t
    · rw [hx₀ i hi]; ring
    · simp [show t i = 0 by simpa using hi]
  have tests (j) (hn : ¬Axis (c.A j)) : ∃ e, Sign e ∧ ∀ l, c.A j l = e*t l := by
    rcases (row j).resolve_left hn with h|h
    · exact ⟨1,.inl rfl,fun l => by rw [h,one_mul]⟩
    · exact ⟨-1,.inr rfl,fun l => by rw [h]; simp⟩
  by_cases bad : ∃ i ∈ supp t, ∃ j e, c.At j i e ∧ v j ≠ e*v (c.coord i)
  · obtain ⟨i,hi,j,e,ha,hne⟩ := bad
    have fix (x) (hx : x ∈ good (supp t) v) : sgn x i = v (c.coord i) := by
      have hs := mem_powerset.mp (mem_filter.mp hx).1
      obtain ⟨w,hw,hh⟩ := (mem_good hs).mp hx
      have hn : i ∉ w := fun h => (mem_sdiff.mp (hw h)).2 hi
      have e1 : sgn (x ∪ w) i = sgn x i := by simp [sgn,hn]
      have := hh j
      rw [ha.up,e1] at this
      have hvj : v j = -(e*v (c.coord i)) := ((hv j).cases (ha.1.mul (hv _))).resolve_left hne
      rw [hvj] at this
      apply ((sgn_sign x i).cases (hv (c.coord i))).resolve_right
      intro hs
      rw [hs] at this
      rcases ha.1.mul (hv (c.coord i)) with k|k <;> rcases this with this|this <;> linarith
    have le : #(good (supp t) v) ≤ #((supp t).erase i).powerset := by
      apply card_le_card_of_injOn (fun x => x.erase i)
      · intro x hx
        exact mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp (mem_filter.mp hx).1))
      · intro x hx y hy hxy
        have hh : sgn x i = sgn y i := (fix x hx).trans (fix y hy).symm
        have hh : i ∈ x ↔ i ∈ y := by
          by_cases a : i ∈ x <;> by_cases b : i ∈ y <;> simp [sgn,a,b] at hh ⊢ <;> norm_num at hh
        ext l
        by_cases hl : l = i
        · rw [hl,hh]
        · have : l ∈ x.erase i ↔ l ∈ y.erase i := by simp only at hxy; rw [hxy]
          simpa [hl] using this
    rw [card_powerset,card_erase_of_mem hi,h3] at le
    omega
  push Not at bad
  have good_iff (x : Finset c.I) (hx : x ⊆ supp t) : x ∈ good (supp t) v ↔
      ∀ j e, Sign e → (∀ l, c.A j l = e*t l) → Sign (v j + e*(dot t x - dot t x₀)) := by
    rw [mem_good hx]
    constructor
    · rintro ⟨w,hw,hh⟩ j e he hj
      rw [← test j e he hj x w hx hw]
      exact hh j
    · intro hh
      refine ⟨w₀,filter_subset _ _,fun j => ?_⟩
      by_cases ha : Axis (c.A j)
      · obtain ⟨i,e,he,ha⟩ := ha
        have ha : c.At j i e := ⟨he,ha⟩
        rw [ha.up]
        by_cases hi : i ∈ supp t
        · rw [bad i hi j e ha,mul_sub,add_sub_cancel]
          exact he.mul (sgn_sign _ _)
        · have : sgn (x ∪ w₀) i = v (c.coord i) := by
            have hn : i ∉ x := fun h => hi (hx h)
            rcases hv (c.coord i) with k|k
            · simp [sgn,w₀,hn,hi,k]
            · simp only [sgn,w₀,mem_union,hn,mem_filter,mem_sdiff,mem_univ,hi,k]; norm_num
          rw [this]
          simpa using hv j
      · obtain ⟨e,he,hj⟩ := tests j ha
        rw [test j e he hj x w₀ hx (filter_subset _ _)]
        exact hh j e he hj
  obtain ⟨q,hq,hq3⟩ : ∃ q : ℕ, dot t x₀ = 2*(q:ℝ) - 3 ∧ q ≤ 3 := by
    have := dot_pure ht x₀
    rw [h3] at this
    exact ⟨_,this,(card_le_card inter_subset_right).trans h3.le⟩
  let L (j : ℕ) := (supp t).powerset.filter fun x => dot t x = 2*(j:ℝ) - #(supp t)
  have hL (j : ℕ) : #(L j) = Nat.choose 3 j := by rw [← h3]; exact window ht
  have memL (j : ℕ) (x) : x ∈ L j ↔ x ⊆ supp t ∧ dot t x = 2*(j:ℝ) - 3 := by
    simp only [L,mem_filter,mem_powerset,h3]; norm_num
  have one {s e z : ℝ} (hs : Sign s) (he : Sign e) : Sign (s+e*z) ↔ z = 0 ∨ z = -2*(e*s) := by
    constructor
    · rintro (h|h) <;> rcases hs with rfl|rfl <;> rcases he with rfl|rfl <;>
        first | (left; linarith) | (right; linarith)
    · rintro (rfl|rfl)
      · simpa using hs
      · rcases hs with rfl|rfl <;> rcases he with rfl|rfl <;> norm_num [Sign]
  have hs₀ := hv j₀
  have row₀ : ∀ l, c.A j₀ l = 1*t l := fun l => by rw [hj₀,one_mul]
  have disj {i j : ℕ} (hij : i ≠ j) : Disjoint (L i) (L j) := by
    rw [disjoint_left]
    intro x hx hy
    have a := ((memL _ _).mp hx).2
    have b := ((memL _ _).mp hy).2
    exact hij (by exact_mod_cast (show (i:ℝ) = j by linarith))
  by_cases all : ∀ j e, Sign e → (∀ l, c.A j l = e*t l) → e*v j = v j₀
  · have eq (x : Finset c.I) (hx : x ⊆ supp t) : x ∈ good (supp t) v ↔
        dot t x = dot t x₀ ∨ dot t x = dot t x₀ - 2*v j₀ := by
      rw [good_iff x hx]
      constructor
      · intro hh
        have := (one hs₀ (.inl rfl)).mp (hh j₀ 1 (.inl rfl) row₀)
        rcases this with h|h
        · left; linarith
        · right; linarith
      · intro hh j e he hj
        apply (one (hv j) he).mpr
        rw [all j e he hj]
        rcases hh with h|h
        · left; linarith
        · right; linarith
    rcases hs₀ with hs|hs
    · rcases Nat.eq_zero_or_pos q with rfl|hp
      · have : good (supp t) v = L 0 := by
          ext x
          by_cases hx : x ⊆ supp t
          · rw [eq x hx,memL,hq,hs]
            have := dot_pure ht x
            rw [h3] at this
            have p : (0:ℝ) ≤ #(symmDiff x (univ.filter fun i => t i = -1) ∩ supp t) := by positivity
            simp only [hx,true_and]
            constructor
            · rintro (h|h)
              · exact h
              · push_cast at *; linarith
            · exact .inl
          · exact iff_of_false (fun h => hx (mem_powerset.mp (mem_filter.mp h).1))
              (fun h => hx ((memL _ _).mp h).1)
        rw [this,hL]; simp
      · obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
        have : good (supp t) v = L (p+1) ∪ L p := by
          ext x
          by_cases hx : x ⊆ supp t
          · rw [eq x hx,mem_union,memL,memL,hq,hs]
            simp only [hx,true_and,Nat.succ_eq_add_one]
            push_cast
            exact or_congr Iff.rfl ⟨fun h => by linarith,fun h => by linarith⟩
          · exact iff_of_false (fun h => hx (mem_powerset.mp (mem_filter.mp h).1))
              (fun h => (mem_union.mp h).elim (fun h => hx ((memL _ _).mp h).1)
                (fun h => hx ((memL _ _).mp h).1))
        rw [this,card_union_of_disjoint (disj (by omega)),hL,hL]
        have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
        rcases this with rfl|rfl|rfl <;> decide
    · have : good (supp t) v = L q ∪ L (q+1) := by
        ext x
        by_cases hx : x ⊆ supp t
        · rw [eq x hx,mem_union,memL,memL,hq,hs]
          simp only [hx,true_and]
          push_cast
          exact or_congr Iff.rfl ⟨fun h => by linarith,fun h => by linarith⟩
        · exact iff_of_false (fun h => hx (mem_powerset.mp (mem_filter.mp h).1))
            (fun h => (mem_union.mp h).elim (fun h => hx ((memL _ _).mp h).1)
              (fun h => hx ((memL _ _).mp h).1))
      rw [this,card_union_of_disjoint (disj (by omega)),hL,hL]
      interval_cases q <;> decide
  · push Not at all
    obtain ⟨j,e,he,hj,hn⟩ := all
    have : good (supp t) v = L q := by
      ext x
      by_cases hx : x ⊆ supp t
      · rw [good_iff x hx,memL,← hq]
        simp only [hx,true_and]
        constructor
        · intro hh
          have a := (one hs₀ (.inl rfl)).mp (hh j₀ 1 (.inl rfl) row₀)
          have b := (one (hv j) he).mp (hh j e he hj)
          rcases a with a|a
          · linarith
          rcases b with b|b
          · linarith
          exact (hn (by linarith)).elim
        · intro hh j e _ _
          rw [hh,sub_self,mul_zero,add_zero]
          exact hv j
      · exact iff_of_false (fun h => hx (mem_powerset.mp (mem_filter.mp h).1))
          (fun h => hx ((memL _ _).mp h).1)
    rw [this,hL]
    interval_cases q <;> decide

end Chart
end CubeSections.Signs
