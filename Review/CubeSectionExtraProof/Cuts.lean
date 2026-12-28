module

public import Review.CubeSectionExtraProof.Frames

@[expose] public section
/-!
# Dense subspaces of codimension one and two

Fix a bounded set of controls. If the number of forced bits takes few values
the size has a short description. Otherwise tests that are constant on the
dense part cut out a subspace that contains nearly all sign vectors.
-/
noncomputable section
namespace CubeSections.Signs
open Finset Module Unary
open scoped Classical

lemma allows_sign {t e : ℝ} (h : Allows t e) (he : e ≠ 0) : Sign e ∧ t = (1-e)/2 := by
  unfold Allows bit at h
  unfold Sign
  rcases h with ⟨h|h,k|k⟩
  · exact (he (by linarith)).elim
  · exact ⟨.inl (by linarith),by linarith⟩
  · exact ⟨.inr (by linarith),by linarith⟩
  · exact (he (by linarith)).elim

section Tests
variable {ι J : Type*} [Fintype ι] {X : Finset ι} {a : J → ι → ℝ} {b : J → ℝ} {r H d : ℕ}

lemma inside {y : Finset ι} (h : y ∈ solutions univ a b) :
    y \ X ∈ solutions (univ \ X) a (shift a b (y ∩ X)) := by
  refine mem_solutions.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,?_⟩
  have e : (y ∩ X) ∪ (y \ X) = y := by ext i; simp only [mem_union,mem_inter,mem_sdiff]; tauto
  rw [← accepts_union _ _ (disjoint_left.mpr fun i hi hj =>
    (mem_sdiff.mp hj).2 (mem_inter.mp hi).2),e]
  exact (mem_solutions.mp h).2

lemma outside {x w : Finset ι} (hx : x ⊆ X)
    (h : w ∈ solutions (univ \ X) a (shift a b x)) :
    x ∪ w ∈ solutions univ a b ∧ (x ∪ w) ∩ X = x := by
  obtain ⟨hw,h⟩ := mem_solutions.mp h
  have n (i) (hi : i ∈ w) : i ∉ X := (mem_sdiff.mp (hw hi)).2
  refine ⟨mem_solutions.mpr ⟨subset_univ _,(accepts_union _ _ ?_).mpr h⟩,?_⟩
  · exact disjoint_left.mpr fun i hi hj => n i hj (hx hi)
  · ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_right fun k => n i k h.2,fun h => ⟨.inl h,hx h⟩⟩

/-- The controls with many forced bits carry few solutions. -/
lemma rare (hu : Single (univ \ X) a) :
    2^r*#((solutions univ a b).filter fun y => y ∩ X ∉ large X (univ \ X) a b r) ≤
      2^Fintype.card ι := by
  let Z := large X (univ \ X) a b r
  rw [card_eq_sum_card_fiberwise (f := fun y => y ∩ X) (t := X.powerset.filter (· ∉ Z)) (by
    intro y hy
    exact mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,(mem_filter.mp hy).2⟩),mul_sum]
  have each (x) (hx : x ∈ X.powerset.filter (· ∉ Z)) :
      2^r*#(((solutions univ a b).filter fun y => y ∩ X ∉ Z).filter fun y => y ∩ X = x) ≤
        2^#(univ \ X) := by
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    refine le_trans (Nat.mul_le_mul_left _ ?_) (small hu hx hz)
    apply card_le_card_of_injOn (fun y => y \ X)
    · intro y hy
      obtain ⟨hq,rfl⟩ := mem_filter.mp hy
      exact inside (mem_filter.mp hq).1
    · intro y hy z hz e
      have h1 := (mem_filter.mp hy).2
      have h2 := (mem_filter.mp hz).2
      ext i
      have p : i ∈ y ∩ X ↔ i ∈ z ∩ X := by rw [h1,h2]
      have q : i ∈ y \ X ↔ i ∈ z \ X := by simp only at e; rw [e]
      simp only [mem_inter,mem_sdiff] at p q
      tauto
  apply (sum_le_card_nsmul _ _ _ each).trans
  rw [smul_eq_mul]
  apply (Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))).trans
  rw [card_powerset,← pow_add,add_comm,card_sdiff_add_card_eq_card (subset_univ X),card_univ]

/-- Few different numbers of forced bits give a short description. -/
lemma short (hu : Single (univ \ X) a) (hz : (large X (univ \ X) a b r).Nonempty)
    (hd : #((feasible X (univ \ X) a b).image
      (loss (univ \ X) (exceptions (large X (univ \ X) a b r) (univ \ X) a b) a b)) ≤ 2^d)
    (hh : #X + 2^#X*r ≤ H) : Description (Fintype.card ι) H d #(solutions univ a b) := by
  let E := exceptions (large X (univ \ X) a b r) (univ \ X) a b
  have hE : #X+#E ≤ H := (Nat.add_le_add_left exceptions_bound _).trans hh
  obtain ⟨h1,h2⟩ := grouped (X := X) (b := b) hu (show E ⊆ univ \ X from exceptions_sub)
  have k : Fintype.card ι = #X + #(univ \ X) := by
    rw [add_comm,card_sdiff_add_card_eq_card (subset_univ X),card_univ]
  refine ⟨_,hE,_,free_class hz (filter_subset _ _),hd,_,
    fun i => (h1 i).trans (Nat.pow_le_pow_right (by decide) hE),?_⟩
  rw [k,Nat.add_sub_add_left,split_count (subset_univ X)]
  exact h2

lemma lost {Z : Finset (Finset ι)} {x y : Finset ι}
    (h : ¬(forced (univ \ X) a (shift a b x) \ exceptions Z (univ \ X) a b ⊆
      forced (univ \ X) a (shift a b y))) :
    ∃ i ∉ X, ∃ j, a j i ≠ 0 ∧ ¬Allows (shift a b x j) (a j i) ∧ Allows (shift a b y j) (a j i) ∧
      ∀ z ∈ Z, Allows (shift a b z j) (a j i) := by
  obtain ⟨i,hi,hn⟩ := not_subset.mp h
  obtain ⟨hf,he⟩ := mem_sdiff.mp hi
  obtain ⟨hs,j,hj,hx⟩ := forced_iff.mp hf
  refine ⟨i,(mem_sdiff.mp hs).2,j,hj,hx,?_,fun z hz => outside_all hs hj he hz⟩
  by_contra k
  exact hn (forced_iff.mpr ⟨hs,j,hj,k⟩)

end Tests

variable {n : ℕ} {U : Submodule ℝ (Fin n → ℝ)} (c : Chart U)

/-- A test with one bit is a difference of two coordinates on the sign vectors. -/
lemma tie_up {X : Finset c.I} (hu : Single (univ \ X) c.A) {i : c.I} (hi : i ∉ X) {j : Fin n}
    (hj : c.A j i ≠ 0) (y : Finset c.I) :
    tie j (c.coord i) (c.A j i) (c.up 0 y) =
      2*shift c.A (c.off 0) (y ∩ X) j - 1 + c.A j i := by
  have h := c.up_shift (v := 0) y j
  have s : ∑ l ∈ y, c.A j l = ∑ l ∈ y ∩ X, c.A j l + ∑ l ∈ y \ X, c.A j l := by
    rw [sum_inter_add_sum_sdiff]
  have k := contribution hu (mem_sdiff.mpr ⟨mem_univ i,hi⟩) hj
    (sdiff_subset_sdiff (subset_univ y) (Subset.refl X))
  rw [s,k] at h
  rw [tie_apply,c.up_coord,shift]
  have m : i ∈ y \ X ↔ i ∈ y := by simp [hi]
  rw [ite_congr (propext m) (fun _ => rfl) (fun _ => rfl)] at h
  unfold sgn
  split at h <;> rename_i hy <;> simp only [hy,↓reduceIte] <;> linarith

def headroom (M r : ℕ) := headLimit M + 2^headLimit M*r

lemma tie_zero {X : Finset c.I} (hu : Single (univ \ X) c.A) {i : c.I} (hi : i ∉ X) {j : Fin n}
    (hj : c.A j i ≠ 0) {y : Finset c.I} (h : Allows (shift c.A (c.off 0) (y ∩ X) j) (c.A j i)) :
    Sign (c.A j i) ∧ tie j (c.coord i) (c.A j i) (c.up 0 y) = 0 := by
  obtain ⟨a,b⟩ := allows_sign h hj
  exact ⟨a,by rw [tie_up c hu hi hj,b]; ring⟩

lemma tie_nonzero {X : Finset c.I} (hu : Single (univ \ X) c.A) {i : c.I} (hi : i ∉ X) {j : Fin n}
    (hj : Sign (c.A j i)) {y : Finset c.I}
    (h : ¬Allows (shift c.A (c.off 0) (y ∩ X) j) (c.A j i)) :
    tie j (c.coord i) (c.A j i) (c.up 0 y) ≠ 0 := by
  intro e
  rw [tie_up c hu hi hj.ne_zero] at e
  apply h
  have : shift c.A (c.off 0) (y ∩ X) j = (1-c.A j i)/2 := by linarith
  rw [this]
  unfold Allows bit
  rcases hj with h|h <;> rw [h] <;> norm_num

private lemma most {X : Finset c.I} (hu : Single (univ \ X) c.A) {r : ℕ}
    (P : (Fin n → ℝ) → Prop)
    (h : ∀ y, y ∩ X ∈ large X (univ \ X) c.A (c.off 0) r → P (c.up 0 y)) :
    2^r*(points U 0).ncard ≤ 2^r*{u ∈ points U 0 | P u}.ncard + 2^finrank ℝ U := by
  rw [c.size,c.count,← c.card]
  have s := card_filter_add_card_filter_not (s := solutions univ c.A (c.off 0))
    (fun y => P (c.up 0 y))
  have sub : #((solutions univ c.A (c.off 0)).filter fun y => ¬P (c.up 0 y)) ≤
      #((solutions univ c.A (c.off 0)).filter
        fun y => y ∩ X ∉ large X (univ \ X) c.A (c.off 0) r) :=
    card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,
      fun k => (mem_filter.mp hy).2 (h y k)⟩
  have := (Nat.mul_le_mul_left (2^r) sub).trans (rare hu)
  rw [← s,mul_add]
  omega

private lemma controls {M r : ℕ} (h : 2^finrank ℝ U ≤ M*(points U 0).ncard) (hM : M < 2^r) :
    ∃ X : Finset c.I, #X ≤ headLimit M ∧ Single (univ \ X) c.A ∧
      (large X (univ \ X) c.A (c.off 0) r).Nonempty := by
  rw [c.size,← c.card_univ'] at h
  obtain ⟨X,_,hX,hu⟩ := bounded_head c.A univ (c.off 0) h
  refine ⟨X,hX,hu,?_⟩
  by_contra! he
  have := rare (b := c.off 0) (r := r) hu
  rw [he] at this
  simp only [notMem_empty,not_false_eq_true,filter_true] at this
  rw [card_univ] at h
  have p : 0 < 2^Fintype.card c.I := by positivity
  have q : 0 < #(solutions univ c.A (c.off 0)) := by
    by_contra! z
    simp [Nat.le_zero.mp z] at h
  have := Nat.mul_lt_mul_of_pos_right hM q
  omega

private lemma over {X x : Finset c.I} (hx : x ∈ feasible X (univ \ X) c.A (c.off 0)) :
    ∃ y, c.up 0 y ∈ points U 0 ∧ y ∩ X = x := by
  obtain ⟨hx,w,hw⟩ := mem_filter.mp hx
  obtain ⟨a,b⟩ := outside (mem_powerset.mp hx) hw
  exact ⟨_,c.up_mem.mpr a,b⟩

lemma points_mem {W : Submodule ℝ (Fin n → ℝ)} {u : Fin n → ℝ} (h : u ∈ points W 0) : u ∈ W := by
  simpa using h.1

/-- Either the size is one of boundedly many, or there is one dense hyperplane. -/
theorem one_dense {M r : ℕ} (h : 2^finrank ℝ U ≤ M*(points U 0).ncard) (hM : M < 2^r) :
    Description (finrank ℝ U) (headroom M r) 0 (points U 0).ncard ∨
    ∃ a b e, Sign e ∧ finrank ℝ (U ⊓ LinearMap.ker (tie a b e) : Submodule ℝ (Fin n → ℝ)) + 1 =
      finrank ℝ U ∧ 2^r*(points U 0).ncard ≤
        2^r*(points (U ⊓ LinearMap.ker (tie a b e)) 0).ncard + 2^finrank ℝ U := by
  obtain ⟨c⟩ := exists_chart U
  obtain ⟨X,hX,hu,hz⟩ := controls c h hM
  let Z := large X (univ \ X) c.A (c.off 0) r
  let E := exceptions Z (univ \ X) c.A (c.off 0)
  by_cases hd : #((feasible X (univ \ X) c.A (c.off 0)).image
      (loss (univ \ X) E c.A (c.off 0))) ≤ 2^0
  · left
    rw [c.size,← c.card]
    exact short hu hz hd (Nat.add_le_add hX (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) hX)))
  right
  obtain ⟨z,hzz⟩ := hz
  have hf : 0 ∈ (feasible X (univ \ X) c.A (c.off 0)).image (loss (univ \ X) E c.A (c.off 0)) :=
    free_class ⟨z,hzz⟩ (filter_subset _ _)
  have one : 1 < #((feasible X (univ \ X) c.A (c.off 0)).image
      (loss (univ \ X) E c.A (c.off 0))) := by omega
  obtain ⟨l,hl,hl0⟩ := exists_mem_ne one 0
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
  have hn : ¬(forced (univ \ X) c.A (shift c.A (c.off 0) x) \ E ⊆
      forced (univ \ X) c.A (shift c.A (c.off 0) z)) := by
    intro k
    apply hl0
    rw [loss,card_eq_zero,sdiff_eq_empty_iff_subset]
    intro i hi
    by_contra he
    exact he (mem_biUnion.mpr ⟨z,hzz,k (mem_sdiff.mpr ⟨hi,he⟩)⟩)
  obtain ⟨i,hi,j,hj,hbad,hgood,hall⟩ := lost hn
  obtain ⟨y,hy,rfl⟩ := over c hx
  have hs := (allows_sign hgood hj).1
  refine ⟨j,c.coord i,c.A j i,hs,tie_rank U _ (points_mem hy) (tie_nonzero c hu hi hs hbad),?_⟩
  rw [← slice_zero]
  exact most c hu _ fun y hy => (tie_zero c hu hi hj (hall _ hy)).2

/-- Either the size is one of linearly many, or there is a dense plane of codimension two. -/
theorem two_dense {M r : ℕ} (h : 2^finrank ℝ U ≤ M*(points U 0).ncard) (hM : M < 2^r) :
    Description (finrank ℝ U) (headroom M r) 1 (points U 0).ncard ∨
    ∃ a b e a' b' e', Sign e ∧ Sign e' ∧
      finrank ℝ (U ⊓ LinearMap.ker ((tie a b e).prod (tie a' b' e')) :
        Submodule ℝ (Fin n → ℝ)) + 2 = finrank ℝ U ∧
      2^r*(points U 0).ncard ≤ 2^r*(points (U ⊓ LinearMap.ker
        ((tie a b e).prod (tie a' b' e'))) 0).ncard + 2^finrank ℝ U := by
  obtain ⟨c⟩ := exists_chart U
  obtain ⟨X,hX,hu,hz⟩ := controls c h hM
  let Z := large X (univ \ X) c.A (c.off 0) r
  let E := exceptions Z (univ \ X) c.A (c.off 0)
  by_cases hd : #((feasible X (univ \ X) c.A (c.off 0)).image
      (loss (univ \ X) E c.A (c.off 0))) ≤ 2^1
  · left
    rw [c.size,← c.card]
    exact short hu hz hd (Nat.add_le_add hX (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) hX)))
  right
  obtain ⟨z,hzz⟩ := hz
  have hf : 0 ∈ (feasible X (univ \ X) c.A (c.off 0)).image (loss (univ \ X) E c.A (c.off 0)) :=
    free_class ⟨z,hzz⟩ (filter_subset _ _)
  have two : 1 < #(((feasible X (univ \ X) c.A (c.off 0)).image
      (loss (univ \ X) E c.A (c.off 0))).erase 0) := by rw [card_erase_of_mem hf]; omega
  obtain ⟨l,hl,l',hl',hne⟩ := one_lt_card.mp two
  wlog lt : l' < l generalizing l l'
  · exact this l' hl' l hl hne.symm (by omega)
  obtain ⟨hl0,hl⟩ := mem_erase.mp hl
  obtain ⟨hl0',hl'⟩ := mem_erase.mp hl'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
  obtain ⟨x',hx',rfl⟩ := mem_image.mp hl'
  have hn : ¬(forced (univ \ X) c.A (shift c.A (c.off 0) x) \ E ⊆
      forced (univ \ X) c.A (shift c.A (c.off 0) x')) := by
    intro k
    apply lt.not_ge
    exact card_le_card fun i hi => mem_sdiff.mpr ⟨k hi,(mem_sdiff.mp hi).2⟩
  have hn' : ¬(forced (univ \ X) c.A (shift c.A (c.off 0) x') \ E ⊆
      forced (univ \ X) c.A (shift c.A (c.off 0) z)) := by
    intro k
    apply hl0'
    rw [loss,card_eq_zero,sdiff_eq_empty_iff_subset]
    intro i hi
    by_contra he
    exact he (mem_biUnion.mpr ⟨z,hzz,k (mem_sdiff.mpr ⟨hi,he⟩)⟩)
  obtain ⟨i,hi,j,hj,hbad,hgood,hall⟩ := lost hn
  obtain ⟨i',hi',j',hj',hbad',hgood',hall'⟩ := lost hn'
  obtain ⟨y,hy,rfl⟩ := over c hx
  obtain ⟨y',hy',rfl⟩ := over c hx'
  have hs := (allows_sign hgood hj).1
  have hs' := (allows_sign hgood' hj').1
  have n1 := tie_nonzero c hu hi hs hbad
  have n2 := tie_nonzero c hu hi' hs' hbad'
  have z1 := (tie_zero c hu hi hj hgood).2
  refine ⟨j,c.coord i,c.A j i,j',c.coord i',c.A j' i',hs,hs',?_,?_⟩
  · set L := tie j (c.coord i) (c.A j i)
    set L' := tie j' (c.coord i') (c.A j' i')
    have := cut_rank U (L.prod L') (fun d => by
      let s := d.1/L (c.up 0 y)
      let t := (d.2 - s*L' (c.up 0 y))/L' (c.up 0 y')
      refine ⟨s • c.up 0 y + t • c.up 0 y',
        U.add_mem (U.smul_mem _ (points_mem hy)) (U.smul_mem _ (points_mem hy')),?_⟩
      refine Prod.ext ?_ ?_
      · change L (s • c.up 0 y + t • c.up 0 y') = d.1
        rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,z1,mul_zero,add_zero]
        exact div_mul_cancel₀ _ n1
      · change L' (s • c.up 0 y + t • c.up 0 y') = d.2
        rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,div_mul_cancel₀ _ n2]
        ring)
    rwa [finrank_prod,finrank_self] at this
  rw [← slice_zero]
  exact most c hu _ fun y hy => Prod.ext (tie_zero c hu hi hj (hall _ hy)).2
    (tie_zero c hu hi' hj' (hall' _ hy)).2

end CubeSections.Signs
