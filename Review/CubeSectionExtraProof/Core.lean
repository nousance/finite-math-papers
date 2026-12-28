module

public import Review.CubeSectionExtraProof.SignSums

@[expose] public section
/-!
# The dense part: free coordinates and at most one test

If more than five eighths of all signs pass, then all rows are signed
coordinates except possibly one signed sum of three. Above one half a
single sum of five or seven is the only other exception without a sum of three.
-/
noncomputable section
namespace CubeSections.Signs
open Finset
open scoped Classical

variable {I J : Type*} [Fintype I]

lemma dot_update (c : I → ℝ) (i : I) (x : Finset I) :
    dot c x = dot (Function.update c i 0) x + c i*sgn x i := by
  have h (l : I) : Function.update c i 0 l*sgn x l =
      c l*sgn x l - if l = i then c i*sgn x i else 0 := by
    by_cases h : l = i
    · subst h; simp
    · simp [h]
  unfold dot
  simp_rw [h]
  rw [sum_sub_distrib]
  simp

lemma pair_bound {c c' : I → ℝ} {i : I} (h : c i = 0) (h' : Sign (c' i)) :
    2*#(passes c ∩ passes c') ≤
      #(passes c) + #(univ.filter fun x => dot (Function.update c' i 0) x = 0) := by
  let P := passes c ∩ passes c'
  have card : #(P.image (flip i)) = #P := card_image_of_injective _ (flip_inj i)
  have up : P ∪ P.image (flip i) ⊆ passes c := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact (mem_inter.mp hx).1
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      rw [mem_passes,dot_flip,h]
      simpa using mem_passes.mp (mem_inter.mp hy).1
  have low : P ∩ P.image (flip i) ⊆ univ.filter fun x => dot (Function.update c' i 0) x = 0 := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    obtain ⟨y,hz,rfl⟩ := mem_image.mp hy
    have a := mem_passes.mp (mem_inter.mp hx).2
    have b := mem_passes.mp (mem_inter.mp hz).2
    rw [← flip_flip i y,dot_flip] at b
    have e := dot_update c' i (flip i y)
    have s := h'.mul (sgn_sign (flip i y) i)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases s with s|s <;> rw [s] at b e <;> rcases a with a|a <;> rcases b with b|b <;> linarith
  have := card_union_add_card_inter P (P.image (flip i))
  have := card_le_card up
  have := card_le_card low
  change 2*#P ≤ _
  omega

lemma same_support {c c' : I → ℝ} (hc : Pure c) (hc' : Pure c') (hs : supp c = supp c')
    (h1 : c' ≠ c) (h2 : c' ≠ -c) : 2*#(passes c ∩ passes c') ≤ 2^Fintype.card I := by
  have both (i : I) : (c i = 0 ∧ c' i = 0) ∨ (Sign (c i) ∧ Sign (c' i)) := by
    have hi : i ∈ supp c ↔ i ∈ supp c' := by rw [hs]
    rw [mem_supp,mem_supp] at hi
    rcases hc i with h|h <;> rcases hc' i with k|k
    · exact .inl ⟨h,k⟩
    · exact (hi.mpr k.ne_zero h).elim
    · exact (hi.mp h.ne_zero k).elim
    · exact .inr ⟨h,k⟩
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h2
  obtain ⟨b,hb⟩ := Function.ne_iff.mp h1
  have ha : Sign (c a) ∧ c' a = c a := by
    rcases both a with ⟨h,k⟩|⟨h,k⟩
    · exact (ha (by simp [h,k])).elim
    · exact ⟨h,(k.cases h).resolve_right ha⟩
  have hb : Sign (c b) ∧ c' b = -c b := by
    rcases both b with ⟨h,k⟩|⟨h,k⟩
    · exact (hb (by simp [h,k])).elim
    · exact ⟨h,(k.cases h).resolve_left hb⟩
  let f : Finset I → Finset I := fun x => if dot c x = -dot c' x then flip a x else flip b x
  have sa (x : Finset I) := ha.1.mul (sgn_sign x a)
  have sb (x : Finset I) := hb.1.mul (sgn_sign x b)
  have fa (x : Finset I) : dot c' (flip a x) = dot c' x - 2*(c a*sgn x a) := by
    rw [dot_flip,ha.2]
  have fb (x : Finset I) : dot c' (flip b x) = dot c' x + 2*(c b*sgn x b) := by
    rw [dot_flip,hb.2]; ring
  have hp {x} (hx : x ∈ passes c ∩ passes c') : Sign (dot c x) ∧ Sign (dot c' x) :=
    ⟨mem_passes.mp (mem_inter.mp hx).1,mem_passes.mp (mem_inter.mp hx).2⟩
  have mixed {x y : Finset I} (hy : y ∈ passes c ∩ passes c')
      (ex : dot c x = -dot c' x) (ey : ¬dot c y = -dot c' y) : flip a x ≠ flip b y := by
    intro h
    have e := ((hp hy).1.cases (hp hy).2).resolve_right ey
    have u := dot_flip c a x
    have v := fa x
    have u' := dot_flip c b y
    have v' := fb y
    rw [h] at u v
    rcases sa x with s|s <;> rw [s] at u v <;> rcases (hp hy).1 with t|t <;> linarith
  apply half f
  · intro x hx y hy h
    unfold f at h
    split at h <;> split at h
    next => exact flip_inj a h
    next ex ey => exact (mixed hy ex ey h).elim
    next ex ey => exact (mixed hx ey ex h.symm).elim
    next => exact flip_inj b h
  · intro x hx hf
    obtain ⟨p,q⟩ := hp hf
    unfold f at p q
    split at p
    next e =>
      rw [ite_eq_left e,fa] at q
      rw [dot_flip] at p
      rcases sa x with s|s <;> rw [s] at p q <;> rcases p with p|p <;> rcases q with q|q <;> linarith
    next e =>
      rw [ite_eq_right e,fb] at q
      rw [dot_flip] at p
      have e := ((hp hx).1.cases (hp hx).2).resolve_right e
      rcases sb x with s|s <;> rw [s] at p q <;> rcases (hp hx).1 with t|t <;>
        rcases p with p|p <;> rcases q with q|q <;> linarith

lemma zero_card {c : I → ℝ} (h : Pure c) {t : ℕ} (ht : #(supp c) = 2*t) :
    #(univ.filter fun x => dot c x = 0) = Nat.centralBinom t*2^(Fintype.card I - 2*t) := by
  have e := value_card h t
  rw [ht] at e
  rw [Nat.centralBinom,← e]
  congr 1
  ext x
  simp

omit [Fintype I] in
lemma update_pure {c : I → ℝ} (h : Pure c) (i : I) : Pure (Function.update c i 0) := by
  intro l
  by_cases e : l = i
  · subst e; simp
  · simpa [e] using h l

lemma update_supp (c : I → ℝ) (i : I) : supp (Function.update c i 0) = (supp c).erase i := by
  ext l
  by_cases e : l = i
  · subst e; simp
  · simp [e]

/-- Signs that pass every row. -/
def sol (A : J → I → ℝ) : Finset (Finset I) := univ.filter fun x => ∀ j, Sign (dot (A j) x)

variable {A : J → I → ℝ}

@[simp] lemma mem_sol {x : Finset I} : x ∈ sol A ↔ ∀ j, Sign (dot (A j) x) := by simp [sol]

lemma sol_le (A : J → I → ℝ) (j : J) : #(sol A) ≤ #(passes (A j)) :=
  card_le_card fun _ h => mem_passes.mpr (mem_sol.mp h j)

lemma sol_le_pair (A : J → I → ℝ) (j l : J) : #(sol A) ≤ #(passes (A j) ∩ passes (A l)) :=
  card_le_card fun _ h => mem_inter.mpr
    ⟨mem_passes.mpr (mem_sol.mp h j),mem_passes.mpr (mem_sol.mp h l)⟩

lemma rows_pure (h : 2^Fintype.card I < 2*#(sol A)) (j : J) :
    Pure (A j) ∧ ∃ t, t ≤ 3 ∧ #(supp (A j)) = 2*t+1 := by
  have hj := sol_le A j
  have p : Pure (A j) := pure_of_dense (by omega)
  refine ⟨p,?_⟩
  obtain ⟨t,ht|ht⟩ := Nat.even_or_odd' #(supp (A j))
  · rw [even_never p ht] at hj
    simp at hj
    simp [hj] at h
  refine ⟨t,?_,ht⟩
  by_contra! lt
  have := long_passes p ht (show 4 ≤ t by omega)
  norm_num [Nat.centralBinom,Nat.choose] at this
  omega

/-- A row of support one: a signed coordinate. -/
def Axis (c : I → ℝ) : Prop := ∃ (i : I) (e : ℝ), Sign e ∧ ∀ l, c l = if l = i then e else 0

lemma axis_of_card {c : I → ℝ} (h : Pure c) (hs : #(supp c) = 1) : Axis c := by
  obtain ⟨i,hi⟩ := card_eq_one.mp hs
  have m (l : I) : c l ≠ 0 ↔ l = i := by rw [← mem_supp,hi,mem_singleton]
  refine ⟨i,c i,(h i).resolve_left ((m i).mpr rfl),fun l => ?_⟩
  by_cases e : l = i
  · subst e; simp
  · rw [ite_eq_right e]
    exact not_not.mp fun hn => e ((m l).mp hn)

lemma Axis.passes {c : I → ℝ} (h : Axis c) (x : Finset I) : Sign (dot c x) := by
  obtain ⟨i,e,he,hc⟩ := h
  have : dot c x = e*sgn x i := by simp [dot,hc]
  rw [this]
  exact he.mul (sgn_sign x i)

theorem free_card (h : ∀ j, Axis (A j)) : #(sol A) = 2^Fintype.card I := by
  rw [← Fintype.card_finset,← card_univ]
  congr 1
  ext x
  simp [fun j => (h j).passes x]

theorem single_card {c : I → ℝ} (hc : ∃ j, A j = c)
    (h : ∀ j, Axis (A j) ∨ A j = c ∨ A j = -c) : sol A = passes c := by
  ext x
  rw [mem_sol,mem_passes]
  constructor
  · intro hx
    obtain ⟨j,rfl⟩ := hc
    exact hx j
  · intro hx j
    rcases h j with h|h|h
    · exact h.passes x
    · rwa [h]
    · rwa [h,dot_neg,sign_neg]

lemma apart {c c' : I → ℝ} (h' : Pure c') (hs : supp c ≠ supp c')
    (le : #(supp c) ≤ #(supp c')) : ∃ i, c i = 0 ∧ Sign (c' i) := by
  by_contra! hn
  apply hs
  symm
  apply eq_of_subset_of_card_le _ le
  intro i hi
  by_contra hc
  exact hn i (by simpa using hc) ((h' i).resolve_left (by simpa using hi))

theorem core (h : 5*2^Fintype.card I < 8*#(sol A)) :
    (∀ j, Axis (A j)) ∨ ∃ c, Pure c ∧ #(supp c) = 3 ∧ (∃ j, A j = c) ∧
      ∀ j, Axis (A j) ∨ A j = c ∨ A j = -c := by
  have row (j : J) : Pure (A j) ∧ (#(supp (A j)) = 1 ∨ #(supp (A j)) = 3) := by
    obtain ⟨p,t,_,ht⟩ := rows_pure (A := A) (by omega) j
    refine ⟨p,?_⟩
    by_cases lt : t ≤ 1
    · omega
    have := long_passes p ht (show 2 ≤ t by omega)
    have := sol_le A j
    norm_num [Nat.centralBinom,Nat.choose] at *
    omega
  by_cases hu : ∀ j, #(supp (A j)) = 1
  · exact .inl fun j => axis_of_card (row j).1 (hu j)
  push Not at hu
  obtain ⟨j,hj⟩ := hu
  have h3 := (row j).2.resolve_left hj
  refine .inr ⟨A j,(row j).1,h3,⟨j,rfl⟩,fun l => ?_⟩
  rcases (row l).2 with hl|hl
  · exact .inl (axis_of_card (row l).1 hl)
  right
  by_contra! hn
  have le := sol_le_pair A j l
  by_cases hs : supp (A j) = supp (A l)
  · have := same_support (row j).1 (row l).1 hs hn.1 hn.2
    omega
  obtain ⟨i,h0,h1⟩ := apart (row l).1 hs (by omega)
  have b := pair_bound h0 h1
  have e1 := odd_passes (row j).1 (t := 1) h3
  have hz : #(supp (Function.update (A l) i 0)) = 2*1 := by
    rw [update_supp,card_erase_of_mem (by simpa using h1.ne_zero),hl]
  have e2 := zero_card (update_pure (row l).1 i) hz
  have hm : 4 ≤ Fintype.card I := by
    have : #(insert i (supp (A j))) = 4 := by rw [card_insert_of_notMem (by simp [h0]),h3]
    rw [← this]
    exact card_le_univ _
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hm
  rw [e1,e2,hm] at b
  rw [hm] at h
  norm_num [Nat.centralBinom,Nat.choose,show 4+m-3 = m+1 by omega,show 4+m-2=m+2 by omega,
    pow_add] at b h
  omega

theorem upper_half (h : 2^Fintype.card I < 2*#(sol A)) :
    (∀ j, Axis (A j)) ∨ (∃ j, Pure (A j) ∧ #(supp (A j)) = 3) ∨
    ∃ c, Pure c ∧ (#(supp c) = 5 ∨ #(supp c) = 7) ∧ sol A = passes c := by
  have row := rows_pure h
  by_cases hu : ∀ j, #(supp (A j)) = 1
  · exact .inl fun j => axis_of_card (row j).1 (hu j)
  by_cases h3 : ∃ j, #(supp (A j)) = 3
  · obtain ⟨j,hj⟩ := h3
    exact .inr (.inl ⟨j,(row j).1,hj⟩)
  push Not at hu h3
  have size (j : J) (hj : #(supp (A j)) ≠ 1) : #(supp (A j)) = 5 ∨ #(supp (A j)) = 7 := by
    obtain ⟨_,t,ht,e⟩ := row j
    have := h3 j
    omega
  obtain ⟨j,hj⟩ := hu
  right; right
  refine ⟨A j,(row j).1,size j hj,single_card ⟨j,rfl⟩ fun l => ?_⟩
  by_cases hl : #(supp (A l)) = 1
  · exact .inl (axis_of_card (row l).1 hl)
  right
  by_contra! hn
  have le := sol_le_pair A j l
  by_cases hs : supp (A j) = supp (A l)
  · have := same_support (row j).1 (row l).1 hs hn.1 hn.2
    omega
  -- one of the two supports has an index outside the other
  have key {j l : J} (hj : #(supp (A j)) ≠ 1) (hl : #(supp (A l)) ≠ 1)
      (hs : supp (A j) ≠ supp (A l)) (hle : #(supp (A j)) ≤ #(supp (A l))) :
      2*#(passes (A j) ∩ passes (A l)) ≤ 2^Fintype.card I := by
    obtain ⟨i,h0,h1⟩ := apart (row l).1 hs hle
    have b := pair_bound h0 h1
    have e1 : #(passes (A j))*32 ≤ 20*2^Fintype.card I := by
      rcases size j hj with e|e
      · simpa [Nat.centralBinom,Nat.choose] using long_passes (row j).1 (t := 2) (s := 2) e le_rfl
      · simpa [Nat.centralBinom,Nat.choose] using
          long_passes (row j).1 (t := 2) (s := 3) e (by decide)
    have he : #(supp (Function.update (A l) i 0)) = #(supp (A l)) - 1 := by
      rw [update_supp,card_erase_of_mem (by simpa using h1.ne_zero)]
    have hm : #(supp (A l)) ≤ Fintype.card I := card_le_univ _
    rcases size l hl with e|e
    · have e2 := zero_card (update_pure (row l).1 i) (t := 2) (by omega)
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (e ▸ hm)
      rw [e2] at b
      rw [hm] at b e1 ⊢
      norm_num [Nat.centralBinom,Nat.choose,show 5+m-4 = m+1 by omega,pow_add] at b e1 ⊢
      omega
    · have e2 := zero_card (update_pure (row l).1 i) (t := 3) (by omega)
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (e ▸ hm)
      rw [e2] at b
      rw [hm] at b e1 ⊢
      norm_num [Nat.centralBinom,Nat.choose,show 7+m-6 = m+1 by omega,pow_add] at b e1 ⊢
      omega
  rcases le_total #(supp (A j)) #(supp (A l)) with t|t
  · have := key hj hl hs t
    omega
  · have := key hl hj (Ne.symm hs) t
    rw [inter_comm] at this
    omega

end CubeSections.Signs
