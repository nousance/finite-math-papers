module

public import Review.CubeSectionExtraProof.StepBridge

@[expose] public section
/-!
# The number of sign vectors in each class, and the sizes for codimension one and two
-/
noncomputable section
namespace FiniteMath.Verification.CubeSectionSteps
open Finset Module
open CubeSections.Signs (points Chart tie Pure supp Sign Axis)
open scoped Classical

variable {n : ℕ} {U W : Submodule ℝ (Fin n → ℝ)}

theorem core_cases (h : 5 * 2^finrank ℝ W < 8 * (signs W).ncard) :
    ((signs W).ncard = 2^finrank ℝ W ∧ ∃ T, Free W T) ∨
    (4 * (signs W).ncard = 3 * 2^finrank ℝ W ∧ ∃ T z, Balanced W T z) := by
  obtain ⟨c⟩ := CubeSections.Signs.exists_chart W
  rw [signs_card] at *
  rcases CubeSections.Signs.frame c h with ⟨hc,e⟩|⟨S,hc,h3,_,e⟩
  · exact .inl ⟨e,_,free_of_chart c hc⟩
  · exact .inr ⟨e,balanced_of_chart c hc h3⟩

/-! ## The classes -/

lemma signs_finite (U : Submodule ℝ (Fin n → ℝ)) : (signs U).Finite := by
  apply Set.Finite.of_finite_image _ Subtype.val_injective.injOn
  refine (CubeSections.Signs.finite_points U 0).subset ?_
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨by simp,hu⟩

lemma images_finite (U W : Submodule ℝ (Fin n → ℝ)) : (images U W).Finite :=
  (signs_finite U).image _

lemma signs_neg {u : U} (h : u ∈ signs U) : -u ∈ signs U := fun i =>
  CubeSections.Signs.Sign.neg (h i)

lemma images_neg {d : Quo U W} (h : d ∈ images U W) : -d ∈ images U W := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨-u,signs_neg hu,map_neg _ _⟩

lemma number_neg (d : Quo U W) : number U W (-d) = number U W d := by
  apply Set.ncard_congr (fun u _ => -u)
  · intro u h
    exact ⟨signs_neg h.1,by rw [map_neg,h.2,neg_neg]⟩
  · exact fun _ _ _ _ h => neg_injective h
  · intro u h
    exact ⟨-u,⟨signs_neg h.1,by rw [map_neg,h.2]⟩,by simp⟩

lemma number_zero (h : W ≤ U) : number U W 0 = (signs W).ncard := by
  rw [← map_zero (toQuo U W),number_eq h,signs_card]
  rfl

lemma number_not {d : Quo U W} (h : d ∉ images U W) : number U W d = 0 := by
  unfold number
  rw [show {u ∈ signs U | toQuo U W u = d} = ∅ from
    Set.eq_empty_of_forall_notMem fun u k => h ⟨u,k⟩,Set.ncard_empty]

/-- The sum over any finite set that contains all images. -/
lemma sum_number {D : Finset (Quo U W)} (h : images U W ⊆ D) :
    (signs U).ncard = ∑ d ∈ D, number U W d := by
  let P := (signs_finite U).toFinset
  have hP : (signs U).ncard = #P := Set.ncard_eq_toFinset_card _ _
  rw [hP,card_eq_sum_card_fiberwise (f := toQuo U W) (t := D)
    (fun u hu => h ⟨u,(signs_finite U).mem_toFinset.mp hu,rfl⟩)]
  refine sum_congr rfl fun d _ => ?_
  rw [number,← Set.ncard_coe_finset]
  congr 1
  ext u
  rw [mem_coe,mem_filter,(signs_finite U).mem_toFinset]
  rfl

theorem fibre_sum (h : W ≤ U) : (signs U).ncard =
    (signs W).ncard + ∑ᶠ d ∈ images U W \ {0}, number U W d := by
  let D := insert 0 (images_finite U W).toFinset
  have sub : images U W ⊆ D := fun d hd =>
    mem_coe.mpr (mem_insert_of_mem ((images_finite U W).mem_toFinset.mpr hd))
  rw [sum_number sub,← add_sum_erase D _ (mem_insert_self _ _),number_zero h]
  congr 1
  rw [finsum_mem_eq_sum_of_inter_support_eq]
  ext d
  simp only [Set.mem_inter_iff,Set.mem_sdiff,Set.mem_singleton_iff,mem_coe,mem_erase,D,mem_insert,
    Set.Finite.mem_toFinset]
  tauto

theorem free_number (h : W ≤ U) {T : Finset (Fin n)} (hT : Free W T) {d : Quo U W}
    (hd : d ∈ images U W) : #{i ∈ T | Forced U W d i} ≤ finrank ℝ W ∧
    number U W d = 2^(finrank ℝ W - #{i ∈ T | Forced U W d i}) := by
  refine ⟨(card_le_card (filter_subset _ _)).trans hT.card.le,?_⟩
  obtain ⟨v,hv,rfl⟩ := hd
  obtain ⟨c,hc,e⟩ := hT.chart
  rw [number_eq h,hc.free_size hv,fo_card,sdiff_empty,e]

lemma Balanced.rest {T : Finset (Fin n)} {z : Fin 4 → Fin n} (hT : Balanced W T z) :
    3 ≤ finrank ℝ W ∧ #(T \ univ.image z) = finrank ℝ W - 3 := by
  have sub : univ.image z ⊆ T := fun i hi => by
    obtain ⟨r,_,rfl⟩ := mem_image.mp hi
    exact hT.mem r
  have four : #(univ.image z) = 4 := by rw [card_image_of_injective _ hT.distinct]; rfl
  have le := card_le_card sub
  rw [card_sdiff_of_subset sub,four,hT.card]
  rw [four,hT.card] at le
  omega

theorem balanced_number (h : W ≤ U) {T : Finset (Fin n)} {z : Fin 4 → Fin n} (hT : Balanced W T z)
    {d : Quo U W} (hd : d ∈ images U W) :
    #{i ∈ T \ univ.image z | Forced U W d i} ≤ finrank ℝ W - 3 ∧
    ∃ R ∈ ({1, 2, 3, 4, 6} : Finset ℕ),
      number U W d = R * 2^(finrank ℝ W - 3 - #{i ∈ T \ univ.image z | Forced U W d i}) := by
  refine ⟨(card_le_card (filter_subset _ _)).trans hT.rest.2.le,?_⟩
  obtain ⟨v,hv,rfl⟩ := hd
  obtain ⟨c,S,hc,h3,e⟩ := hT.chart
  obtain ⟨R,hR,eq⟩ := hc.balanced_size h3 hv
  exact ⟨R,by simpa using hR,by rw [number_eq h,eq,fo_card,e]⟩

/-! ## Differences of tied coordinates -/

lemma difference_values {l : Dual ℝ (Quo U W)} (hl : l ∈ differences U W) {d : Quo U W}
    (hd : d ∈ images U W) : l d = 0 ∨ l d = 2 ∨ l d = -2 := by
  obtain ⟨i,j,e,h⟩ := hl
  obtain ⟨u,hu,rfl⟩ := hd
  rw [h.2]
  simpa using CubeSections.Signs.tie_values (a := i) (b := j) h.1.1 hu

/-- The differences separate the points of the quotient. -/
lemma separate (h : CutOut U W) {d : Quo U W} (hd : ∀ l ∈ differences U W, l d = 0) : d = 0 := by
  obtain ⟨u,rfl⟩ := Submodule.mkQ_surjective _ d
  change toQuo U W u = 0
  rw [← map_zero (toQuo U W),toQuo_eq]
  simp only [ZeroMemClass.coe_zero,sub_zero]
  refine h.2 _ u.2 fun i j e ht => ?_
  obtain ⟨l,hl⟩ := exists_difference (U := U) ht
  have := hd l ⟨i,j,e,hl⟩
  rw [show l ((W.submoduleOf U).mkQ u) = _ from hl.2 u] at this
  linarith

lemma quo_rank (h : W ≤ U) : finrank ℝ (Quo U W) + finrank ℝ W = finrank ℝ U := by
  rw [← Submodule.finrank_quotient_add_finrank (W.submoduleOf U)]
  congr 1
  exact (LinearEquiv.finrank_eq (Submodule.submoduleOfEquivOfLe h)).symm

theorem direction (h : CutOut U W) (hd : finrank ℝ U = finrank ℝ W + 1) :
    ∃ l ∈ differences U W, ∀ d, l d = 0 → d = 0 := by
  have r : finrank ℝ (Quo U W) = 1 := by have := quo_rank h.1; omega
  have : Nontrivial (Quo U W) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨a,ha⟩ := exists_ne (0 : Quo U W)
  have : ∃ l ∈ differences U W, l a ≠ 0 := by
    by_contra! hn
    exact ha (separate h hn)
  obtain ⟨l,hl,hla⟩ := this
  refine ⟨l,hl,fun d hd => ?_⟩
  obtain ⟨t,rfl⟩ := (finrank_eq_one_iff_of_ne_zero' a ha).mp r d
  rw [map_smul,smul_eq_mul] at hd
  rw [(mul_eq_zero.mp hd).resolve_right hla,zero_smul]

theorem one_image (h : CutOut U W) (hd : finrank ℝ U = finrank ℝ W + 1) :
    ∃ d, images U W ⊆ {0, d, -d} := by
  obtain ⟨l,hl,inj⟩ := direction h hd
  by_cases hn : ∃ d ∈ images U W, d ≠ 0
  swap
  · push Not at hn
    exact ⟨0,fun d hd => .inl (hn d hd)⟩
  obtain ⟨d,hd,h0⟩ := hn
  refine ⟨d,fun e he => ?_⟩
  have vd := (difference_values hl hd).resolve_left fun k => h0 (inj d k)
  rcases difference_values hl he with k|k
  · exact .inl (inj e k)
  have : l e = l d ∨ l e = -l d := by
    rcases k with k|k <;> rcases vd with v|v <;> rw [k,v] <;> norm_num
  rcases this with k|k
  · exact .inr (.inl (sub_eq_zero.mp (inj _ (by rw [map_sub,k,sub_self]))))
  · exact .inr (.inr (eq_neg_of_add_eq_zero_left (inj _ (by rw [map_add,k,neg_add_cancel]))))

/-- A difference that does not vanish at `d` gives a forced set in every set of representatives. -/
lemma some_forced {T : Finset (Fin n)} (hT : ∀ i, ∃ j ∈ T, ∃ e, Tied W i j e) {d : Quo U W}
    {l : Dual ℝ (Quo U W)} (hl : l ∈ differences U W) (h : l d ≠ 0) :
    0 < #{i ∈ T | Forced U W d i} := by
  obtain ⟨i,j,e,hl⟩ := hl
  obtain ⟨r,hr,f,hf⟩ := hT i
  have he := hl.1.1
  refine card_pos.mpr ⟨r,mem_filter.mpr ⟨hr,i,j,e,f,e*f,l,hf,⟨CubeSections.Signs.Sign.mul he hf.1,fun w hw => ?_⟩,hl,h⟩⟩
  have a := hl.1.2 w hw
  have b := hf.2 w hw
  have := CubeSections.Signs.Sign.sq he
  calc w j = (e*e)*w j := by rw [this,one_mul]
    _ = e*f*w r := by rw [mul_assoc,← a,b,mul_assoc]

theorem linear_shape {k a : ℕ} (h : CutOut U W) (hU : finrank ℝ U = k + 1) (hW : finrank ℝ W = k)
    (ha : (signs U).ncard = 2 * a) (dense : 5 * 2^k < 8 * (signs W).ncard) :
    ((∃ T, Free W T) ∧ 1 ≤ k ∧ (a = 2^(k-1) ∨ a ∈ freeList k)) ∨
    ((∃ T z, Balanced W T z) ∧ 3 ≤ k ∧ (a = 3 * 2^(k-3) ∨ a ∈ balancedList k)) := by
  have hd : finrank ℝ U = finrank ℝ W + 1 := by omega
  obtain ⟨l,hl,inj⟩ := direction h hd
  obtain ⟨d₀,sub⟩ := one_image h hd
  have hld' (d : Quo U W) (h0 : d ≠ 0) : l d ≠ 0 := fun k => h0 (inj d k)
  -- the size, as one class counted twice
  have total : (signs U).ncard = (signs W).ncard ∨ ∃ d ∈ images U W, l d ≠ 0 ∧
      (signs U).ncard = (signs W).ncard + 2 * number U W d := by
    by_cases hn : ∃ d ∈ images U W, d ≠ 0
    · right
      obtain ⟨d,hd,h0⟩ := hn
      refine ⟨d,hd,fun k => h0 (inj d k),?_⟩
      have ne : d ≠ -d := fun e => hld' d h0 (by
        have := congrArg l e
        rw [map_neg] at this
        linarith)
      have sub' : images U W ⊆ (({0,d,-d} : Finset (Quo U W)) : Set (Quo U W)) := by
        intro e he
        have a := sub he
        have b := sub hd
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff,coe_insert,coe_singleton] at a b ⊢
        rcases b with b|b|b
        · exact (h0 b).elim
        · rwa [b]
        · rw [b,neg_neg]; tauto
      rw [sum_number sub',sum_insert (by simp [h0,Ne.symm h0,eq_comm]),sum_insert (by simpa using ne),
        sum_singleton,number_neg,number_zero h.1]
      ring
    · left
      push Not at hn
      rw [sum_number (D := {0}) (fun d hd => by simpa using hn d hd),sum_singleton,number_zero h.1]
  rcases core_cases (W := W) (by rwa [hW]) with ⟨e,T,hT⟩|⟨e,T,z,hT⟩
  · left
    rw [hW] at e
    have k1 : 1 ≤ k := by
      by_contra hk
      have k0 : k = 0 := by omega
      have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
      obtain ⟨u,hu⟩ := exists_ne (0 : U)
      obtain ⟨i,_⟩ := Function.ne_iff.mp fun k => hu (Subtype.ext k)
      obtain ⟨j,hj,_⟩ := hT.represents i
      have := card_pos.mpr ⟨j,hj⟩
      rw [hT.card] at this
      omega
    refine ⟨⟨T,hT⟩,k1,?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' k1
    rw [pow_succ] at e
    rw [Nat.add_sub_cancel]
    rcases total with t|⟨d,hd,hld,t⟩
    · left; omega
    · right
      obtain ⟨le,eq⟩ := free_number h.1 hT hd
      have pos := some_forced hT.represents hl hld
      rw [hW] at le eq
      refine mem_image.mpr ⟨_,mem_Icc.mpr ⟨pos,le⟩,?_⟩
      rw [Nat.add_sub_cancel,← eq]
      omega
  · right
    rw [hW] at e
    have k3 := hT.rest.1
    rw [hW] at k3
    refine ⟨⟨T,z,hT⟩,k3,?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' k3
    rw [pow_add] at e
    rw [Nat.add_sub_cancel]
    rcases total with t|⟨d,hd,hld,t⟩
    · left; omega
    · right
      obtain ⟨le,R,hR,eq⟩ := balanced_number h.1 hT hd
      rw [hW,Nat.add_sub_cancel] at le eq
      refine mem_image.mpr ⟨(#{i ∈ T \ univ.image z | Forced U W d i},R),mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,?_⟩,hR⟩,?_⟩
      · rwa [Nat.add_sub_cancel]
      · simp only [Nat.add_sub_cancel]
        rw [← eq]
        omega

/-! ## Three directions -/

section Three
variable {x y : Dual ℝ (Quo U W)} {d₁ d₂ d₃ : Quo U W} (h : Directions U W x y d₁ d₂ d₃)
include h

lemma Directions.meet {l : Dual ℝ (Quo U W)} (hl : l ∈ differences U W) :
    (l d₁ ≠ 0 → l d₂ ≠ 0 ∨ l d₃ ≠ 0) ∧ (l d₂ ≠ 0 → l d₁ ≠ 0 ∨ l d₃ ≠ 0) ∧
    (l d₃ ≠ 0 → l d₁ ≠ 0 ∨ l d₂ ≠ 0) := by
  have := h.differences_sub hl
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at this
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [h.first.1,h.first.2,h.second.1,h.second.2,h.third.1,h.third.2]

omit h in
lemma forced_union {a b c : Quo U W} (T : Finset (Fin n))
    (k : ∀ l ∈ differences U W, l a ≠ 0 → l b ≠ 0 ∨ l c ≠ 0) :
    #{i ∈ T | Forced U W a i} ≤ #{i ∈ T | Forced U W b i} + #{i ∈ T | Forced U W c i} := by
  refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
  obtain ⟨hi,j,l,e,f,g,m,h1,h2,h3,h4⟩ := mem_filter.mp hi
  rcases k m ⟨j,l,e,h3⟩ h4 with h5|h5
  · exact mem_union_left _ (mem_filter.mpr ⟨hi,j,l,e,f,g,m,h1,h2,h3,h5⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hi,j,l,e,f,g,m,h1,h2,h3,h5⟩)

theorem Directions.triangle (T : Finset (Fin n)) :
    #{i ∈ T | Forced U W d₁ i} ≤ #{i ∈ T | Forced U W d₂ i} + #{i ∈ T | Forced U W d₃ i} ∧
    #{i ∈ T | Forced U W d₂ i} ≤ #{i ∈ T | Forced U W d₁ i} + #{i ∈ T | Forced U W d₃ i} ∧
    #{i ∈ T | Forced U W d₃ i} ≤ #{i ∈ T | Forced U W d₁ i} + #{i ∈ T | Forced U W d₂ i} :=
  ⟨forced_union T fun _ hl => (h.meet hl).1,forced_union T fun _ hl => (h.meet hl).2.1,
    forced_union T fun _ hl => (h.meet hl).2.2⟩

lemma Directions.total (hw : W ≤ U) : (signs U).ncard = (signs W).ncard +
    2 * (number U W d₁ + number U W d₂ + number U W d₃) := by
  have ne {a b : Quo U W} (l : Dual ℝ (Quo U W)) (k : l a ≠ l b) : a ≠ b := fun e => k (by rw [e])
  obtain ⟨a₁,b₁⟩ := h.first
  obtain ⟨a₂,b₂⟩ := h.second
  obtain ⟨a₃,b₃⟩ := h.third
  rw [sum_number (D := {0,d₁,-d₁,d₂,-d₂,d₃,-d₃}) (by rw [h.images_eq]; simp)]
  have two : (2:ℝ) ≠ -2 := by norm_num
  have p1 : (0 : Quo U W) ∉ ({d₁,-d₁,d₂,-d₂,d₃,-d₃} : Finset (Quo U W)) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨ne x (by simp [a₁]),ne x (by simp [a₁]),ne y (by simp [b₂]),ne y (by simp [b₂]),
      ne x (by simp [a₃]),ne x (by simp [a₃])⟩
  have p2 : d₁ ∉ ({-d₁,d₂,-d₂,d₃,-d₃} : Finset (Quo U W)) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨ne x (by simp [a₁,two]),ne y (by simp [b₁,b₂]),ne y (by simp [b₁,b₂]),
      ne y (by simp [b₁,b₃]),ne y (by simp [b₁,b₃])⟩
  have p3 : -d₁ ∉ ({d₂,-d₂,d₃,-d₃} : Finset (Quo U W)) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨ne y (by simp [b₁,b₂]),ne y (by simp [b₁,b₂]),ne y (by simp [b₁,b₃]),
      ne y (by simp [b₁,b₃])⟩
  have p4 : d₂ ∉ ({-d₂,d₃,-d₃} : Finset (Quo U W)) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨ne y (by simp [b₂,two]),ne x (by simp [a₂,a₃]),ne x (by simp [a₂,a₃])⟩
  have p5 : -d₂ ∉ ({d₃,-d₃} : Finset (Quo U W)) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨ne x (by simp [a₂,a₃]),ne x (by simp [a₂,a₃])⟩
  have p6 : d₃ ∉ ({-d₃} : Finset (Quo U W)) := by
    simp only [mem_singleton]
    exact ne x (by simp [a₃,two])
  rw [sum_insert p1,sum_insert p2,sum_insert p3,sum_insert p4,sum_insert p5,sum_insert p6,
    sum_singleton,number_neg,number_neg,number_neg,number_zero hw]
  ring

theorem Directions.sizes {k a : ℕ} (hc : CutOut U W) (hW : finrank ℝ W + 1 = k)
    (ha : (signs U).ncard = 2 * a) (dense : 5 * 2^(k-1) < 8 * (signs W).ncard) :
    (∃ T, Free W T ∧ 2 ≤ k ∧ a = 2^(k-2) + 2^(k-1-#{i ∈ T | Forced U W d₁ i}) +
      2^(k-1-#{i ∈ T | Forced U W d₂ i}) + 2^(k-1-#{i ∈ T | Forced U W d₃ i})) ∨
    (∃ T z, Balanced W T z ∧ 4 ≤ k ∧ ∃ R₁ ∈ ({1, 2, 3, 4, 6} : Finset ℕ),
      ∃ R₂ ∈ ({1, 2, 3, 4, 6} : Finset ℕ), ∃ R₃ ∈ ({1, 2, 3, 4, 6} : Finset ℕ),
      a = 3 * 2^(k-4) + R₁ * 2^(k-4-#{i ∈ T \ univ.image z | Forced U W d₁ i}) +
        R₂ * 2^(k-4-#{i ∈ T \ univ.image z | Forced U W d₂ i}) +
        R₃ * 2^(k-4-#{i ∈ T \ univ.image z | Forced U W d₃ i})) := by
  have m1 : d₁ ∈ images U W := by rw [h.images_eq]; simp
  have m2 : d₂ ∈ images U W := by rw [h.images_eq]; simp
  have m3 : d₃ ∈ images U W := by rw [h.images_eq]; simp
  have t := h.total hc.1
  have hW' : finrank ℝ W = k-1 := by omega
  rcases core_cases (W := W) (by rwa [hW']) with ⟨e,T,hT⟩|⟨e,T,z,hT⟩
  · left
    have h0 : d₁ ≠ 0 := by
      rintro rfl
      have := h.first.1
      simp at this
    have : ∃ l ∈ differences U W, l d₁ ≠ 0 := by
      by_contra! hn
      exact h0 (separate hc hn)
    obtain ⟨l,hl,hld⟩ := this
    have pos := (some_forced hT.represents hl hld).trans_le (card_le_card (filter_subset _ _))
    rw [hT.card] at pos
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
    obtain ⟨_,e1⟩ := free_number hc.1 hT m1
    obtain ⟨_,e2⟩ := free_number hc.1 hT m2
    obtain ⟨_,e3⟩ := free_number hc.1 hT m3
    rw [hW'] at e e1 e2 e3
    refine ⟨T,hT,by omega,?_⟩
    rw [← e1,← e2,← e3]
    rw [show m+2-1 = m+1 by omega,pow_succ] at e
    rw [Nat.add_sub_cancel]
    omega
  · right
    have k3 := hT.rest.1
    rw [hW'] at k3 e
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ k by omega)
    obtain ⟨_,R₁,r1,e1⟩ := balanced_number hc.1 hT m1
    obtain ⟨_,R₂,r2,e2⟩ := balanced_number hc.1 hT m2
    obtain ⟨_,R₃,r3,e3⟩ := balanced_number hc.1 hT m3
    rw [hW',show m+4-1-3 = m+4-4 by omega] at e1 e2 e3
    refine ⟨T,z,hT,by omega,R₁,r1,R₂,r2,R₃,r3,?_⟩
    rw [← e1,← e2,← e3]
    rw [show m+4-1 = m+3 by omega,pow_add] at e
    rw [Nat.add_sub_cancel]
    omega

end Three
end FiniteMath.Verification.CubeSectionSteps
end
