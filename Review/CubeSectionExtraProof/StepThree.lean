module

public import Review.CubeSectionExtraProof.StepFibres
public import Review.CubeSectionExtraProof.StepReduce

@[expose] public section
/-!
# Three directions

Outside a quadratic number of sizes a dense space of codimension two has exactly three nonzero
classes. They come from two basis directions and their sum.
-/
noncomputable section
namespace FiniteMath.Verification.CubeSectionSteps
open Finset Module
open CubeSections.Signs (points Chart tie Sign common marks)
open scoped Classical

variable {n : ℕ} {U W : Submodule ℝ (Fin n → ℝ)}

/-! ## Marks as functions on the quotient -/

section Marks
variable {I : Type} [Fintype I] (g : I → Fin n) (J : I → Set (Fin n × ℝ))

/-- The bits forced at a point of the quotient. -/
def Marks (d : Quo U W) : Finset I :=
  univ.filter fun i => ∃ p ∈ J i, ∃ l, Difference U W p.1 (g i) p.2 l ∧ l d ≠ 0

variable {g J}

lemma marks_eq (h : ∀ i, ∀ p ∈ J i, Tied W p.1 (g i) p.2) (u : U) :
    marks g J u.1 = Marks g J (toQuo U W u) := by
  ext i
  simp only [marks,Marks,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨p,hp,hn⟩
    obtain ⟨l,hl⟩ := exists_difference (U := U) (h i p hp)
    refine ⟨p,hp,l,hl,?_⟩
    rw [hl.2]
    simpa using hn
  · rintro ⟨p,hp,l,hl,hn⟩
    refine ⟨p,hp,?_⟩
    rw [hl.2] at hn
    simpa using hn

lemma marks_sub {d e : Quo U W} (h : ∀ l ∈ differences U W, l d ≠ 0 → l e ≠ 0) :
    Marks g J d ⊆ Marks g J e := by
  intro i hi
  obtain ⟨_,p,hp,l,hl,hn⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,p,hp,l,hl,h l ⟨_,_,_,hl⟩ hn⟩

lemma marks_zero : Marks g J (0 : Quo U W) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨_,p,_,l,_,hn⟩ := mem_filter.mp hi
  exact hn (map_zero l)

lemma marks_neg (d : Quo U W) : Marks g J (-d) = Marks g J d := by
  apply Subset.antisymm <;> apply marks_sub <;> intro l _ h <;> simpa using h

/-- If the sum and the difference of two images are images, no bit is forced at both, and the bits
forced at the sum or at the difference are those forced at one of the two. -/
lemma marks_add {a b : Quo U W} (ha : a ∈ images U W) (hb : b ∈ images U W)
    (hs : a + b ∈ images U W) (ht : a - b ∈ images U W) :
    #(Marks g J (a+b)) = #(Marks g J a) + #(Marks g J b) ∧
    #(Marks g J (a-b)) = #(Marks g J a) + #(Marks g J b) := by
  have one (l) (hl : l ∈ differences U W) : l a = 0 ∨ l b = 0 := by
    have h1 := difference_values hl ha
    have h2 := difference_values hl hb
    have h3 := difference_values hl hs
    have h4 := difference_values hl ht
    rw [map_add] at h3
    rw [map_sub] at h4
    rcases h1 with h1|h1|h1
    · exact .inl h1
    all_goals
      rcases h2 with h2|h2|h2
      · exact .inr h2
      all_goals
        exfalso
        rw [h1,h2] at h3 h4
        first
          | (norm_num at h3; done)
          | norm_num at h4
  have disj : Disjoint (Marks g J a) (Marks g J b) := by
    rw [disjoint_left]
    intro i hi hi'
    obtain ⟨_,p,_,l,hl,hn⟩ := mem_filter.mp hi
    obtain ⟨_,q,_,m,hm,hn'⟩ := mem_filter.mp hi'
    have l0 := (one l ⟨_,_,_,hl⟩).resolve_left hn
    have m0 := (one m ⟨_,_,_,hm⟩).resolve_right hn'
    -- the difference of the two tests is a difference of tied coordinates
    have sq := CubeSections.Signs.Sign.sq hm.1.1
    have td : Tied W p.1 q.1 (p.2*q.2) := by
      refine ⟨CubeSections.Signs.Sign.mul hl.1.1 hm.1.1,fun w hw => ?_⟩
      rw [hl.1.2 w hw,hm.1.2 w hw]
      linear_combination (-p.2 * w (g i)) * sq
    obtain ⟨v,hv⟩ := exists_difference (U := U) td
    have ev (d : Quo U W) : v d = l d - p.2*q.2*m d := by
      obtain ⟨u,rfl⟩ := Submodule.mkQ_surjective _ d
      change v (toQuo U W u) = l (toQuo U W u) - p.2*q.2*m (toQuo U W u)
      rw [hv.2,hl.2,hm.2]
      linear_combination (-p.2 * u.1 (g i)) * sq
    have pn := CubeSections.Signs.Sign.ne_zero (CubeSections.Signs.Sign.mul hl.1.1 hm.1.1)
    rcases one v ⟨_,_,_,hv⟩ with k|k
    · rw [ev,m0,mul_zero,sub_zero] at k
      exact hn k
    · rw [ev,l0,zero_sub,neg_eq_zero] at k
      exact (mul_ne_zero pn hn') k
  have uni {c : Quo U W} (h1 : ∀ l : Dual ℝ (Quo U W), l a = 0 → (l c = 0 ↔ l b = 0))
      (h2 : ∀ l : Dual ℝ (Quo U W), l b = 0 → (l c = 0 ↔ l a = 0)) :
      Marks g J c = Marks g J a ∪ Marks g J b := by
    apply Subset.antisymm
    · intro i hi
      obtain ⟨_,p,hp,l,hl,hn⟩ := mem_filter.mp hi
      rcases one l ⟨_,_,_,hl⟩ with k|k
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,p,hp,l,hl,fun e => hn ((h1 l k).mpr e)⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,p,hp,l,hl,fun e => hn ((h2 l k).mpr e)⟩)
    · apply union_subset <;> apply marks_sub <;> intro l hl hn
      · have k := (one l hl).resolve_left hn
        exact fun e => hn ((h2 l k).mp e)
      · have k := (one l hl).resolve_right hn
        exact fun e => hn ((h1 l k).mp e)
  constructor
  · rw [uni (fun l h => by rw [map_add,h,zero_add]) (fun l h => by rw [map_add,h,add_zero]),
      card_union_of_disjoint disj]
  · rw [uni (fun l h => by rw [map_sub,h,zero_sub,neg_eq_zero])
      (fun l h => by rw [map_sub,h,sub_zero]),card_union_of_disjoint disj]

end Marks

/-! ## The description by two forms -/

/-- Two forms that separate the points, and three images. -/
structure Shape (U W : Submodule ℝ (Fin n → ℝ)) (x y : Dual ℝ (Quo U W)) (d₁ d₂ d₃ : Quo U W) :
    Prop where
  left : x ∈ differences U W
  right : y ∈ differences U W ∨ -y ∈ differences U W
  inj : ∀ d, x d = 0 → y d = 0 → d = 0
  mem : d₁ ∈ images U W ∧ d₂ ∈ images U W ∧ d₃ ∈ images U W
  first : x d₁ = 2 ∧ y d₁ = 0
  second : x d₂ = 0 ∧ y d₂ = 2
  third : x d₃ = 2 ∧ y d₃ = 2
  absent : ∀ d ∈ images U W, ¬(x d = 2 ∧ y d = -2)

section
variable {x y : Dual ℝ (Quo U W)} {d₁ d₂ d₃ : Quo U W}

lemma Shape.eq (h : Shape U W x y d₁ d₂ d₃) {d e : Quo U W} (hx : x d = x e) (hy : y d = y e) :
    d = e := sub_eq_zero.mp (h.inj _ (by rw [map_sub,hx,sub_self]) (by rw [map_sub,hy,sub_self]))

lemma Shape.values (h : Shape U W x y d₁ d₂ d₃) {d : Quo U W} (hd : d ∈ images U W) :
    (x d = 0 ∨ x d = 2 ∨ x d = -2) ∧ (y d = 0 ∨ y d = 2 ∨ y d = -2) := by
  refine ⟨difference_values h.left hd,?_⟩
  rcases h.right with k|k
  · exact difference_values k hd
  · have := difference_values k hd
    rw [LinearMap.neg_apply] at this
    rcases this with k|k|k
    · left; linarith
    · right; right; linarith
    · right; left; linarith

theorem Shape.directions (h : Shape U W x y d₁ d₂ d₃) (h0 : 0 ∈ images U W) :
    Directions U W x y d₁ d₂ d₃ := by
  obtain ⟨x₁,y₁⟩ := h.first
  obtain ⟨x₂,y₂⟩ := h.second
  obtain ⟨x₃,y₃⟩ := h.third
  have write (l : Dual ℝ (Quo U W)) : l = (l d₁/2) • x + (l d₂/2) • y := by
    refine LinearMap.ext fun d => ?_
    have : d = (x d/2) • d₁ + (y d/2) • d₂ := by
      apply h.eq
      · simp only [map_add,map_smul,smul_eq_mul,x₁,x₂]; ring
      · simp only [map_add,map_smul,smul_eq_mul,y₁,y₂]; ring
    conv_lhs => rw [this]
    simp only [map_add,map_smul,smul_eq_mul,LinearMap.add_apply,LinearMap.smul_apply]
    ring
  refine ⟨?_,?_,?_,h.first,h.second,h.third,?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t e
    have a := LinearMap.congr_fun e d₁
    have b := LinearMap.congr_fun e d₂
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply,
      x₁,y₁,x₂,y₂] at a b
    constructor <;> linarith
  · rw [eq_top_iff]
    exact fun l _ => Submodule.mem_span_pair.mpr ⟨_,_,(write l).symm⟩
  · apply Set.Subset.antisymm
    · intro d hd
      have a := h.absent d hd
      have b := h.absent _ (images_neg hd)
      rw [map_neg,map_neg] at b
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      obtain ⟨p,q⟩ := h.values hd
      rcases p with p|p|p <;> rcases q with q|q|q
      · exact .inl (h.inj d p q)
      · exact .inr (.inr (.inr (.inl (h.eq (by rw [p,x₂]) (by rw [q,y₂])))))
      · exact .inr (.inr (.inr (.inr (.inl
          (h.eq (by rw [p,map_neg,x₂,neg_zero]) (by rw [q,map_neg,y₂]))))))
      · exact .inr (.inl (h.eq (by rw [p,x₁]) (by rw [q,y₁])))
      · exact .inr (.inr (.inr (.inr (.inr (.inl (h.eq (by rw [p,x₃]) (by rw [q,y₃])))))))
      · exact (a ⟨p,q⟩).elim
      · exact .inr (.inr (.inl (h.eq (by rw [p,map_neg,x₁]) (by rw [q,map_neg,y₁,neg_zero]))))
      · exact (b ⟨by rw [p]; norm_num,by rw [q]⟩).elim
      · exact .inr (.inr (.inr (.inr (.inr (.inr
          (h.eq (by rw [p,map_neg,x₃]) (by rw [q,map_neg,y₃])))))))
    · rintro d (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      exacts [h0,h.mem.1,images_neg h.mem.1,h.mem.2.1,images_neg h.mem.2.1,h.mem.2.2,
        images_neg h.mem.2.2]
  · intro l hl
    have a := difference_values hl h.mem.1
    have b := difference_values hl h.mem.2.1
    have c := difference_values hl h.mem.2.2
    have w := write l
    have e : l d₃ = l d₁ + l d₂ := by
      conv_lhs => rw [w]
      simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,x₃,y₃]
      ring
    rw [e] at c
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rcases a with a|a|a <;> rcases b with b|b|b <;> rw [a,b] at w c
    · left; rw [w]; simp
    · right; right; right; left; rw [w]; norm_num
    · right; right; right; right; left; rw [w]; module
    · right; left; rw [w]; norm_num
    · exfalso; norm_num at c
    · right; right; right; right; right; left; rw [w]; module
    · right; right; left; rw [w]; module
    · right; right; right; right; right; right; rw [w]; module
    · exfalso; norm_num at c

theorem Shape.classes (h : Shape U W x y d₁ d₂ d₃) (h0 : 0 ∈ images U W) :
    {c ∈ classOf U W '' images U W | c.Nonempty}.ncard = 3 := by
  obtain ⟨x₁,y₁⟩ := h.first
  obtain ⟨x₂,y₂⟩ := h.second
  obtain ⟨x₃,y₃⟩ := h.third
  have two : (2:ℝ) ≠ 0 := two_ne_zero
  have neg (d : Quo U W) : classOf U W (-d) = classOf U W d := by
    ext l; simp [classOf]
  have zero : classOf U W 0 = ∅ := by
    ext l; simp [classOf]
  -- a form that vanishes exactly where `y` does
  obtain ⟨y',hy',iff⟩ : ∃ y' ∈ differences U W, ∀ d, y' d = 0 ↔ y d = 0 := by
    rcases h.right with k|k
    · exact ⟨y,k,fun _ => Iff.rfl⟩
    · exact ⟨-y,k,fun _ => by simp⟩
  have mx (d) : x ∈ classOf U W d ↔ x d ≠ 0 := and_iff_right h.left
  have my (d) : y' ∈ classOf U W d ↔ y d ≠ 0 :=
    (and_iff_right hy').trans (not_congr (iff d))
  have ne₁₂ : classOf U W d₁ ≠ classOf U W d₂ := fun e =>
    ((mx d₂).mp (e ▸ (mx d₁).mpr (by rw [x₁]; exact two))) x₂
  have ne₁₃ : classOf U W d₁ ≠ classOf U W d₃ := fun e =>
    ((my d₁).mp (e ▸ (my d₃).mpr (by rw [y₃]; exact two))) y₁
  have ne₂₃ : classOf U W d₂ ≠ classOf U W d₃ := fun e =>
    ((mx d₂).mp (e ▸ (mx d₃).mpr (by rw [x₃]; exact two))) x₂
  rw [Set.ncard_eq_three]
  refine ⟨_,_,_,ne₁₂,ne₁₃,ne₂₃,?_⟩
  ext c
  constructor
  · rintro ⟨⟨d,hd,rfl⟩,hc⟩
    rw [(h.directions h0).images_eq] at hd
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hd ⊢
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [zero] at hc; exact (Set.not_nonempty_empty hc).elim
    all_goals simp [neg]
  · rintro (rfl|rfl|rfl)
    · exact ⟨⟨_,h.mem.1,rfl⟩,x,(mx _).mpr (by rw [x₁]; exact two)⟩
    · exact ⟨⟨_,h.mem.2.1,rfl⟩,y',(my _).mpr (by rw [y₂]; exact two)⟩
    · exact ⟨⟨_,h.mem.2.2,rfl⟩,x,(mx _).mpr (by rw [x₃]; exact two)⟩

end

/-! ## Finding the forms -/

theorem find_shape (hc : CutOut U W) (rank : finrank ℝ (Quo U W) ≤ 2) {I : Type} [Fintype I]
    {g : I → Fin n} {J : I → Set (Fin n × ℝ)} {L : Finset ℕ}
    (hL : ∀ l ∈ L, ∃ d ∈ images U W, #(Marks g J d) = l)
    (many : ∀ i ≤ Fintype.card I, ∀ j ≤ Fintype.card I, ¬L ⊆ {0,i,j,i+j}) :
    finrank ℝ (Quo U W) = 2 ∧ ∃ x y d₁ d₂ d₃, Shape U W x y d₁ d₂ d₃ := by
  let φ : Quo U W → ℕ := fun d => #(Marks g J d)
  have bd (d) : φ d ≤ Fintype.card I := card_le_univ _
  have φ0 : φ 0 = 0 := by simp only [φ,marks_zero,card_empty]
  have φn (d) : φ (-d) = φ d := by simp only [φ,marks_neg]
  -- a nonzero difference
  have : ∃ x ∈ differences U W, x ≠ 0 := by
    by_contra! hn
    refine many 0 (Nat.zero_le _) 0 (Nat.zero_le _) fun l hl => ?_
    obtain ⟨d,_,rfl⟩ := hL l hl
    have : d = 0 := separate hc fun l hl => by rw [hn l hl]; rfl
    rw [this]
    change φ 0 ∈ _
    simp [φ0]
  obtain ⟨x,hx,x0⟩ := this
  obtain ⟨u,hu⟩ : ∃ u, x u ≠ 0 := by
    by_contra! hn
    exact x0 (LinearMap.ext hn)
  -- a difference that is not a multiple of it
  have : ∃ y ∈ differences U W, ∃ v, x v = 0 ∧ y v ≠ 0 := by
    by_contra! hn
    have inj (d) (hd : x d = 0) : d = 0 := separate hc fun l hl => hn l hl d hd
    by_cases he : ∃ e ∈ images U W, x e ≠ 0
    · obtain ⟨e,he,hxe⟩ := he
      refine many (φ e) (bd e) 0 (Nat.zero_le _) fun l hl => ?_
      obtain ⟨d,hd,rfl⟩ := hL l hl
      change φ d ∈ _
      have ve := (difference_values hx he).resolve_left hxe
      rcases difference_values hx hd with k|k
      · rw [inj d k,φ0]; simp
      · have : x d = x e ∨ x d = -x e := by
          rcases k with k|k <;> rcases ve with v|v <;> rw [k,v] <;> norm_num
        rcases this with k|k
        · rw [sub_eq_zero.mp (inj (d-e) (by rw [map_sub,k,sub_self]))]; simp
        · rw [eq_neg_of_add_eq_zero_left (inj (d+e) (by rw [map_add,k,neg_add_cancel])),φn]; simp
    · push Not at he
      refine many 0 (Nat.zero_le _) 0 (Nat.zero_le _) fun l hl => ?_
      obtain ⟨d,hd,rfl⟩ := hL l hl
      change φ d ∈ _
      rw [inj d (he d hd),φ0]; simp
  obtain ⟨y,hy,v,xv,yv⟩ := this
  have surj : Function.Surjective (x.prod y) := by
    rintro ⟨s,t⟩
    refine ⟨(s/x u) • u + ((t - s/x u*y u)/y v) • v,Prod.ext ?_ ?_⟩
    · change x _ = s
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,xv]
      field_simp
      ring
    · change y _ = t
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      field_simp
      ring
  have r2 : finrank ℝ (Quo U W) = 2 := by
    refine le_antisymm rank ?_
    have := LinearMap.finrank_le_finrank_of_surjective surj
    rwa [finrank_prod,finrank_self] at this
  refine ⟨r2,?_⟩
  have inj' := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := x.prod y)
    (by rw [r2,finrank_prod,finrank_self])).mpr surj
  have eq {d e : Quo U W} (h1 : x d = x e) (h2 : y d = y e) : d = e := inj' (Prod.ext h1 h2)
  have inj (d) (h1 : x d = 0) (h2 : y d = 0) : d = 0 := eq (by rw [h1,map_zero]) (by rw [h2,map_zero])
  -- the four possible nonzero images up to sign
  have cover (l) (hl : l ∈ L) : l = 0 ∨ ∃ d ∈ images U W, φ d = l ∧ ((x d = 2 ∧ y d = 0) ∨
      (x d = 0 ∧ y d = 2) ∨ (x d = 2 ∧ y d = 2) ∨ (x d = 2 ∧ y d = -2)) := by
    obtain ⟨d,hd,rfl⟩ := hL l hl
    change φ d = 0 ∨ ∃ e ∈ images U W, φ e = φ d ∧ _
    have p := difference_values hx hd
    have q := difference_values hy hd
    rcases p with p|p|p <;> rcases q with q|q|q
    · left; rw [inj d p q,φ0]
    · exact .inr ⟨d,hd,rfl,.inr (.inl ⟨p,q⟩)⟩
    · exact .inr ⟨-d,images_neg hd,φn d,.inr (.inl (by simp [p,q]))⟩
    · exact .inr ⟨d,hd,rfl,.inl ⟨p,q⟩⟩
    · exact .inr ⟨d,hd,rfl,.inr (.inr (.inl ⟨p,q⟩))⟩
    · exact .inr ⟨d,hd,rfl,.inr (.inr (.inr ⟨p,q⟩))⟩
    · exact .inr ⟨-d,images_neg hd,φn d,.inl (by simp [p,q])⟩
    · exact .inr ⟨-d,images_neg hd,φn d,.inr (.inr (.inr (by simp [p,q])))⟩
    · exact .inr ⟨-d,images_neg hd,φn d,.inr (.inr (.inl (by simp [p,q])))⟩
  let At (s t : ℝ) : Prop := ∃ d ∈ images U W, x d = s ∧ y d = t
  have same {s t : ℝ} {d e : Quo U W} (hd : x d = s ∧ y d = t) (he : x e = s ∧ y e = t) : d = e :=
    eq (hd.1.trans he.1.symm) (hd.2.trans he.2.symm)
  -- both diagonal images force the same bits if one of the axes occurs
  have diag {s t c : Quo U W} (k : ∀ l : Dual ℝ (Quo U W), l s + l t = 2*l c ∨ l s - l t = 2*l c)
      (hs : s ∈ images U W) (ht : t ∈ images U W) (hc : c ∈ images U W) : φ s = φ t := by
    have key (l) (hl : l ∈ differences U W) : l s ≠ 0 ↔ l t ≠ 0 := by
      have h1 := difference_values hl hs
      have h2 := difference_values hl ht
      have h3 := difference_values hl hc
      have h4 := k l
      rcases h1 with h1|h1|h1 <;> rcases h2 with h2|h2|h2 <;> rw [h1,h2] <;> norm_num <;>
        rw [h1,h2] at h4 <;> rcases h3 with h3|h3|h3 <;> rw [h3] at h4 <;> norm_num at h4
    have : Marks g J s = Marks g J t := Subset.antisymm (marks_sub fun l hl => (key l hl).mp)
      (marks_sub fun l hl => (key l hl).mpr)
    simp only [φ,this]
  -- the number of forced bits at each of the four points, zero for a point that does not occur
  let pt (s t : ℝ) : ℕ := if h : At s t then φ h.choose else 0
  have pt_le (s t) : pt s t ≤ Fintype.card I := by
    unfold pt; split; exacts [bd _,Nat.zero_le _]
  have pt_eq {s t : ℝ} {d} (hd : d ∈ images U W) (v : x d = s ∧ y d = t) : φ d = pt s t := by
    have h : At s t := ⟨d,hd,v⟩
    unfold pt
    rw [dite_eq_left h,same v h.choose_spec.2]
  have pt_no {s t : ℝ} (h : ¬At s t) : pt s t = 0 := by
    unfold pt; rw [dite_eq_right h]
  have bad (i j : ℕ) (hi : i ≤ Fintype.card I) (hj : j ≤ Fintype.card I)
      (h : ∀ l, l = 0 ∨ l = pt 2 0 ∨ l = pt 0 2 ∨ l = pt 2 2 ∨ l = pt 2 (-2) →
        l = 0 ∨ l = i ∨ l = j ∨ l = i+j) : False := by
    refine many i hi j hj fun l hl => ?_
    simp only [mem_insert,mem_singleton]
    apply h
    rcases cover l hl with k|⟨d,hd,rfl,k|k|k|k⟩
    · exact .inl k
    · exact .inr (.inl (pt_eq hd k))
    · exact .inr (.inr (.inl (pt_eq hd k)))
    · exact .inr (.inr (.inr (.inl (pt_eq hd k))))
    · exact .inr (.inr (.inr (.inr (pt_eq hd k))))
  by_cases hs : At 2 2
  · by_cases ht : At 2 (-2)
    · exfalso
      obtain ⟨s,hs,vs⟩ := hs
      obtain ⟨t,ht,vt⟩ := ht
      by_cases ha : At 2 0
      · obtain ⟨a,ha,va⟩ := ha
        by_cases hb : At 0 2
        · -- all four occur
          obtain ⟨b,hb,vb⟩ := hb
          have es : s = a + b := eq (by rw [map_add,va.1,vb.1,vs.1]; norm_num)
            (by rw [map_add,va.2,vb.2,vs.2]; norm_num)
          have et : t = a - b := eq (by rw [map_sub,va.1,vb.1,vt.1]; norm_num)
            (by rw [map_sub,va.2,vb.2,vt.2]; norm_num)
          obtain ⟨m1,m2⟩ := marks_add (g := g) (J := J) ha hb (es ▸ hs) (et ▸ ht)
          rw [← es] at m1
          rw [← et] at m2
          change φ s = φ a + φ b at m1
          change φ t = φ a + φ b at m2
          rw [pt_eq ha va,pt_eq hb vb,pt_eq hs vs] at m1
          rw [pt_eq ha va,pt_eq hb vb,pt_eq ht vt] at m2
          exact bad _ _ (pt_le 2 0) (pt_le 0 2) (by intro l _; omega)
        · have e : s + t = (2:ℝ) • a := eq (by rw [map_add,map_smul,va.1,vs.1,vt.1]; norm_num)
            (by rw [map_add,map_smul,va.2,vs.2,vt.2]; norm_num)
          have m := diag (c := a) (fun l => .inl (by rw [← map_add,e,map_smul,smul_eq_mul])) hs ht ha
          rw [pt_eq hs vs,pt_eq ht vt] at m
          have := pt_no hb
          exact bad _ _ (pt_le 2 0) (pt_le 2 2) (by intro l _; omega)
      · have na := pt_no ha
        by_cases hb : At 0 2
        · obtain ⟨b,hb,vb⟩ := hb
          have e : s - t = (2:ℝ) • b := eq (by rw [map_sub,map_smul,vb.1,vs.1,vt.1]; norm_num)
            (by rw [map_sub,map_smul,vb.2,vs.2,vt.2]; norm_num)
          have m := diag (c := b) (fun l => .inr (by rw [← map_sub,e,map_smul,smul_eq_mul])) hs ht hb
          rw [pt_eq hs vs,pt_eq ht vt] at m
          exact bad _ _ (pt_le 0 2) (pt_le 2 2) (by intro l _; omega)
        · have := pt_no hb
          exact bad _ _ (pt_le 2 2) (pt_le 2 (-2)) (by intro l _; omega)
    · have nt := pt_no ht
      by_cases ha : At 2 0
      swap
      · have := pt_no ha
        exact (bad _ _ (pt_le 0 2) (pt_le 2 2) (by intro l _; omega)).elim
      by_cases hb : At 0 2
      swap
      · have := pt_no hb
        exact (bad _ _ (pt_le 2 0) (pt_le 2 2) (by intro l _; omega)).elim
      obtain ⟨a,ha,va⟩ := ha
      obtain ⟨b,hb,vb⟩ := hb
      obtain ⟨s,hs,vs⟩ := hs
      exact ⟨x,y,a,b,s,hx,.inl hy,inj,⟨ha,hb,hs⟩,va,vb,vs,fun d hd k => ht ⟨d,hd,k⟩⟩
  · have ns := pt_no hs
    by_cases ha : At 2 0
    swap
    · have := pt_no ha
      exact (bad _ _ (pt_le 0 2) (pt_le 2 (-2)) (by intro l _; omega)).elim
    by_cases hb : At 0 2
    swap
    · have := pt_no hb
      exact (bad _ _ (pt_le 2 0) (pt_le 2 (-2)) (by intro l _; omega)).elim
    by_cases ht : At 2 (-2)
    swap
    · have := pt_no ht
      exact (bad _ _ (pt_le 2 0) (pt_le 0 2) (by intro l _; omega)).elim
    -- change the sign of `y`
    obtain ⟨a,ha,va⟩ := ha
    obtain ⟨b,hb,vb⟩ := hb
    obtain ⟨t,ht,vt⟩ := ht
    refine ⟨x,-y,a,-b,t,hx,.inr (by rwa [neg_neg]),fun d h1 h2 => inj d h1 (by simpa using h2),
      ⟨ha,images_neg hb,ht⟩,?_,?_,?_,fun d hd k => hs ⟨d,hd,k.1,by simpa using k.2⟩⟩
    · exact ⟨va.1,by simp [va.2]⟩
    · exact ⟨by simp [vb.1],by simp [vb.2]⟩
    · exact ⟨vt.1,by simp [vt.2]⟩

/-! ## The lemma -/

theorem three_directions {α : ℝ} (lo : 1/8 < α) : ∃ C, ∀ k ≥ 1, ∃ E : Finset ℕ,
    #E ≤ C * k^2 ∧ ∀ a ∈ sizes k, α * 2^k ≤ a → a ∉ E →
    ∀ (n : ℕ) (U : Submodule ℝ (Fin n → ℝ)), finrank ℝ U = k + 1 → (signs U).ncard = 2 * a →
    ∃ W, CutOut U W ∧ finrank ℝ W + 1 = k ∧ 4 * α * 2^(k-1) ≤ (signs W).ncard ∧
      {c ∈ classOf U W '' images U W | c.Nonempty}.ncard = 3 ∧
      ∃ x y d₁ d₂ d₃, Directions U W x y d₁ d₂ d₃ := by
  obtain ⟨ε,he,gap⟩ := CubeSections.Signs.density_gap (show 1/2 < 4*α by linarith)
  obtain ⟨r,h1⟩ := pow_unbounded_of_one_lt (8 + 4/ε + 1/(α-1/8)) (by norm_num : (1:ℝ) < 2)
  have p1 : 0 < 4/ε := by positivity
  have p2 : 0 < 1/(α-1/8) := one_div_pos.mpr (by linarith)
  have r1 : 8 < 2^r := by
    have : (8:ℝ) < 2^r := by linarith
    exact_mod_cast this
  have r2 : 4 < ε*2^r := by
    have : 4/ε < 2^r := by linarith
    rwa [div_lt_iff₀ he,mul_comm] at this
  have r3 : 1 < (α-1/8)*2^r := by
    have : 1/(α-1/8) < 2^r := by linarith
    rwa [div_lt_iff₀ (by linarith),mul_comm] at this
  obtain ⟨H,red⟩ := CubeSections.Signs.reduce_all r1
  refine ⟨9*((H+1)*(2^H+1)^4),fun k hk =>
    ⟨(CubeSections.Signs.short3 (k+1) H).image (·/2),?_,?_⟩⟩
  · refine (card_image_le.trans (CubeSections.Signs.short3_card _ _)).trans ?_
    have : (k+1+1)^2 ≤ 9*k^2 := by nlinarith
    calc _ ≤ (H+1)*(2^H+1)^4*(9*k^2) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  intro a _ ha hE n U hU hN
  have hN' : (points U 0).ncard = 2*a := by rw [← signs_card,hN]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  have pm : (0:ℝ) < 2^m := by positivity
  have pr : (0:ℝ) < 2^r := by positivity
  rw [pow_succ] at ha
  have big : 2^finrank ℝ U ≤ 8*(points U 0).ncard := by
    rw [hU,hN',pow_succ,pow_succ]
    have : (2:ℝ)^m*2*2 ≤ 8*(2*a) := by nlinarith
    exact_mod_cast this
  obtain ⟨I,_,g,J,sg,card,dense,a₀,ha₀,L,w,hw,sum,hL⟩ := red big
  let W := common U g J
  have mem {u} : u ∈ W ↔ u ∈ U ∧ ∀ i, ∀ p ∈ J i, tie p.1 (g i) p.2 u = 0 :=
    CubeSections.Signs.mem_common
  have hWU : W ≤ U := fun u hu => (mem.mp hu).1
  have td (i) (p) (hp : p ∈ J i) : Tied W p.1 (g i) p.2 := by
    refine ⟨sg i p hp,fun w hw => ?_⟩
    have := (mem.mp hw).2 i p hp
    rw [CubeSections.Signs.tie_apply] at this
    linarith
  have hc : CutOut U W := by
    refine ⟨hWU,fun u hu h => mem.mpr ⟨hu,fun i p hp => ?_⟩⟩
    rw [CubeSections.Signs.tie_apply,h _ _ _ (td i p hp),sub_self]
  have dens : (2:ℝ)^r*(2*a) ≤ 2^r*(points W 0).ncard + 4*2^m := by
    rw [hN',hU,pow_succ,pow_succ] at dense
    have : (2:ℝ)^r*((2*a:ℕ):ℝ) ≤ 2^r*(points W 0).ncard + 2^m*2*2 := by exact_mod_cast dense
    push_cast at this
    linarith
  -- the codimension is at most two
  have rank : finrank ℝ (Quo U W) ≤ 2 := by
    have q := quo_rank hWU
    have top : (points W 0).ncard ≤ 2^finrank ℝ W := by
      obtain ⟨c⟩ := CubeSections.Signs.exists_chart W
      rw [c.size,← c.card_univ']
      exact CubeSections.solutions_le _ _ _
    have low : (2:ℝ)^(m+2) < 2^(finrank ℝ W+3) := by
      have top : ((points W 0).ncard:ℝ) ≤ 2^finrank ℝ W := by exact_mod_cast top
      have : (2:ℝ)^r*(4*2^m) < 2^r*(8*(points W 0).ncard) := by nlinarith
      have := lt_of_mul_lt_mul_left this pr.le
      rw [pow_add,pow_add]
      linarith
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp low
    omega
  have hL' (l) (hl : l ∈ L) : ∃ d ∈ images U W, #(Marks g J d) = l := by
    obtain ⟨u,hu,e⟩ := hL l hl
    have uU : u ∈ U := CubeSections.Signs.points_mem hu
    refine ⟨toQuo U W ⟨u,uU⟩,⟨⟨u,uU⟩,hu.2,rfl⟩,?_⟩
    rw [← marks_eq td ⟨u,uU⟩,e]
  obtain ⟨r2',x,y,d₁,d₂,d₃,sh⟩ := find_shape hc rank hL' (by
    intro i hi j hj sub
    apply hE
    refine mem_image.mpr ⟨2*a,?_,by omega⟩
    rw [← hU]
    exact CubeSections.Signs.mem_short3 ha₀ hw (hN'.symm.trans sum) (card ▸ hi) (card ▸ hj) sub)
  have hW : finrank ℝ W = m := by have := quo_rank hWU; omega
  have pos : (4*α-ε)*2^finrank ℝ W < (points W 0).ncard := by
    rw [hW]
    have : (2:ℝ)^r*((4*α-ε)*2^m) < 2^r*(points W 0).ncard := by nlinarith
    exact lt_of_mul_lt_mul_left this pr.le
  have low := gap W pos
  rw [hW] at low
  have h0 : 0 ∈ images U W := by
    have : (0:ℝ) < (points W 0).ncard := lt_of_lt_of_le (by nlinarith) low
    have : 0 < (points W 0).ncard := by exact_mod_cast this
    obtain ⟨u,hu⟩ := (Set.ncard_pos (CubeSections.Signs.finite_points W 0)).mp this
    have uW : u ∈ W := CubeSections.Signs.points_mem hu
    refine ⟨⟨u,hWU uW⟩,hu.2,?_⟩
    rw [← map_zero (toQuo U W),toQuo_eq]
    simpa using uW
  exact ⟨W,hc,by omega,by rwa [signs_card],sh.classes h0,x,y,d₁,d₂,d₃,sh.directions h0⟩

end FiniteMath.Verification.CubeSectionSteps
end
