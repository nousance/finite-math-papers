module

public import Review.CubeSectionExtraProof.StepStatement
public import Review.CubeSectionExtraProof.Shapes

@[expose] public section
/-!
# Sets of tied coordinates and charts

The free and the balanced case of the statement file correspond to the two shapes of a chart, and
the forced sets of tied coordinates correspond to the forced indices of the chart.
-/
noncomputable section
namespace FiniteMath.Verification.CubeSectionSteps
open Finset Module
open CubeSections.Signs (points Chart tie Pure supp Sign Axis)
open scoped Classical

variable {n : ℕ} {U W : Submodule ℝ (Fin n → ℝ)}

lemma signs_card (U : Submodule ℝ (Fin n → ℝ)) : (signs U).ncard = (points U 0).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext u
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨by simp,hu⟩
  · rintro ⟨hu,hs⟩
    exact ⟨⟨u,by simpa using hu⟩,hs,rfl⟩

lemma toQuo_eq (u v : U) : toQuo U W u = toQuo U W v ↔ u.1 - v.1 ∈ W := by
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  rfl

lemma number_eq (h : W ≤ U) (v : U) : number U W (toQuo U W v) = (points W v.1).ncard := by
  unfold number
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext u
  constructor
  · rintro ⟨u,⟨hs,he⟩,rfl⟩
    exact ⟨(toQuo_eq _ _).mp he,hs⟩
  · rintro ⟨hw,hs⟩
    have hu : u ∈ U := by simpa using U.add_mem (h hw) v.2
    exact ⟨⟨u,hu⟩,⟨hs,(toQuo_eq _ _).mpr hw⟩,rfl⟩

lemma exists_difference {i j : Fin n} {e : ℝ} (h : Tied W i j e) : ∃ l, Difference U W i j e l := by
  refine ⟨(W.submoduleOf U).liftQ ((tie i j e).domRestrict U) ?_,h,fun u => ?_⟩
  · intro u hu
    have : u.1 ∈ W := hu
    simp [h.2 _ this]
  · simp

/-- Forced sets in terms of a sign vector. -/
lemma forced_vector (v : U) (i : Fin n) : Forced U W (toQuo U W v) i ↔
    ∃ j k e f g, Tied W j i f ∧ Tied W k i g ∧ Tied W j k e ∧ v.1 j ≠ e * v.1 k := by
  constructor
  · rintro ⟨j,k,e,f,g,l,h1,h2,h3,h4⟩
    refine ⟨j,k,e,f,g,h1,h2,h3.1,fun h => h4 ?_⟩
    rw [h3.2,h,sub_self]
  · rintro ⟨j,k,e,f,g,h1,h2,h3,h4⟩
    obtain ⟨l,hl⟩ := exists_difference (U := U) h3
    exact ⟨j,k,e,f,g,l,h1,h2,hl,by rw [hl.2]; exact sub_ne_zero.mpr h4⟩

/-! ## Charts -/

/-- A chart from an isomorphism given by coordinates. -/
def ofEquiv {I : Type} [Fintype I] (coord : I → Fin n) (e : W ≃ₗ[ℝ] (I → ℝ))
    (he : ∀ (w : W) (i : I), e w i = w.val (coord i)) (hc : Fintype.card I = finrank ℝ W) :
    Chart W :=
  have back (y : I → ℝ) (j : Fin n) :
      (e.symm y).val j = ∑ i, (e.symm (Pi.single i 1)).val j * y i := by
    have hy : y = ∑ i, y i • (Pi.single i (1:ℝ) : I → ℝ) := by
      ext l
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hy,map_sum]
    simp only [map_smul,Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul]
    exact sum_congr rfl fun i _ => mul_comm _ _
  { I := I
    coord := coord
    A := fun j i => (e.symm (Pi.single i 1)).val j
    card := hc
    rep := fun w hw j => by
      have h := back (e ⟨w,hw⟩) j
      rw [e.symm_apply_apply] at h
      exact h.trans (sum_congr rfl fun i _ => by rw [he])
    lift := fun y => by
      have h : (fun j => ∑ i, (e.symm (Pi.single i 1)).val j * y i) = (e.symm y).val :=
        funext fun j => (back y j).symm
      rw [h]
      exact (e.symm y).property
    unit := fun i l => by
      rw [← he,e.apply_symm_apply,Pi.single_apply]
      by_cases h : i = l
      · simp [h]
      · simp [h,Ne.symm h] }

lemma equiv_of {T : Finset (Fin n)} (hc : #T = finrank ℝ W)
    (ind : LinearIndependent ℝ fun j : T => coordinate W j) :
    ∃ e : W ≃ₗ[ℝ] (T → ℝ), ∀ (w : W) (i : T), e w i = w.val i := by
  have hc' : Fintype.card T = finrank ℝ W := by rw [Fintype.card_coe,hc]
  have sp := ind.span_eq_top_of_card_eq_finrank' (by rw [hc',Subspace.dual_finrank_eq])
  let g : W →ₗ[ℝ] (T → ℝ) := LinearMap.pi fun i => coordinate W i
  have hi : Function.Injective g := by
    intro x y he
    have hs (l : Dual ℝ W) (hl : l ∈ Submodule.span ℝ (Set.range fun j : T => coordinate W j)) :
        l x = l y := by
      induction hl using Submodule.span_induction with
      | mem l hl => obtain ⟨i,rfl⟩ := hl; exact congrFun he i
      | zero => rfl
      | add l r _ _ h1 h2 => simp only [LinearMap.add_apply,h1,h2]
      | smul t l _ h => simp only [LinearMap.smul_apply,h]
    apply Subtype.ext
    exact funext fun i => hs (coordinate W i) (by rw [sp]; trivial)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := g) (by rw [finrank_pi,hc'])).mp hi
  exact ⟨LinearEquiv.ofBijective g ⟨hi,hs⟩,fun _ _ => rfl⟩

section Chart
variable (c : Chart W)

/-- The vector of `W` with coordinate one at one chosen position and zero at the others. -/
def vec (l : c.I) : Fin n → ℝ := fun j => c.A j l

lemma vec_mem (l : c.I) : vec c l ∈ W := by
  have h := c.lift (Pi.single l 1)
  convert h using 1
  ext j
  simp [vec,Pi.single_apply]

lemma vec_coord (l i : c.I) : vec c l (c.coord i) = if l = i then 1 else 0 := c.unit i l

lemma coord_inj : Function.Injective c.coord := by
  intro i j h
  have a := vec_coord c i i
  rw [h,vec_coord] at a
  by_contra hn
  simp [hn] at a

variable {c}

lemma at_iff {j : Fin n} {i : c.I} {e : ℝ} : c.At j i e ↔ Tied W j (c.coord i) e := by
  constructor
  · exact fun h => ⟨h.1,fun w hw => h.on hw⟩
  · intro h
    refine ⟨h.1,fun l => ?_⟩
    have := h.2 _ (vec_mem c l)
    rw [vec_coord] at this
    change vec c l j = _
    rw [this]
    split <;> simp

lemma row_tied {j k : Fin n} {e : ℝ} (h : Tied W j k e) (l : c.I) : c.A j l = e * c.A k l :=
  h.2 _ (vec_mem c l)

lemma forced_coord (v : U) (i : c.I) : Forced U W (toQuo U W v) (c.coord i) ↔
    ∃ j e, c.At j i e ∧ v.1 j ≠ e * v.1 (c.coord i) := by
  rw [forced_vector]
  constructor
  · rintro ⟨j,k,e,f,g,h1,h2,h3,h4⟩
    by_contra! hn
    apply h4
    have a := h1.2 _ (vec_mem c i)
    have b := h2.2 _ (vec_mem c i)
    have d := h3.2 _ (vec_mem c i)
    rw [vec_coord,ite_eq_left rfl,mul_one] at a b
    rw [hn j f (at_iff.mpr h1),hn k g (at_iff.mpr h2),← mul_assoc,← a,← b,← d]
  · rintro ⟨j,e,h,hn⟩
    exact ⟨j,_,e,e,1,at_iff.mp h,⟨.inl rfl,fun w _ => (one_mul _).symm⟩,at_iff.mp h,hn⟩

lemma fo_card (S : Finset c.I) (v : U) : #(c.Fo S v.1) =
    #{i ∈ (univ \ S).image c.coord | Forced U W (toQuo U W v) i} := by
  rw [filter_image,card_image_of_injective _ (coord_inj c)]
  congr 1
  ext i
  simp only [Chart.Fo,mem_filter,mem_univ,true_and,mem_sdiff,forced_coord]

end Chart

/-! ## The two cases -/

theorem Free.chart {T : Finset (Fin n)} (h : Free W T) :
    ∃ c : Chart W, c.Framed ∅ ∧ univ.image c.coord = T := by
  obtain ⟨e,he⟩ := equiv_of h.card h.independent
  let c : Chart W := ofEquiv (fun i : T => i.1) e he (by rw [Fintype.card_coe,h.card])
  refine ⟨c,.inl ⟨rfl,fun j => ?_⟩,?_⟩
  · obtain ⟨i,hi,e,ht⟩ := h.represents j
    exact ⟨⟨i,hi⟩,e,at_iff (c := c) (i := ⟨i,hi⟩) |>.mpr ht⟩
  · ext i
    constructor
    · intro hi
      obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      exact i.2
    · exact fun hi => mem_image.mpr ⟨⟨i,hi⟩,mem_univ _,rfl⟩

theorem Balanced.chart {T : Finset (Fin n)} {z : Fin 4 → Fin n} (h : Balanced W T z) :
    ∃ (c : Chart W) (S : Finset c.I), c.Framed S ∧ #S = 3 ∧
      (univ \ S).image c.coord = T \ univ.image z := by
  have hc : #(T.erase (z 0)) = finrank ℝ W := by
    rw [card_erase_of_mem (h.mem 0),h.card,Nat.add_sub_cancel]
  obtain ⟨e,he⟩ := equiv_of hc (h.independent 0)
  let c : Chart W := ofEquiv (fun i : T.erase (z 0) => i.1) e he (by rw [Fintype.card_coe,hc])
  let p : Fin 3 → c.I := fun r =>
    ⟨z r.succ,mem_erase.mpr ⟨fun k => (Fin.succ_ne_zero r) (h.distinct k),h.mem _⟩⟩
  have pc (r) : c.coord (p r) = z r.succ := rfl
  have pi : Function.Injective p := fun r s k =>
    Fin.succ_injective _ (h.distinct (congrArg Subtype.val k))
  let S : Finset c.I := univ.image p
  obtain ⟨s,hs,rel⟩ := h.relation
  have val (l : c.I) : s 0 * c.A (z 0) l = -∑ r : Fin 3, s r.succ * if l = p r then 1 else 0 := by
    have := rel _ (vec_mem c l)
    rw [Fin.sum_univ_succ] at this
    simp only [← pc,vec_coord] at this
    change s 0 * c.A (z 0) l + _ = 0 at this
    linarith
  have at_p (r : Fin 3) : Sign (c.A (z 0) (p r)) := by
    have := val (p r)
    simp only [pi.eq_iff,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true] at this
    rcases hs 0 with a|a <;> rcases hs r.succ with b|b <;> rw [a,b] at this <;>
      first
        | (left; linarith)
        | (right; linarith)
  have off (l : c.I) (hl : l ∉ S) : c.A (z 0) l = 0 := by
    have := val l
    rw [sum_eq_zero fun r _ => by
      rw [ite_eq_right fun k => hl (mem_image.mpr ⟨r,mem_univ _,k.symm⟩),mul_zero],neg_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (CubeSections.Signs.Sign.ne_zero (hs 0))
  have on (l : c.I) (hl : l ∈ S) : Sign (c.A (z 0) l) := by
    obtain ⟨r,_,rfl⟩ := mem_image.mp hl
    exact at_p r
  have hS : #S = 3 := by rw [card_image_of_injective _ pi]; rfl
  refine ⟨c,S,.inr ⟨c.A (z 0),?_,?_,hS,⟨z 0,rfl⟩,?_⟩,hS,?_⟩
  · intro l
    by_cases hl : l ∈ S
    · exact .inr (on l hl)
    · exact .inl (off l hl)
  · ext l
    rw [CubeSections.Signs.mem_supp]
    refine ⟨fun k => ?_,fun hl => CubeSections.Signs.Sign.ne_zero (on l hl)⟩
    by_contra hl
    exact k (off l hl)
  · intro j
    obtain ⟨i,hi,e,ht⟩ := h.represents j
    by_cases h0 : i = z 0
    · subst h0
      right
      rcases ht.1 with k|k
      · left; ext l; rw [row_tied ht,k,one_mul]
      · right; ext l; rw [row_tied ht,k]; simp
    · left
      exact ⟨⟨i,mem_erase.mpr ⟨h0,hi⟩⟩,e,
        at_iff (c := c) (i := ⟨i,mem_erase.mpr ⟨h0,hi⟩⟩) |>.mpr ht⟩
  · ext i
    simp only [mem_image,mem_sdiff,mem_univ,true_and,not_exists]
    constructor
    · rintro ⟨l,hl,rfl⟩
      refine ⟨mem_of_mem_erase l.2,fun r => ?_⟩
      refine Fin.cases ?_ (fun r => ?_) r
      · exact fun k => (mem_erase.mp l.2).1 k.symm
      · exact fun k => hl (mem_image.mpr ⟨r,mem_univ _,Subtype.ext k⟩)
    · rintro ⟨hi,hn⟩
      refine ⟨⟨i,mem_erase.mpr ⟨fun k => hn 0 k.symm,hi⟩⟩,fun hl => ?_,rfl⟩
      obtain ⟨r,_,k⟩ := mem_image.mp hl
      exact hn r.succ (congrArg Subtype.val k)

/-- Coordinates are independent if each has a vector that is nonzero only there. -/
lemma independent_of {T : Finset (Fin n)}
    (h : ∀ j ∈ T, ∃ w ∈ W, w j ≠ 0 ∧ ∀ k ∈ T, k ≠ j → w k = 0) :
    LinearIndependent ℝ fun j : T => coordinate W j := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  obtain ⟨w,hw,h0,h1⟩ := h j.1 j.2
  have := LinearMap.congr_fun hg ⟨w,hw⟩
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply] at this
  rw [sum_eq_single j (fun k _ hk => by
    have : coordinate W k ⟨w,hw⟩ = w k := rfl
    rw [this,h1 k.1 k.2 fun e => hk (Subtype.ext e),mul_zero]) (by simp)] at this
  exact (mul_eq_zero.mp this).resolve_right h0

theorem free_of_chart (c : Chart W) (h : c.Framed ∅) : Free W (univ.image c.coord) := by
  refine ⟨fun j => ?_,?_,independent_of fun j hj => ?_⟩
  · have ax : Axis (c.A j) := by
      rcases h with h|⟨_,_,_,h,_⟩
      · exact h.2 j
      · simp at h
    obtain ⟨i,e,ha⟩ := ax
    exact ⟨_,mem_image_of_mem _ (mem_univ i),e,at_iff.mp ha⟩
  · rw [card_image_of_injective _ (coord_inj c),card_univ,c.card]
  · obtain ⟨l,_,rfl⟩ := mem_image.mp hj
    refine ⟨vec c l,vec_mem c l,by rw [vec_coord]; simp,fun k hk hne => ?_⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    rw [vec_coord,ite_eq_right fun e => hne (by rw [e])]

theorem balanced_of_chart (c : Chart W) {S : Finset c.I} (h : c.Framed S) (h3 : #S = 3) :
    ∃ T z, Balanced W T z := by
  obtain ⟨rfl,_⟩|⟨t,ht,rfl,_,⟨j₀,hj₀⟩,row⟩ := h
  · simp at h3
  obtain ⟨x,y,u,hxy,hxu,hyu,hs⟩ := card_eq_three.mp h3
  have st (i) (hi : i ∈ ({x,y,u} : Finset c.I)) : Sign (t i) :=
    (ht i).resolve_left (CubeSections.Signs.mem_supp.mp (hs ▸ hi))
  have tx := st x (by simp)
  have ty := st y (by simp)
  have tu := st u (by simp)
  have off (i) (h1 : i ≠ x) (h2 : i ≠ y) (h4 : i ≠ u) : t i = 0 := by
    have : i ∉ supp t := by rw [hs]; simp [h1,h2,h4]
    simpa using this
  have at₀ (l : c.I) : vec c l j₀ = t l := congrFun hj₀ l
  have new (i : c.I) : j₀ ≠ c.coord i := by
    intro e
    have a (l) : t l = if l = i then 1 else 0 := by rw [← at₀,e,vec_coord]
    have : supp t ⊆ {i} := fun l hl => by
      by_contra hn
      rw [CubeSections.Signs.mem_supp,a,ite_eq_right (by simpa using hn)] at hl
      exact hl rfl
    have := card_le_card this
    rw [h3,card_singleton] at this
    omega
  have inj := coord_inj c
  let T := insert j₀ (univ.image c.coord)
  have mc (i) : c.coord i ∈ T := mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  -- one of the three basis coordinates may be exchanged for the test
  have swap (a : c.I) (ha : t a ≠ 0) :
      LinearIndependent ℝ fun j : T.erase (c.coord a) => coordinate W j := by
    refine independent_of fun j hj => ?_
    obtain ⟨hja,hj⟩ := mem_erase.mp hj
    rcases mem_insert.mp hj with rfl|hj
    · refine ⟨vec c a,vec_mem c a,by rwa [at₀],fun k hk hne => ?_⟩
      obtain ⟨hka,hk⟩ := mem_erase.mp hk
      obtain ⟨i,_,rfl⟩ := mem_image.mp ((mem_insert.mp hk).resolve_left hne)
      rw [vec_coord,ite_eq_right fun e => hka (by rw [e])]
    · obtain ⟨l,_,rfl⟩ := mem_image.mp hj
      have la : a ≠ l := fun e => hja (by rw [e])
      refine ⟨vec c l - (t l / t a) • vec c a,W.sub_mem (vec_mem c l) (W.smul_mem _ (vec_mem c a)),
        ?_,fun k hk hne => ?_⟩
      · simp [vec_coord,la]
      · obtain ⟨hka,hk⟩ := mem_erase.mp hk
        rcases mem_insert.mp hk with rfl|hk
        · simp [at₀,ha]
        · obtain ⟨i,_,rfl⟩ := mem_image.mp hk
          have h1 : l ≠ i := fun e => hne (by rw [e])
          have h2 : a ≠ i := fun e => hka (by rw [e])
          simp [vec_coord,h1,h2]
  refine ⟨T,![j₀,c.coord x,c.coord y,c.coord u],?_,?_,?_,?_,?_,?_⟩
  · intro j
    have neg : c.A j = t ∨ c.A j = -t → ∃ i ∈ T, ∃ e, Tied W j i e := by
      intro h
      have rj (w) (hw : w ∈ W) : w j₀ = ∑ i, t i * w (c.coord i) := by rw [c.rep w hw j₀,hj₀]
      rcases h with h|h
      · refine ⟨j₀,mem_insert_self _ _,1,.inl rfl,fun w hw => ?_⟩
        rw [c.rep w hw j,h,one_mul,rj w hw]
      · refine ⟨j₀,mem_insert_self _ _,-1,.inr rfl,fun w hw => ?_⟩
        rw [c.rep w hw j,h,rj w hw]
        simp
    rcases row j with ⟨i,e,ha⟩|h
    · exact ⟨_,mc i,e,at_iff.mp ha⟩
    · exact neg h
  · rw [card_insert_of_notMem (by
      intro hj
      obtain ⟨i,_,e⟩ := mem_image.mp hj
      exact new i e.symm),card_image_of_injective _ inj,card_univ,c.card]
  · intro r
    fin_cases r
    · exact mem_insert_self _ _
    · exact mc x
    · exact mc y
    · exact mc u
  · intro r s h
    fin_cases r <;> fin_cases s <;> simp [new,(new _).symm,inj.eq_iff,hxy,hxu,hyu,hxy.symm,hxu.symm,
      hyu.symm] at h ⊢
  · refine ⟨![-1,t x,t y,t u],?_,fun w hw => ?_⟩
    · intro r
      fin_cases r
      · exact .inr rfl
      · exact tx
      · exact ty
      · exact tu
    · have := c.rep w hw j₀
      rw [hj₀,← sum_subset (subset_univ ({x,y,u} : Finset c.I)) (fun i _ hi => by
        simp only [mem_insert,mem_singleton,not_or] at hi
        rw [off i hi.1 hi.2.1 hi.2.2,zero_mul]),sum_insert (by simp [hxy,hxu]),
        sum_insert (by simp [hyu]),sum_singleton] at this
      simp [Fin.sum_univ_succ,this]
  · intro r
    fin_cases r
    · have e : T.erase j₀ = univ.image c.coord := erase_insert (by
        intro hj
        obtain ⟨i,_,e⟩ := mem_image.mp hj
        exact new i e.symm)
      change LinearIndependent ℝ fun j : T.erase j₀ => coordinate W j
      rw [e]
      refine independent_of fun j hj => ?_
      obtain ⟨l,_,rfl⟩ := mem_image.mp hj
      refine ⟨vec c l,vec_mem c l,by rw [vec_coord]; simp,fun k hk hne => ?_⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hk
      rw [vec_coord,ite_eq_right fun e => hne (by rw [e])]
    · exact swap x tx.ne_zero
    · exact swap y ty.ne_zero
    · exact swap u tu.ne_zero

end FiniteMath.Verification.CubeSectionSteps
end
