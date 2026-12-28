module

public import Review.LawProperProof.Local

/-! Appending independent rows reduces a short rectangle to one with a single
row less than columns. A pattern that uses a new row costs one further row. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Matrix Finset Filter Shannon JSS.Sparse JSS.Moving
open scoped Classical Topology

variable {m n k M : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ} {F : Type*} [Field F] {a : ι → F}

/-- A union over any finite set of indices. -/
theorem mass_union_finset {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {L : Type*} (S : Finset L) (hw : ∀ i, 0 < w i)
    (B : L → Matrix I J ι → Prop) {b : ℝ} (h : ∀ f ∈ S, mass w (B f) ≤ b) :
    mass w (fun X => ∃ f ∈ S, B f X) ≤ #S * b := by
  have := mass_union_le hw (fun X => ∃ f ∈ S, B f X) (fun t : Fin #S => B (S.equivFin.symm t).val)
    (fun X ⟨f,hf,hX⟩ => ⟨S.equivFin ⟨f,hf⟩,by rw [Equiv.symm_apply_apply]; exact hX⟩)
    (fun t => h _ (S.equivFin.symm t).property)
  rwa [Fintype.card_fin] at this

theorem card_patterns (G : Type*) [Fintype G] (m k : ℕ) :
    #(patterns (α := Fin m) (G := G) univ k) ≤ ((Fintype.card G + 2) * (m+1)^2)^k := by
  let V := Fin m × Mark (Fin m) G
  have hV : Fintype.card V ≤ (Fintype.card G + 2) * (m+1)^2 := by
    simp only [V,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
    nlinarith [Nat.zero_le (m*m*Fintype.card G),Nat.zero_le (m*Fintype.card G),Nat.zero_le m,
      Nat.zero_le (m*m),Nat.zero_le (Fintype.card G)]
  let decode (g : Fin k → V) (i : Fin m) : Mark (Fin m) G :=
    if h : ∃ t, (g t).1 = i then (g h.choose).2 else none
  have hsub : patterns (α := Fin m) (G := G) univ k ⊆ univ.image decode := by
    intro f hf
    have hc := (mem_patterns.mp hf).2
    let s := (marked f).orderEmbOfFin hc
    refine mem_image.mpr ⟨fun t => (s t,f (s t)),mem_univ _,?_⟩
    funext i
    unfold decode
    by_cases h : ∃ t, s t = i
    · rw [dite_eq_left h]
      dsimp only
      rw [h.choose_spec]
    · rw [dite_eq_right h]
      by_contra hne
      have : i ∈ Set.range s := by
        rw [(marked f).range_orderEmbOfFin hc]
        exact mem_marked.mpr (Ne.symm hne)
      exact h this
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_univ,Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_left hV k

/-- One row with a prescribed letter in each position. -/
theorem row_mass (P : Fin n → ι → Prop) :
    mass w (fun Z : Matrix Unit (Fin n) ι => ∀ j, P j (Z () j)) =
      ∏ j, ∑ x, if P j x then w x else 0 := by
  rw [Fintype.prod_sum (fun j x => if P j x then w x else 0)]
  unfold mass
  refine Fintype.sum_equiv (Equiv.funUnique Unit (Fin n → ι)) _ _ fun Z => ?_
  rw [Fintype.prod_ite_zero]
  simp only [weight,Finset.univ_unique,prod_singleton]
  by_cases h : ∀ j, P j (Z () j)
  · rw [ite_eq_left h]
    exact (ite_eq_left h).symm
  · rw [ite_eq_right h]
    exact (ite_eq_right h).symm

theorem prescribed_row (hw : ∀ i, 0 ≤ w i) (ha : Function.Injective a) {ζ : ℝ}
    (hζ : ∀ i, w i ≤ ζ) (hζ0 : 0 ≤ ζ) (c : Fin n → F) :
    mass w (fun Z : Matrix Unit (Fin n) ι => ∀ j, a (Z () j) = c j) ≤ ζ^n := by
  rw [row_mass (fun j x => a x = c j)]
  have h : ∀ j : Fin n, (∑ x, if a x = c j then w x else 0) ≤ ζ := by
    intro j
    by_cases h : ∃ x, a x = c j
    · obtain ⟨x,hx⟩ := h
      rw [sum_eq_single x (fun y _ hy => ite_eq_right (fun e => hy (ha (e.trans hx.symm))))
        (fun h => (h (mem_univ _)).elim),ite_eq_left hx]
      exact hζ x
    · push Not at h
      simp [h,hζ0]
  calc
    _ ≤ ∏ _j : Fin n, ζ := prod_le_prod₀ (fun j _ => sum_nonneg fun x _ => ite_nonneg (hw x) le_rfl)
      (fun j _ => h j)
    _ = ζ^n := by simp

/-- The first `m` rows. -/
def top (h : m ≤ M) (Y : Matrix (Fin M) (Fin n) ι) : Matrix (Fin m) (Fin n) ι :=
  Y.submatrix (Fin.castLEEmb h) (Function.Embedding.refl (Fin n))

theorem rank_top (h : m ≤ M) (Y : Matrix (Fin M) (Fin n) ι) (a : ι → F) :
    (Y.map a).rank ≤ ((top h Y).map a).rank + (M-m) := by
  let S := Submodule.span F (Set.range ((top h Y).map a).row)
  let N := {i : Fin M // m ≤ i.val}
  let T := Submodule.span F (Set.range fun i : N => (Y.map a).row i.val)
  have hN : Fintype.card N = M-m := by
    have h1 := Fintype.card_subtype_compl (fun i : Fin M => i.val < m)
    have h2 : Fintype.card {i : Fin M // i.val < m} = m := by
      let e : {i : Fin M // i.val < m} ≃ Fin m :=
        ⟨fun i => ⟨i.val.val,i.property⟩,fun i => ⟨Fin.castLE h i,i.isLt⟩,fun _ => rfl,fun _ => rfl⟩
      rw [Fintype.card_congr e,Fintype.card_fin]
    rw [h2,Fintype.card_fin] at h1
    rw [← h1]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => not_lt.symm)
  have hle : Submodule.span F (Set.range (Y.map a).row) ≤ S ⊔ T := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rcases lt_or_ge i.val m with hi | hi
    · exact (le_sup_left : S ≤ S ⊔ T) (Submodule.subset_span ⟨⟨i.val,hi⟩,rfl⟩)
    · exact (le_sup_right : T ≤ S ⊔ T) (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
  rw [← Matrix.finrank_span_range_row,← Matrix.finrank_span_range_row]
  refine (Submodule.finrank_mono hle).trans ((Submodule.finrank_add_le_finrank_add_finrank S T).trans ?_)
  refine Nat.add_le_add_left ?_ _
  rw [← hN]
  exact finrank_range_le_card _

/-- A pattern whose marked rows all lie in the first `m` rows. -/
theorem occurs_top (h : m ≤ M) {Y : Matrix (Fin M) (Fin n) ι} {f : Row (Fin M) a}
    (hf : f ∈ patterns univ k) (hit : Hit f Y) (hm : ∀ i ∈ marked f, i.val < m) :
    Occurs a k (top h Y) := by
  obtain ⟨adm,hc⟩ := mem_patterns.mp hf
  let p : Finset (Fin m) := {i | f (Fin.castLE h i) ≠ none}
  have hp : #p = k := by
    rw [← hc]
    symm
    refine card_bij' (fun i hi => (⟨i.val,hm i hi⟩ : Fin m)) (fun i _ => Fin.castLE h i) ?_ ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,mem_marked.mp hi⟩
    · intro i hi
      exact mem_marked.mpr (mem_filter.mp hi).2
    · intro _ _; rfl
    · intro _ _; rfl
  apply occurs_of_rows p hp
  intro i hi
  have hne := (mem_filter.mp hi).2
  rcases e : f (Fin.castLE h i) with _ | _ | ⟨r,g⟩
  · exact (hne e).elim
  · exact Or.inl fun j => (hit j _).1 e
  · obtain ⟨_,h1,h2⟩ := adm.2 _ r g e
    have hr : r.val < m := lt_trans h1 i.isLt
    refine Or.inr ⟨⟨r.val,hr⟩,?_,(g:F),fun j => (hit j _).2 r g e⟩
    intro h'
    exact (mem_filter.mp h').2 h2

theorem new_row_mass (hpos : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (ha : Function.Injective a) {ζ : ℝ}
    (hζ : ∀ i, w i ≤ ζ) (hζ0 : 0 ≤ ζ) (h : m ≤ M) (G : Matrix (Fin m) (Fin n) ι → Prop)
    {f : Row (Fin M) a} (hf : f ∈ patterns univ k) {i : Fin M} (hi : i ∈ marked f) (him : m ≤ i.val) :
    mass w (fun Y : Matrix (Fin M) (Fin n) ι => G (top h Y) ∧ Hit f Y) ≤
      mass w (fun Y : Matrix (Fin M) (Fin n) ι => G (top h Y)) * ζ^n := by
  obtain ⟨adm,_⟩ := mem_patterns.mp hf
  let e : Unit ↪ Fin M := ⟨fun _ => i,fun _ _ _ => rfl⟩
  let g := Function.Embedding.refl (Fin n)
  have same (Y : Matrix (Fin M) (Fin n) ι) (Z : Matrix Unit (Fin n) ι) (r : Fin M) (hr : r ≠ i) (j) :
      replace e g Y Z r j = Y r j := by
    rw [replace_out]
    rintro ⟨⟨u,v⟩,huv⟩
    exact hr (congrArg Prod.fst huv).symm
  let E (Y : Matrix (Fin M) (Fin n) ι) : Prop := G (top h Y)
  have hE : ∀ Y Z, E (replace e g Y Z) ↔ E Y := by
    intro Y Z
    have : top h (replace e g Y Z) = top h Y := by
      ext x j
      refine same Y Z _ (fun e => ?_) _
      have h1 : x.val = i.val := congrArg Fin.val e
      have := x.isLt
      omega
    unfold E
    rw [this]
  have main (c : Matrix (Fin M) (Fin n) ι → Fin n → F)
      (hc : ∀ Y Z, c (replace e g Y Z) = c Y)
      (hB : ∀ Y, Hit f Y → ∀ j, a (Y i j) = c Y j) :
      mass w (fun Y : Matrix (Fin M) (Fin n) ι => G (top h Y) ∧ Hit f Y) ≤
        mass w E * ζ^n := by
    let B (Y : Matrix (Fin M) (Fin n) ι) (Z : Matrix Unit (Fin n) ι) : Prop := ∀ j, a (Z () j) = c Y j
    refine (mass_mono hpos (F := fun Y => E Y ∧ B Y (Y.submatrix e g))
      (fun Y hY => ⟨hY.1,hB Y hY.2⟩)).trans ?_
    exact mass_rect_le e g hpos hs E B hE (fun Y Z Z' => by unfold B; rw [hc])
      (fun Y => prescribed_row (fun i => (hpos i).le) ha hζ hζ0 (c Y))
  rcases e' : f i with _ | _ | ⟨r,γ⟩
  · exact (mem_marked.mp hi e').elim
  · exact main (fun _ _ => 0) (fun _ _ => rfl) fun Y hY j => (hY j i).1 e'
  · have hr := (adm.2 i r γ e').2.1.ne
    refine main (fun Y j => (γ:F) * a (Y r j)) (fun Y Z => ?_) fun Y hY j => (hY j i).2 r γ e'
    funext j
    rw [same Y Z r hr j]

theorem card_labels (hM : M ≤ n) {S : Finset (Row (Fin M) a)} (hS : S ⊆ patterns univ k) :
    (#S : ℝ) ≤ ((Fintype.card (ratios a):ℝ)+2)^k * ((n:ℝ)+1)^(2*k) := by
  have h2 : (#S : ℝ) ≤ (((Fintype.card (ratios a):ℝ)+2) * ((M:ℝ)+1)^2)^k := by
    have h := Nat.cast_le (α := ℝ).mpr ((card_le_card hS).trans (card_patterns (ratios a) M k))
    refine h.trans (le_of_eq ?_)
    push_cast
    rfl
  refine h2.trans ?_
  rw [mul_pow,← pow_mul]
  have : (M:ℝ)+1 ≤ (n:ℝ)+1 := by
    have : (M:ℝ) ≤ n := by exact_mod_cast hM
    linarith
  gcongr

variable [Algebra ℚ F]

/-- Some pattern uses one of the new rows. -/
def NewRow (a : ι → F) (k : ℕ) (h : m ≤ M) (G : Matrix (Fin m) (Fin n) ι → Prop)
    (Y : Matrix (Fin M) (Fin n) ι) : Prop :=
  ∃ f : Row (Fin M) a, (f ∈ patterns univ k ∧ ∃ i ∈ marked f, m ≤ i.val) ∧ G (top h Y) ∧ Hit f Y

theorem new_rows_mass {v : ι → ℝ} (hv : (∀ i, 0 < v i) ∧ ∑ i, v i = 1) (ha : Function.Injective a) {ζ : ℝ}
    (hζ : ∀ i, v i ≤ ζ) (hζ0 : 0 ≤ ζ) (h : m ≤ M) (hM : M ≤ n) (G : Matrix (Fin m) (Fin n) ι → Prop) :
    mass v (NewRow a k h G) ≤ ((Fintype.card (ratios a):ℝ)+2)^k * ((n:ℝ)+1)^(2*k) *
      (mass v (fun Y : Matrix (Fin M) (Fin n) ι => G (top h Y)) * ζ^n) := by
  let S : Finset (Row (Fin M) a) := {f ∈ patterns univ k | ∃ i ∈ marked f, m ≤ i.val}
  have h1 := mass_union_finset S hv.1 (fun f Y => G (top h Y) ∧ Hit f Y)
    (b := mass v (fun Y : Matrix (Fin M) (Fin n) ι => G (top h Y)) * ζ^n) (fun f hf => by
      obtain ⟨hf,i,hi,him⟩ := mem_filter.mp hf
      exact new_row_mass hv.1 hv.2 ha hζ hζ0 h G hf hi him)
  refine (mass_mono hv.1 fun Y ⟨f,hf,hY⟩ => ⟨f,mem_filter.mpr hf,hY⟩).trans (h1.trans ?_)
  exact mul_le_mul_of_nonneg_right (card_labels hM (filter_subset _ _))
    (mul_nonneg (mass_nonneg hv.1 _) (pow_nonneg hζ0 n))

/-- One reduction from `m` rows to `n-1` rows. -/
theorem append_rows {v : ι → ℝ} (hv : (∀ i, 0 < v i) ∧ ∑ i, v i = 1) (ha : Function.Injective a) {ζ t : ℝ}
    (hζ : ∀ i, v i ≤ ζ) (hζ0 : 0 ≤ ζ) {m n : ℕ} (hmn : m < n)
    (hrect : ∀ m : ℕ, m + 1 = n → mass v (fun X : Matrix (Fin m) (Fin n) ι =>
      (X.map a).rank + k ≤ m ∧ ¬Occurs a k X) ≤ t)
    (hhalf : ((Fintype.card (ratios a):ℝ)+2)^k * ((n:ℝ)+1)^(2*k) * ζ^n ≤ 1/2) :
    mass v (fun X : Matrix (Fin m) (Fin n) ι => (X.map a).rank + k ≤ m ∧ ¬Occurs a k X) ≤ 2 * t := by
  let M := n-1
  have hM : M + 1 = n := by omega
  have hmM : m ≤ M := by omega
  let G (X : Matrix (Fin m) (Fin n) ι) : Prop := (X.map a).rank + k ≤ m ∧ ¬Occurs a k X
  let g := mass v (fun Y : Matrix (Fin M) (Fin n) ι => G (top hmM Y))
  have hg : mass v G = g :=
    (mass_submatrix (w := v) (Fin.castLEEmb hmM) (Function.Embedding.refl (Fin n)) hv.1 hv.2 G).symm
  have hg0 : 0 ≤ g := mass_nonneg hv.1 _
  have hsplit : ∀ Y : Matrix (Fin M) (Fin n) ι, G (top hmM Y) →
      ((Y.map a).rank + k ≤ M ∧ ¬Occurs a k Y) ∨ NewRow a k hmM G Y := by
    intro Y hY
    by_cases hocc : Occurs a k Y
    · right
      obtain ⟨f,hf,hit⟩ := hocc
      have : ∃ i ∈ marked f, m ≤ i.val := by
        by_contra! hn
        exact hY.2 (occurs_top hmM hf hit hn)
      exact ⟨f,⟨hf,this⟩,hY,hit⟩
    · left
      refine ⟨?_,hocc⟩
      have := rank_top hmM Y a
      have := hY.1
      omega
  have hnew := new_rows_mass (k := k) hv ha hζ hζ0 hmM (Nat.sub_le n 1) G
  have hfinal : g ≤ t + (1/2) * g := by
    calc
      g ≤ _ := mass_mono hv.1 hsplit
      _ ≤ _ := mass_or_le hv.1 _ _
      _ ≤ t + ((Fintype.card (ratios a):ℝ)+2)^k * ((n:ℝ)+1)^(2*k) * (g * ζ^n) := add_le_add (hrect M hM) hnew
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hhalf hg0]
  refine hg.le.trans ?_
  linarith

theorem complement_all (law : Law w) (two : Two w) (ha : Function.Injective a) (hk : 0 < k) :
    ∃ T : ℝ, 0 < T ∧ T < Exact.base a w k ∧ ∀ᶠ p in moving w, ∀ m : ℕ, m < p.2 →
      mass p.1 (fun X : Matrix (Fin m) (Fin p.2) ι =>
        (X.map a).rank + k ≤ m ∧ ¬Occurs a k X) ≤ T^p.2 := by
  obtain ⟨T₁,hT₁,hT₁M,hrect⟩ := complement_rect law two ha hk
  obtain ⟨T,hT₁T,hTM⟩ := exists_between hT₁M
  obtain ⟨ζ,hζ0,hζ1,hζ⟩ : ∃ ζ : ℝ, 0 ≤ ζ ∧ ζ < 1 ∧ ∀ᶠ v in near w, ∀ i, v i ≤ ζ := by
    obtain ⟨i₀,_⟩ := law.has_pos
    let : Nonempty ι := ⟨i₀⟩
    obtain ⟨p, _, hmax⟩ := exists_max_image univ w univ_nonempty
    obtain ⟨ζ,h1,h2⟩ := exists_between (law.lt_one two p)
    refine ⟨ζ,(law.1 p).trans h1.le,h2,eventually_all.mpr fun i => ?_⟩
    exact ((coordinate w i).eventually_lt_const ((hmax i (mem_univ _)).trans_lt h1)).mono
      fun _ => le_of_lt
  let R := Fintype.card (ratios a)
  obtain ⟨ξ,hζξ,hξ1⟩ := exists_between hζ1
  have habs := polynomial_absorption hζ0 hζξ (C := 2 * ((R:ℝ)+2)^k) (by positivity) (2*k)
  have hξ : ∀ᶠ n : ℕ in atTop, ξ^n ≤ 1 :=
    Eventually.of_forall fun n => pow_le_one₀ (hζ0.trans hζξ.le) hξ1.le
  have habs' := polynomial_absorption hT₁.le hT₁T (C := 2) (by norm_num) 0
  refine ⟨T,hT₁.trans hT₁T,hTM,?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_positive w),tendsto_fst.eventually hζ,hrect,
    tendsto_snd.eventually habs,tendsto_snd.eventually hξ,tendsto_snd.eventually habs',
    tendsto_snd.eventually (eventually_ge_atTop 1)] with p hv hζ hrect hab hξ hab' hn
  rcases p with ⟨v,n⟩
  dsimp only at hv hζ hrect hab hξ hab' hn ⊢
  intro m hmn
  refine (append_rows hv ha hζ hζ0 hmn hrect ?_).trans ?_
  · have h2 := hab.trans hξ
    linarith
  · simpa only [pow_zero,mul_one] using hab'

end JSS.Proper
