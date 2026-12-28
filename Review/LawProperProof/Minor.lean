module

public import Review.LawProperProof.Complement

/-! A square without short relations. A vanishing minor of the target order
makes the corresponding full columns or full rows dependent. The estimate for
extra rows then pays for one more dimension. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Matrix Finset Filter Shannon JSS.Sparse JSS.Moving
open scoped Classical Topology

variable {q n k W : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] {w : ι → ℝ}
  {A : ι → ℤ_[q]} {F : Type*} [Field F] {a : ι → F}

/-- Some minor of order `t` vanishes. -/
def Minor (t : ℕ) (Y : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ r c : Fin t ↪o Fin n, (Y.submatrix r c).det = 0

theorem Minor.transpose {t : ℕ} {Y : Matrix (Fin n) (Fin n) F} (h : Minor t Y) : Minor t Yᵀ := by
  obtain ⟨r,c,h⟩ := h
  exact ⟨c,r,by rw [← Matrix.transpose_submatrix,Matrix.det_transpose]; exact h⟩

theorem rank_lt_of_ker {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J F) {v : J → F}
    (hv : v ≠ 0) (h : M *ᵥ v = 0) : M.rank + 1 ≤ Fintype.card J := by
  have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_pi] at hdim
  have hpos : 0 < Module.finrank F (LinearMap.ker M.mulVecLin) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v,h⟩,fun e => hv (congrArg Subtype.val e)⟩
  omega

theorem minor_cases {Y : Matrix (Fin n) (Fin n) F} (hY : Y.rank + k ≤ n)
    {r c : Fin (n-k) ↪o Fin n} (h : (Y.submatrix r c).det = 0) :
    (Y.submatrix id c).rank + 1 ≤ n-k ∨ (Y.submatrix r id).rank + 1 ≤ n-k := by
  by_contra! hn
  obtain ⟨_,h2⟩ := hn
  let Z := Y.submatrix r id
  have hle : Z.rank ≤ Y.rank := Matrix.rank_submatrix_le Y r id
  have hspan : Submodule.span F (Set.range Z.row) = Submodule.span F (Set.range Y.row) := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨r i,rfl⟩
    · rw [Matrix.finrank_span_range_row,Matrix.finrank_span_range_row]
      change n-k < Z.rank + 1 at h2
      omega
  obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hall : Y.submatrix id c *ᵥ v = 0 := by
    let L : (Fin n → F) →ₗ[F] F := ∑ j, v j • LinearMap.proj (c j)
    have hL (y : Fin n → F) : L y = ∑ j, y (c j) * v j := by
      simp [L,mul_comm]
    have hz : ∀ y ∈ Submodule.span F (Set.range Z.row), L y = 0 := by
      intro y hy
      have : Submodule.span F (Set.range Z.row) ≤ LinearMap.ker L := by
        rw [Submodule.span_le]
        rintro _ ⟨i,rfl⟩
        change L _ = 0
        rw [hL]
        exact congrFun hker i
      exact this hy
    funext i
    have := hz (Y.row i) (hspan ▸ Submodule.subset_span ⟨i,rfl⟩)
    rw [hL] at this
    exact this
  have h3 := rank_lt_of_ker (Y.submatrix id c) hv hall
  rw [Fintype.card_fin] at h3
  omega

theorem noShort_cols {m h : ℕ} {B : Matrix (Fin n) (Fin n) (ZMod q)} (hB : NoShortRight W B)
    (f : Fin h ↪ Fin n) : NoShortRight W (B.submatrix id f) := by
  intro x hx hker
  have h1 : pivotExpand f x ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    intro e
    have := congrFun e (f i)
    rw [pivotExpand_apply f.injective] at this
    exact hi this
  have h2 := hB _ h1 (by rw [pivotExpand_mulVec]; exact hker)
  refine h2.trans_le ?_
  have hsub : univ.filter (fun i => pivotExpand f x i ≠ 0) ⊆
      (univ.filter (fun i => x i ≠ 0)).map f := by
    intro i hi
    by_contra hn
    refine (mem_filter.mp hi).2 (pivotExpand_zero f x i fun hm => hn ?_)
    obtain ⟨u,hu,e⟩ := mem_image.mp hm
    exact mem_map.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,mem_pivotSupport.mp hu⟩,e⟩
  exact (card_le_card hsub).trans_eq (card_map _)

/-- The columns outside `C` are dependent and have no short relation. -/
def Dependent (A : ι → ℤ_[q]) (W : ℕ) (C : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) ι) : Prop :=
  Sided 0 W 1 ((X.submatrix id (keep C)).map A)

theorem dependent_of_minor (ha : ∀ m n (M : Matrix (Fin m) (Fin n) ι),
      (M.map (fun i ↦ (A i : ℚ_[q]))).rank ≤ (M.map a).rank) (hk : k ≤ n)
    {X : Matrix (Fin n) (Fin n) ι} (hr : (X.map a).rank + k ≤ n)
    (h₁ : NoShortRight W (X.map fun i => PadicInt.toZMod (A i)))
    (h₂ : NoShortRight W (X.map fun i => PadicInt.toZMod (A i))ᵀ) (hm : Minor (n-k) (X.map a)) :
    ∃ C : Small n k, #C.val = k ∧ (Dependent A W C.val X ∨ Dependent A W C.val Xᵀ) := by
  obtain ⟨r,c,hdet⟩ := hm
  have main (Z : Matrix (Fin n) (Fin n) ι) (c : Fin (n-k) ↪o Fin n)
      (h : ((Z.map a).submatrix id c).rank + 1 ≤ n-k)
      (hs : NoShortRight W (Z.map fun i => PadicInt.toZMod (A i))) :
      ∃ C : Small n k, #C.val = k ∧ Dependent A W C.val Z := by
    let C : Finset (Fin n) := (univ.map c.toEmbedding)ᶜ
    have hC : #C = k := by
      rw [card_compl,card_map,card_univ,Fintype.card_fin,Fintype.card_fin]
      omega
    refine ⟨⟨C,hC.le⟩,hC,?_,?_,noShort_zero _⟩
    · have hrange (u : Fin (n-#C)) : ∃ v, c v = keep C u := by
        have := keep_notMem C u
        rw [mem_compl,not_not] at this
        obtain ⟨v,_,hv⟩ := mem_map.mp this
        exact ⟨v,hv⟩
      choose σ hσ using hrange
      have h3 : ((Z.submatrix id (keep C)).map a).rank ≤ ((Z.map a).submatrix id c).rank := by
        have h4 := Matrix.rank_submatrix_le ((Z.map a).submatrix id c) id σ
        refine le_trans (le_of_eq ?_) h4
        congr 1
        ext x y
        simp [hσ]
      have h5 := ha _ _ (Z.submatrix id (keep C))
      have e : ((Z.submatrix id (keep C)).map A).map (fun z : ℤ_[q] => (z : ℚ_[q])) =
          (Z.submatrix id (keep C)).map (fun i ↦ (A i : ℚ_[q])) := by
        rw [Matrix.map_map]; rfl
      dsimp only
      rw [e]
      omega
    · have := noShort_cols (m := n) hs (keep C)
      exact this
  rcases minor_cases hr hdet with h | h
  · obtain ⟨C,hC,hD⟩ := main X c h h₁
    exact ⟨C,hC,Or.inl hD⟩
  · obtain ⟨C,hC,hD⟩ := main Xᵀ r (by
      have : (Xᵀ.map a).submatrix id r = ((X.map a).submatrix r id)ᵀ := rfl
      rw [this,Matrix.rank_transpose]
      exact h) h₂
    exact ⟨C,hC,Or.inr hD⟩

theorem zero_case (law : Law w) (two : Two w) (flat : Flat w)
    (hb : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (ha : ∀ m n (M : Matrix (Fin m) (Fin n) ι),
      (M.map (fun i ↦ (A i : ℚ_[q]))).rank ≤ (M.map a).rank) {α : ℝ}
    (hα : Real.exp (-entropy w) < α) (k : ℕ) :
    ∃ W₀ : ℕ, ∀ W ≥ W₀, ∀ᶠ p in moving w,
      mass p.1 (fun X : Matrix (Fin p.2) (Fin p.2) ι =>
        NoShortRight W (X.map fun i => PadicInt.toZMod (A i)) ∧
        NoShortRight W (X.map fun i => PadicInt.toZMod (A i))ᵀ ∧
        (X.map a).rank + k ≤ p.2 ∧ Minor (p.2-k) (X.map a)) ≤
        2 * ((p.2:ℝ)+1)^k * (α^(k+1))^p.2 := by
  obtain ⟨δ₀,ε,hδpos,hδα,hε,hexp⟩ := slack_entropy hα
  obtain ⟨W₀,h⟩ := extra_rows_flat (r := 1) law two flat hb hε one_pos k
  refine ⟨W₀,fun W hW => ?_⟩
  obtain ⟨N₀,hN₀⟩ := box (P := fun v n => ∀ m : ℕ, n ≤ m → m ≤ n+k →
    ∀ U : Matrix (Fin m) (Fin n) ℤ_[q],
      (∑ X : Matrix (Fin m) (Fin n) ι, if Sided 0 W 1 (X.map A + U) then
        ∏ i, ∏ j, v (X i j) else 0) ≤
      Real.exp (-(((1+(m-n) : ℕ):ℝ) * n * (entropy w - ε)))) (h W hW)
  filter_upwards [tendsto_fst.eventually (eventually_positive w),tendsto_fst.eventually hN₀,
    tendsto_snd.eventually (eventually_ge_atTop (N₀ + k)),
    tendsto_snd.eventually (sparse_width_loss hδpos.le hδα k)] with p hv hp hn hwidth
  rcases p with ⟨v,n⟩
  dsimp only at hv hp hn hwidth ⊢
  have hα0 : 0 ≤ α := (Real.exp_pos _).le.trans hα.le
  let D (C : Small n k) (X : Matrix (Fin n) (Fin n) ι) : Prop :=
    #C.val = k ∧ (Dependent A W C.val X ∨ Dependent A W C.val Xᵀ)
  have one (C : Finset (Fin n)) (hC : #C = k) : mass v (Dependent A W C) ≤ (α^(k+1))^n := by
    have e := mass_submatrix (w := v) (Function.Embedding.refl (Fin n)) (keep C) hv.1 hv.2
      (fun Y : Matrix (Fin n) (Fin (n-#C)) ι => Sided 0 W 1 (Y.map A))
    have h1 := hp (n-#C) (by omega) n (by omega) (by omega) 0
    simp only [add_zero] at h1
    rw [← mass_eq,hexp,show 1+(n-(n-#C)) = k+1 by omega] at h1
    change mass v (fun X : Matrix (Fin n) (Fin n) ι => Sided 0 W 1 ((X.submatrix id (keep C)).map A)) ≤ _
    refine (e.le.trans h1).trans ?_
    rw [← pow_mul,← pow_mul,Nat.mul_comm (k+1),Nat.mul_comm (k+1),pow_mul,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hδpos.le _) (hwidth _ (Nat.sub_le _ _) (by omega)) _
  refine (mass_union_le hv.1 _ D ?_ (b := 2 * (α^(k+1))^n) ?_).trans ?_
  · intro X hX
    exact dependent_of_minor ha (by omega) hX.2.2.1 hX.1 hX.2.1 hX.2.2.2
  · intro C
    by_cases hC : #C.val = k
    · refine (mass_mono hv.1 (fun X hX => hX.2)).trans ((mass_or_le hv.1 _ _).trans ?_)
      have ht := mass_transpose (w := v) (Dependent A W C.val)
      rw [ht,two_mul]
      exact add_le_add (one C.val hC) (one C.val hC)
    · have : ∀ X, ¬D C X := fun X hX => hC hX.1
      simpa [mass,this] using pow_nonneg (pow_nonneg hα0 (k+1)) n
  · have hc : (Fintype.card (Small n k) : ℝ) ≤ ((n:ℝ)+1)^k := by exact_mod_cast card_small n k
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    ring

end JSS.Proper
