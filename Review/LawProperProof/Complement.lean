module

public import Review.LawProperProof.Reduce
public import Review.LawProperProof.Numeric
public import Review.LawProperProof.Terminal

/-! Outside the patterns the loss of rank is exponentially less likely, near
each law with two letters. The rectangle has one row less than columns. In the
square one extra condition is needed at a law that is uniform on its support. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Matrix Finset Filter Shannon JSS.Sparse JSS.Moving JSS.Shannon.Residual
open scoped Classical Topology

variable {q m n k K W c : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] {w : ι → ℝ}
  {A : ι → ℤ_[q]} {b : ι → ZMod q} {F : Type*} [Field F] {a : ι → F}

theorem mass_nonneg {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (hpos : ∀ x, 0 < w x) (E : Matrix I J ι → Prop) : 0 ≤ mass w E :=
  sum_nonneg fun X _ => ite_nonneg (weight_pos hpos X).le le_rfl

/-- Few rows whose rank drops by `k`, with no pattern. -/
theorem rows_off (hpos : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (ref : SameProducts a b) {τ : ℝ}
    (hτ : 0 ≤ τ) (hgap : SpaceGap w b k c τ (family k)) (R : Finset (Fin m)) (hc : #R ≤ c) :
    mass w (fun X : Matrix (Fin m) (Fin n) ι =>
      ((X.map b).submatrix (fun x : R => x.val) id).rank + k ≤ #R ∧ ¬Occurs a k X) ≤
      (2 : ℝ) ^ (q ^ c) * τ ^ n := by
  let e : R ↪ Fin m := ⟨Subtype.val, Subtype.val_injective⟩
  let f := Function.Embedding.refl (Fin n)
  let B : Matrix R (Fin n) ι → Prop := badColumns b (family k) k
  refine (mass_mono hpos (F := fun X => B (X.submatrix e f)) ?_).trans ?_
  · intro X hX
    let Z : Matrix R (Fin n) (ZMod q) := (X.submatrix e f).map b
    let S := Submodule.span (ZMod q) (Set.range Z.col)
    have hcols (j : Fin n) : (fun i : R => b (X i.val j)) ∈ S :=
      Submodule.subset_span ⟨j, rfl⟩
    refine ⟨S, ?_, ?_, hcols⟩
    · change Module.finrank (ZMod q) (Submodule.span (ZMod q) (Set.range Z.col)) + k ≤ _
      rw [Matrix.finrank_span_range_col]
      have hZ : Z = (X.map b).submatrix (fun i : R => i.val) id := by
        ext i j
        rfl
      rw [hZ]
      simpa only [Fintype.card_coe] using hX.1
    · intro hgood
      exact hX.2 (force_pattern ref X R S hgood hcols)
  · rw [mass_submatrix e f hpos hs B]
    exact mass_badColumns hpos hτ hgap (by simpa only [Fintype.card_coe] using hc)

/-- Few columns whose rank drops by `d`. -/
theorem cols_low (hpos : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hb : Function.Injective b)
    (C : Finset (Fin n)) (hc : #C ≤ c) (d : ℕ) :
    mass w (fun X : Matrix (Fin m) (Fin n) ι =>
      ((X.map b).submatrix id (fun x : C => x.val)).rank + d ≤ #C) ≤
      (2 : ℝ) ^ (q ^ c) * Exact.base b w d ^ m := by
  let e : C ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  have h := mass_low_rank (b := b) hpos hs hb (I := C) (c := c) (by rw [Fintype.card_coe]; exact hc) d m
  have ht := mass_transpose (w := w) (fun Z : Matrix C (Fin m) ι => (Z.map b).rank + d ≤ Fintype.card C)
  have hs' := mass_submatrix (w := w) (Function.Embedding.refl (Fin m)) e hpos hs
    (fun Z : Matrix (Fin m) C ι => (Zᵀ.map b).rank + d ≤ Fintype.card C)
  rw [← ht,← hs'] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  funext X
  rw [Matrix.transpose_map,Matrix.rank_transpose,Fintype.card_coe]
  rfl

/-- A bound for every kind of test gives a bound for the event. -/
theorem union_bound (hpos : ∀ x, 0 < w x) (hW : 1 ≤ W) (hmn : m ≤ n) (hK : K = k + (n-m))
    (E : Matrix (Fin m) (Fin n) ι → Prop)
    (hE : ∀ X, E X → ((X.map A).map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + k ≤ m) {t : ℝ}
    (ht : 0 ≤ t)
    (h₁ : ∀ R : Finset (Fin m), #R ≤ pivotBound W K → mass w (fun X : Matrix (Fin m) (Fin n) ι =>
      ((X.map fun i => PadicInt.toZMod (A i)).submatrix (fun x : R => x.val) id).rank + k ≤ #R ∧ E X) ≤ t)
    (h₂ : ∀ C : Finset (Fin n), #C ≤ pivotBound W K → mass w (fun X : Matrix (Fin m) (Fin n) ι =>
      ((X.map fun i => PadicInt.toZMod (A i)).submatrix id (fun x : C => x.val)).rank + K ≤ #C ∧ E X) ≤ t)
    (h₃ : ∀ (R C : Finset (Fin n)) (r : ℕ) (i j : Fin r → Fin n), Valid m K (pivotBound W K) R C r →
      (m = n → ¬(#R - r = 0 ∧ #C - r = 0)) →
      mass w (fun X : Matrix (Fin m) (Fin n) ι => Test W K R C i j (X.map A)) ≤ t)
    (h₄ : m = n → mass w (fun X : Matrix (Fin m) (Fin n) ι =>
      NoShortRight W (X.map fun i => PadicInt.toZMod (A i)) ∧
      NoShortRight W (X.map fun i => PadicInt.toZMod (A i))ᵀ ∧ E X) ≤ t) :
    mass w E ≤ (4 * ((pivotBound W K : ℝ)+1) * ((n:ℝ)+1)^(4*pivotBound W K)) * t := by
  let c := pivotBound W K
  let P : ℝ := ((c:ℝ)+1) * ((n:ℝ)+1)^(4*c)
  have hn1 : (1:ℝ) ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hc1 : (1:ℝ) ≤ (c:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg c)
  have small (n' : ℕ) (hn' : n' ≤ n) : (Fintype.card (Small n' c) : ℝ) ≤ P := by
    have h : (Fintype.card (Small n' c) : ℝ) ≤ ((n':ℝ)+1)^c := by exact_mod_cast card_small n' c
    refine h.trans ?_
    calc
      ((n':ℝ)+1)^c ≤ ((n:ℝ)+1)^c :=
        pow_le_pow_left₀ (by positivity) (by have : (n':ℝ) ≤ n := Nat.cast_le.mpr hn'; linarith) c
      _ ≤ ((n:ℝ)+1)^(4*c) := pow_le_pow_right₀ hn1 (by omega)
      _ ≤ P := le_mul_of_one_le_left (by positivity) hc1
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le hc1 (one_le_pow₀ hn1)
  let B₁ (R : Small m c) (X : Matrix (Fin m) (Fin n) ι) : Prop :=
    ((X.map fun i => PadicInt.toZMod (A i)).submatrix (fun x : R.val => x.val) id).rank + k ≤ #R.val ∧ E X
  let B₂ (C : Small n c) (X : Matrix (Fin m) (Fin n) ι) : Prop :=
    ((X.map fun i => PadicInt.toZMod (A i)).submatrix id (fun x : C.val => x.val)).rank + K ≤ #C.val ∧ E X
  let B₃ (l : Label n c) (X : Matrix (Fin m) (Fin n) ι) : Prop :=
    (Valid m K c l.1.val l.2.1.val l.2.2.1.val ∧
      (m = n → ¬(#l.1.val - l.2.2.1.val = 0 ∧ #l.2.1.val - l.2.2.1.val = 0))) ∧
      Test W K l.1.val l.2.1.val l.2.2.2.1 l.2.2.2.2 (X.map A)
  let B₄ (X : Matrix (Fin m) (Fin n) ι) : Prop := m = n ∧
    NoShortRight W (X.map fun i => PadicInt.toZMod (A i)) ∧
      NoShortRight W (X.map fun i => PadicInt.toZMod (A i))ᵀ ∧ E X
  have hcov : ∀ X, E X → (((∃ R, B₁ R X) ∨ ∃ C, B₂ C X) ∨ ∃ l, B₃ l X) ∨ B₄ X := by
    intro X hX
    have h := deterministic_cover hW hmn hK (X.map A) (hE X hX)
    rw [Matrix.map_map] at h
    rcases h with ⟨R,h⟩ | ⟨C,h⟩ | ⟨l,hv,ht,h0⟩
    · exact Or.inl (Or.inl (Or.inl ⟨R,h,hX⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨C,h,hX⟩))
    · by_cases hz : m = n ∧ #l.1.val - l.2.2.1.val = 0 ∧ #l.2.1.val - l.2.2.1.val = 0
      · obtain ⟨h5,h6⟩ := h0 hz.1 hz.2.1 hz.2.2
        exact Or.inr ⟨hz.1,h5,h6,hX⟩
      · exact Or.inl (Or.inr ⟨l,⟨hv,fun e h => hz ⟨e,h⟩⟩,ht⟩)
  have b₁ : mass w (fun X => ∃ R, B₁ R X) ≤ P * t :=
    (mass_union_le hpos _ B₁ (fun _ h => h) (fun R => h₁ R.val R.property)).trans
      (mul_le_mul_of_nonneg_right (small m hmn) ht)
  have b₂ : mass w (fun X => ∃ C, B₂ C X) ≤ P * t :=
    (mass_union_le hpos _ B₂ (fun _ h => h) (fun C => h₂ C.val C.property)).trans
      (mul_le_mul_of_nonneg_right (small n le_rfl) ht)
  have b₃ : mass w (fun X => ∃ l, B₃ l X) ≤ P * t := by
    refine (mass_union_le hpos _ B₃ (fun _ h => h) (b := t) (fun l => ?_)).trans
      (mul_le_mul_of_nonneg_right ?_ ht)
    · by_cases hv : Valid m K c l.1.val l.2.1.val l.2.2.1.val ∧
        (m = n → ¬(#l.1.val - l.2.2.1.val = 0 ∧ #l.2.1.val - l.2.2.1.val = 0))
      · exact (mass_mono hpos fun X hX => hX.2).trans (h₃ _ _ _ _ _ hv.1 hv.2)
      · have : ∀ X, ¬B₃ l X := fun X hX => hv hX.1
        simpa [mass,this] using ht
    · have h : ((Fintype.card (Label n c) : ℕ) : ℝ) ≤ (((c+1)*(n+1)^(4*c) : ℕ) : ℝ) := Nat.cast_le.mpr (card_Label n c)
      refine h.trans (le_of_eq ?_)
      simp only [P]
      push_cast
      ring
  have b₄ : mass w B₄ ≤ P * t := by
    refine le_trans ?_ (le_mul_of_one_le_left ht hP)
    by_cases e : m = n
    · exact (mass_mono hpos fun X hX => hX.2).trans (h₄ e)
    · have : ∀ X, ¬B₄ X := fun X hX => e hX.1
      simpa [mass,this] using ht
  refine (mass_mono hpos hcov).trans ?_
  refine (mass_or_le hpos _ _).trans ?_
  have h12 := mass_or_le hpos (fun X => ∃ R, B₁ R X) (fun X => ∃ C, B₂ C X)
  have h123 := mass_or_le hpos (fun X => (∃ R, B₁ R X) ∨ ∃ C, B₂ C X) (fun X => ∃ l, B₃ l X)
  have e : (4 * ((pivotBound W K : ℝ)+1) * ((n:ℝ)+1)^(4*pivotBound W K)) * t = 4 * (P * t) := by
    unfold P
    ring
  rw [e]
  linarith

/-- The strip bound with bases above the limiting ones and a single rate. -/
theorem strip_rate (law : Law w) (two : Two w)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i))) {M : ℝ} (hM : 0 < M) (e : ℕ)
    (good : ℕ → ℕ → Prop)
    (hnum : ∀ d₁ d₂ : ℕ, d₁ < K → d₂ < K → good d₁ d₂ →
      Exact.base (fun i => PadicInt.toZMod (A i)) w (d₁-e) *
        Exact.base (fun i => PadicInt.toZMod (A i)) w d₂ *
        Real.exp (-entropy w) ^ max (K-d₁) (K-d₂) < M) :
    ∃ W₀ : ℕ, ∃ θ : ℝ, 0 < θ ∧ θ < M ∧ ∀ W ≥ W₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in moving w,
      ∀ m : ℕ, m ≤ p.2 → p.2 - m = e → ∀ (R C' : Finset (Fin p.2)) (r : ℕ) (i j : Fin r → Fin p.2),
        Valid m K (pivotBound W K) R C' r → good (#R-r) (#C'-r) →
        mass p.1 (fun X : Matrix (Fin m) (Fin p.2) ι => Test W K R C' i j (X.map A)) ≤ C * θ^p.2 := by
  let b := fun i => PadicInt.toZMod (A i)
  let P := {d : Fin K × Fin K // good d.1.val d.2.val}
  let g (d : P) (s : ℝ) : ℝ := (Exact.base b w (d.val.1.val-e) + s) * (Exact.base b w d.val.2.val + s) *
    (Real.exp (-entropy w) + s) ^ max (K-d.val.1.val) (K-d.val.2.val)
  obtain ⟨s,hs,_,hsg⟩ := choose_slack g (fun d => by unfold g; fun_prop) (M := M) one_pos (fun d => by
    simpa [g] using hnum _ _ d.val.1.isLt d.val.2.isLt d.property)
  obtain ⟨θ,hθ,hθM,hgθ⟩ := finite_below (fun d => g d s) hM hsg
  let α := Real.exp (-entropy w) + s
  have hα : 0 ≤ α := by positivity
  obtain ⟨W₀,hW₀⟩ := strong_dense (A := A) law two ha (α := α) (lt_add_of_pos_right _ hs) K
  refine ⟨W₀,θ,hθ,hθM,fun W hW => ?_⟩
  let N := pivotBound W K
  let B (d : ℕ) := Exact.base b w d + s
  have hB (d : ℕ) : 0 < B d := add_pos (law.base_pos b d) hs
  let L := ∑ d ∈ range (K+1), (1 + (B d)⁻¹)^N
  have hL (d : ℕ) (hd : d < K) : (1 + (B d)⁻¹)^N ≤ L :=
    single_le_sum (f := fun d => (1 + (B d)⁻¹)^N) (fun d _ => pow_nonneg (add_nonneg zero_le_one
      (inv_nonneg.mpr (hB d).le)) _) (mem_range.mpr (by omega))
  have hL0 : 0 ≤ L := sum_nonneg fun d _ => pow_nonneg (add_nonneg zero_le_one
      (inv_nonneg.mpr (hB d).le)) _
  refine ⟨(2:ℝ)^(q^N) * (2:ℝ)^(q^N) * L,by positivity,?_⟩
  have hnear : ∀ᶠ v in near w, ∀ d ∈ range (K+1), Exact.base b v d ≤ B d := by
    refine (eventually_all_finset _).mpr fun d _ => ?_
    exact (((continuous_base b d).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (lt_add_of_pos_right _ hs)).mono fun _ => le_of_lt
  filter_upwards [tendsto_fst.eventually (eventually_positive w),tendsto_fst.eventually hnear,
    hW₀ W hW] with p hv hb hd
  rcases p with ⟨v,n⟩
  dsimp only at hv hb hd ⊢
  intro m hmn he R C' r i j hvalid hgood
  let d₁ := #R - r
  let d₂ := #C' - r
  have h := strip_mass hv.1 hv.2 ha hmn hα hd R C' i j hvalid.size hvalid.dead hvalid.left
    hvalid.right hvalid.room hvalid.rows hvalid.cols
  rw [he] at h
  refine h.trans ?_
  have v0 (d : ℕ) : 0 ≤ Exact.base b v d := (Law.base_pos ⟨fun i => (hv.1 i).le,hv.2⟩ b d).le
  have hRn : #R ≤ N := by have := hvalid.size; omega
  have hR' : #R ≤ n := by simpa using card_le_univ R
  have b1 : Exact.base b v (d₁-e) ^ n ≤ B (d₁-e) ^ n :=
    pow_le_pow_left₀ (v0 _) (hb _ (mem_range.mpr (by have := hvalid.rows; omega))) n
  have b2 : Exact.base b v d₂ ^ (n-#R) ≤ L * B d₂ ^ n := by
    refine (pow_le_pow_left₀ (v0 _) (hb _ (mem_range.mpr (by have := hvalid.cols; omega))) _).trans ?_
    have hBd := hB d₂
    have e1 : B d₂ ^ (n-#R) = (B d₂)⁻¹ ^ #R * B d₂ ^ n := by
      have h0 : B d₂ ^ n = B d₂ ^ (n-#R) * B d₂ ^ #R := by rw [← pow_add,Nat.sub_add_cancel hR']
      have h1 : B d₂ ^ #R ≠ 0 := (pow_pos hBd _).ne'
      rw [h0,inv_pow]
      field_simp
    rw [e1]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hBd.le _)
    have h1 : (B d₂)⁻¹ ^ #R ≤ (1+(B d₂)⁻¹) ^ #R :=
      pow_le_pow_left₀ (inv_nonneg.mpr hBd.le) (le_add_of_nonneg_left zero_le_one) _
    have h2 : (1+(B d₂)⁻¹) ^ #R ≤ (1+(B d₂)⁻¹) ^ N :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (inv_nonneg.mpr hBd.le)) hRn
    exact (h1.trans h2).trans (hL d₂ hvalid.cols)
  have hfin := hgθ ⟨(⟨d₁,hvalid.rows⟩,⟨d₂,hvalid.cols⟩),hgood⟩
  change B (d₁-e) * B d₂ * α ^ max (K-d₁) (K-d₂) ≤ θ at hfin
  have hprod : B (d₁-e) ^ n * B d₂ ^ n * (α ^ max (K-d₁) (K-d₂)) ^ n ≤ θ^n := by
    rw [← mul_pow,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (hB _).le (hB _).le) (pow_nonneg hα _)) hfin n
  have hα' : 0 ≤ (α ^ max (K-d₁) (K-d₂)) ^ n := by positivity
  calc
    _ ≤ ((2:ℝ)^(q^N) * B (d₁-e) ^ n) * ((2:ℝ)^(q^N) * (L * B d₂ ^ n)) *
        (α ^ max (K-d₁) (K-d₂)) ^ n := by
      apply mul_le_mul_of_nonneg_right _ hα'
      exact mul_le_mul (mul_le_mul_of_nonneg_left b1 (by positivity))
        (mul_le_mul_of_nonneg_left b2 (by positivity)) (mul_nonneg (by positivity) (pow_nonneg (v0 _) _))
        (mul_nonneg (by positivity) (pow_nonneg (hB _).le _))
    _ = (2:ℝ)^(q^N) * (2:ℝ)^(q^N) * L *
        (B (d₁-e) ^ n * B d₂ ^ n * (α ^ max (K-d₁) (K-d₂)) ^ n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)

end JSS.Proper
