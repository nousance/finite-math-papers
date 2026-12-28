module

public import Review.LawProperProof.Search
public import Review.LawProperProof.Spaces

/-! The cost of one choice of exposed rows and columns. The equations on the
rows, those on the columns outside these rows and the residual rectangle use
disjoint sets of entries. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Matrix Finset JSS.Sparse JSS.Moving
open scoped Classical

variable {q m n W K r c d : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] {w : ι → ℝ}
  {A : ι → ℤ_[q]} {b : ι → ZMod q}

theorem mass_low_rank (hpos : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hb : Function.Injective b)
    {I : Type} [Fintype I] [DecidableEq I] (hc : Fintype.card I ≤ c) (d n : ℕ) :
    mass w (fun X : Matrix I (Fin n) ι => (X.map b).rank + d ≤ Fintype.card I) ≤
      (2 : ℝ) ^ (q ^ c) * Exact.base b w d ^ n := by
  have h0 : 0 ≤ Exact.base b w d := (Law.base_pos ⟨fun i => (hpos i).le,hs⟩ b d).le
  let T := Submodule (ZMod q) (I → ZMod q)
  let B (S : T) (X : Matrix I (Fin n) ι) : Prop :=
    Module.finrank (ZMod q) S + d ≤ Fintype.card I ∧ ∀ j, (X.map b).col j ∈ S
  refine le_trans (mass_union_le hpos _ B ?_ (b := Exact.base b w d ^ n) ?_)
    (mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0 n))
  · intro X hX
    refine ⟨Submodule.span (ZMod q) (Set.range (X.map b).col), ?_, ?_⟩
    · rwa [← Matrix.finrank_span_range_col] at hX
    · exact fun j => Submodule.subset_span ⟨j,rfl⟩
  · intro S
    by_cases h : Module.finrank (ZMod q) S + d ≤ Fintype.card I
    · let E (x : I → ι) : Prop := (fun i => b (x i)) ∈ S
      refine le_trans (mass_mono hpos (F := fun X => ∀ j, E (X.col j))
        (fun X hx => hx.2)) ?_
      rw [mass_columns]
      exact pow_le_pow_left₀ (sum_nonneg fun x _ =>
        ite_nonneg (prod_nonneg fun _ _ => (hpos _).le) le_rfl) (space_mass hpos hs hb S h) n
    · simpa [mass, B, h] using pow_nonneg h0 n
  · exact_mod_cast count_subspaces I q hc

/-- The residual probability in terms of both deficiencies. -/
def Strong (v : ι → ℝ) (A : ι → ℤ_[q]) (W K n : ℕ) (α : ℝ) : Prop :=
  ∀ ρ₁ ρ₂ : ℕ, 0 < ρ₁ → ρ₁ ≤ K → 0 < ρ₂ → ρ₂ ≤ K → ∀ M N ρ : ℕ, M = ρ + ρ₁ → N = ρ + ρ₂ →
    M ≤ n → N ≤ n → n ≤ M + pivotBound W K → n ≤ N + pivotBound W K →
    ∀ U : Matrix (Fin M) (Fin N) ℤ_[q],
      mass v (fun X : Matrix (Fin M) (Fin N) ι => Rest W ρ (X.map A + U)) ≤ (α ^ max ρ₁ ρ₂) ^ n

/-- The rows of the rectangle in an exposed set of the square. -/
def live (m : ℕ) (R : Finset (Fin n)) : Finset (Fin m) :=
  {i | ∃ h : i.val < n, (⟨i.val,h⟩ : Fin n) ∈ R}

theorem mem_live {hmn : m ≤ n} {R : Finset (Fin n)} {i : Fin m} :
    i ∈ live m R ↔ Fin.castLE hmn i ∈ R := by
  simp only [live,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨_,h⟩⟩

/-- All rows added by zeros are exposed. -/
def DeadIn (m : ℕ) (R : Finset (Fin n)) : Prop := ∀ i : Fin n, m ≤ i.val → i ∈ R

theorem card_live_le (hmn : m ≤ n) (R : Finset (Fin n)) : #(live m R) ≤ #R := by
  apply card_le_card_of_injOn (Fin.castLE hmn)
  · intro i hi
    exact (mem_live (hmn := hmn)).mp hi
  · exact (Fin.castLE_injective hmn).injOn

theorem card_live_ge (hmn : m ≤ n) (R : Finset (Fin n)) : #R ≤ #(live m R) + (n-m) := by
  let D : Finset (Fin n) := {i | m ≤ i.val}
  have hD : #D = n-m := by
    have : D = (univ.map (Fin.castLEEmb hmn))ᶜ := by
      ext i
      simp only [D,mem_filter,mem_univ,true_and,mem_compl,mem_map,not_exists]
      constructor
      · intro h u hu
        have h1 : u.val = i.val := congrArg Fin.val hu
        omega
      · intro h
        by_contra hn
        exact h ⟨i.val,by omega⟩ rfl
    rw [this,card_compl,card_map,card_univ,Fintype.card_fin,Fintype.card_fin]
  have hsub : R ⊆ (live m R).map (Fin.castLEEmb hmn) ∪ D := by
    intro i hi
    rcases lt_or_ge i.val m with h | h
    · refine mem_union_left _ (mem_map.mpr ⟨⟨i.val,h⟩,(mem_live (hmn := hmn)).mpr hi,rfl⟩)
    · exact mem_union_right _ (by simp [D,h])
  calc
    #R ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ = _ := by rw [card_map,hD]

theorem card_live (hmn : m ≤ n) {R : Finset (Fin n)} (hR : DeadIn m R) : #(live m R) + (n-m) = #R := by
  have h1 := card_live_le hmn Rᶜ
  have h2 := card_live_ge hmn R
  have h3 : #(live m Rᶜ) = m - #(live m R) := by
    have : live m Rᶜ = (live m R)ᶜ := by
      ext i
      rw [mem_compl,mem_live (hmn := hmn),mem_live (hmn := hmn),mem_compl]
    rw [this,card_compl,Fintype.card_fin]
  have h4 : #Rᶜ ≤ #(live m Rᶜ) := by
    have hsub : Rᶜ ⊆ (live m Rᶜ).map (Fin.castLEEmb hmn) := by
      intro i hi
      have h : i.val < m := by
        by_contra hn
        exact mem_compl.mp hi (hR i (by omega))
      exact mem_map.mpr ⟨⟨i.val,h⟩,(mem_live (hmn := hmn)).mpr hi,rfl⟩
    exact (card_le_card hsub).trans_eq (card_map _)
  rw [card_compl,Fintype.card_fin] at h4
  have h5 := card_le_univ (live m R)
  have h6 := card_le_univ R
  rw [Fintype.card_fin] at h5 h6
  omega

/-- The retained rows, as rows of the rectangle. -/
def keepLive (m : ℕ) (R : Finset (Fin n)) (hR : DeadIn m R) : Fin (n - #R) ↪ Fin m where
  toFun u := ⟨(keep R u).val,by
    by_contra h
    exact keep_notMem R u (hR _ (by omega))⟩
  inj' := by
    intro u v h
    exact (keep R).injective (Fin.ext (congrArg (fun z : Fin m => z.val) h))

theorem keepLive_notMem (hmn : m ≤ n) (R : Finset (Fin n)) (hR : DeadIn m R) (u : Fin (n - #R)) :
    keepLive m R hR u ∉ live m R := by
  rw [mem_live (hmn := hmn)]
  exact keep_notMem R u

theorem pad_keep {S : Type} [Zero S] (X : Matrix (Fin m) (Fin n) S) (R C : Finset (Fin n))
    (hR : DeadIn m R) :
    (pad X).submatrix (keep R) (keep C) = X.submatrix (keepLive m R hR) (keep C) := by
  ext u v
  have h : (keep R u).val < m := (keepLive m R hR u).isLt
  simp only [Matrix.submatrix_apply,pad,h,dite_true]
  rfl

/-- One label: the exposed sets and an ordered pivot. -/
structure Test (W K : ℕ) (R C : Finset (Fin n)) (i j : Fin r → Fin n)
    (X : Matrix (Fin m) (Fin n) ℤ_[q]) : Prop where
  rows : ((X.map PadicInt.toZMod).submatrix (fun x : live m R => x.val) id).rank +
    (#R - r - (n-m)) ≤ #(live m R)
  cols : ((X.map PadicInt.toZMod).submatrix id (fun x : C => x.val)).rank + (#C - r) ≤ #C
  rest : Rest W (n - K - r) ((pad X).submatrix (keep R) (keep C) + shift R C i j (pad X))

theorem strip_mass (hpos : ∀ x, 0 < w x) (hs : ∑ x, w x = 1)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i))) (hmn : m ≤ n) {α : ℝ}
    (hα : 0 ≤ α) (hd : Strong w A W K n α) (R C : Finset (Fin n)) (i j : Fin r → Fin n)
    (hc : #R + #C ≤ pivotBound W K) (hR : DeadIn m R) (hrR : r ≤ #R) (hrC : r ≤ #C)
    (hKn : K + r ≤ n) (h₁ : #R - r < K) (h₂ : #C - r < K) :
    mass w (fun X : Matrix (Fin m) (Fin n) ι => Test W K R C i j (X.map A)) ≤
      ((2:ℝ)^(q^pivotBound W K) * Exact.base (fun i => PadicInt.toZMod (A i)) w (#R - r - (n-m)) ^ n) *
      ((2:ℝ)^(q^pivotBound W K) * Exact.base (fun i => PadicInt.toZMod (A i)) w (#C - r) ^ (n - #R)) *
      (α ^ max (K - (#R - r)) (K - (#C - r))) ^ n := by
  let b := fun i => PadicInt.toZMod (A i)
  let e := keepLive m R hR
  let f := keep C
  let g : C ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  let E₁ (X : Matrix (Fin m) (Fin n) ι) : Prop :=
    ((X.map b).submatrix (fun x : live m R => x.val) id).rank + (#R - r - (n-m)) ≤ #(live m R)
  let B₂ (Y : Matrix (Fin (n - #R)) C ι) : Prop := (Y.map b).rank + (#C - r) ≤ #C
  let E (X : Matrix (Fin m) (Fin n) ι) : Prop := E₁ X ∧ B₂ (X.submatrix e g)
  let D (X : Matrix (Fin m) (Fin n) ι) (Y : Matrix (Fin (n - #R)) (Fin (n - #C)) ι) : Prop :=
    Rest W (n - K - r) (Y.map A + shift R C i j (pad (X.map A)))
  have hsub : ∀ X : Matrix (Fin m) (Fin n) ι, Test W K R C i j (X.map A) →
      E X ∧ D X (X.submatrix e f) := by
    intro X hX
    refine ⟨⟨?_,?_⟩,?_⟩
    · simpa only [Matrix.map_map,Function.comp_def] using hX.rows
    · have h := hX.cols
      rw [Matrix.map_map] at h
      have hle : ((X.submatrix e g).map b).rank ≤ ((X.map b).submatrix id (fun x : C => x.val)).rank :=
        Matrix.rank_submatrix_le ((X.map b).submatrix id (fun x : C => x.val)) e id
      change ((X.submatrix e g).map b).rank + (#C - r) ≤ #C
      exact (Nat.add_le_add_right hle _).trans h
    · have h := hX.rest
      rw [pad_keep _ R C hR] at h
      exact h
  have hE₁ {N' : Type} (f' : N' ↪ Fin n) (X : Matrix (Fin m) (Fin n) ι)
      (Y : Matrix (Fin (n - #R)) N' ι) : E₁ (replace e f' X Y) ↔ E₁ X := by
    have : ((replace e f' X Y).map b).submatrix (fun x : live m R => x.val) id =
        (X.map b).submatrix (fun x : live m R => x.val) id := by
      ext x y
      simp only [Matrix.submatrix_apply,Matrix.map_apply,id]
      rw [replace_out]
      rintro ⟨⟨u,v⟩,huv⟩
      have : e u = x.val := congrArg Prod.fst huv
      exact keepLive_notMem hmn R hR u (by rw [show keepLive m R hR u = x.val from this]; exact x.property)
    unfold E₁
    rw [this]
  have hB₂ (X : Matrix (Fin m) (Fin n) ι) (Y : Matrix (Fin (n - #R)) (Fin (n - #C)) ι) :
      (replace e f X Y).submatrix e g = X.submatrix e g := by
    ext x y
    simp only [Matrix.submatrix_apply]
    rw [replace_out]
    rintro ⟨⟨u,v⟩,huv⟩
    have : f v = y.val := congrArg Prod.snd huv
    exact keep_notMem C v (by rw [show keep C v = y.val from this]; exact y.property)
  have hshift (X : Matrix (Fin m) (Fin n) ι) (Y : Matrix (Fin (n - #R)) (Fin (n - #C)) ι) :
      shift R C i j (pad ((replace e f X Y).map A)) = shift R C i j (pad (X.map A)) := by
    apply shift_congr
    intro x y hxy
    unfold pad
    split
    · rename_i hx
      simp only [Matrix.map_apply]
      rw [replace_out]
      rintro ⟨⟨u,v⟩,huv⟩
      have h1 : keep R u = x := Fin.ext (congrArg (fun p : Fin m × Fin n => p.1.val) huv)
      have h2 : keep C v = y := congrArg Prod.snd huv
      rcases hxy with h | h
      · exact keep_notMem R u (h1 ▸ h)
      · exact keep_notMem C v (h2 ▸ h)
    · rfl
  have hM : n - #R = (n - K - r) + (K - (#R - r)) := by omega
  have hN : n - #C = (n - K - r) + (K - (#C - r)) := by omega
  have hdense : ∀ X, mass w (D X) ≤ (α ^ max (K - (#R - r)) (K - (#C - r))) ^ n := fun X =>
    hd _ _ (by omega) (by omega) (by omega) (by omega) _ _ _ hM hN (by omega) (by omega)
      (by omega) (by omega) _
  refine (mass_mono hpos hsub).trans ?_
  refine (mass_rect_le e f hpos hs E D (fun X Y => ?_) (fun X Y Z => ?_) hdense).trans ?_
  · unfold E
    rw [hB₂ X Y,hE₁ f X Y]
  · unfold D
    rw [hshift X Y]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (pow_nonneg hα _) _)
  have h1 : mass w E₁ ≤ (2:ℝ)^(q^pivotBound W K) * Exact.base b w (#R - r - (n-m)) ^ n := by
    let e' : live m R ↪ Fin m := ⟨Subtype.val,Subtype.val_injective⟩
    have h := mass_submatrix (w := w) e' (Function.Embedding.refl (Fin n)) hpos hs
      (fun Z => (Z.map b).rank + (#R - r - (n-m)) ≤ Fintype.card (live m R))
    have h' := mass_low_rank (b := b) hpos hs ha (I := live m R) (c := pivotBound W K)
      (by rw [Fintype.card_coe]; have := card_live_le hmn R; omega) (#R - r - (n-m)) n
    rw [← h] at h'
    simp only [Fintype.card_coe] at h'
    exact h'
  have h2 : mass w B₂ ≤ (2:ℝ)^(q^pivotBound W K) * Exact.base b w (#C - r) ^ (n - #R) := by
    have h := mass_transpose (w := w) (fun Z : Matrix C (Fin (n - #R)) ι =>
      (Z.map b).rank + (#C - r) ≤ Fintype.card C)
    have h' := mass_low_rank (b := b) hpos hs ha (I := C) (c := pivotBound W K)
      (by rw [Fintype.card_coe]; omega) (#C - r) (n - #R)
    rw [← h] at h'
    simp only [Fintype.card_coe] at h'
    refine (le_of_eq ?_).trans h'
    congr 1
    funext Y
    change ((Y.map b).rank + (#C - r) ≤ #C) = (((Y.map b)ᵀ).rank + (#C - r) ≤ #C)
    rw [Matrix.rank_transpose]
  refine (mass_rect_le e g hpos hs E₁ (fun _ => B₂) (fun X Y => hE₁ g X Y)
    (fun _ _ _ => Iff.rfl) (fun _ => h2)).trans ?_
  exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (by positivity)
    (pow_nonneg (Law.base_pos ⟨fun i => (hpos i).le,hs⟩ b _).le _))

end JSS.Proper
