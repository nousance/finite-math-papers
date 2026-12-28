module

public import Review.SymmGridProof.Cells
public import Review.SymmCountControlProof.Tuples

@[expose] public section

/-! # The weighted encoding of a pivot over a finite pool, for either transpose sign -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset FiniteMath.SymmCount FiniteMath.SymmWeight
open scoped Classical

variable {K : Type} [Field K] {s d : ℕ} {a : ℝ} {Γ : Pool K}

theorem split_weight {σ : Fin s → Fin s → Γ.Sym → ℝ} (h : IsSym Γ a σ) {U : Fin s → Fin s → Γ.Sym}
    (hU : ∀ i j, U i j = Γ.opp (U j i)) (G D E T : Finset (Fin s)) (gd : Disjoint G D) (ge : Disjoint G E)
    (gt : Disjoint G T) (de : Disjoint D E) (dt : Disjoint D T) (et : Disjoint E T) :
    bwt σ U ≤ (∏ z : Sym2 ↥G, cell (fun i j : ↥G => σ i j) (block U G) z) *
      ((∏ c : ↥D, wgt (rowGrid σ G c) (word U G c)) * ((∏ c : ↥E, wgt (rowGrid σ G c) (word U G c)) *
        ((∏ z : Sym2 ↥D, cell (fun i j : ↥D => σ i j) (block U D) z) *
          ((∏ z : Sym2 ↥E, cell (fun i j : ↥E => σ i j) (block U E) z) *
            ∏ c : ↥T, wgt (rowGrid σ G c) (word U G c))))) := by
  let inn : ∀ X : Finset (Fin s), Sym2 ↥X → Sym2 (Fin s) := fun X => Sym2.map Subtype.val
  let out : ∀ X : Finset (Fin s), ↥X × ↥G → Sym2 (Fin s) := fun X q => s(q.1.1, q.2.1)
  let ψ : Sym2 ↥G ⊕ (↥D × ↥G) ⊕ (↥E × ↥G) ⊕ Sym2 ↥D ⊕ Sym2 ↥E ⊕ (↥T × ↥G) → Sym2 (Fin s) :=
    Sum.elim (inn G) (Sum.elim (out D) (Sum.elim (out E) (Sum.elim (inn D) (Sum.elim (inn E) (out T)))))
  have iinn : ∀ X, Function.Injective (inn X) := fun X => Sym2.map.injective Subtype.val_injective
  have iout : ∀ X, Disjoint G X → Function.Injective (out X) := by
    rintro X hX ⟨c, i⟩ ⟨c', i'⟩ h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · exact absurd c.2 (disjoint_left.1 hX (by simp only at h1; rw [h1]; exact i'.2))
  -- membership tests separate the parts
  have mi : ∀ (X : Finset (Fin s)) (z : Sym2 ↥X) x, x ∈ inn X z → x ∈ X := by
    intro X z x hx
    obtain ⟨y, -, rfl⟩ := Sym2.mem_map.1 hx; exact y.2
  have ne : ∀ (X : Finset (Fin s)) (z : Sym2 ↥X), ∃ x, x ∈ inn X z := by
    intro X z
    induction z with
    | _ i j => exact ⟨i.1, Sym2.mem_mk_left _ _⟩
  have m1 : ∀ (X : Finset (Fin s)) (q : ↥X × ↥G), q.1.1 ∈ out X q := fun X q => Sym2.mem_mk_left _ _
  have m2 : ∀ (X : Finset (Fin s)) (q : ↥X × ↥G), q.2.1 ∈ out X q := fun X q => Sym2.mem_mk_right _ _
  have ii : ∀ X Y, Disjoint X Y → ∀ z w, inn X z ≠ inn Y w := by
    intro X Y hXY z w e
    obtain ⟨x, hx⟩ := ne X z
    exact disjoint_left.1 hXY (mi X z x hx) (mi Y w x (e ▸ hx))
  have go : ∀ X, Disjoint G X → ∀ z q, inn G z ≠ out X q := by
    intro X hX z q e
    exact disjoint_left.1 hX (mi G z _ (e ▸ m1 X q)) q.1.2
  have oi : ∀ X Y, Disjoint G Y → ∀ q w, out X q ≠ inn Y w := by
    intro X Y hY q w e
    exact disjoint_left.1 hY q.2.2 (mi Y w _ (e ▸ m2 X q))
  have oo : ∀ X Y, Disjoint X Y → Disjoint G X → ∀ q q', out X q ≠ out Y q' := by
    intro X Y hXY hX q q' e
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact disjoint_left.1 hXY q.1.2 (by rw [h1]; exact q'.1.2)
    · exact disjoint_left.1 hX q'.2.2 (by rw [← h1]; exact q.1.2)
  have hψ : Function.Injective ψ := by
    refine (iinn G).sumElim ((iout D gd).sumElim ((iout E ge).sumElim ((iinn D).sumElim
      ((iinn E).sumElim (iout T gt) fun z q => ?_) ?_) ?_) ?_) ?_
    · intro e; exact oi T E ge q z e.symm
    · rintro z (w | q)
      · exact ii D E de z w
      · intro e; exact oi T D gd q z e.symm
    · rintro q (w | w | q')
      · exact oi E D gd q w
      · exact oi E E ge q w
      · exact oo E T et ge q q'
    · rintro q (q' | w | w | q')
      · exact oo D E de gd q q'
      · exact oi D D gd q w
      · exact oi D E ge q w
      · exact oo D T dt gd q q'
    · rintro z (q | q | w | w | q)
      · exact go D gd z q
      · exact go E ge z q
      · exact ii G D gd z w
      · exact ii G E ge z w
      · exact go T gt z q
  refine (prod_sub_le (F := cell σ (symAt U)) (fun z => h.cell_nonneg _ z) (fun z => h.cell_le_one _ z)
    ψ hψ).trans (le_of_eq ?_)
  have p1 : ∀ X : Finset (Fin s), ∏ z : Sym2 ↥X, cell σ (symAt U) (inn X z) =
      ∏ z : Sym2 ↥X, cell (fun i j : ↥X => σ i j) (block U X) z := by
    intro X
    refine prod_congr rfl fun z _ => ?_
    induction z with
    | _ i j =>
      refine Eq.trans ?_ (cell_mk (h.comap (f := fun i : ↥X => i.1) Subtype.val_injective)
        (U := fun i j : ↥X => U i j) (fun _ _ => hU _ _) i j).symm
      exact cell_mk h hU i.1 j.1
  have p2 : ∀ X : Finset (Fin s), ∏ q : ↥X × ↥G, cell σ (symAt U) (out X q) =
      ∏ c : ↥X, wgt (rowGrid σ G c) (word U G c) := by
    intro X
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun c _ => prod_congr rfl fun i _ => ?_
    exact cell_mk h hU c.1 i.1
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type,
    Fintype.prod_sum_type, ← p1, ← p1, ← p1, ← p2, ← p2, ← p2]
  rfl

/-- The words of one omitted row, when the block on `G` is known. -/
theorem word_mass (a1 : 1 ≤ a) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (X G : Finset (Fin s)) (hX : X ⊆ G)
    (S : Finset (Fin s → Fin s → Γ.Sym)) (c : Fin s) (f : ℕ)
    (hf : X.card + rowsRank Λ₁ G ≤ f + rowsRank Λ₂ X)
    (hS : ∀ U ∈ S, ∀ V ∈ S, ∀ i ∈ G, ∀ j ∈ G, U i j = V i j)
    (h : ∀ U ∈ S, ∃ (α : Fin s → K) (β : Fin d → K), (∀ i ∉ X, α i = 0) ∧
      (entries Γ U).row c = Matrix.vecMul α (entries Γ U) + Λ₁.mulVec β ∧
      Λ₂.row c = Matrix.vecMul α Λ₂) {u : ↥G → Γ.Sym → ℝ} (hu : IsGrid a u) :
    mass (wgt u) (S.image fun U => word U G c) ≤ a ^ f := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨U₀, h₀⟩
  · simp only [image_empty, mass, sum_empty]; positivity
  let W := rowDifferences (entries Γ U₀) Λ₁ Λ₂ X G
  have hW : Module.finrank K W ≤ f := by
    have h' : Module.finrank K W + rowsRank Λ₂ X ≤ X.card + rowsRank Λ₁ G :=
      rowDifferences_finrank (entries Γ U₀) Λ₁ Λ₂ X G
    omega
  refine le_trans (spread_mass a1 hu W _ ?_) (pow_le_pow_right₀ a1 hW)
  have key : ∀ U ∈ S, ∃ (α : Fin s → K) (β : Fin d → K), (∀ i ∉ X, α i = 0) ∧
      spread Γ (word U G c) = cut K G (Matrix.vecMul α (entries Γ U₀) + Λ₁.mulVec β) ∧
      Λ₂.row c = Matrix.vecMul α Λ₂ := by
    intro U hU
    obtain ⟨α, β, h0, e1, e2⟩ := h U hU
    refine ⟨α, β, h0, ?_, e2⟩
    funext i
    rw [spread_word]
    change _ = if i ∈ G then _ else _
    split_ifs with hi
    · change (entries Γ U).row c i = _
      rw [e1, Pi.add_apply, Pi.add_apply]
      congr 1
      change ∑ k, α k * entries Γ U k i = ∑ k, α k * entries Γ U₀ k i
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ X
      · rw [show entries Γ U k i = entries Γ U₀ k i by
          simp [entries, hS U hU U₀ h₀ k (hX hk) i hi]]
      · rw [h0 k hk, zero_mul, zero_mul]
    · rfl
  intro a ha b hb
  obtain ⟨U, hU, rfl⟩ := mem_image.1 ha
  obtain ⟨V, hV, rfl⟩ := mem_image.1 hb
  obtain ⟨α, β, h0, e1, e2⟩ := key U hU
  obtain ⟨α', β', h0', e1', e2'⟩ := key V hV
  rw [e1, e1']
  exact mem_rowDifferences _ _ _ _ _ _ _ _ _ h0 h0' (e2.symm.trans e2')

theorem sum_prod4 {A B C D : Type} (P : Finset A) (Q : Finset B) (R : Finset C) (S : Finset D) (w : ℝ)
    (f : A → ℝ) (g : B → ℝ) (h : C → ℝ) (k : D → ℝ) :
    ∑ q ∈ P ×ˢ Q ×ˢ R ×ˢ S, w * (f q.1 * (g q.2.1 * (h q.2.2.1 * k q.2.2.2))) =
      w * ((∑ x ∈ P, f x) * ((∑ x ∈ Q, g x) * ((∑ x ∈ R, h x) * ∑ x ∈ S, k x))) := by
  rw [← mul_sum, sum_product]
  simp only [← mul_sum]
  rw [← sum_mul, sum_product]
  simp only [← mul_sum]
  rw [← sum_mul, sum_product]
  simp only [← mul_sum]
  rw [← sum_mul]

set_option maxHeartbeats 600000 in
/-- The weighted encoding, with an arbitrary bound `M` for the weight of the families of words
on the indices omitted on both sides. -/
theorem encoding_mass (a1 : 1 ≤ a) {σ : Fin s → Fin s → Γ.Sym → ℝ} (hσ : IsSym Γ a σ)
    (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (A T Δ₂ Δ₁ : Finset (Fin s))
    (h2 : Δ₂ ⊆ A \ T) (h1 : Δ₁ ⊆ Aᶜ \ T) (δ : ℕ) (c2 : Δ₂.card = δ) (c1 : Δ₁.card = δ)
    (g e : ℕ) (M : ℝ) (M0 : 0 ≤ M) (hg : (kept A T Δ₂ Δ₁).card = g)
    (he : e = rowsRank Λ₁ (A \ (T ∪ Δ₂)) + rowsRank Λ₂ (Aᶜ \ (T ∪ Δ₁)))
    (hM : ∀ U, Labelled Γ Λ₁ Λ₂ A T Δ₂ Δ₁ U →
      ∀ P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K,
      core (entries Γ U) Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1 → P * core (entries Γ U) Λ₁ Λ₂ T Δ₂ Δ₁ = 1 →
      (∑ x ∈ (univ : Finset (↥T → ↥(kept A T Δ₂ Δ₁) → Γ.Sym)).filter (fun x =>
        ∀ c c' : ↥T, c.1 < c'.1 →
          Fits Γ (entries Γ U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c.1 c'.1 (x c) (x c')),
        ∏ c : ↥T, wgt (rowGrid σ (kept A T Δ₂ Δ₁) c.1) (x c)) ≤ M) :
    (∑ U ∈ (univ : Finset (Fin s → Fin s → Γ.Sym)).filter (Labelled Γ Λ₁ Λ₂ A T Δ₂ Δ₁), bwt σ U) ≤
      a ^ (g.choose 2 + δ*(g+e) + (δ.choose 2 + δ.choose 2)) * (Γ.size:ℝ) ^ (g+δ+δ) * M := by
  have a0 : 0 ≤ a := by linarith
  set G := kept A T Δ₂ Δ₁ with hG
  set S := (univ : Finset (Fin s → Fin s → Γ.Sym)).filter (Labelled Γ Λ₁ Λ₂ A T Δ₂ Δ₁) with hSdef
  have mS : ∀ U ∈ S, Labelled Γ Λ₁ Λ₂ A T Δ₂ Δ₁ U := fun U hU => (mem_filter.1 hU).2
  -- disjointness of the parts
  have gT : Disjoint G T := by
    refine disjoint_left.2 fun i hi hT => ?_
    rw [hG, kept, mem_union] at hi
    rcases hi with hi | hi <;> exact (mem_sdiff.1 hi).2 (mem_union_left _ hT)
  have gD : Disjoint G Δ₂ := by
    refine disjoint_left.2 fun i hi hD => ?_
    exact mem_compl.1 (kept_sub₂ h2 hi) (mem_union_right _ hD)
  have gE : Disjoint G Δ₁ := by
    refine disjoint_left.2 fun i hi hD => ?_
    exact mem_compl.1 (kept_sub₁ h1 hi) (mem_union_right _ hD)
  have DE : Disjoint Δ₂ Δ₁ := disjoint_left.2 fun i hi hi' =>
    mem_compl.1 (mem_sdiff.1 (h1 hi')).1 (mem_sdiff.1 (h2 hi)).1
  have DT : Disjoint Δ₂ T := disjoint_left.2 fun i hi hi' => (mem_sdiff.1 (h2 hi)).2 hi'
  have ET : Disjoint Δ₁ T := disjoint_left.2 fun i hi hi' => (mem_sdiff.1 (h1 hi)).2 hi'
  have r2 : ∀ c ∈ Δ₂, IsGrid a (rowGrid σ G c) := fun c hc => hσ.row (disjoint_right.1 gD hc)
  have r1 : ∀ c ∈ Δ₁, IsGrid a (rowGrid σ G c) := fun c hc => hσ.row (disjoint_right.1 gE hc)
  have rT : ∀ c ∈ T, IsGrid a (rowGrid σ G c) := fun c hc => hσ.row (disjoint_right.1 gT hc)
  let Code := (_ : Sym2 ↥G → Γ.Sym) × ((↥Δ₂ → ↥G → Γ.Sym) × (↥Δ₁ → ↥G → Γ.Sym) ×
    (Sym2 ↥Δ₂ → Γ.Sym) × (Sym2 ↥Δ₁ → Γ.Sym))
  let φ : (Fin s → Fin s → Γ.Sym) → Code := fun U =>
    ⟨block U G, fun c => word U G c.1, fun c => word U G c.1, block U Δ₂, block U Δ₁⟩
  let bw : ∀ X : Finset (Fin s), (Sym2 ↥X → Γ.Sym) → ℝ := fun X f => ∏ z : Sym2 ↥X, cell (fun i j : ↥X => σ i j) f z
  let ww : ∀ X : Finset (Fin s), (↥X → ↥G → Γ.Sym) → ℝ := fun X f => ∏ c : ↥X, wgt (rowGrid σ G c.1) (f c)
  let cw : Code → ℝ := fun q => bw G q.1 * (ww Δ₂ q.2.1 * (ww Δ₁ q.2.2.1 * (bw Δ₂ q.2.2.2.1 * bw Δ₁ q.2.2.2.2)))
  have bw0 : ∀ X f, 0 ≤ bw X f := fun X f => Finset.prod_nonneg fun z _ => hσ.nonneg _ _ _
  have wg0 : ∀ c (x : ↥G → Γ.Sym), 0 ≤ wgt (rowGrid σ G c) x := fun c x =>
    Finset.prod_nonneg fun i _ => hσ.nonneg _ _ _
  have ww0 : ∀ X f, 0 ≤ ww X f := fun X f => Finset.prod_nonneg fun c _ => wg0 _ _
  have cw0 : ∀ q, 0 ≤ cw q := fun q => mul_nonneg (bw0 _ _) (mul_nonneg (ww0 _ _) (mul_nonneg (ww0 _ _)
    (mul_nonneg (bw0 _ _) (bw0 _ _))))
  have split : ∀ U ∈ S, bwt σ U ≤ cw (φ U) * ww T (fun c => word U G c.1) := by
    intro U hU
    refine (split_weight hσ (mS U hU).1 G Δ₂ Δ₁ T gD gE gT DE DT ET).trans (le_of_eq ?_)
    simp only [cw, bw, ww, φ]; ring
  have base : ∀ U ∈ S, ∀ V ∈ S, φ U = φ V → SameBase A T Δ₂ Δ₁ U V := by
    intro U hU V hV h
    have sU := (mS U hU).1
    have sV := (mS V hV).1
    have a : block U G = block V G := congrArg Sigma.fst h
    have h' := congrArg (fun x : Code => x.2) h
    have b := congrArg Prod.fst h'
    have c := congrArg (fun x => x.2.1) h'
    have e := congrArg (fun x => x.2.2.1) h'
    have f := congrArg (fun x => x.2.2.2) h'
    exact ⟨block_eq sU sV _ a, fun i hi j hj => congrFun (congrFun b ⟨i, hi⟩) ⟨j, hj⟩,
      fun i hi j hj => congrFun (congrFun c ⟨i, hi⟩) ⟨j, hj⟩, block_eq sU sV _ e, block_eq sU sV _ f⟩
  have fiber : ∀ q ∈ S.image φ, ∑ U ∈ S.filter (fun U => φ U = q), ww T (fun c => word U G c.1) ≤ M := by
    intro q hq
    obtain ⟨U₀, hU₀, rfl⟩ := mem_image.1 hq
    have L₀ := mS U₀ hU₀
    obtain ⟨P, p1, p2, -⟩ := L₀.2.2.2
    refine le_trans ?_ (hM U₀ L₀ P p1 p2)
    have inj : ∀ U ∈ S.filter (fun U => φ U = φ U₀), ∀ V ∈ S.filter (fun U => φ U = φ U₀),
        (fun c : ↥T => word U G c.1) = (fun c : ↥T => word V G c.1) → U = V := by
      intro U hU V hV hw
      have hU' := mem_filter.1 hU
      have hV' := mem_filter.1 hV
      exact (recover h1 h2 (mS U hU'.1) (mS V hV'.1)
        (base U hU'.1 V hV'.1 (hU'.2.trans hV'.2.symm))).2.2.2
        fun c hc => congrFun hw ⟨c, hc⟩
    rw [← sum_image (f := fun x => ww T x) (g := fun U (c : ↥T) => word U G c.1) inj]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => ww0 _ _
    intro x hx
    obtain ⟨U, hU, rfl⟩ := mem_image.1 hx
    have hU' := mem_filter.1 hU
    have L := mS U hU'.1
    obtain ⟨r1, r2, r3, -⟩ := recover h1 h2 L L₀ (base U hU'.1 U₀ hU₀ hU'.2)
    refine mem_filter.2 ⟨mem_univ _, fun c c' _ => ?_⟩
    have := fits_word h1 h2 L P (by rw [r1]; exact p1) (by rw [r1]; exact p2) c.1 c'.1
    unfold Fits at this ⊢
    rwa [r2, r3] at this
  have u1 := rowsRank_union Λ₁ (A \ (T ∪ Δ₂)) (Aᶜ \ (T ∪ Δ₁))
  have u2 := rowsRank_union Λ₂ (A \ (T ∪ Δ₂)) (Aᶜ \ (T ∪ Δ₁))
  have v1 := rowsRank_le_card Λ₂ (A \ (T ∪ Δ₂))
  have v2 := rowsRank_le_card Λ₁ (Aᶜ \ (T ∪ Δ₁))
  have cG : (A \ (T ∪ Δ₂)).card + (Aᶜ \ (T ∪ Δ₁)).card = g := by
    rw [← hg, hG, kept, card_union_of_disjoint]
    exact disjoint_left.2 fun x hx hx' => mem_compl.1 (mem_sdiff.1 hx').1 (mem_sdiff.1 hx).1
  obtain ⟨f₂, hf₂⟩ : ∃ f₂, f₂ + rowsRank Λ₂ (A \ (T ∪ Δ₂)) =
      (A \ (T ∪ Δ₂)).card + rowsRank Λ₁ G := ⟨_, Nat.sub_add_cancel (by omega)⟩
  obtain ⟨f₁, hf₁⟩ : ∃ f₁, f₁ + rowsRank Λ₁ (Aᶜ \ (T ∪ Δ₁)) =
      (Aᶜ \ (T ∪ Δ₁)).card + rowsRank Λ₂ G := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have hff : f₂ + f₁ ≤ g + e := by
    rw [hG] at hf₂ hf₁; unfold kept at hf₂ hf₁; omega
  let R₂ : (Sym2 ↥G → Γ.Sym) → ↥Δ₂ → Finset (↥G → Γ.Sym) := fun a c =>
    (S.filter fun U => block U G = a).image fun U => word U G c.1
  let R₁ : (Sym2 ↥G → Γ.Sym) → ↥Δ₁ → Finset (↥G → Γ.Sym) := fun a c =>
    (S.filter fun U => block U G = a).image fun U => word U G c.1
  have same : ∀ a, ∀ U ∈ S.filter (fun U => block U G = a), ∀ V ∈ S.filter (fun U => block U G = a),
      ∀ i ∈ G, ∀ j ∈ G, U i j = V i j := by
    intro a U hU V hV
    have hU' := mem_filter.1 hU
    have hV' := mem_filter.1 hV
    exact block_eq (mS U hU'.1).1 (mS V hV'.1).1 G (hU'.2.trans hV'.2.symm)
  have cR₂ : ∀ b c, mass (wgt (rowGrid σ G c.1)) (R₂ b c) ≤ a ^ f₂ := fun b c =>
    word_mass a1 Λ₁ Λ₂ (A \ (T ∪ Δ₂)) G subset_union_left _ c.1 f₂ hf₂.ge (same b)
      (fun U hU => (mS U (mem_filter.1 hU).1).2.1 c.1 c.2) (r2 c.1 c.2)
  have cR₁ : ∀ b c, mass (wgt (rowGrid σ G c.1)) (R₁ b c) ≤ a ^ f₁ := fun b c =>
    word_mass a1 Λ₂ Λ₁ (Aᶜ \ (T ∪ Δ₁)) G subset_union_right _ c.1 f₁ hf₁.ge (same b)
      (fun U hU => by
        have L := mS U (mem_filter.1 hU).1
        obtain ⟨α, β, h0, e1, e2⟩ := L.2.2.1 c.1 c.2
        refine ⟨α, Γ.ε • β, h0, ?_, e2⟩
        have ht : (entries Γ U).transpose = Γ.ε • entries Γ U := by
          ext i j; exact symm_entries L.1 j i
        have h2 : (entries Γ U).row c.1 = Γ.ε • (entries Γ U).col c.1 := by
          funext i; exact symm_entries L.1 c.1 i
        rw [h2, e1, ← Matrix.vecMul_transpose, ht, smul_add, Matrix.vecMul_smul, smul_smul, Γ.sq,
          one_smul, Matrix.mulVec_smul]) (r1 c.1 c.2)
  have m0 : ∀ c (X : Finset (↥G → Γ.Sym)), 0 ≤ mass (wgt (rowGrid σ G c)) X := fun c X =>
    mass_nonneg (wg0 c) X
  have pw : ∀ (X : Finset (Fin s)) (R : ↥X → Finset (↥G → Γ.Sym)) (f : ℕ),
      (∀ c, mass (wgt (rowGrid σ G c.1)) (R c) ≤ a^f) →
      ∑ x ∈ Fintype.piFinset R, ww X x ≤ a^(X.card*f) := by
    intro X R f hR
    rw [← prod_univ_sum R (fun c x => wgt (rowGrid σ G c.1) x), Nat.mul_comm, pow_mul]
    calc ∏ c : ↥X, ∑ x ∈ R c, wgt (rowGrid σ G c.1) x ≤ ∏ _c : ↥X, a^f :=
          prod_le_prod₀ (fun c _ => m0 _ _) fun c _ => hR c
      _ = _ := by rw [prod_const, card_univ, Fintype.card_coe]
  have pb : ∀ X : Finset (Fin s), ∑ f : Sym2 ↥X → Γ.Sym, bw X f ≤ a^X.card.choose 2 * (Γ.size:ℝ)^X.card :=
    fun X => hσ.sub_sum X
  have img : ∑ q ∈ S.image φ, cw q ≤
      a ^ (g.choose 2 + δ*(g+e) + (δ.choose 2 + δ.choose 2)) * (Γ.size:ℝ) ^ (g+δ+δ) := by
    calc ∑ q ∈ S.image φ, cw q ≤ ∑ q ∈ (univ : Finset (Sym2 ↥G → Γ.Sym)).sigma fun a =>
          Fintype.piFinset (R₂ a) ×ˢ Fintype.piFinset (R₁ a) ×ˢ
            (univ : Finset (Sym2 ↥Δ₂ → Γ.Sym)) ×ˢ (univ : Finset (Sym2 ↥Δ₁ → Γ.Sym)), cw q := by
          refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun q _ _ => cw0 q
          obtain ⟨U, hU, rfl⟩ := mem_image.1 hx
          have hU' : U ∈ S.filter fun V => block V G = block U G := mem_filter.2 ⟨hU, rfl⟩
          exact mem_sigma.2 ⟨mem_univ _, mem_product.2
            ⟨Fintype.mem_piFinset.2 fun c => mem_image_of_mem (fun U => word U G c.1) hU',
              mem_product.2
              ⟨Fintype.mem_piFinset.2 fun c => mem_image_of_mem (fun U => word U G c.1) hU',
                mem_product.2 ⟨mem_univ _, mem_univ _⟩⟩⟩⟩
      _ = ∑ b, bw G b * ((∑ x ∈ Fintype.piFinset (R₂ b), ww Δ₂ x) * ((∑ x ∈ Fintype.piFinset (R₁ b), ww Δ₁ x) *
            ((∑ f, bw Δ₂ f) * ∑ f, bw Δ₁ f))) := by
          rw [sum_sigma]
          refine sum_congr rfl fun b _ => ?_
          exact sum_prod4 _ _ _ _ (bw G b) (ww Δ₂) (ww Δ₁) (bw Δ₂) (bw Δ₁)
      _ ≤ ∑ b, bw G b * (a^(δ*f₂) * (a^(δ*f₁) * ((a^δ.choose 2 * (Γ.size:ℝ)^δ) * (a^δ.choose 2 * (Γ.size:ℝ)^δ)))) := by
          refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (bw0 _ _)
          have e1 := pw Δ₂ (R₂ b) f₂ (cR₂ b)
          have e2 := pw Δ₁ (R₁ b) f₁ (cR₁ b)
          have e3 := pb Δ₂
          have e4 := pb Δ₁
          rw [c2] at e1 e3
          rw [c1] at e2 e4
          have n2 : 0 ≤ ∑ x ∈ Fintype.piFinset (R₁ b), ww Δ₁ x := sum_nonneg fun _ _ => ww0 _ _
          have n3 : 0 ≤ ∑ f, bw Δ₂ f := sum_nonneg fun _ _ => bw0 _ _
          have n4 : 0 ≤ ∑ f, bw Δ₁ f := sum_nonneg fun _ _ => bw0 _ _
          gcongr
      _ = (∑ b, bw G b) * (a^(δ*f₂) * (a^(δ*f₁) * ((a^δ.choose 2 * (Γ.size:ℝ)^δ) * (a^δ.choose 2 * (Γ.size:ℝ)^δ)))) := by
          rw [sum_mul]
      _ ≤ (a^g.choose 2 * (Γ.size:ℝ)^g) * (a^(δ*f₂) * (a^(δ*f₁) * ((a^δ.choose 2 * (Γ.size:ℝ)^δ) * (a^δ.choose 2 * (Γ.size:ℝ)^δ)))) := by
          have := pb G
          rw [hg] at this
          gcongr
      _ = a^(g.choose 2 + δ*(f₂+f₁) + (δ.choose 2 + δ.choose 2)) * (Γ.size:ℝ)^(g+δ+δ) := by ring
      _ ≤ _ := by gcongr
  calc ∑ U ∈ S, bwt σ U ≤ ∑ U ∈ S, cw (φ U) * ww T (fun c => word U G c.1) := sum_le_sum split
    _ = ∑ q ∈ S.image φ, ∑ U ∈ S.filter (fun U => φ U = q), cw (φ U) * ww T (fun c => word U G c.1) :=
        (sum_fiberwise_of_maps_to (fun U hU => mem_image_of_mem φ hU) _).symm
    _ ≤ ∑ q ∈ S.image φ, cw q * M := by
        refine sum_le_sum fun q hq => ?_
        calc _ = ∑ U ∈ S.filter (fun U => φ U = q), cw q * ww T (fun c => word U G c.1) :=
              sum_congr rfl fun U hU => by rw [(mem_filter.1 hU).2]
          _ = cw q * ∑ U ∈ S.filter (fun U => φ U = q), ww T (fun c => word U G c.1) := (mul_sum _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (fiber q hq) (cw0 q)
    _ = (∑ q ∈ S.image φ, cw q) * M := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right img M0


end FiniteMath.SymmGrid
