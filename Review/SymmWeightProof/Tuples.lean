module

public import Review.SymmWeightProof.Lists

@[expose] public section

/-! # The weighted cost of the families in the encoding -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmWeight
open Finset Matrix FiniteMath.SymmCount
open scoped Classical

/-- Families of words on ordered labels, as lists. -/
theorem family_embed {W L : Type} [Fintype W] [Fintype L] {Lab : Type} [Fintype Lab] (lt : Lab → Lab → Prop) {R : ℕ} (e : Fin R ≃ L)
    (l : L → Lab) (he : ∀ i j, i < j → lt (l (e i)) (l (e j)))
    (r : Lab × W → Lab × W → Prop) {ω : Lab × W → ℝ} (w0 : ∀ x, 0 ≤ ω x) (C : Finset (L → W))
    (hC : ∀ x ∈ C, ∀ c c' : L, lt (l c) (l c') → r (l c, x c) (l c', x c')) :
    ∑ x ∈ C, ∏ c, ω (l c, x c) ≤
      listMass ω (chains r R (fun i => univ.filter fun a => a.1 = l (e i)) univ) := by
  let φ : (L → W) → Fin R → Lab × W := fun x i => (l (e i), x (e i))
  have inj : Function.Injective φ := by
    intro x y hxy
    funext c
    have h := congrFun hxy (e.symm c)
    have h' : x (e (e.symm c)) = y (e (e.symm c)) := congrArg Prod.snd h
    rwa [e.apply_symm_apply] at h'
  have pe : ∀ x, ∏ c, ω (l c, x c) = ∏ i, ω (φ x i) := fun x =>
    (Equiv.prod_comp e (fun c => ω (l c, x c))).symm
  have h1 : ∑ x ∈ C, ∏ c, ω (l c, x c) = ∑ z ∈ C.image φ, ∏ i, ω (z i) := by
    rw [sum_image fun x _ y _ h => inj h]
    exact sum_congr rfl fun x _ => pe x
  rw [h1]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => Finset.prod_nonneg fun i _ => w0 _
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
  exact (mem_chains _ _ _ _ _).2 ⟨fun i => ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, rfl⟩⟩,
    fun i j hij => hC x hx _ _ (he i j hij)⟩

/-- Families of words on ordered labels, with every earlier-to-later test required. -/
theorem family_mass {W L : Type} [Fintype W] [Fintype L] {Lab : Type} [Fintype Lab] (lt : Lab → Lab → Prop) {R : ℕ} (e : Fin R ≃ L)
    (l : L → Lab) (he : ∀ i j, i < j → lt (l (e i)) (l (e j)))
    (r : Lab × W → Lab × W → Prop) {ω : Lab × W → ℝ} (w0 : ∀ x, 0 ≤ ω x)
    (η N h : ℝ) (h0 : 0 < η) (hN : 1 ≤ N) (hh : 1 ≤ h)
    (hN' : ∀ c, mass ω (univ.filter fun a : Lab × W => a.1 = c) ≤ N)
    (hH : ∀ (c : Lab) (X : Finset (Lab × W)), mass ω ((X ∩ univ.filter fun a => a.1 = c).filter
      fun a => η * mass ω X < mass ω (X.filter (r a))) ≤ h)
    (m : ℕ) (hm : mass ω univ * η^m ≤ 1) (C : Finset (L → W))
    (hC : ∀ x ∈ C, ∀ c c' : L, lt (l c) (l c') → r (l c, x c) (l c', x c')) :
    ∑ x ∈ C, ∏ c, ω (l c, x c) ≤ 2^R * h^R * N^m :=
  (family_embed lt e l he r w0 C hC).trans (chains_mass_le w0 r η h0 N h hN hh R _ (fun i => hN' _)
    (fun i X => by convert hH (l (e i)) X) univ m hm)

variable {s d : ℕ}

theorem label_mass {W : Type} [Fintype W] (ω : Fin s × W → ℝ) (c : Fin s) :
    mass ω (univ.filter fun a : Fin s × W => a.1 = c) = ∑ x, ω (c, x) := by
  have : (univ.filter fun a : Fin s × W => a.1 = c) = univ.image fun x => (c, x) := by
    ext ⟨a, b⟩; simp [eq_comm]
  unfold mass
  rw [this, sum_image fun x _ y _ h => (Prod.mk.inj h).2]

/-- The weighted families of one label, at one `s` where the rectangle theorem holds. -/
theorem tuple_mass {β B η a : ℝ} (hs : 1 ≤ s) (hd : 2*d ≤ s) (hR : RectangleAt β 869 B s) (a1 : 1 ≤ a)
    (hB : 0 ≤ B) (h0 : 0 < η) (h1 : η ≤ 1) (hη : (s:ℝ)^(-β) ≤ η/64) (h4 : (4:ℝ)⁻¹^s ≤ η^2/(32*s))
    (U : Matrix (Fin s) (Fin s) ℚ) (hU : IntB (s+2) U)
    (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℚ) (t₁ : Tame (s+2) (2*s) Λ₁) (t₂ : Tame (s+2) (2*s) Λ₂)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (hΔ₂ : Δ₂ ⊆ A \ T) (hΔ₁ : Δ₁ ⊆ Aᶜ \ T)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) ℚ)
    (p1 : core U Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1) (p2 : P * core U Λ₁ Λ₂ T Δ₂ Δ₁ = 1)
    (u : Fin s → ↥(kept A T Δ₂ Δ₁) → Bool → ℝ) (hu : ∀ c, IsGrid a (u c)) (l : ℕ)
    (hl : (s:ℝ) * a^(kept A T Δ₂ Δ₁).card * η^l ≤ 1) :
    (∑ x ∈ (univ : Finset (↥T → ↥(kept A T Δ₂ Δ₁) → Bool)).filter (fun x =>
        ∀ c c' : ↥T, c.1 < c'.1 → Fits U Λ₁ Λ₂ A T Δ₂ Δ₁ P c.1 c'.1 (x c) (x c')),
        ∏ c : ↥T, wgt (u c.1) (x c)) ≤
      2^T.card * (Real.sqrt (2*s/η *
        (loss β B (η/2) s ^ 2 * a^Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d))))^T.card *
          (a^(kept A T Δ₂ Δ₁).card)^l := by
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have b0 := card_border_le (d := d) (by omega : d ≤ s) (T ∪ Δ₁)ᶜ
  set Z := loss β B (η/2) s ^ 2 * a^Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) with hZ
  have lone : 1 ≤ loss β B (η/2) s := by
    unfold loss
    have e1 : 1 ≤ 72*(s:ℝ)^2/(η/2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have e2 : (1:ℝ) ≤ (2:ℝ)^(B * (s:ℝ)^(1-β)) := Real.one_le_rpow one_le_two (by positivity)
    exact one_le_mul_of_one_le_of_one_le e1 e2
  have Z1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le (one_le_pow₀ lone) (one_le_pow₀ a1)
  have q1 : 1 ≤ 2*(s:ℝ)/η*Z := by
    have : 1 ≤ 2*(s:ℝ)/η := by rw [le_div_iff₀ h0]; linarith
    exact one_le_mul_of_one_le_of_one_le this Z1
  let ω : Fin s × (↥(kept A T Δ₂ Δ₁) → Bool) → ℝ := fun q => wgt (u q.1) q.2
  have w0 : ∀ q, 0 ≤ ω q := fun q => (hu q.1).wgt_nonneg _
  have cW : ∀ S : Finset (↥(kept A T Δ₂ Δ₁) → Bool), S.card ≤ 2^s := by
    intro S
    refine (card_le_univ S).trans ?_
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    refine Nat.pow_le_pow_right two_pos ?_
    have := card_le_univ (kept A T Δ₂ Δ₁); rwa [Fintype.card_fin] at this
  have lab : ∀ c, mass ω (univ.filter fun a : Fin s × (↥(kept A T Δ₂ Δ₁) → Bool) => a.1 = c) ≤
      a^(kept A T Δ₂ Δ₁).card := by
    intro c
    rw [label_mass]
    have := (hu c).sum_le
    rwa [Fintype.card_coe] at this
  refine family_mass (fun i j : Fin s => i < j) (T.orderIsoOfFin rfl).toEquiv (fun c : ↥T => c.1)
    (fun i j hij => (T.orderIsoOfFin rfl).strictMono hij) (fun a b => Fits U Λ₁ Λ₂ A T Δ₂ Δ₁ P a.1 b.1 a.2 b.2) w0 η
    (a^(kept A T Δ₂ Δ₁).card) _ h0 (one_le_pow₀ a1) (Real.one_le_sqrt.2 q1) (fun c => by convert lab c) ?_ l ?_ _
    fun x hx => (mem_filter.1 hx).2
  · intro c X
    refine Real.le_sqrt_of_sq_le ?_
    have θ0 : 0 < η/(2*(s:ℝ)) := by positivity
    have key := heavy_mass w0 (fun a b => Fits U Λ₁ Λ₂ A T Δ₂ Δ₁ P a.1 b.1 a.2 b.2) c η (η/(2*s)) Z h0
      (by rw [div_le_one (by positivity)]; linarith) (by rw [Fintype.card_fin]) ?_
      (by rw [Fintype.card_fin]; exact q1) X
    · rw [Fintype.card_fin] at key; convert key
    intro c' S S' hS hS' hd'
    have tt := tame_table (by omega : 1 ≤ s+2) (by omega : d ≤ s) U hU Λ₁ Λ₂ t₁ t₂ A T Δ₂ Δ₁ P p1 p2 c c'
    set F := testTable U Λ₁ Λ₂ A T Δ₂ Δ₁ P c c' with hF
    have rk : ∀ v : ℚ, (F - Matrix.of fun _ _ => v).rank ≤ 3*s := by
      intro v
      let R : Matrix (↥(kept A T Δ₂ Δ₁) → Bool) (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) ℚ :=
        Matrix.of fun x => rowMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x
      let C : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(kept A T Δ₂ Δ₁) → Bool) ℚ :=
        P * (Matrix.of fun x => colMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x)ᵀ
      have e : F - Matrix.of (fun _ _ => v) = Matrix.fromCols R (Matrix.of fun _ (_ : Unit) => (1:ℚ)) *
          Matrix.fromRows C (Matrix.of fun (_ : Unit) _ => -v) := by
        rw [Matrix.fromCols_mul_fromRows]
        ext x y
        simp only [Matrix.sub_apply, Matrix.add_apply, hF, testTable, Matrix.mul_assoc, Matrix.of_apply, R, C]
        rw [sub_eq_add_neg]
        congr 1
        simp [Matrix.mul_apply]
      rw [e]
      refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
      rw [Fintype.card_sum, Fintype.card_unit]; omega
    have big : ∀ m : ℝ, η/(2*(s:ℝ)) ≤ m → (4:ℝ)⁻¹^s ≤ η/2/8*m := by
      intro m hm
      refine h4.trans ?_
      calc η^2/(32*(s:ℝ)) = η/2/8*(η/(2*(s:ℝ))) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    refine pair_mass hs hR (by positivity : 0 < η/2) (by linarith) a1
      (rowMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c) (colMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c') P _ p1
      (readOff (kept A T Δ₂ Δ₁) (T ∪ Δ₁)ᶜ d) (readOff (kept A T Δ₂ Δ₁) (T ∪ Δ₂)ᶜ d)
      ?_ ?_ ?_ ?_ F (testTable_apply _ _ _ _ _ _ _ _ _ _) ?_ ?_ (pad_grid a1 (hu c)) (pad_grid a1 (hu c'))
      (hu c).wgt_nonneg (hu c).wgt_le_one (hu c').wgt_nonneg (hu c').wgt_le_one ?_ ?_
      S S' (cW S) (cW S') (big _ hS) (big _ hS') ?_
    · intro x y h
      rw [readOff_row _ _ _ _ _ _ _ hΔ₁, readOff_row _ _ _ _ _ _ _ hΔ₁] at h
      exact spread_inj h
    · intro x y h
      rw [readOff_col _ _ _ _ _ _ _ hΔ₂, readOff_col _ _ _ _ _ _ _ hΔ₂] at h
      exact spread_inj h
    · intro x i; rw [readOff_row _ _ _ _ _ _ _ hΔ₁]; exact spread_binary x i
    · intro x i; rw [readOff_col _ _ _ _ _ _ _ hΔ₂]; exact spread_binary x i
    · intro v _
      have : ((F - Matrix.of fun _ _ => v).rank : ℝ) ≤ 3*s := by exact_mod_cast rk v
      have h3 : (3:ℝ)*s ≤ 869*s := by gcongr; norm_num
      exact this.trans h3
    · intro v hv n I J
      by_cases hz : ((F - Matrix.of fun _ _ => v).submatrix I J).det = 0
      · rw [hz, height_zero]
        exact Real.one_le_rpow (by linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]) (by positivity)
      · have hn := (minor_le_rank _ I J hz).trans (rk v)
        have iv : IntB (s+2) (-(Matrix.of fun _ _ => v) :
            Matrix (↥(kept A T Δ₂ Δ₁) → Bool) (↥(kept A T Δ₂ Δ₁) → Bool) ℚ) := by
          refine IntB.neg fun i j => ?_
          rcases hv with rfl | rfl
          · exact ⟨0, by simp, by rw [abs_zero]; push_cast; omega⟩
          · exact ⟨1, by simp, by rw [abs_one]; push_cast; omega⟩
        have t3 := tt.add iv.tame
        rw [← sub_eq_add_neg] at t3
        have := (t3.mono (by omega : 5*(s+2) + (s+2) ≤ 6*(s+2)) (by omega : 76*s+0 ≤ 76*s)).height
          (by omega) (3*s) n I J hn
        exact this.trans (bound_pow hs)
    · intro x; rw [readOff_row _ _ _ _ _ _ _ hΔ₁]; exact (pad_wgt _ x).le
    · intro x; rw [readOff_col _ _ _ _ _ _ _ hΔ₂]; exact (pad_wgt _ x).le
    · refine hd'.trans (le_of_eq ?_)
      refine sum_congr rfl fun q _ => ?_
      rw [hF, testTable_apply]; rfl
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hl
    have : mass ω univ = ∑ c, ∑ x, ω (c, x) := Fintype.sum_prod_type _
    rw [this]
    calc _ ≤ ∑ _c : Fin s, a^(kept A T Δ₂ Δ₁).card := sum_le_sum fun c _ => by
          rw [← label_mass]; exact lab c
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end FiniteMath.SymmWeight
