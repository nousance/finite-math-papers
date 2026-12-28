module

public import Review.SymmGridProof.Dense
public import Review.SymmWeightProof.Tuples

@[expose] public section

/-! # The weighted cost of the families in the encoding, over a finite pool -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset Matrix FiniteMath.SymmCount
open FiniteMath.SymmWeight (mass mass_nonneg mass_mono when loss loss_nonneg family_mass label_mass heavy_mass)
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] {l : ℕ} {b : Module.Basis (Fin l) ℚ K} {Γ : Pool K} {s d : ℕ}

/-- Read a word off the kept coordinates. -/
def readOff (K : Type) [Field K] (G₀ G : Finset (Fin s)) (d : ℕ) : (↥G ⊕ Fin d → K) →ₗ[K] (Fin s → K) where
  toFun v i := if h : i ∈ G ∧ i ∈ G₀ then v (Sum.inl ⟨i, h.1⟩) else 0
  map_add' v w := by ext i; by_cases h : i ∈ G ∧ i ∈ G₀ <;> simp [h]
  map_smul' t v := by ext i; by_cases h : i ∈ G ∧ i ∈ G₀ <;> simp [h]

theorem readOff_row (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (h1 : Δ₁ ⊆ Aᶜ \ T)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K) (c : Fin s)
    (x : ↥(kept A T Δ₂ Δ₁) → Γ.Sym) :
    readOff K (kept A T Δ₂ Δ₁) (T ∪ Δ₁)ᶜ d (rowMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x) = spread Γ x := by
  ext i
  change (if h : i ∈ (T ∪ Δ₁)ᶜ ∧ i ∈ kept A T Δ₂ Δ₁ then
    rowMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x (Sum.inl ⟨i, h.1⟩) else 0) = _
  by_cases h : i ∈ kept A T Δ₂ Δ₁
  · rw [dite_eq_left ⟨kept_sub₁ h1 h, h⟩]
    exact ite_eq_left h
  · rw [dite_eq_right (fun h' => h h'.2)]
    simp only [spread, h, dite_false]

theorem readOff_col (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (h2 : Δ₂ ⊆ A \ T)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K) (c : Fin s)
    (x : ↥(kept A T Δ₂ Δ₁) → Γ.Sym) :
    readOff K (kept A T Δ₂ Δ₁) (T ∪ Δ₂)ᶜ d (colMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x) = Γ.ε • spread Γ x := by
  ext i
  change (if h : i ∈ (T ∪ Δ₂)ᶜ ∧ i ∈ kept A T Δ₂ Δ₁ then
    colMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x (Sum.inl ⟨i, h.1⟩) else 0) = _
  by_cases h : i ∈ kept A T Δ₂ Δ₁
  · rw [dite_eq_left ⟨kept_sub₂ h2 h, h⟩]
    exact congrArg (Γ.ε * ·) (ite_eq_left h)
  · rw [dite_eq_right (fun h' => h h'.2)]
    simp only [spread, h, dite_false, Pi.smul_apply, smul_zero]

theorem readOff_col' (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (h2 : Δ₂ ⊆ A \ T)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K) (c : Fin s)
    (x : ↥(kept A T Δ₂ Δ₁) → Γ.Sym) :
    (Γ.ε • readOff K (kept A T Δ₂ Δ₁) (T ∪ Δ₂)ᶜ d) (colMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x) = spread Γ x := by
  rw [LinearMap.smul_apply, readOff_col _ _ _ _ _ _ _ h2, smul_smul, Γ.sq, one_smul]

/-- The exponent for the heights of the test tables. -/
def tableA (n₀ c₀ l : ℕ) : ℝ := (((62*n₀+3*l)*(62*n₀+3*l+6*c₀+2) + 3*l : ℕ):ℝ)

set_option maxHeartbeats 800000 in
/-- The weighted families of one label, at one `s` where the rectangle theorem holds. -/
theorem tuple_mass {β B η a : ℝ} {q n₀ c₀ : ℕ} (hs : 1 ≤ s) (hd : 2*d ≤ s) (hq : 1 ≤ q) (hcard : Γ.size ≤ 2^q) (hR : RectK b β (tableA n₀ c₀ l) B Γ.size s)
    (hn : l ≤ n₀) (hc : 1 ≤ c₀) (hΓ : Γ.Int b c₀) (a1 : 1 ≤ a)
    (hB : 0 ≤ B) (h0 : 0 < η) (h1 : η ≤ 1) (hη : (s:ℝ)^(-β) ≤ η/64) (h4 : (4:ℝ)⁻¹^(q*s) ≤ η^2/(32*s))
    (U : Matrix (Fin s) (Fin s) K) (hU : IntK b (c₀*(s+2)) U)
    (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (t₁ : TameK b (c₀*(s+2)) (n₀*s) Λ₁) (t₂ : TameK b (c₀*(s+2)) (n₀*s) Λ₂)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (hΔ₂ : Δ₂ ⊆ A \ T) (hΔ₁ : Δ₁ ⊆ Aᶜ \ T)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (p1 : core U Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1) (p2 : P * core U Λ₁ Λ₂ T Δ₂ Δ₁ = 1)
    (u : Fin s → ↥(kept A T Δ₂ Δ₁) → Γ.Sym → ℝ) (hu : ∀ c, IsGrid a (u c)) (m : ℕ)
    (hl : (s:ℝ) * a^(kept A T Δ₂ Δ₁).card * η^m ≤ 1) :
    (∑ x ∈ (univ : Finset (↥T → ↥(kept A T Δ₂ Δ₁) → Γ.Sym)).filter (fun x =>
        ∀ c c' : ↥T, c.1 < c'.1 → Fits Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c.1 c'.1 (x c) (x c')),
        ∏ c : ↥T, wgt (u c.1) (x c)) ≤
      2^T.card * (Real.sqrt (2*s/η *
        (lossK q β B (η/2) s ^ 2 * a^Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d))))^T.card *
          (a^(kept A T Δ₂ Δ₁).card)^m := by
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have b0 := card_border_le (d := d) (by omega : d ≤ s) (T ∪ Δ₁)ᶜ
  set Z := lossK q β B (η/2) s ^ 2 * a^Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) with hZ
  have lone : 1 ≤ lossK q β B (η/2) s := by
    unfold lossK loss
    have e1 : 1 ≤ 72*(s:ℝ)^2/(η/2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have e2 : (1:ℝ) ≤ (2:ℝ)^(B * (s:ℝ)^(1-β)) := Real.one_le_rpow one_le_two (by positivity)
    have e3 : (1:ℝ) ≤ (q:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hq)
    exact one_le_mul_of_one_le_of_one_le e3 (one_le_mul_of_one_le_of_one_le e1 e2)
  have Z1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le (one_le_pow₀ lone) (one_le_pow₀ a1)
  have q1 : 1 ≤ 2*(s:ℝ)/η*Z := by
    have : 1 ≤ 2*(s:ℝ)/η := by rw [le_div_iff₀ h0]; linarith
    exact one_le_mul_of_one_le_of_one_le this Z1
  let ω : Fin s × (↥(kept A T Δ₂ Δ₁) → Γ.Sym) → ℝ := fun q => wgt (u q.1) q.2
  have w0 : ∀ q, 0 ≤ ω q := fun q => (hu q.1).wgt_nonneg _
  have cW : ∀ S : Finset (↥(kept A T Δ₂ Δ₁) → Γ.Sym), S.card ≤ 2^(q*s) := by
    intro S
    refine (card_le_univ S).trans ?_
    rw [Fintype.card_fun, Fintype.card_coe, Nat.pow_mul]
    have := card_le_univ (kept A T Δ₂ Δ₁); rw [Fintype.card_fin] at this
    exact (Nat.pow_le_pow_right Γ.size_pos this).trans (Nat.pow_le_pow_left hcard _)
  have lab : ∀ c, mass ω (univ.filter fun a : Fin s × (↥(kept A T Δ₂ Δ₁) → Γ.Sym) => a.1 = c) ≤
      a^(kept A T Δ₂ Δ₁).card := by
    intro c
    rw [label_mass]
    have := (hu c).sum_le
    rwa [Fintype.card_coe] at this
  refine family_mass (fun i j : Fin s => i < j) (T.orderIsoOfFin rfl).toEquiv (fun c : ↥T => c.1)
    (fun i j hij => (T.orderIsoOfFin rfl).strictMono hij) (fun a b => Fits Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P a.1 b.1 a.2 b.2) w0 η
    (a^(kept A T Δ₂ Δ₁).card) _ h0 (one_le_pow₀ a1) (Real.one_le_sqrt.2 q1) (fun c => by convert lab c) ?_ m ?_ _
    fun x hx => (mem_filter.1 hx).2
  · intro c X
    refine Real.le_sqrt_of_sq_le ?_
    have θ0 : 0 < η/(2*(s:ℝ)) := by positivity
    have key := heavy_mass w0 (fun a b => Fits Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P a.1 b.1 a.2 b.2) c η (η/(2*s)) Z h0
      (by rw [div_le_one (by positivity)]; linarith) (by rw [Fintype.card_fin]) ?_
      (by rw [Fintype.card_fin]; exact q1) X
    · rw [Fintype.card_fin] at key; convert key
    intro c' S S' hS hS' hd'
    have c1 : 1 ≤ c₀*(s+2) := Nat.mul_pos hc (by omega)
    have N0 : s*l ≤ n₀*s := by rw [Nat.mul_comm s l]; exact Nat.mul_le_mul_right s hn
    have hΓ' : Γ.Int b (c₀*(s+2)) := ⟨fun x => (hΓ.1 x).mono (Nat.le_mul_of_pos_right _ (by omega)), hΓ.2.mono (Nat.le_mul_of_pos_right _ (by omega))⟩
    have tt := tame_table c1 (by omega : d ≤ s) N0 hΓ' U hU Λ₁ Λ₂ t₁ t₂ A T Δ₂ Δ₁ P p1 p2 c c'
    set F := testTable Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c c' with hF
    have rk : ∀ v : K, (big b (F - Matrix.of fun _ _ => v)).rank ≤ (3*l)*s := by
      intro v
      let R : Matrix (↥(kept A T Δ₂ Δ₁) → Γ.Sym) (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) K :=
        Matrix.of fun x => rowMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x
      let C : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(kept A T Δ₂ Δ₁) → Γ.Sym) K :=
        P * (Matrix.of fun x => colMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x)ᵀ
      have e : F - Matrix.of (fun _ _ => v) = Matrix.fromCols R (Matrix.of fun _ (_ : Unit) => (1:K)) *
          Matrix.fromRows C (Matrix.of fun (_ : Unit) _ => -v) := by
        rw [Matrix.fromCols_mul_fromRows]
        ext x y
        simp only [Matrix.sub_apply, Matrix.add_apply, hF, testTable, Matrix.mul_assoc, Matrix.of_apply, R, C]
        rw [sub_eq_add_neg]
        congr 1
        simp [Matrix.mul_apply]
      rw [e]
      refine (big_rank_mul _ _).trans ?_
      have : Fintype.card ((↥(T ∪ Δ₁)ᶜ ⊕ Fin d) ⊕ Unit) ≤ 3*s := by
        rw [Fintype.card_sum, Fintype.card_unit]; omega
      calc _ ≤ 3*s*l := Nat.mul_le_mul_right l this
        _ = _ := by ring
    have fine : ∀ γ, Fine b (tableA n₀ c₀ l) s (F - Matrix.of fun _ _ => Γ.val γ) := by
      intro γ
      have iv : IntK b (c₀*(s+2)) (-(Matrix.of fun _ _ => Γ.val γ) :
          Matrix (↥(kept A T Δ₂ Δ₁) → Γ.Sym) (↥(kept A T Δ₂ Δ₁) → Γ.Sym) K) := by
        intro i j
        change IntB _ (reg b (-Γ.val γ))
        rw [map_neg]; exact (hΓ'.1 γ).neg
      have t3 := tt.add iv.tame
      rw [← sub_eq_add_neg] at t3
      exact TameK.fine hs (by omega) (t3.mono (by ring_nf; omega : _ ≤ (6*c₀)*(s+2)) (by ring_nf; omega : _ ≤ (62*n₀)*s)) (rk _)
    have big : ∀ m : ℝ, η/(2*(s:ℝ)) ≤ m → (4:ℝ)⁻¹^(q*s) ≤ η/2/8*m := by
      intro m hm
      refine h4.trans ?_
      calc η^2/(32*(s:ℝ)) = η/2/8*(η/(2*(s:ℝ))) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    refine pair_mass hs hq hR (by positivity : 0 < η/2) (by linarith) a1
      (rowMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c) (colMap Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c') P _ p1
      (readOff K (kept A T Δ₂ Δ₁) (T ∪ Δ₁)ᶜ d) (Γ.ε • readOff K (kept A T Δ₂ Δ₁) (T ∪ Δ₂)ᶜ d)
      ?_ ?_ ?_ ?_ F (testTable_apply _ _ _ _ _ _ _ _ _ _) fine (pad_grid a1 (hu c)) (pad_grid a1 (hu c'))
      (hu c).wgt_nonneg (hu c).wgt_le_one (hu c').wgt_nonneg (hu c').wgt_le_one ?_ ?_
      S S' (cW S) (cW S') (big _ hS) (big _ hS') ?_
    · intro x y h
      rw [readOff_row _ _ _ _ _ _ _ hΔ₁, readOff_row _ _ _ _ _ _ _ hΔ₁] at h
      exact spread_inj h
    · intro x y h
      rw [readOff_col' _ _ _ _ _ _ _ hΔ₂, readOff_col' _ _ _ _ _ _ _ hΔ₂] at h
      exact spread_inj h
    · intro x i; rw [readOff_row _ _ _ _ _ _ _ hΔ₁]; exact spread_mem x i
    · intro x i; rw [readOff_col' _ _ _ _ _ _ _ hΔ₂]; exact spread_mem x i
    · intro x; rw [readOff_row _ _ _ _ _ _ _ hΔ₁]; exact (pad_wgt _ x).le
    · intro x; rw [readOff_col' _ _ _ _ _ _ _ hΔ₂]; exact (pad_wgt _ x).le
    · refine hd'.trans (le_of_eq ?_)
      refine sum_congr rfl fun q _ => ?_
      rw [hF, testTable_apply]; rfl
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hl
    have : mass ω univ = ∑ c, ∑ x, ω (c, x) := Fintype.sum_prod_type _
    rw [this]
    calc _ ≤ ∑ _c : Fin s, a^(kept A T Δ₂ Δ₁).card := sum_le_sum fun c _ => by
          rw [← label_mass]; exact lab c
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end FiniteMath.SymmGrid
