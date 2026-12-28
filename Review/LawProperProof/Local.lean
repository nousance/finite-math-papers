module

public import Review.LawProperProof.Minor

/-! The bound outside the patterns near one law. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Matrix Finset Filter Shannon JSS.Sparse JSS.Moving JSS.Shannon.Residual
open scoped Classical Topology

variable {q n k W : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] {w : ι → ℝ}
  {A : ι → ℤ_[q]} {F : Type*} [Field F] {a : ι → F} [Algebra ℚ F]

theorem complement_rect (law : Law w) (two : Two w) (ha : Function.Injective a) (hk : 0 < k) :
    ∃ T : ℝ, 0 < T ∧ T < Exact.base a w k ∧ ∀ᶠ p in moving w, ∀ m : ℕ, m + 1 = p.2 →
      mass p.1 (fun X : Matrix (Fin m) (Fin p.2) ι =>
        (X.map a).rank + k ≤ m ∧ ¬Occurs a k X) ≤ T^p.2 := by
  obtain ⟨q,hq,hcard,A,heq,hz,_,hprod,hrank⟩ := exists_specialization_multiplicative a (Fintype.card ι)
  have : Fact q.Prime := hq
  let b := fun i => PadicInt.toZMod (A i)
  have hb : Function.Injective b := fun i j h => ha ((heq i j).mp h)
  have ref : SameProducts a b := ⟨hz,hprod⟩
  have hM := law.base_pos a k
  obtain ⟨W₀,θ,hθ,hθM,hstrip⟩ := strip_rate (K := k+1) (A := A) law two hb hM 1 (fun _ _ => True)
    (fun d₁ d₂ _ h₂ _ => by
      have := numeric_rect (k := k) (a := a) (d₁ := d₁) law two ha h₂
      rw [← ref.eq_base,← ref.eq_base w d₂] at this
      exact this)
  let W := max W₀ 1
  let c := pivotBound W (k+1)
  obtain ⟨C₃,hC₃,h₃⟩ := hstrip W (le_max_left _ _)
  obtain ⟨τ,hτ,hτM,hgap⟩ := terminal_pattern law two hb hcard hk c
  rw [ref.eq_base] at hτM
  obtain ⟨β,hβ,hβM⟩ := exists_between (drop_base law two ha k)
  have hβ0 : 0 < β := (law.base_pos a _).trans hβ
  have hnext : ∀ᶠ v in near w, Exact.base b v (k+1) < β := by
    rw [← ref.eq_base] at hβ
    exact ((continuous_base b (k+1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hβ
  let s := max τ (max β θ)
  have hs : 0 ≤ s := hτ.trans (le_max_left _ _)
  have hs0 : 0 < s := hβ0.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨T,hsT,hTM⟩ := exists_between (max_lt hτM (max_lt hβM hθM))
  let D : ℝ := (2:ℝ)^(q^c) + (2:ℝ)^(q^c) * β⁻¹ + C₃
  have hD : 0 ≤ D := by unfold D; positivity
  have habs := polynomial_absorption hs hsT (C := 4 * ((c:ℝ)+1) * D) (by positivity) (4*c)
  refine ⟨T,hs0.trans hsT,hTM,?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_positive w),tendsto_fst.eventually hgap,
    tendsto_fst.eventually hnext,h₃,tendsto_snd.eventually habs] with p hv hg hnx h₃ hab
  rcases p with ⟨v,n⟩
  dsimp only at hv hg hnx h₃ hab ⊢
  intro m hmn
  have hτn : τ^n ≤ s^n := pow_le_pow_left₀ hτ (le_max_left _ _) n
  have hβn : β^n ≤ s^n := pow_le_pow_left₀ hβ0.le ((le_max_left _ _).trans (le_max_right _ _)) n
  have hθn : θ^n ≤ s^n := pow_le_pow_left₀ hθ.le ((le_max_right _ _).trans (le_max_right _ _)) n
  have hsn : 0 ≤ s^n := pow_nonneg hs n
  have hD₁ : (2:ℝ)^(q^c) ≤ D := by unfold D; linarith [show 0 ≤ (2:ℝ)^(q^c) * β⁻¹ by positivity]
  have hD₂ : (2:ℝ)^(q^c) * β⁻¹ ≤ D := by unfold D; linarith [show 0 ≤ (2:ℝ)^(q^c) by positivity]
  have hD₃ : C₃ ≤ D := by
    unfold D
    linarith [show 0 ≤ (2:ℝ)^(q^c) * β⁻¹ by positivity,show 0 ≤ (2:ℝ)^(q^c) by positivity]
  have h := union_bound (A := A) (K := k+1) (W := W) (k := k) hv.1 (le_max_right _ _)
    (show m ≤ n by omega) (by omega)
    (fun X : Matrix (Fin m) (Fin n) ι => (X.map a).rank + k ≤ m ∧ ¬Occurs a k X)
    (fun X hX => by
      have h1 := hrank m n X
      rw [Matrix.map_map]
      exact (Nat.add_le_add_right h1 k).trans hX.1) (t := D * s^n) (by positivity) ?_ ?_ ?_ ?_
  · refine h.trans (le_trans (le_of_eq ?_) hab)
    ring
  · intro R hR
    refine (mass_mono hv.1 (fun X hX => ⟨hX.1,hX.2.2⟩)).trans
      ((rows_off (b := b) hv.1 hv.2 ref hτ hg R hR).trans ?_)
    exact mul_le_mul hD₁ hτn (pow_nonneg hτ n) hD
  · intro C hC
    refine (mass_mono hv.1 (fun X hX => hX.1)).trans
      ((cols_low (b := b) hv.1 hv.2 hb C hC (k+1)).trans ?_)
    have h0 := (Law.base_pos ⟨fun i => (hv.1 i).le,hv.2⟩ b (k+1)).le
    have h1 := pow_le_pow_left₀ h0 hnx.le m
    have h2 : β^m = β⁻¹ * β^n := by
      rw [← hmn,pow_succ]
      field_simp
    calc
      _ ≤ (2:ℝ)^(q^c) * (β⁻¹ * β^n) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2:ℝ)^(q^c) * β⁻¹) * β^n := by ring
      _ ≤ _ := mul_le_mul hD₂ hβn (pow_nonneg hβ0.le n) hD
  · intro R C r i j hvalid _
    exact (h₃ m (by omega) (by omega) R C r i j hvalid trivial).trans
      (mul_le_mul hD₃ hθn (pow_nonneg hθ.le n) hD)
  · intro e
    omega

/-- The square near a law that is uniform on its support. -/
theorem complement_flat (law : Law w) (two : Two w) (flat : Flat w) (ha : Function.Injective a)
    (hk : 0 < k) :
    ∃ T : ℝ, 0 < T ∧ T < Exact.base a w k ∧ ∀ᶠ p in moving w,
      mass p.1 (fun X : Matrix (Fin p.2) (Fin p.2) ι =>
        ((X.map a).rank + k ≤ p.2 ∧ Minor (p.2-k) (X.map a)) ∧
          ¬(Occurs a k X ∨ Occurs a k Xᵀ)) ≤ T^p.2 := by
  obtain ⟨q,hq,hcard,A,heq,hz,_,hprod,hrank⟩ := exists_specialization_multiplicative a (Fintype.card ι)
  have : Fact q.Prime := hq
  let b := fun i => PadicInt.toZMod (A i)
  have hb : Function.Injective b := fun i j h => ha ((heq i j).mp h)
  have ref : SameProducts a b := ⟨hz,hprod⟩
  have hM := law.base_pos a k
  obtain ⟨W₁,θ,hθ,hθM,hstrip⟩ := strip_rate (K := k) (A := A) law two hb hM 0
    (fun d₁ d₂ => ¬(d₁ = 0 ∧ d₂ = 0))
    (fun d₁ d₂ h₁ h₂ hne => by
      have := numeric_square (k := k) (a := a) law two ha h₁ h₂ hne
      rw [← ref.eq_base,← ref.eq_base w d₂] at this
      exact this)
  obtain ⟨α,hα,hαM⟩ : ∃ α, Real.exp (-entropy w) < α ∧ α^(k+1) < Exact.base a w k := by
    have h : ∀ᶠ α : ℝ in 𝓝[>] (Real.exp (-entropy w)), α^(k+1) < Exact.base a w k :=
      (((continuous_pow (k+1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).eventually_lt_const
        (numeric_zero law two a)
    obtain ⟨α,h1,h2⟩ := (h.and (eventually_mem_nhdsWithin)).exists
    exact ⟨α,h2,h1⟩
  have hα0 : 0 < α := (Real.exp_pos _).trans hα
  obtain ⟨W₂,hzero⟩ := zero_case (A := A) (a := a) law two flat hb hrank hα k
  let W := max (max W₁ W₂) 1
  let c := pivotBound W k
  obtain ⟨C₃,hC₃,h₃⟩ := hstrip W ((le_max_left _ _).trans (le_max_left _ _))
  have h₄ := hzero W ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨τ,hτ,hτM,hgap⟩ := terminal_pattern law two hb hcard hk c
  rw [ref.eq_base] at hτM
  let β := α^(k+1)
  have hβ0 : 0 < β := pow_pos hα0 _
  let s := max τ (max β θ)
  have hs : 0 ≤ s := hτ.trans (le_max_left _ _)
  have hs0 : 0 < s := hβ0.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨T,hsT,hTM⟩ := exists_between (max_lt hτM (max_lt hαM hθM))
  let D : ℝ := (2:ℝ)^(q^c) + 2 + C₃
  have hD : 0 ≤ D := by unfold D; positivity
  have habs := polynomial_absorption hs hsT (C := 4 * ((c:ℝ)+1) * D) (by positivity) (4*c+k)
  refine ⟨T,hs0.trans hsT,hTM,?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_positive w),tendsto_fst.eventually hgap,
    h₃,h₄,tendsto_snd.eventually habs] with p hv hg h₃ h₄ hab
  rcases p with ⟨v,n⟩
  dsimp only at hv hg h₃ h₄ hab ⊢
  have hτn : τ^n ≤ s^n := pow_le_pow_left₀ hτ (le_max_left _ _) n
  have hβn : β^n ≤ s^n := pow_le_pow_left₀ hβ0.le ((le_max_left _ _).trans (le_max_right _ _)) n
  have hθn : θ^n ≤ s^n := pow_le_pow_left₀ hθ.le ((le_max_right _ _).trans (le_max_right _ _)) n
  have hsn : 0 ≤ s^n := pow_nonneg hs n
  have hp1 : (1:ℝ) ≤ ((n:ℝ)+1)^k := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have h2c : 0 ≤ (2:ℝ)^(q^c) := by positivity
  have hlift {x y : ℝ} (hx : x ≤ D) (hx0 : 0 ≤ x) (hy : y ≤ s^n) (hy0 : 0 ≤ y) :
      x * y ≤ D * ((n:ℝ)+1)^k * s^n :=
    mul_le_mul (hx.trans (le_mul_of_one_le_right hD hp1)) hy hy0 (by positivity)
  have rowsbound (R : Finset (Fin n)) (hR : #R ≤ c) : mass v (fun X : Matrix (Fin n) (Fin n) ι =>
      ((X.map b).submatrix (fun x : R => x.val) id).rank + k ≤ #R ∧ ¬Occurs a k X) ≤
      D * ((n:ℝ)+1)^k * s^n :=
    (rows_off (b := b) hv.1 hv.2 ref hτ hg R hR).trans
      (hlift (by unfold D; linarith) h2c hτn (pow_nonneg hτ n))
  have h := union_bound (A := A) (K := k) (W := W) (k := k) hv.1 (le_max_right _ _) (le_refl n) (by omega)
    (fun X : Matrix (Fin n) (Fin n) ι => ((X.map a).rank + k ≤ n ∧ Minor (n-k) (X.map a)) ∧
      ¬(Occurs a k X ∨ Occurs a k Xᵀ))
    (fun X hX => by
      have h1 := hrank n n X
      rw [Matrix.map_map]
      exact (Nat.add_le_add_right h1 k).trans hX.1.1) (t := D * ((n:ℝ)+1)^k * s^n) (by positivity) ?_ ?_ ?_ ?_
  · refine h.trans (le_trans (le_of_eq ?_) hab)
    rw [pow_add]
    ring
  · intro R hR
    exact (mass_mono hv.1 (fun X hX => ⟨hX.1,fun h => hX.2.2 (Or.inl h)⟩)).trans (rowsbound R hR)
  · intro C hC
    have ht := mass_transpose (w := v) (fun X : Matrix (Fin n) (Fin n) ι =>
      ((X.map b).submatrix (fun x : C => x.val) id).rank + k ≤ #C ∧ ¬Occurs a k X)
    refine (mass_mono hv.1 (fun X hX => ⟨?_,fun h => hX.2.2 (Or.inr h)⟩)).trans
      (ht.le.trans (rowsbound C hC))
    have h1 := hX.1
    have e : (Xᵀ.map b).submatrix (fun x : C => x.val) id =
        ((X.map b).submatrix id (fun x : C => x.val))ᵀ := rfl
    rw [e,Matrix.rank_transpose]
    exact h1
  · intro R C r i j hvalid hne
    exact (h₃ n le_rfl (Nat.sub_self n) R C r i j hvalid (hne rfl)).trans
      (hlift (by unfold D; linarith) hC₃ hθn (pow_nonneg hθ.le n))
  · intro _
    refine (mass_mono hv.1 (fun X hX => ⟨hX.1,hX.2.1,hX.2.2.1.1,hX.2.2.1.2⟩)).trans (h₄.trans ?_)
    have : 2 * ((n:ℝ)+1)^k * (α^(k+1))^n ≤ D * ((n:ℝ)+1)^k * s^n :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by unfold D; linarith) (by positivity)) hβn
        (by positivity) (by positivity)
    exact this

end JSS.Proper
