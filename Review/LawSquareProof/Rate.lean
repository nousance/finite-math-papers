module

public import Review.LawSquareProof.Rectangle

/-! Exponential saving off the vanishing-minor event. All short-relation
branches are discharged using the Section 21 search. The long-relation
branch at corank at least two uses the doubled strip. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper.SquareProof

open Matrix Finset Filter Shannon JSS.Sparse JSS.Moving JSS.Shannon.Residual
open scoped Classical Topology

variable {q n k W : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] {w : ι → ℝ}
  {A : ι → ℤ_[q]} {F : Type*} [Field F] {a : ι → F}

def outside (a : ι → F) (k : ℕ) (X : Matrix (Fin n) (Fin n) ι) : Prop :=
  (X.map a).rank + k ≤ n ∧ ¬Minor (n-k) (X.map a)

def Gap (a : ι → F) (k : ℕ) (w : ι → ℝ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ T < Exact.base a w k ∧ ∀ᶠ p in moving w,
    mass p.1 (outside (n := p.2) a k) ≤ T^p.2

def DenseGap (a : ι → F) (k : ℕ) (w : ι → ℝ) (b : ι → ZMod q) : Prop :=
  ∃ β : ℝ, 0 < β ∧ β < Exact.base a w k ∧ ∃ W₀ : ℕ, ∀ W ≥ W₀, ∀ᶠ p in moving w,
    mass p.1 (residual (n := p.2) a k W b) ≤ β^p.2

theorem dense_many (law : Law w) (two : Two w) (flat : Flat w) (hk : 2 ≤ k)
    (hb : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (ha : ∀ m n (M : Matrix (Fin m) (Fin n) ι),
      (M.map (fun i ↦ (A i : ℚ_[q]))).rank ≤ (M.map a).rank) :
    DenseGap a k w (fun i => PadicInt.toZMod (A i)) := by
  obtain ⟨α,hα,hαM⟩ : ∃ α, Real.exp (-entropy w) < α ∧ α^(k+1) < Exact.base a w k := by
    have h : ∀ᶠ α : ℝ in 𝓝[>] (Real.exp (-entropy w)), α^(k+1) < Exact.base a w k :=
      ((continuous_pow (k+1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
        (numeric_zero law two a)
    obtain ⟨α,h1,h2⟩ := (h.and eventually_mem_nhdsWithin).exists
    exact ⟨α,h2,h1⟩
  obtain ⟨δ,ε,hδ,hδα,hε,hexp⟩ := slack_entropy hα
  obtain ⟨W₀,h⟩ := extra_rows_flat (r := k-1) law two flat hb hε (by omega) 2
  refine ⟨α^(k+1),pow_pos (hδ.trans hδα) _,hαM,W₀,fun W hW => ?_⟩
  obtain ⟨N₀,hN₀⟩ := box (P := fun v n => ∀ m : ℕ, n ≤ m → m ≤ n+2 →
    ∀ U : Matrix (Fin m) (Fin n) ℤ_[q],
      (∑ X : Matrix (Fin m) (Fin n) ι, if Sided 0 W (k-1) (X.map A + U) then
        ∏ i, ∏ j, v (X i j) else 0) ≤
      Real.exp (-(((k-1+(m-n) : ℕ):ℝ) * n * (entropy w - ε)))) (h W hW)
  filter_upwards [tendsto_fst.eventually (eventually_positive w),tendsto_fst.eventually hN₀,
    tendsto_snd.eventually (eventually_ge_atTop (N₀ + k)),
    tendsto_snd.eventually (sparse_width_loss hδ.le hδα 1)] with p hv hp hn hwidth
  rcases p with ⟨v,_|n⟩
  · dsimp only at hn
    omega
  dsimp only at hv hp hn hwidth ⊢
  have h1 := hp n (by omega) (n+2) (by omega) le_rfl 0
  simp only [add_zero] at h1
  rw [← mass_eq,hexp,show k-1+(n+2-n) = k+1 by omega] at h1
  refine ((residual_le_rectangle hv.1 hv.2 ha hk (by omega)).trans h1).trans ?_
  rw [← pow_mul,← pow_mul,Nat.mul_comm (k+1),Nat.mul_comm (k+1),pow_mul,pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hδ.le _) (hwidth _ (by omega) (by omega)) _

theorem no_labels (hk : 0 < k) (hn : k+2 ≤ n) {X : Matrix (Fin n) (Fin n) ι}
    (hX : outside a k X) : ¬(Occurs a k X ∨ Occurs a k Xᵀ) := by
  rintro (⟨f,hf,hit⟩ | ⟨f,hf,hit⟩)
  · exact hX.2 (hit.minor hf hk hn)
  · exact hX.2 (by simpa only [transpose_map,transpose_transpose] using (hit.minor hf hk hn).transpose)

theorem gap_of_dense (law : Law w) (two : Two w) (ha : Function.Injective a) (hk : 0 < k)
    (hcard : Fintype.card ι < q)
    (hb : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (ref : SameProducts a (fun i => PadicInt.toZMod (A i)))
    (hrank : ∀ m n (M : Matrix (Fin m) (Fin n) ι),
      (M.map (fun i ↦ (A i : ℚ_[q]))).rank ≤ (M.map a).rank)
    (dense : DenseGap a k w (fun i => PadicInt.toZMod (A i))) : Gap a k w := by
  let b := fun i => PadicInt.toZMod (A i)
  have hM := law.base_pos a k
  obtain ⟨W₁,θ,hθ,hθM,hstrip⟩ := strip_rate (K := k) (A := A) law two hb hM 0
    (fun d₁ d₂ => ¬(d₁ = 0 ∧ d₂ = 0))
    (fun d₁ d₂ h₁ h₂ hne => by
      have := numeric_square (k := k) (a := a) law two ha h₁ h₂ hne
      rw [← ref.eq_base,← ref.eq_base w d₂] at this
      exact this)
  obtain ⟨β,hβ,hβM,W₂,hzero⟩ := dense
  let W := max (max W₁ W₂) 1
  let c := pivotBound W k
  obtain ⟨C,hC,h₃⟩ := hstrip W ((le_max_left _ _).trans (le_max_left _ _))
  have h₄ := hzero W ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨τ,hτ,hτM,hgap⟩ := terminal_pattern law two hb hcard hk c
  rw [ref.eq_base] at hτM
  let s := max τ (max β θ)
  have hs : 0 < s := hβ.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨T,hsT,hTM⟩ := exists_between (max_lt hτM (max_lt hβM hθM))
  let D : ℝ := (2:ℝ)^(q^c) + 1 + C
  have hD : 0 ≤ D := by unfold D; positivity
  have habs := polynomial_absorption hs.le hsT (C := 4 * ((c:ℝ)+1) * D) (by positivity) (4*c)
  refine ⟨T,hs.trans hsT,hTM,?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_positive w),tendsto_fst.eventually hgap,
    h₃,h₄,tendsto_snd.eventually habs,tendsto_snd.eventually (eventually_ge_atTop (k+2))]
    with p hv hg h₃ h₄ hab hn
  rcases p with ⟨v,n⟩
  dsimp only at hv hg h₃ h₄ hab hn ⊢
  have h2c : 0 ≤ (2:ℝ)^(q^c) := by positivity
  have rowsbound (R : Finset (Fin n)) (hR : #R ≤ c) : mass v (fun X : Matrix (Fin n) (Fin n) ι =>
      ((X.map b).submatrix (fun x : R => x.val) id).rank + k ≤ #R ∧ ¬Occurs a k X) ≤ D * s^n :=
    (rows_off (b := b) hv.1 hv.2 ref hτ hg R hR).trans
      (mul_le_mul (by unfold D; linarith) (pow_le_pow_left₀ hτ (le_max_left _ _) n) (pow_nonneg hτ n) hD)
  have h := union_bound (A := A) (K := k) (W := W) (k := k) hv.1 (le_max_right _ _) (le_refl n)
    (by omega) (outside a k)
    (fun X hX => by
      have h1 := hrank n n X
      rw [Matrix.map_map]
      exact (Nat.add_le_add_right h1 k).trans hX.1) (t := D * s^n) (by positivity) ?_ ?_ ?_ ?_
  · refine h.trans (le_trans (le_of_eq ?_) hab)
    ring
  · intro R hR
    exact (mass_mono hv.1 (fun X hX => ⟨hX.1,fun h => no_labels hk hn hX.2 (Or.inl h)⟩)).trans (rowsbound R hR)
  · intro C hC
    have ht := mass_transpose (w := v) (fun X : Matrix (Fin n) (Fin n) ι =>
      ((X.map b).submatrix (fun x : C => x.val) id).rank + k ≤ #C ∧ ¬Occurs a k X)
    refine (mass_mono hv.1 (fun X hX => ⟨?_,fun h => no_labels hk hn hX.2 (Or.inr h)⟩)).trans
      (ht.le.trans (rowsbound C hC))
    rw [Matrix.transpose_map,← Matrix.transpose_submatrix,Matrix.rank_transpose]
    exact hX.1
  · intro R C r i j hvalid hne
    have hθn : θ^n ≤ s^n := pow_le_pow_left₀ hθ.le ((le_max_right _ _).trans (le_max_right _ _)) n
    exact (h₃ n le_rfl (Nat.sub_self n) R C r i j hvalid (hne rfl)).trans
      (mul_le_mul (by unfold D; linarith) hθn (pow_nonneg hθ.le n) hD)
  · intro _
    exact h₄.trans ((pow_le_pow_left₀ hβ.le ((le_max_left _ _).trans (le_max_right _ _)) n).trans
      (le_mul_of_one_le_left (pow_nonneg hs.le _) (by unfold D; linarith)))

variable [Algebra ℚ F]

theorem gap_many (ha : Function.Injective a) (hk : 2 ≤ k) (law : Law w) (two : Two w) (flat : Flat w) :
    Gap a k w := by
  obtain ⟨q,hq,hcard,A,heq,hz,_,hprod,hrank⟩ := exists_specialization_multiplicative a (Fintype.card ι)
  have : Fact q.Prime := hq
  have hb : Function.Injective (fun i => PadicInt.toZMod (A i)) := fun i j h => ha ((heq i j).mp h)
  exact gap_of_dense (A := A) law two ha (by omega) hcard hb ⟨hz,hprod⟩ hrank
    (dense_many law two flat hk hb hrank)

theorem gap_unequal (ha : Function.Injective a) (hk : 0 < k) (law : Law w) (flat : ¬Flat w) :
    Gap a k w := by
  have neq : Unequal w := by
    unfold Flat at flat
    push Not at flat
    obtain ⟨i,j,h1,h2,h3⟩ := flat
    exact ⟨i,j,h1,h2,h3⟩
  obtain ⟨T,hT,hTM,h⟩ := complement law neq hk a ha
  refine ⟨T,hT,hTM,?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_positive w),h,
    tendsto_snd.eventually (eventually_ge_atTop (k+2))] with p hv hp hn
  exact (mass_mono hv.1 (fun X hX => ⟨hX.1,fun ho => no_labels hk hn hX (occurs_label ho)⟩)).trans hp

end JSS.Proper.SquareProof
