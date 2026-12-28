module

public import Review.LawProperProof.Strip
public import Review.LawProperProof.ExtraRows

/-! The two residual deficiencies enter through their maximum. This gives a
strict saving at every law with two letters. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Filter Finset Matrix Shannon JSS.Sparse JSS.Moving
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {q K k W : ℕ} [Fact q.Prime]
  {A : ι → ℤ_[q]} {F : Type*} [Field F] {a : ι → F}

theorem base_zero (law : Law w) (a : ι → F) : Exact.base a w 0 = 1 := by simp [Exact.base,law.2]

theorem base_antitone (law : Law w) (two : Two w) (ha : Function.Injective a) :
    StrictAnti (Exact.base a w) := strictAnti_nat_of_succ_lt fun d => drop_base law two ha d

theorem exp_entropy_lt_one (law : Law w) (two : Two w) : Real.exp (-entropy w) < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (entropy_pos law two))

/-- The weak comparison for every law with two letters. -/
theorem weak_gap (law : Law w) (two : Two w) (a : ι → F) {d : ℕ} (hd : d ≤ k) :
    Exact.base a w d * Real.exp (-entropy w) ^ (k-d) ≤ Exact.base a w k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : d = 0 := by omega
    subst this
    simp
  let := two.nontrivial
  have hB := law.base_pos a k
  have h0 : 0 ≤ ∑ i : Pos w, if a i.val = 0 then restrict w i else 0 :=
    sum_nonneg fun i _ => ite_nonneg (restrict_pos w i).le le_rfl
  have h1 : Exact.base a w d ≤ Exact.base a w k ^ ((d:ℝ)/k) := by
    rw [← restrict_base law a d,← restrict_base law a k]
    exact RateGap.base_interpolation h0 (restrict_pos w) (restrict_sum law) hk hd
  have h2 : Real.exp (-entropy w) ^ (k-d) ≤ Exact.base a w k ^ (((k-d : ℕ):ℝ)/k) := by
    rw [← RateGap.pow_rpow_ratio (Real.exp_pos _).le hk (k-d)]
    exact Real.rpow_le_rpow (by positivity) (entropy_le_rate a law k) (by positivity)
  refine (mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg hB.le _)).trans_eq ?_
  rw [← Real.rpow_add hB,← add_div,← Nat.cast_add,Nat.add_sub_cancel' hd,
    div_self (by exact_mod_cast hk.ne'),Real.rpow_one]

/-- One column more than rows. -/
theorem numeric_rect (law : Law w) (two : Two w) (ha : Function.Injective a) {d₁ d₂ : ℕ}
    (h₂ : d₂ < k+1) :
    Exact.base a w (d₁-1) * Exact.base a w d₂ *
      Real.exp (-entropy w) ^ max (k+1-d₁) (k+1-d₂) < Exact.base a w k := by
  have hE := exp_entropy_lt_one law two
  have hE0 := Real.exp_pos (-entropy w)
  have hanti := base_antitone law two ha
  have h1 : Exact.base a w (d₁-1) ≤ 1 := (hanti.antitone (Nat.zero_le _)).trans_eq (base_zero law a)
  have p1 := law.base_pos a (d₁-1)
  have p2 := law.base_pos a d₂
  calc
    _ ≤ 1 * Exact.base a w d₂ * Real.exp (-entropy w) ^ (k+1-d₂) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right h1 p2.le) ?_ (by positivity) (by positivity)
      exact pow_le_pow_of_le_one hE0.le hE.le (le_max_right _ _)
    _ ≤ Exact.base a w (k+1) := by
      rw [one_mul]
      exact weak_gap law two a h₂.le
    _ < _ := hanti (Nat.lt_succ_self k)

/-- A square with at least one short relation. -/
theorem numeric_square (law : Law w) (two : Two w) (ha : Function.Injective a) {d₁ d₂ : ℕ}
    (h₁ : d₁ < k) (h₂ : d₂ < k) (hne : ¬(d₁ = 0 ∧ d₂ = 0)) :
    Exact.base a w d₁ * Exact.base a w d₂ *
      Real.exp (-entropy w) ^ max (k-d₁) (k-d₂) < Exact.base a w k := by
  have hE0 := Real.exp_pos (-entropy w)
  have hanti := base_antitone law two ha
  have key (x y : ℕ) (hx : x ≤ k) (hxy : x ≤ y) (hy : 0 < y) :
      Exact.base a w y * (Exact.base a w x * Real.exp (-entropy w) ^ (k-x)) < Exact.base a w k := by
    have h1 : Exact.base a w y < 1 := (hanti hy).trans_eq (base_zero law a)
    have h2 := weak_gap law two a hx
    have h3 := law.base_pos a k
    have h4 := law.base_pos a y
    calc
      _ ≤ Exact.base a w y * Exact.base a w k := mul_le_mul_of_nonneg_left h2 h4.le
      _ < _ := mul_lt_of_lt_one_left h3 h1
  rcases le_total d₁ d₂ with h | h
  · rw [max_eq_left (by omega)]
    have := key d₁ d₂ h₁.le h (by omega)
    nlinarith
  · rw [max_eq_right (by omega)]
    have := key d₂ d₁ h₂.le h (by omega)
    nlinarith

theorem numeric_zero (law : Law w) (two : Two w) (a : ι → F) :
    Real.exp (-entropy w) ^ (k+1) < Exact.base a w k := by
  have h1 := weak_gap (k := k) law two a (Nat.zero_le k)
  rw [base_zero law a,one_mul,Nat.sub_zero] at h1
  rw [pow_succ]
  exact (mul_lt_of_lt_one_right (by positivity) (exp_entropy_lt_one law two)).trans_le h1

/-- Finitely many strict inequalities survive a small common change. -/
theorem choose_slack {P : Type} [Finite P] (g : P → ℝ → ℝ) (hg : ∀ p, Continuous (g p)) {M s₀ : ℝ}
    (hs₀ : 0 < s₀) (h : ∀ p, g p 0 < M) :
    ∃ s : ℝ, 0 < s ∧ s < s₀ ∧ ∀ p, g p s < M := by
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ p, g p s < M := by
    rw [eventually_all]
    intro p
    exact ((hg p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (h p)
  have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := eventually_mem_nhdsWithin
  have h3 : ∀ᶠ s : ℝ in 𝓝[>] 0, s < s₀ :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const hs₀
  obtain ⟨s,a,b,c⟩ := (h1.and (h2.and h3)).exists
  exact ⟨s,b,c,a⟩

theorem finite_below {P : Type} [Finite P] (x : P → ℝ) {M : ℝ} (h0 : 0 < M) (h : ∀ p, x p < M) :
    ∃ θ : ℝ, 0 < θ ∧ θ < M ∧ ∀ p, x p ≤ θ := by
  have h1 : ∀ᶠ θ : ℝ in 𝓝[<] M, ∀ p, x p ≤ θ := by
    rw [eventually_all]
    intro p
    exact (((tendsto_id.mono_left nhdsWithin_le_nhds).eventually_const_lt (h p))).mono fun _ => le_of_lt
  have h2 : ∀ᶠ θ : ℝ in 𝓝[<] M, θ < M := eventually_mem_nhdsWithin
  have h3 : ∀ᶠ θ : ℝ in 𝓝[<] M, 0 < θ :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_const_lt h0
  obtain ⟨θ,a,b,c⟩ := (h1.and (h2.and h3)).exists
  exact ⟨θ,c,b,a⟩

/-- Convert the exponential to a power of a base above it. -/
theorem slack_entropy {α : ℝ} (hα : Real.exp (-entropy w) < α) :
    ∃ δ₀ ε : ℝ, 0 < δ₀ ∧ δ₀ < α ∧ 0 < ε ∧ ∀ s n : ℕ,
      Real.exp (-((s:ℝ) * n * (entropy w - ε))) = (δ₀^s)^n := by
  obtain ⟨δ₀, hδ₀, hδα⟩ := exists_between hα
  have hδpos : 0 < δ₀ := (Real.exp_pos _).trans hδ₀
  refine ⟨δ₀,entropy w + Real.log δ₀,hδpos,hδα,?_,fun s n => ?_⟩
  · have hl := Real.strictMonoOn_log (Real.exp_pos _) hδpos hδ₀
    rw [Real.log_exp] at hl
    linarith
  · have : -((s:ℝ) * n * (entropy w - (entropy w + Real.log δ₀))) = n * (s * Real.log δ₀) := by ring
    rw [this,Real.exp_natCast_mul,Real.exp_natCast_mul,Real.exp_log hδpos]

theorem rest_transpose {M N ρ : ℕ} (Y : Matrix (Fin M) (Fin N) ℤ_[q]) :
    Rest W ρ Yᵀ ↔ Rest W ρ Y := by
  unfold Rest
  rw [Matrix.transpose_map,Matrix.rank_transpose,Matrix.transpose_map,Matrix.transpose_transpose]
  exact and_congr Iff.rfl and_comm

theorem strong_dense (law : Law w) (two : Two w)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i))) {α : ℝ}
    (hα : Real.exp (-entropy w) < α) (K : ℕ) :
    ∃ W₀ : ℕ, ∀ W ≥ W₀, ∀ᶠ p in moving w, Strong p.1 A W K p.2 α := by
  obtain ⟨δ₀,ε,hδpos,hδα,hε,hexp⟩ := slack_entropy hα
  have hall : ∀ r : ℕ, ∃ W₀ : ℕ, 0 < r → ∀ W ≥ W₀, ∀ᶠ p in moving w,
      ∀ m : ℕ, p.2 ≤ m → m ≤ p.2+K → ∀ U : Matrix (Fin m) (Fin p.2) ℤ_[q],
      mass p.1 (fun X : Matrix (Fin m) (Fin p.2) ι => Sided W W r (X.map A + U)) ≤
        (δ₀^(r+(m-p.2)))^p.2 := by
    intro r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact ⟨0,fun h => (lt_irrefl _ h).elim⟩
    · obtain ⟨W₀,h⟩ := extra_rows law two ha hε hr K
      refine ⟨W₀,fun _ W hW => (h W hW).mono fun p hp m h1 h2 U => ?_⟩
      rw [mass_eq,← hexp]
      exact hp m h1 h2 U
  choose W₀ hW₀ using hall
  refine ⟨∑ r ∈ range (K+1), W₀ r,fun W hW => ?_⟩
  let P (v : ι → ℝ) (n : ℕ) : Prop := ∀ r ∈ Icc 1 K,
    ∀ m : ℕ, n ≤ m → m ≤ n+K → ∀ U : Matrix (Fin m) (Fin n) ℤ_[q],
      mass v (fun X : Matrix (Fin m) (Fin n) ι => Sided W W r (X.map A + U)) ≤ (δ₀^(r+(m-n)))^n
  have hP : ∀ᶠ p in moving w, P p.1 p.2 := by
    refine (eventually_all_finset _).mpr fun r hr => ?_
    obtain ⟨h1,h2⟩ := mem_Icc.mp hr
    exact hW₀ r h1 W ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))).trans hW)
  obtain ⟨N₀,hN₀⟩ := box (P := P) hP
  filter_upwards [tendsto_fst.eventually hN₀,
    tendsto_snd.eventually (eventually_ge_atTop (N₀ + pivotBound W K)),
    tendsto_snd.eventually (sparse_width_loss hδpos.le hδα (pivotBound W K))] with p hp hn hwidth
  rcases p with ⟨v,n⟩
  dsimp only at hp hn hwidth ⊢
  have tall : ∀ ρ₁ ρ₂ : ℕ, 0 < ρ₂ → ρ₂ ≤ ρ₁ → ρ₁ ≤ K → ∀ M N ρ : ℕ, M = ρ+ρ₁ → N = ρ+ρ₂ →
      N ≤ n → n ≤ N + pivotBound W K → ∀ U : Matrix (Fin M) (Fin N) ℤ_[q],
      mass v (fun X : Matrix (Fin M) (Fin N) ι => Rest W ρ (X.map A + U)) ≤ (α^ρ₁)^n := by
    intro ρ₁ ρ₂ h1 h2 h3 M N ρ hM hN hNn hnN U
    have h := hp N (by omega) ρ₂ (mem_Icc.mpr ⟨h1,by omega⟩) M (by omega) (by omega) U
    have e : (fun X : Matrix (Fin M) (Fin N) ι => Sided W W ρ₂ (X.map A + U)) =
        fun X => Rest W ρ (X.map A + U) := by
      funext X
      unfold Sided Rest
      apply propext
      refine and_congr ?_ Iff.rfl
      omega
    rw [e,show ρ₂ + (M-N) = ρ₁ by omega] at h
    refine h.trans ?_
    rw [← pow_mul,← pow_mul,Nat.mul_comm,Nat.mul_comm ρ₁ n,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hδpos.le _) (hwidth N hNn hnN) ρ₁
  intro ρ₁ ρ₂ h1 h1' h2 h2' M N ρ hM hN hMn hNn hnM hnN U
  rcases le_total ρ₂ ρ₁ with h | h
  · rw [max_eq_left h]
    exact tall ρ₁ ρ₂ h2 h h1' M N ρ hM hN hNn hnN U
  · rw [max_eq_right h]
    have ht := mass_transpose (w := v) (fun X : Matrix (Fin N) (Fin M) ι => Rest W ρ (X.map A + Uᵀ))
    have e : (fun X : Matrix (Fin M) (Fin N) ι => Rest W ρ (Xᵀ.map A + Uᵀ)) =
        fun X => Rest W ρ (X.map A + U) := by
      funext X
      rw [Matrix.transpose_map,← Matrix.transpose_add,rest_transpose]
    rw [e] at ht
    rw [ht]
    exact tall ρ₂ ρ₁ h1 h h2' N M ρ hN hM hMn hnM Uᵀ

end JSS.Proper
