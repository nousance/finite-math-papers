module

public import Review.BallsTiltProof.Transfer

@[expose] public section

/-! The tilted law is admissible: finite form with explicit errors. -/

noncomputable section
namespace BallsTilt
open Finset
open scoped Classical

lemma ratio_bound {m1 m0 P p0 b c lo hi A β ρ : ℝ} (hc : 0 < c) (hlo : 0 < lo) (hA : 1 ≤ A) (hρ : 1 ≤ ρ) (hhi : hi = ρ * lo) (hp0 : 0 < p0) (hP : 0 ≤ P)
    (hPp : P ≤ p0) (hb : 0 ≤ b) (hβ : β ≤ 1 / 2) (hβ0 : 0 ≤ β) (hbβ : b ≤ β * p0)
    (u1 : m1 ≤ c * (hi * (A * P + b))) (l1 : c * (lo * (A⁻¹ * (P - b))) ≤ m1) (m1n : 0 ≤ m1)
    (u0 : m0 ≤ c * (hi * (A * p0 + b))) (l0 : c * (lo * (A⁻¹ * (p0 - b))) ≤ m0) :
    |m1 / m0 - P / p0| ≤ (ρ * A ^ 2 / (1 - β) - 1) * (P / p0) + ρ * A ^ 2 * β / (1 - β) := by
  have A0 : 0 < A := by linarith
  have ρ0 : 0 < ρ := by linarith
  have b1 : 0 < 1 - β := by linarith
  have m0p : 0 < m0 := by
    refine lt_of_lt_of_le ?_ l0
    have : 0 < p0 - b := by nlinarith
    positivity
  obtain ⟨p, hp⟩ : ∃ p, p = P / p0 := ⟨_, rfl⟩
  have eP : P = p * p0 := by rw [hp]; field_simp
  have p1 : p ≤ 1 := by rw [hp]; exact (div_le_one hp0).2 hPp
  have pn : 0 ≤ p := by rw [hp]; positivity
  rw [← hp]
  set r := ρ * A ^ 2 with hr
  have r1 : 1 ≤ r := by rw [hr]; nlinarith [one_le_pow₀ (n := 2) hA]
  -- upper bound
  have up : m1 / m0 ≤ r * (p + β) / (1 - β) := by
    rw [div_le_div_iff₀ m0p b1]
    have h1 : m1 ≤ c * (lo * (A * ρ * p0 * (p + β))) := by
      refine u1.trans ?_
      rw [hhi, eP]
      have : A * (p * p0) + b ≤ A * p0 * (p + β) := by
        have : β * p0 ≤ A * (β * p0) := le_mul_of_one_le_left (by positivity) hA
        nlinarith
      calc c * (ρ * lo * (A * (p * p0) + b)) ≤ c * (ρ * lo * (A * p0 * (p + β))) := by gcongr
        _ = _ := by ring
    have h2 : c * (lo * (A⁻¹ * (p0 * (1 - β)))) ≤ m0 := by
      refine le_trans ?_ l0
      have : p0 * (1 - β) ≤ p0 - b := by linarith
      gcongr
    calc m1 * (1 - β) ≤ c * (lo * (A * ρ * p0 * (p + β))) * (1 - β) := by gcongr
      _ = r * (p + β) * (c * (lo * (A⁻¹ * (p0 * (1 - β))))) := by rw [hr]; field_simp
      _ ≤ _ := by gcongr
  have q1 : 1 ≤ r / (1 - β) := by rw [le_div_iff₀ b1]; linarith
  have e1 : r * (p + β) / (1 - β) = r / (1 - β) * p + r * β / (1 - β) := by ring
  have q3 : β ≤ r * β / (1 - β) := by
    rw [le_div_iff₀ b1]
    have : β ≤ r * β := le_mul_of_one_le_left hβ0 r1
    nlinarith
  rw [abs_le]
  constructor
  · by_cases hpβ : p ≤ β
    · have : 0 ≤ m1 / m0 := by positivity
      nlinarith [mul_nonneg (sub_nonneg.2 q1) pn]
    · push Not at hpβ
      have low : (p - β) * (1 - β) / r ≤ m1 / m0 := by
        rw [div_le_div_iff₀ (by linarith) m0p]
        have h1 : c * (lo * (A⁻¹ * (p0 * (p - β)))) ≤ m1 := by
          refine le_trans ?_ l1
          have : p0 * (p - β) ≤ P - b := by rw [eP]; linarith
          gcongr
        have h2 : m0 ≤ c * (lo * (ρ * A * p0 * (1 + β))) := by
          refine u0.trans ?_
          rw [hhi]
          have : A * p0 + b ≤ A * p0 * (1 + β) := by
            have : β * p0 ≤ A * (β * p0) := le_mul_of_one_le_left (by positivity) hA
            nlinarith
          calc c * (ρ * lo * (A * p0 + b)) ≤ c * (ρ * lo * (A * p0 * (1 + β))) := by gcongr
            _ = _ := by ring
        have h3 : 0 ≤ p - β := by linarith
        calc (p - β) * (1 - β) * m0 ≤ (p - β) * (1 - β) * (c * (lo * (ρ * A * p0 * (1 + β)))) := by gcongr
          _ = ((1 - β) * (1 + β)) * (c * (lo * (A⁻¹ * (p0 * (p - β)))) * r) := by rw [hr]; field_simp
          _ ≤ 1 * (c * (lo * (A⁻¹ * (p0 * (p - β)))) * r) := by
            gcongr; nlinarith
          _ ≤ m1 * r := by rw [one_mul]; gcongr
      have q2 : 2 - r / (1 - β) ≤ (1 - β) / r := by
        rw [le_div_iff₀ (by linarith), sub_mul, div_mul_eq_mul_div, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ b1]
        nlinarith [sq_nonneg (r - (1 - β))]
      have h3 : 0 ≤ p - β := by linarith
      have h4 : (p - β) * (2 - r / (1 - β)) ≤ (p - β) * ((1 - β) / r) := by gcongr
      rw [← mul_div_assoc] at h4
      have h5 : 0 ≤ β * (r / (1 - β) - 1) := mul_nonneg hβ0 (by linarith)
      nlinarith
  · rw [e1] at up; linarith

variable {G : Type} [Fintype G] {n : ℕ} {k : G → ℕ} {T : G → Fin n → ℕ} {d : ℕ}

/-- The tilted law of the fillings with an extra factor f. -/
def tilted (D : Tab k n → ℝ) (f : (∀ g, Filling k T d g) → ℝ) (x : ∀ g, Filling k T d g) : ℝ :=
  Real.exp (-D (tab x)) * f x / ∑ y, Real.exp (-D (tab y)) * f y

set_option maxHeartbeats 1600000 in
theorem tilt_finite (hn : 1 ≤ n) {κ l : ℕ} (hκ : 1 ≤ κ) (hk : ∀ g, 1 ≤ k g ∧ k g ≤ κ) (hT : ∀ g j, T g j ≤ k g) (htot : ∀ g, ∑ j, T g j = k g * d)
    (hne : Nonempty (∀ g, Filling k T d g))
    {D : Tab k n → ℝ} {f : (∀ g, Filling k T d g) → ℝ} {V δ : ℝ} (hδ : 0 ≤ δ) (hV0 : 0 ≤ V)
    (hV : ∀ F : Finset G, #F ≤ l → ∀ y : Tab k n, (∀ g j, #{i | y g i j = true} = T g j) → (∀ g, g ∉ F → ∀ i, #{j | y g i j = true} = d) →
      ∑ j, (D y - lowest T D F j y) ^ 2 ≤ V)
    (f0 : ∀ x, 0 < f x) (hf : ∀ F : Finset G, #F ≤ l → ∀ x y : ∀ g, Filling k T d g, (∀ g, g ∉ F → x g = y g) → f x ≤ (1 + δ) * f y)
    {τ a β : ℝ} (hτ : 1 ≤ τ) (ha : 0 ≤ a) (hτV : τ ^ 2 * V ≤ 1 / 2) (hβ : β ≤ 1 / 2)
    (hb : 2 * Real.exp (4 * (τ ^ 2 * V) - (τ - 1) * a) ≤ β * (((6 * κ * n : ℕ) : ℝ) ^ (κ * l))⁻¹) :
    BallsAbs.Admissible (unif k T d) (tilted D f) l ((1 + δ) ^ 2 * Real.exp a ^ 2 / (1 - β) - 1) ((1 + δ) ^ 2 * Real.exp a ^ 2 * β / (1 - β)) := by
  have Z : 0 < ∑ y : ∀ g, Filling k T d g, Real.exp (-D (tab y)) * f y := sum_pos (fun y _ => mul_pos (Real.exp_pos _) (f0 y)) univ_nonempty
  refine ⟨fun x => div_pos (mul_pos (Real.exp_pos _) (f0 x)) Z, ?_, fun F hF x₀ E hE => ?_⟩
  · unfold tilted; rw [← sum_div]; exact div_self Z.ne'
  have drop := drop_of (k := k) hT (F := F) (y₀ := tab x₀) (fun g j => (x₀ g).2.1 j) (V := V) (D := D) (fun y h1 h2 => hV F hF y h1 fun g hg i => by
    rw [h2 g hg]; exact (x₀ g).2.2 i)
  -- the factor and the event as functions of tables
  let f' : Tab k n → ℝ := fun y => if h : ∃ x : ∀ g, Filling k T d g, tab x = y ∧ ∀ g, g ∉ F → x g = x₀ g then f h.choose else f x₀
  have f1 : ∀ x : ∀ g, Filling k T d g, (∀ g, g ∉ F → x g = x₀ g) → f' (tab x) = f x := by
    intro x hx
    have h : ∃ x' : ∀ g, Filling k T d g, tab x' = tab x ∧ ∀ g, g ∉ F → x' g = x₀ g := ⟨x, rfl, hx⟩
    simp only [f', h, dite_true]
    rw [tab_inj h.choose_spec.1]
  have fb : ∀ y, f x₀ / (1 + δ) ≤ f' y ∧ f' y ≤ (1 + δ) * f x₀ := by
    intro y
    have c : (0 : ℝ) < 1 + δ := by linarith
    have q := f0 x₀
    by_cases h : ∃ x : ∀ g, Filling k T d g, tab x = y ∧ ∀ g, g ∉ F → x g = x₀ g
    · simp only [f', h, dite_true]
      refine ⟨(div_le_iff₀' c).2 (hf F hF _ _ fun g hg => (h.choose_spec.2 g hg).symm), hf F hF _ _ h.choose_spec.2⟩
    · simp only [f', h, dite_false]
      exact ⟨(div_le_iff₀' c).2 (by nlinarith), by nlinarith⟩
  let u := draw (Γ := F) (k := fun g => k g) (fun g => T g)
  let Ev : (∀ g, Filling k T d g) → (Fin n → ∀ g : F, Fin (k g) → Bool) → Prop := fun _ ω => ∃ x : ∀ g, Filling k T d g, tab x = join F (tab x₀) ω ∧ E x
  let R : (Fin n → ∀ g : F, Fin (k g) → Bool) → Prop := RowSums d
  have w0 := ways_pos (k := k) hT F
  have key : ∀ (D' f'' : Tab k n → ℝ) (E' : (∀ g, Filling k T d g) → Prop),
      ∑ x with (∀ g, g ∉ F → x g = x₀ g) ∧ E' x, Real.exp (-D' (tab x)) * f'' (tab x) =
        ways k T F * mass u (fun ω => D' (join F (tab x₀) ω)) (fun ω => f'' (join F (tab x₀) ω))
          (fun ω => (∃ x : ∀ g, Filling k T d g, tab x = join F (tab x₀) ω ∧ E' x) ∧ RowSums d ω) := by
    intro D' f'' E'
    have h1 := transfer hT F x₀ (fun y => if ∃ x : ∀ g, Filling k T d g, tab x = y ∧ E' x then Real.exp (-D' y) * f'' y else 0)
    have h2 : ∀ x : ∀ g, Filling k T d g, (∃ x' : ∀ g, Filling k T d g, tab x' = tab x ∧ E' x') ↔ E' x := fun x =>
      ⟨fun ⟨x', h, h'⟩ => tab_inj h ▸ h', fun h => ⟨x, rfl, h⟩⟩
    simp only [h2] at h1
    rw [← filter_filter, sum_filter, h1]
    congr 1
    unfold mass
    refine congrArg _ (funext fun ω => ?_)
    by_cases b1 : RowSums d ω
    · simp only [b1, ite_true, and_true]
    · simp only [b1, ite_false, and_false]
  have one : ∀ (E' : (∀ g, Filling k T d g) → Prop), (#{x : ∀ g, Filling k T d g | (∀ g, g ∉ F → x g = x₀ g) ∧ E' x} : ℝ) =
      ways k T F * pr u (fun ω => (∃ x : ∀ g, Filling k T d g, tab x = join F (tab x₀) ω ∧ E' x) ∧ RowSums d ω) := by
    intro E'
    have := key (fun _ => 0) (fun _ => 1) E'
    simp only [neg_zero, Real.exp_zero, mul_one, sum_const, nsmul_eq_mul, mass] at this
    rw [this]; unfold pr; congr!
  have key0 : ∀ (D' f'' : Tab k n → ℝ), ∑ x with (∀ g, g ∉ F → x g = x₀ g), Real.exp (-D' (tab x)) * f'' (tab x) =
        ways k T F * mass u (fun ω => D' (join F (tab x₀) ω)) (fun ω => f'' (join F (tab x₀) ω)) (RowSums d) := by
    intro D' f''
    rw [transfer hT F x₀ (fun y => Real.exp (-D' y) * f'' y)]; rfl
  have one0 : (#{x : ∀ g, Filling k T d g | ∀ g, g ∉ F → x g = x₀ g} : ℝ) = ways k T F * pr u (RowSums d) := by
    have := key0 (fun _ => 0) (fun _ => 1)
    simp only [neg_zero, Real.exp_zero, mul_one, sum_const, nsmul_eq_mul, mass] at this
    rw [this]; unfold pr; congr!
  -- probability of the row sums
  have hp0 : (((6 * κ * n : ℕ) : ℝ) ^ (κ * l))⁻¹ ≤ pr u (RowSums d) := by
    have rc := row_cost (Γ := F) (n := n) (d := d) (κ := κ) (k := fun g : F => k g) (T := fun g : F => T g) hn hκ (fun g => hk g) (fun g j => hT g j) (fun g => htot g)
    refine le_trans ?_ (rc.trans (le_of_eq (by simp only [u]; congr!)))
    have : (1 : ℝ) ≤ ((6 * κ * n : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [Fintype.card_coe]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ this (Nat.mul_le_mul_left _ hF))
  have q0 : (0 : ℝ) < (((6 * κ * n : ℕ) : ℝ) ^ (κ * l))⁻¹ := by positivity
  have β0 : 0 ≤ β := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h q0
    have := Real.exp_pos (4 * (τ ^ 2 * V) - (τ - 1) * a)
    linarith
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : (Fin n → ∀ g : F, Fin (k g) → Bool) → Prop, E₁ = fun ω => (∃ x : ∀ g, Filling k T d g, tab x = join F (tab x₀) ω ∧ E x) ∧ RowSums d ω := ⟨_, rfl⟩
  have lw : Law u := drop.law
  have c0 : (0 : ℝ) < 1 + δ := by linarith
  have l0 : 0 < f x₀ / (1 + δ) := div_pos (f0 x₀) c0
  have B := mass_bounds drop hV0 hτ ha hτV l0 (f := fun ω => f' (join F (tab x₀) ω)) (fun ω _ => fb _)
  have B1 := B E₁
  have B0 := B (RowSums d)
  have cp : BallsAbs.cprob (tilted D f) F x₀ E =
      mass u (fun ω => D (join F (tab x₀) ω)) (fun ω => f' (join F (tab x₀) ω)) E₁ / mass u (fun ω => D (join F (tab x₀) ω)) (fun ω => f' (join F (tab x₀) ω)) (RowSums d) := by
    have h1 := key D f' E
    have h0 := key0 D f'
    rw [← hE₁] at h1
    have e1 : ∑ x with (∀ g, g ∉ F → x g = x₀ g) ∧ E x, Real.exp (-D (tab x)) * f' (tab x) = ∑ x with (∀ g, g ∉ F → x g = x₀ g) ∧ E x, Real.exp (-D (tab x)) * f x :=
      sum_congr rfl fun x hx => by rw [f1 x (mem_filter.1 hx).2.1]
    have e0 : ∑ x with (∀ g, g ∉ F → x g = x₀ g), Real.exp (-D (tab x)) * f' (tab x) = ∑ x with (∀ g, g ∉ F → x g = x₀ g), Real.exp (-D (tab x)) * f x :=
      sum_congr rfl fun x hx => by rw [f1 x (mem_filter.1 hx).2]
    rw [e1] at h1; rw [e0] at h0
    rw [← mul_div_mul_left _ _ w0.ne', ← h1, ← h0]
    unfold BallsAbs.cprob BallsAbs.pr tilted
    rw [← sum_div, ← sum_div, div_div_div_cancel_right₀ Z.ne']
    congr!
  have pp : BallsAbs.pr (BallsAbs.prod (unif k T d)) E = pr u E₁ / pr u (RowSums d) := by
    have h1 := one E
    rw [← hE₁] at h1
    rw [pr_unif hE x₀, h1, one0, mul_div_mul_left _ _ w0.ne']
  rw [cp, pp]
  have pos : 0 < pr u (RowSums d) := q0.trans_le hp0
  have P0 : 0 ≤ pr u E₁ := ex_nonneg lw fun x => by split_ifs <;> norm_num
  have PP : pr u E₁ ≤ pr u (RowSums d) := by
    refine ex_mono lw fun ω _ => ?_
    by_cases h : RowSums d ω
    · rw [ite_eq_left h]; split_ifs <;> norm_num
    · rw [ite_eq_right h, ite_eq_right (by rw [hE₁]; exact fun h' => h h'.2)]
  refine ratio_bound (c := Real.exp (-ex u fun ω => D (join F (tab x₀) ω))) (lo := f x₀ / (1 + δ)) (hi := (1 + δ) * f x₀) (b := 2 * Real.exp (4 * (τ ^ 2 * V) - (τ - 1) * a))
    (Real.exp_pos _) l0 (Real.one_le_exp ha) (by nlinarith) (by field_simp) pos P0 PP (by positivity) hβ β0 (hb.trans (mul_le_mul_of_nonneg_left hp0 β0)) B1.1 ?_ ?_ B0.1 ?_
  · rw [← Real.exp_neg]; exact B1.2
  · refine ex_nonneg lw fun ω => ?_
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (l0.le.trans (fb _).1)
    · exact le_rfl
  · rw [← Real.exp_neg]; exact B0.2

end BallsTilt
