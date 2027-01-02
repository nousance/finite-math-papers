module

public import Review.ExpansionSecondProof.Lifts
public import Review.ExpansionSecondProof.Short

@[expose] public section

/-! # Restricting the list of witnesses before conditioning -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight)

variable {m N : ℕ}

/-- The law of one original column. -/
def origCol (ρ δ : ℝ) (m : ℕ) : (Fin m → Fin 5) → ℝ := weight fun _ : Fin m => orig ρ δ

/-- The conditions on a witness used in the count. -/
def Good (b γ : ℝ) (K : ℕ) {q : ℕ} [NeZero q] (v : Fin m → ZMod q) : Prop :=
  ¬ Fail b K v ∧ Spread γ K v

/-- An annihilator of small order with small support. -/
def Thin (γ : ℝ) (K : ℕ) (x : Fin N → Fin m → Fin 5) : Prop :=
  ∃ d ∈ Ico 3 K, ∃ v ∈ box m d, PrimV (res d v) ∧ KillsV (res d v) x ∧
    ((univ.filter fun i => res d v i ≠ 0).card : ℝ) < γ * m

/-- An annihilator with a large sum but a moderate probability. -/
def Failing (ρ δ b : ℝ) (K D h : ℕ) (x : Fin N → Fin m → Fin 5) : Prop :=
  ∃ d ∈ h.divisors, ∃ v ∈ box m d, KillsV (res d v) x ∧
    (∃ _ : NeZero d, Fail b K (res d v)) ∧
    d * mass (origCol ρ δ m) (fun y => test (res d v) y = 0) ≤ 4 * D

theorem exists_box {d : ℕ} [NeZero d] (v : Fin m → ZMod d) : ∃ w ∈ box m d, res d w = v :=
  ⟨fun i => (v i).val, mem_box.mpr fun i => ZMod.val_lt _,
    funext fun i => ZMod.natCast_zmod_val (v i)⟩

/-- Without thin annihilators the annihilators are spread. -/
theorem spread_of_not_thin {γ : ℝ} {K : ℕ} {x : Fin N → Fin m → Fin 5} (hx : ¬ Thin γ K x)
    {q : ℕ} [NeZero q] {v : Fin m → ZMod q} (hv : PrimV v) (hk : KillsV v x) : Spread γ K v := by
  intro g hg hg'
  by_contra! hc
  have hgq : addOrderOf g ∣ q := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have : NeZero (addOrderOf g) := ⟨by omega⟩
  obtain ⟨w, hw, hwr⟩ := exists_box (red hgq v)
  apply hx
  refine ⟨addOrderOf g, mem_Ico.mpr ⟨hg, hg'⟩, w, hw, by rw [hwr]; exact hv.red hgq,
    by rw [hwr]; exact hk.red hgq, ?_⟩
  rw [hwr]
  refine lt_of_le_of_lt (le_of_eq ?_) hc
  congr 2
  ext i
  simp only [mem_filter, mem_univ, true_and]
  rw [not_iff_not, red_eq_zero_iff, freq_mul_eq_zero]

/-- The product at the frequencies of order four. -/
theorem four_product_le {q : ℕ} [NeZero q] {l : Fin m → Fin 5 → ℝ} (hl : ∀ i, Law (l i))
    {v : Fin m → ZMod q} {i₀ : Fin m} {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (h₀ : l i₀ = orig ρ δ) (hodd : ¬ 2 ∣ (v i₀).val) (h : ZMod q) (h₁ : 2 * h ≠ 0)
    (h₂ : 2 * (2 * h) = 0) : ∏ i, ‖phi (l i) (h * v i)‖ ≤ ρ + 2 * |δ| := by
  have h₃ : ‖phi (l i₀) (h * v i₀)‖ ≤ ρ + 2 * |δ| := by
    rw [h₀]
    apply norm_phi_order_four hρ hρ'
    · have h₄ : 2 * (h * v i₀) = 2 * h := by
        obtain ⟨c, hc⟩ : ∃ c, (v i₀).val = 2 * c + 1 := by
          have := Nat.mod_two_ne_zero.mp (fun e => hodd (Nat.dvd_of_mod_eq_zero e))
          exact ⟨(v i₀).val / 2, by omega⟩
        have : v i₀ = 2 * (c : ZMod q) + 1 := by
          rw [← ZMod.natCast_zmod_val (v i₀), hc]; push_cast; ring
        rw [this]
        linear_combination (c : ZMod q) * h₂
      rw [h₄]; exact h₁
    · linear_combination v i₀ * h₂
  rw [← mul_prod_erase _ _ (mem_univ i₀)]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans h₃
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => norm_phi_le_one (hl i) _

theorem PrimV.exists_odd {q : ℕ} [NeZero q] {v : Fin m → ZMod q} (hv : PrimV v) (h2 : 2 ∣ q) :
    ∃ i, ¬ 2 ∣ (v i).val := by
  have h := hv 2 Nat.prime_two h2
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact ⟨i, fun hd => hi ((red_eq_zero_iff h2 v i).mpr hd)⟩

theorem two_dvd_of_four {q : ℕ} [NeZero q] {h : ZMod q} (h₁ : 2 * h ≠ 0)
    (h₂ : 2 * (2 * h) = 0) : 2 ∣ q := by
  by_contra hc
  apply h₁
  have : IsUnit ((2 : ℕ) : ZMod q) :=
    (ZMod.isUnit_iff_coprime 2 q).mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hc)
  have hu : IsUnit (2 : ZMod q) := by exact_mod_cast this
  exact hu.mul_right_eq_zero.mp h₂

/-- The unconditional probability at a good witness. -/
theorem good_column {q : ℕ} [NeZero q] {ρ δ b γ : ℝ} {K : ℕ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/1000)
    (hδ : |δ| ≤ 1/1000) {v : Fin m → ZMod q} (hv : PrimV v) (hf : ¬ Fail b K v)
    (hs : Spread γ K v) (hb : 2 * Real.exp (-(b*m)) ≤ 1/10)
    (hω : 2 * (K:ℝ)^2 * Real.exp (-(γ*m/(K:ℝ)^2)) ≤ 1/10) :
    q * mass (origCol ρ δ m) (fun y => test v y = 0) ≤ 4 := by
  have hl : ∀ _ : Fin m, Law (orig ρ δ) := fun _ =>
    law_orig hρ (by linarith) (by linarith)
  have h := column_le hl v univ (fun i _ t => norm_phi_orig_le_fm hρ hρ' hδ t) (K := K)
    (σ := ρ + 2 * |δ|) (ω := Real.exp (-(γ*m/(K:ℝ)^2))) (τ := Real.exp (-(b*m)))
    (by positivity) (Real.exp_pos _).le (fun h h₁ h₂ => ?_) (fun h h₁ h₂ => ?_) ?_
  · refine h.trans ?_
    have : (if Odd q then (1:ℝ) else 2 + 4 * (ρ + 2*|δ|)) ≤ 2.1 := by
      split
      · norm_num
      · linarith
    linarith
  · obtain ⟨i₀, hi₀⟩ := hv.exists_odd (two_dvd_of_four h₁ h₂)
    exact four_product_le hl hρ (by linarith) rfl hi₀ h h₁ h₂
  · refine le_trans ?_ (low_product_le v univ (2 * h) h₁ h₂ (hs (2 * h) h₁ h₂))
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
      have := norm_phi_orig_le_fm hρ hρ' hδ (h * v i)
      rwa [← mul_assoc] at this
  · by_contra! hc
    exact hf ⟨univ, by rw [card_univ, Fintype.card_fin]; linarith [Nat.cast_nonneg (α := ℝ) m], hc⟩

/-- Outside the two excluded events every annihilator at a divisor of h is good. -/
theorem good_of_not_excluded {ρ δ b γ : ℝ} {K D h : ℕ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/1000)
    (hδ : |δ| ≤ 1/1000) (hh : h ≠ 0) (hD : 1 ≤ D) (hprimes : ∀ p, p.Prime → p ∣ h → p ≤ D)
    (hb : 2 * Real.exp (-(b*m)) ≤ 1/10)
    (hω : 2 * (K:ℝ)^2 * Real.exp (-(γ*m/(K:ℝ)^2)) ≤ 1/10) {x : Fin N → Fin m → Fin 5}
    (h₁ : ¬ Thin γ K x) (h₂ : ¬ Failing ρ δ b K D h x) :
    ∀ d, d ∣ h → ∀ [NeZero d], ∀ v : Fin m → ZMod d, PrimV v → KillsV v x → Good b γ K v := by
  have hD₀ : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hlaw : Law (origCol ρ δ m) := Law.weight fun _ =>
    law_orig hρ (by linarith) (by linarith)
  have hgood (d : ℕ) (hd : d ∣ h) [NeZero d] (v : Fin m → ZMod d) (hv : PrimV v)
      (hk : KillsV v x) (hP : d * mass (origCol ρ δ m) (fun y => test v y = 0) ≤ 4 * D) :
      Good b γ K v := by
    refine ⟨fun hf => h₂ ?_, spread_of_not_thin h₁ hv hk⟩
    obtain ⟨w, hw, rfl⟩ := exists_box v
    exact ⟨d, Nat.mem_divisors.mpr ⟨hd, hh⟩, w, hw, hk, ⟨inferInstance, hf⟩, hP⟩
  have key : ∀ d, d ∣ h → ∀ [NeZero d], ∀ v : Fin m → ZMod d, PrimV v → KillsV v x →
      d * mass (origCol ρ δ m) (fun y => test v y = 0) ≤ 4 * D := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro hd _ v hv hk
    have hd₀ : 0 < d := NeZero.pos d
    rcases Nat.lt_or_ge 1 d with h1 | h1
    · have hp : d.minFac.Prime := Nat.minFac_prime (by omega)
      have hpd := Nat.minFac_dvd d
      have hdd : d / d.minFac ∣ d := Nat.div_dvd_of_dvd hpd
      have hpos : 0 < d / d.minFac := Nat.div_pos (Nat.minFac_le hd₀) hp.pos
      have : NeZero (d / d.minFac) := ⟨hpos.ne'⟩
      have hlt : d / d.minFac < d := Nat.div_lt_self hd₀ hp.one_lt
      have h₃ := ih _ hlt (hdd.trans hd) (red hdd v) (hv.red hdd) (hk.red hdd)
      have hg := hgood _ (hdd.trans hd) (red hdd v) (hv.red hdd) (hk.red hdd) h₃
      have h₄ := good_column hρ hρ' hδ (hv.red hdd) hg.1 hg.2 hb hω
      have h₅ : mass (origCol ρ δ m) (fun y => test v y = 0) ≤
          mass (origCol ρ δ m) (fun y => test (red hdd v) y = 0) :=
        mass_mono hlaw.nonneg fun y hy => by rw [test_red, hy, map_zero]
      have h₆ : (d : ℝ) = ((d / d.minFac : ℕ) : ℝ) * d.minFac := by
        exact_mod_cast (Nat.div_mul_cancel hpd).symm
      have h₇ : (d.minFac : ℝ) ≤ D := by exact_mod_cast hprimes _ hp (hpd.trans hd)
      have h₈ := mass_nonneg hlaw.nonneg fun y => test (red hdd v) y = 0
      calc d * mass (origCol ρ δ m) (fun y => test v y = 0)
          ≤ d * mass (origCol ρ δ m) (fun y => test (red hdd v) y = 0) :=
            mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg d)
        _ = d.minFac * (((d / d.minFac : ℕ) : ℝ) *
              mass (origCol ρ δ m) (fun y => test (red hdd v) y = 0)) := by
            conv_lhs => rw [h₆]
            ring
        _ ≤ D * 4 := mul_le_mul h₇ h₄ (by positivity) (by linarith)
        _ = _ := by ring
    · have hd1 : d = 1 := by omega
      have h₃ := mass_le_one hlaw fun y => test v y = 0
      have : (d : ℝ) = 1 := by exact_mod_cast hd1
      rw [this, one_mul]
      linarith
  intro d hd _ v hv hk
  exact hgood d hd v hv hk (key d hd v hv hk)

/-! ## The probabilities of the two exclusions -/

/-- At an order at least three one letter decides a primitive test. -/
theorem mass_prim_le {ρ δ : ℝ} (hl : Law (orig ρ δ)) {c : ℝ} (hc : ∀ a, orig ρ δ a ≤ c)
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {v : Fin m → ZMod d} (hv : PrimV v) :
    mass (origCol ρ δ m) (fun y => test v y = 0) ≤ c := by
  have hc₀ : 0 ≤ c := (hl.nonneg 0).trans (hc 0)
  obtain ⟨i, hi⟩ : ∃ i, 2 * v i ≠ 0 := by
    by_contra! hcon
    have h2 := hv.cancel hcon
    have : ((2 : ℕ) : ZMod d) = 0 := by exact_mod_cast h2
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 d).mp this)
    omega
  have hvi : v i ≠ 0 := fun h => hi (by rw [h, mul_zero])
  have hupd (y : Fin m → Fin 5) (a : Fin 5) : test v (Function.update y i a) =
      test v y + v i * ((val a : ZMod d) - val (y i)) := by
    unfold test
    have h (j : Fin m) : v j * (val (Function.update y i a j) : ZMod d) =
        v j * (val (y j) : ZMod d) + if j = i then v i * ((val a : ZMod d) - val (y i)) else 0 := by
      by_cases h : j = i
      · rw [h, Function.update_self, ite_eq_left rfl]; ring
      · rw [Function.update_of_ne h, ite_eq_right h, add_zero]
    simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have h := mass_fresh (fun _ : Fin m => hl) i (fun _ => True)
    (fun y a => test v (Function.update y i a) = 0)
    (fun _ _ => Iff.rfl) (fun A y => by funext a; rw [Function.update_idem]) (c := c) ?_
  · simp only [true_and, Function.update_eq_self] at h
    refine h.trans ?_
    have := mass_le_one (Law.weight (ι := Fin m) fun _ : Fin m => hl) fun _ => True
    nlinarith
  · intro y _
    by_cases hex : ∃ a, orig ρ δ a ≠ 0 ∧ test v (Function.update y i a) = 0
    · obtain ⟨a₀, hs₀, h₀⟩ := hex
      refine le_trans (le_of_eq ?_) (hc a₀)
      unfold mass
      refine (sum_eq_single a₀ (fun a _ ha => ?_)
        (fun h => absurd (mem_univ _) h)).trans (ite_eq_left h₀)
      by_cases hs : orig ρ δ a = 0
      · rw [hs]; simp
      refine ite_eq_right fun (h : test v (Function.update y i a) = 0) => ha ?_
      rw [hupd] at h h₀
      have h₁ : v i * ((val a : ZMod d) - val a₀) = 0 := by linear_combination h - h₀
      have hcase (a : Fin 5) (h : orig ρ δ a ≠ 0) : a = 0 ∨ a = 1 ∨ a = 2 := by
        revert h
        fin_cases a <;> simp [orig]
      have e₀ : ((val 0 : ℤ) : ZMod d) = 0 := by simp [val]
      have e₁ : ((val 1 : ℤ) : ZMod d) = 1 := by simp [val]
      have e₂ : ((val 2 : ℤ) : ZMod d) = -1 := by simp [val]
      rcases hcase a hs with rfl | rfl | rfl <;> rcases hcase a₀ hs₀ with rfl | rfl | rfl <;>
        first
        | rfl
        | (exfalso
           simp only [e₀, e₁, e₂] at h₁
           first
           | exact hvi (by linear_combination h₁)
           | exact hvi (by linear_combination -h₁)
           | exact hi (by linear_combination h₁)
           | exact hi (by linear_combination -h₁))
    · refine le_trans (le_of_eq ?_) hc₀
      refine sum_eq_zero fun a _ => ?_
      by_cases ht : test v (Function.update y i a) = 0
      · rw [ite_eq_left ht]
        by_contra hs
        exact hex ⟨a, hs, ht⟩
      · exact ite_eq_right ht

theorem mass_kills (ν : (Fin m → Fin 5) → ℝ) {q : ℕ} (v : Fin m → ZMod q) :
    mass (weight fun _ : Fin N => ν) (KillsV v) =
      mass ν (fun y => test v y = 0) ^ N := by
  have := mass_forall (fun _ : Fin N => ν) fun _ y => test v y = 0
  rw [prod_const, card_univ, Fintype.card_fin] at this
  exact this

/-- The number of vectors with small support, by an exponential weight. -/
theorem card_thin_le {d : ℕ} [NeZero d] {θ s : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    ((univ.filter fun v : Fin m → ZMod d =>
      ((univ.filter fun i => v i ≠ 0).card : ℝ) < s).card : ℝ) ≤
      θ ^ (-s) * (1 + θ * d) ^ m := by
  have h₁ (v : Fin m → ZMod d) : ∏ i, (if v i ≠ 0 then θ else 1) =
      θ ^ (univ.filter fun i => v i ≠ 0).card := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  have h₂ : ∑ v : Fin m → ZMod d, θ ^ (univ.filter fun i => v i ≠ 0).card ≤ (1 + θ * d) ^ m := by
    simp only [← h₁]
    have := Fintype.prod_sum fun (_ : Fin m) (a : ZMod d) => if a ≠ 0 then θ else 1
    rw [← this, prod_const, card_univ, Fintype.card_fin]
    apply pow_le_pow_left₀ (sum_nonneg fun _ _ => by split <;> positivity)
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, add_comm]
    have e₁ : (univ.filter fun a : ZMod d => ¬ a ≠ 0).card = 1 := by simp [filter_eq']
    have e₂ : ((univ.filter fun a : ZMod d => a ≠ 0).card : ℝ) ≤ d := by
      have := card_filter_le (univ : Finset (ZMod d)) fun a => a ≠ 0
      rw [card_univ, ZMod.card] at this
      exact_mod_cast this
    rw [e₁]
    push_cast
    have := mul_le_mul_of_nonneg_right e₂ hθ.le
    linarith
  have h₃ : ((univ.filter fun v : Fin m → ZMod d =>
      ((univ.filter fun i => v i ≠ 0).card : ℝ) < s).card : ℝ) * θ ^ s ≤ (1 + θ * d) ^ m := by
    refine le_trans ?_ h₂
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun v : Fin m → ZMod d =>
      θ ^ (univ.filter fun i => v i ≠ 0).card) _ fun v hv => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hθ hθ' (mem_filter.mp hv).2.le
  have h₄ : 0 < θ ^ s := Real.rpow_pos_of_pos hθ s
  rw [Real.rpow_neg hθ.le, inv_mul_eq_div, le_div_iff₀ h₄]
  exact h₃

end FiniteMath.SecondTerm
end
