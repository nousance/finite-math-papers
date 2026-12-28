module

public import FiniteMath.FiniteLaw.JSSShannonTypicality
public import FiniteMath.FiniteLaw.JSSParams
public import FiniteMath.FiniteLaw.JSSTruncationJoin

@[expose] public section

/-!
# Independent entropy and maximum-atom scales for the three-block estimate

The first block and maximum precision use `h`. The independent-mask tuple
length and final product atom use a possibly smaller positive scale `κ`.
This separates Shannon typicality from the maximum-atom estimate.
-/

noncomputable section
namespace JSS.Shannon
open Finset Filter
open scoped Classical

variable {ι : Type} [Fintype ι] {q r B : ℕ} [Fact q.Prime]
    {w : ι → ℝ} {A : ι → ℤ_[q]} {δ h κ θ U ρ ν : ℝ}

/-- Every nontrivial positive finite law has a positive maximum-atom scale,
which may be chosen below any prescribed positive entropy scale. -/
theorem exists_atom_scale [Nontrivial ι]
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (hh : 0 < h) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ h ∧ ∀ i, w i ≤ (q : ℝ) ^ (-(κ / 2)) := by
  have hw (i : ι) : w i < 1 := by
    obtain ⟨j, hj⟩ := exists_ne i
    have hs : (∑ x, if x = i then w x else 0) < ∑ x, w x := by
      apply sum_lt_sum
      · intro x _
        split
        · exact le_rfl
        · exact (hpos x).le
      · exact ⟨j, mem_univ _, by simp [hj, hpos j]⟩
    simpa [hsum] using hs
  obtain ⟨i, _, hmax⟩ := exists_max_image univ w univ_nonempty
  have hq : 1 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hlq : 0 < Real.log (q : ℝ) := Real.log_pos hq
  let κ₀ := -2 * Real.log (w i) / Real.log q
  have hk0 : 0 < κ₀ := div_pos (by nlinarith [Real.log_neg (hpos i) (hw i)]) hlq
  have he : (q : ℝ) ^ (-(κ₀ / 2)) = w i := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hq)]
    have hexp : Real.log (q : ℝ) * -(κ₀ / 2) = Real.log (w i) := by
      dsimp [κ₀]
      field_simp
    rw [hexp, Real.exp_log (hpos i)]
  refine ⟨min h κ₀, lt_min hh hk0, min_le_left _ _, fun j => ?_⟩
  refine (hmax j (mem_univ _)).trans ?_
  rw [← he]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  linarith [min_le_right h κ₀]

omit [Fintype ι] [Fact q.Prime] in
theorem final_atom_bound (hpos : ∀ i, 0 < w i)
    (hw : ∀ i, w i ≤ (q : ℝ) ^ (-(κ / 2))) {b : ℕ} (x : Fin b → ι) :
    maskWeight w x ≤ lastCap q κ b := by
  refine (maskWeight_le_pow (fun i => (hpos i).le) hw x).trans_eq ?_
  rw [lastCap, ← Real.rpow_mul_natCast (Nat.cast_nonneg q)]
  congr 1
  ring

/-- The numerical certificate with separate first- and last-block scales. -/
structure SmoothBounds (q r B : ℕ) [Fact q.Prime]
    (δ h κ θ U ρ : ℝ) (n i : ℕ) : Prop where
  first : 2 * (q : ℝ) ^ tupleLen κ (midLen δ n) * firstCap q δ h (firstLen δ r n) ≤
    U / Fintype.card (G q i r)
  last : 2 * (q : ℝ) ^ tupleLen κ (midLen δ n) * lastCap q κ (midLen δ n) ≤
    (θ / 2) / U
  tail : Fintype.card (G q i r) * ((2 / U) ^ tupleLen κ (midLen δ n) +
      (16 * ρ ^ 2 * U ^ 2 / θ ^ 3) ^ tupleLen κ (midLen δ n)) ≤
    1 / (q : ℝ) ^ (B * n)

theorem exists_smoothing_params (hr : 1 ≤ r) (hB : 1 ≤ B)
    (hδ : 0 < δ) (hδ' : δ < 1 / 8) (hh : 0 < h) (hh' : h ≤ 1)
    (hk : 0 < κ) (hkh : κ ≤ h) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ U ρ : ℝ, 0 < U ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ i ≤ maxLevel δ h r n,
        SmoothBounds q r B δ h κ θ U ρ n i := by
  have hq : 1 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).two_le
  obtain ⟨d, hd'⟩ := exists_nat_ge (512 * ((B : ℝ) + 2) / (δ * κ))
  have hd := (div_le_iff₀ (by positivity)).mp hd'
  have hbudget := Smoothing.eventually_tuple_budget hδ hk hd
  let U := 2 * (q : ℝ) ^ d
  have hU : 2 ≤ U := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hq.le)
  have hUp : 0 < U := by linarith
  obtain ⟨ρ, hρ, hρ', hb⟩ := Smoothing.choose_quiet hU hθ hθ'
  refine ⟨U, ρ, hUp, hρ, hρ', ?_⟩
  filter_upwards [eventually_lengths hδ hδ' r,
    Smoothing.eventually_last_cutoff hq hδ hk hθ hUp, hbudget,
    eventually_ge_atTop B] with n hlen hlast hdj hn
  intro i hi
  refine ⟨?_, hlast, ?_⟩
  · refine le_trans ?_ (Smoothing.first_cutoff hδ hδ' hh hr hU hlen.2 hi)
    have hj : tupleLen κ (midLen δ n) ≤ tupleLen h (midLen δ n) := by
      apply Nat.floor_mono
      gcongr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le hj) (by norm_num))
      (Real.rpow_nonneg (Nat.cast_nonneg q) _)
  · rw [card_G, Nat.cast_pow]
    exact Smoothing.combine_tails hq' (hB.trans hn)
      (level_mul_le_width hδ hδ' hh hh' hr hi) hdj rfl hθ hb

/-- The retained law uses Shannon scale `h`, while the final mask only needs
the independent positive atom scale `κ`. -/
theorem smooth_bound {n i : ℕ}
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (hw : ∀ i, w i ≤ (q : ℝ) ^ (-(κ / 2)))
    (hU : 0 < U) (hθ : 0 < θ) (H : SmoothBounds q r B δ h κ θ U ρ n i) :
    pr (blockExcess w A (truncatedLaw w q δ h) θ ρ :
      Smooth.Blocks (G q i r) (firstLen δ r n) (midLen δ n) → Prop) ≤
        1 / (q : ℝ) ^ (B * n) := by
  refine (Smooth.pr_mono (fun _ hV => blockExcess_iff_peakMass.mp hV)).trans ?_
  exact (peakMass_tail hpos hsum ha (truncatedLaw_nonneg hpos)
    (truncatedLaw_le_cap w q δ h) (truncatedLaw_mass_le hpos hsum q δ h _)
    (final_atom_bound hpos hw) hU hθ H.first H.last ρ).trans H.tail

/-- Width-specific graph inputs with an independent exceptional-row exponent. -/
structure TruncationAt (w : ι → ℝ) (A : ι → ℤ_[q])
    (r B L H₀ H₁ : ℕ) (δ h θ ρ ν : ℝ) (n : ℕ) : Prop where
  hs : n = r + firstLen δ r n + midLen δ n + midLen δ n
  hfirst : (n : ℝ) - δ * n / 4 ≤ firstLen δ r n
  hhalf : (n : ℝ) / 2 ≤ firstLen δ r n
  hLJ : L ≤ maxLevel δ h r n
  hJr : maxLevel δ h r n * r ≤ n
  hb : H₀ * q ^ (L*r) ≤ midLen δ n
  hstepSize : 2 * H₁ ≤ midLen δ n
  hquiet : ∀ V : Fin (midLen δ n) → G q L r,
    (∀ χ : AddChar (G q L r) ℂ, χ ≠ 0 → H₀ ≤ #{j | χ (V j) ≠ 1}) → Quiet w A ρ V
  hcases : ∀ V : Smooth.Blocks (G q (maxLevel δ h r n) r) (firstLen δ r n) (midLen δ n),
    Quiet w A ρ (reduceBlocks hLJ V).2.1 →
    peakMass w A (truncatedLaw w q δ h) V ≤
        (1+θ) / Fintype.card (G q (maxLevel δ h r n) r) ∨
      ∃ i : Fin (maxLevel δ h r n + 1),
        Charged w A (truncatedLaw w q δ h) θ ρ L
          (reduceBlocks (Nat.le_of_lt_succ i.isLt) V)
  hcharged : ∀ i ≤ maxLevel δ h r n,
    pr (Charged w A (truncatedLaw w q δ h) θ ρ L :
        Smooth.Blocks (G q i r) (firstLen δ r n) (midLen δ n) → Prop) ≤
      2 / (q : ℝ)^(B*n)
  hbad : ∀ E : LiftOrder n r (firstLen δ r n) (midLen δ n),
    hitMass (rowWeight w) (fun x => ¬rowTypical E (firstTypical w q δ h) x) ≤
      (q : ℝ) ^ (-(ν * firstLen δ r n))

/-- Graph tuning from a generic exponential first-mask tail. -/
theorem exists_truncation_tuning [Nontrivial ι]
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (hr : 1 ≤ r) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ' : δ < 1/8)
    (hh : 0 < h) (hh' : h ≤ 1) (hθ : 0 < θ) (hθ' : θ < 1)
    (hbad : ∀ a : ℕ,
      (∑ x : Fin a → ι, if ¬firstTypical w q δ h x then maskWeight w x else 0) ≤
        (q : ℝ) ^ (-(ν * a))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ L H₀ H₁ : ℕ, 0 < L ∧
      ∀ᶠ n : ℕ in atTop, TruncationAt w A r B L H₀ H₁ δ h θ ρ ν n := by
  obtain ⟨κ, hk, hkh, hw⟩ := exists_atom_scale (q := q) hpos hsum hh
  obtain ⟨U, ρ, hU, hρ, hρ', hsmooth⟩ :=
    exists_smoothing_params (q := q) hr hB hδ hδ' hh hh' hk hkh hθ hθ'
  obtain ⟨L, hL, hrare⟩ := exists_rare_level (q := q) B hr hδ hδ' hh hh'
  obtain ⟨H₀, hquiet⟩ := exists_quiet_hits w A hpos hsum ha hL hρ
  obtain ⟨H₁, hcases⟩ := exists_precision_cases w A hpos hsum ha hL hρ
  refine ⟨ρ, hρ, hρ', L, H₀, H₁, hL, ?_⟩
  filter_upwards [hsmooth, hrare, eventually_lengths hδ hδ' r,
    eventually_firstLen_half hδ hδ' r,
    (tendsto_maxLevel hδ' hh hr).eventually (eventually_ge_atTop L),
    (tendsto_midLen hδ).eventually (eventually_ge_atTop (H₀ * q ^ (L*r))),
    (tendsto_midLen hδ).eventually (eventually_ge_atTop (2 * H₁))]
    with n hs hrn hlen hhalf hLJ hb hstep
  refine ⟨by omega, hlen.2, hhalf, hLJ,
    level_mul_le_width hδ hδ' hh hh' hr le_rfl, hb, hstep, hquiet, ?_, ?_, ?_⟩
  · exact hcases hLJ hstep hθ.le (truncatedLaw_nonneg hpos)
      (truncatedLaw_mass_le hpos hsum q δ h (firstLen δ r n))
  · intro i hi
    exact charged_from_blocks (smooth_bound hpos hsum ha hw hU hθ (hs i hi)) (hrn i hi)
  · intro E
    rw [rowTypical_bad_mass w hsum E (firstTypical w q δ h)]
    exact hbad _

end JSS.Shannon
