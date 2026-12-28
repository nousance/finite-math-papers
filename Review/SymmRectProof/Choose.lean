module

public import Review.SymmPrimeProof.Close
public import Review.SymmPrimeProof.Heavy
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section

/-! # Choosing the list of primes -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmAdapt
open FiniteMath.SymmPrime Finset Module Filter
open scoped Classical

/-- The size conditions on a prime `q`. -/
structure Size (α η : ℝ) (q : ℕ) : Prop where
  B2 : 2 ≤ ⌊(q:ℝ)^α⌋₊
  m2 : 2 ≤ (q:ℝ)/(4*⌊(q:ℝ)^α⌋₊)
  logB : α/2 * Real.logb 2 q ≤ Real.logb 2 ⌊(q:ℝ)^α⌋₊
  logq : 5/η ≤ Real.logb 2 q
  words : Real.logb 2 (2*(⌊(q:ℝ)^α⌋₊:ℝ)-1) ≤ 3*α * Real.logb 2 ((q:ℝ)/2)

theorem size_large (α η : ℝ) (α0 : 0 < α) (α1 : α < 1) (M : ℕ) :
    ∀ᶠ q : ℕ in atTop, Size α η q ∧ M ≤ ⌊(q:ℝ)/(4*⌊(q:ℝ)^α⌋₊)⌋₊ := by
  have c := tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 : Tendsto (fun q : ℕ => (q:ℝ)^α) atTop atTop := (tendsto_rpow_atTop α0).comp c
  have h2 : Tendsto (fun q : ℕ => (q:ℝ)^(1-α)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp c
  have h3 : Tendsto (fun q : ℕ => Real.logb 2 (q:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp c
  filter_upwards [h1.eventually_ge_atTop 4, h2.eventually_ge_atTop (max 8 (4*M)),
    h3.eventually_ge_atTop (max (5/η) (max (2/α) ((1+3*α)/(2*α)))), eventually_ge_atTop 1]
    with q a1 a2 a3 a4
  have q0 : (0:ℝ) < q := by exact_mod_cast a4
  set x := (q:ℝ)^α with hx
  set B := ⌊x⌋₊ with hB
  have Ble : (B:ℝ) ≤ x := Nat.floor_le (by positivity)
  have Bgt : x < B + 1 := Nat.lt_floor_add_one _
  have B3 : (3:ℝ) < B := by linarith
  have lx : Real.logb 2 x = α * Real.logb 2 q := by
    rw [hx, Real.logb_rpow_eq_mul_logb_of_pos q0]
  have split : (q:ℝ) = (q:ℝ)^(1-α) * x := by
    rw [hx, ← Real.rpow_add q0]; simp
  have big : (q:ℝ)^(1-α)/4 ≤ (q:ℝ)/(4*B) := by
    rw [le_div_iff₀ (by positivity)]
    calc (q:ℝ)^(1-α)/4*(4*B) = (q:ℝ)^(1-α) * B := by ring
      _ ≤ (q:ℝ)^(1-α) * x := by gcongr
      _ = q := split.symm
  have l1 := (le_max_left _ _).trans a3
  have l2 := (le_max_left _ _).trans ((le_max_right _ _).trans a3)
  have l3 := (le_max_right _ _).trans ((le_max_right _ _).trans a3)
  rw [div_le_iff₀ α0] at l2
  rw [div_le_iff₀ (by positivity)] at l3
  refine ⟨⟨by exact_mod_cast (by linarith : (2:ℝ) ≤ B), ?_, ?_, l1, ?_⟩, ?_⟩
  · linarith [(le_max_left _ _).trans a2]
  · have : Real.logb 2 (x/2) ≤ Real.logb 2 B :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    rw [Real.logb_div (by positivity) (by norm_num), lx,
      Real.logb_self_eq_one (by norm_num)] at this
    linarith
  · have : Real.logb 2 (2*(B:ℝ)-1) ≤ Real.logb 2 (2*x) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    rw [Real.logb_mul (by norm_num) (by positivity), lx, Real.logb_self_eq_one (by norm_num)] at this
    rw [Real.logb_div q0.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)]
    linarith
  · refine Nat.le_floor (le_trans ?_ big)
    linarith [(le_max_right _ _).trans a2]

/-- A list of `J` primes, each much larger than the earlier ones. -/
theorem prime_list (α η Q₀ : ℝ) (α0 : 0 < α) (α1 : α < 1) (M : ℕ → ℕ) (J : ℕ) :
    ∃ P : Finset ℕ, P.card = J ∧ (∀ q ∈ P, q.Prime ∧ Q₀ < q ∧ Size α η q) ∧
      ∀ p ∈ P, ∀ q ∈ P, p < q → M p ≤ ⌊(q:ℝ)/(4*⌊(q:ℝ)^α⌋₊)⌋₊ := by
  induction J with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ J ih =>
    obtain ⟨P, h1, h2, h3⟩ := ih
    obtain ⟨N, hN⟩ := eventually_atTop.1 (size_large α η α0 α1 (P.sup M))
    obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (max N (max (⌊Q₀⌋₊+1) (P.sup id + 1)))
    have q1 := (le_max_left _ _).trans hq
    have q2 := (le_max_left _ _).trans ((le_max_right _ _).trans hq)
    have q3 := (le_max_right _ _).trans ((le_max_right _ _).trans hq)
    obtain ⟨s1, s2⟩ := hN q q1
    have lt : ∀ p ∈ P, p < q := fun p hp => lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f := id) hp)) q3
    refine ⟨insert q P, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem fun h => lt_irrefl _ (lt q h), h1]
    · intro r hr
      rcases mem_insert.1 hr with rfl | hr
      · exact ⟨hp, (Nat.lt_floor_add_one Q₀).trans_le (by exact_mod_cast q2), s1⟩
      · exact h2 r hr
    · intro r hr r' hr' hlt
      rcases mem_insert.1 hr' with rfl | k'
      · rcases mem_insert.1 hr with rfl | hr
        · exact absurd hlt (lt_irrefl _)
        · exact (le_sup hr).trans s2
      · rcases mem_insert.1 hr with rfl | hr
        · exact absurd (hlt.trans (lt r' k')) (lt_irrefl _)
        · exact h3 r hr r' k' hlt

/-- Two primes of the list at which both dimensions are close. -/
theorem close_pair (P : Finset ℕ) (η : ℝ) (η0 : 0 < η) (t : ℕ) (d d' : ℕ → ℕ)
    (hd : ∀ p ∈ P, d p ≤ t) (hd' : ∀ p ∈ P, d' p ≤ t) (hJ : (⌈1/η⌉₊+1)^2 < P.card) :
    ∃ p ∈ P, ∃ q ∈ P, p < q ∧ |(d q : ℝ) - d p| ≤ η*t ∧ |(d' q : ℝ) - d' p| ≤ η*t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hc : 1 < P.card := lt_of_le_of_lt (Nat.one_le_pow _ _ (Nat.succ_pos _)) hJ
    obtain ⟨p, hp, q, hq, hne⟩ := one_lt_card.1 hc
    have z : ∀ e : ℕ → ℕ, (∀ p ∈ P, e p ≤ 0) → ∀ p ∈ P, ∀ q ∈ P, |(e q : ℝ) - e p| ≤ η*(0:ℕ) := by
      intro e he p hp q hq
      rw [Nat.le_zero.1 (he p hp), Nat.le_zero.1 (he q hq)]; simp
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨p, hp, q, hq, h, z d hd p hp q hq, z d' hd' p hp q hq⟩
    · exact ⟨q, hq, p, hp, h, z d hd q hq p hp, z d' hd' q hq p hp⟩
  have t0 : (0:ℝ) < t := by exact_mod_cast ht
  have w0 : 0 < η*t := by positivity
  let c : ℕ → ℕ → ℕ := fun e _ => ⌊(e:ℝ)/(η*t)⌋₊
  let F : ℕ → ℕ × ℕ := fun p => (⌊(d p:ℝ)/(η*t)⌋₊, ⌊(d' p:ℝ)/(η*t)⌋₊)
  have cell : ∀ e : ℕ, e ≤ t → ⌊(e:ℝ)/(η*t)⌋₊ < ⌈1/η⌉₊+1 := by
    intro e he
    refine Nat.lt_succ_of_le ((Nat.floor_le_floor ?_).trans (Nat.floor_le_ceil _))
    rw [div_le_div_iff₀ w0 η0]
    have : (e:ℝ) ≤ t := by exact_mod_cast he
    nlinarith
  obtain ⟨p, hp, q, hq, hne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (t := range (⌈1/η⌉₊+1) ×ˢ range (⌈1/η⌉₊+1)) (f := F) (by
      rw [card_product, card_range, ← pow_two]; exact hJ) (fun p hp => mem_coe.2 (mem_product.2
        ⟨mem_range.2 (cell _ (hd p hp)), mem_range.2 (cell _ (hd' p hp))⟩))
  have near : ∀ a b : ℕ, ⌊(a:ℝ)/(η*t)⌋₊ = ⌊(b:ℝ)/(η*t)⌋₊ → |(b:ℝ) - a| ≤ η*t := by
    intro a b h
    have h1 := Nat.floor_le (by positivity : 0 ≤ (a:ℝ)/(η*t))
    have h2 := Nat.lt_floor_add_one ((a:ℝ)/(η*t))
    have h3 := Nat.floor_le (by positivity : 0 ≤ (b:ℝ)/(η*t))
    have h4 := Nat.lt_floor_add_one ((b:ℝ)/(η*t))
    rw [h] at h1 h2
    rw [le_div_iff₀ w0] at h1 h3
    rw [div_lt_iff₀ w0] at h2 h4
    rw [abs_le]; constructor <;> linarith
  have e1 := (Prod.mk.inj e).1
  have e2 := (Prod.mk.inj e).2
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨p, hp, q, hq, h, near _ _ e1, near _ _ e2⟩
  · exact ⟨q, hq, p, hp, h, near _ _ e1.symm, near _ _ e2.symm⟩

end FiniteMath.SymmAdapt
