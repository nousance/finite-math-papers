module

public import Review.MarginGoodProof.Blocks
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

/-! # Smoothing by three blocks at fixed row phases

The first block bounds the height, a separated middle block makes the error
small in mean square after one character is removed, and random entries of the
last block give a uniform bound. -/

noncomputable section
namespace MarginGood
open Finset MarginCost Smooth
open scoped Real Classical ComplexConjugate

variable {r : ℕ} {t : Fin r → ℕ} {A B C J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype J]

lemma K_le_one {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (x : T) : K p x ≤ 1 := by
  refine (K_le p x).trans (Real.exp_le_one_iff.2 ?_)
  have := mul_nonneg (mul_nonneg hp (sub_nonneg.2 hp1)) (sub_nonneg.2 (e_re_le x))
  linarith

lemma prodK_nonneg (p : ℝ) (y : J → T) : 0 ≤ ∏ i, K p (y i) := prod_nonneg fun _ _ => K_nonneg _ _

lemma prodK_le_one {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (y : J → T) : ∏ i, K p (y i) ≤ 1 :=
  prod_le_one₀ (fun _ _ => K_nonneg _ _) fun _ _ => K_le_one hp hp1 _

/-- The estimate for many masks, for a block and its weights. -/
lemma masks_pr (ν : (J → Bool) → ℝ) {ν₀ τ : ℝ} (nonneg : ∀ x, 0 ≤ ν x) (total : ∑ x, ν x ≤ 1)
    (atoms : ∀ x, ν x ≤ ν₀) {s : ℕ} (hτ : 0 < τ) (large : 2 ^ (s + 1) * ν₀ ≤ τ) (D : Finset (Grp t)) :
    pr (fun v : J → Grp t => τ ≤ ∑ x, if pk v x ∈ D then ν x else 0) ≤ (2 * (#D / gr t) / τ) ^ s := by
  rw [pr_card]
  exact masks_answer t ν nonneg total atoms hτ large D

/-- The height of the first block. -/
theorem height {p U ν₀ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hU : 0 < U) (E : (A → Bool) → Prop)
    (atoms : ∀ c, E c → bt p c ≤ ν₀) (h0 : 0 ≤ ν₀) {s : ℕ} (large : 2 ^ (s + 1) * ν₀ ≤ U / gr t) :
    pr (fun v : A → Grp t => ∃ ω, U ≤ ma p E v ω) ≤ gr t * (2 / U) ^ s := by
  apply pr_union (fun (v : A → Grp t) ω => U ≤ ma p E v ω)
  intro ω
  have g0 := gr_pos (t := t)
  have h := masks_pr (t := t) (fun c => if E c then bt p c else 0) (ν₀ := ν₀)
    (fun c => by split_ifs <;> [exact bt_nonneg hp hp1 c; exact le_rfl])
    ((sum_le_sum fun c _ => by
      split_ifs <;> [exact le_rfl; exact bt_nonneg hp hp1 c]).trans (bt_sum p).le)
    (fun c => by split_ifs with h <;> [exact atoms c h; exact h0]) (div_pos hU g0) large {ω}
  refine (pr_mono fun v hv => ?_).trans (h.trans (le_of_eq ?_))
  · rw [div_le_iff₀' g0]
    refine hv.trans (le_of_eq ?_)
    unfold ma
    congr 1
    apply sum_congr rfl
    intro c _
    by_cases h1 : E c <;> by_cases h2 : pk v c = ω <;> simp [h1, h2]
  · congr 1
    rw [card_singleton]
    field_simp
    simp

lemma hat_le (f : Grp t → ℂ) (z : Grp t) : ‖hat f z‖ ≤ (gr t)⁻¹ * ∑ ω, ‖f ω‖ := by
  unfold hat
  have g0 := gr_pos (t := t)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg g0.le]
  gcongr
  refine (norm_sum_le _ _).trans (sum_le_sum fun ω _ => ?_)
  rw [norm_mul, e_norm, mul_one]

/-- Two characters cannot both be large on a separated block. -/
lemma one_character {p b S : ℝ} (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b) {v : B → Grp t}
    (sep : ∀ z : Grp t, z ≠ 0 → ∀ u : T, S ≤ ∑ i, ‖pairing (v i) z + u‖ ^ 2)
    (big : -Real.log b * 4 < 8 * (p * (1 - p)) * S) (y : B → T) :
    ∃ z₀ : Grp t, ∀ z, z ≠ z₀ → ∏ i, K p (y i + pairing (v i) z) ≤ b := by
  by_cases h : ∃ z, b < ∏ i, K p (y i + pairing (v i) z)
  · obtain ⟨z₀, h0⟩ := h
    refine ⟨z₀, fun z hne => not_lt.1 fun h => ?_⟩
    set φ := Fintype.equivFin B
    refine one_large (S := S) hp hp1 hb (fun i => pairing (v (φ.symm i)) z)
      (fun i => pairing (v (φ.symm i)) z₀) ?_ big (fun i => y (φ.symm i)) 0 0 ?_ ?_
    · intro s
      refine (sep (z - z₀) (sub_ne_zero.2 hne) s).trans (le_of_eq ?_)
      simp only [pairing_sub]
      exact (φ.symm.sum_comp fun i => ‖pairing (v i) z - pairing (v i) z₀ + s‖ ^ 2).symm
    · simp only [add_zero]
      rw [φ.symm.prod_comp fun i => K p (y i + pairing (v i) z)]; exact h
    · simp only [add_zero]
      rw [φ.symm.prod_comp fun i => K p (y i + pairing (v i) z₀)]; exact h0
  · push Not at h
    exact ⟨0, fun z _ => h z⟩

/-- The middle block. One character is split off, the rest is small in mean square. -/
theorem middle {p b S U : ℝ} (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hU : 0 ≤ U)
    (E : (A → Bool) → Prop) (vA : A → Grp t) (yA : A → T) (hh : ∀ ω, ma p E vA ω ≤ U) {v : B → Grp t}
    (sep : ∀ z : Grp t, z ≠ 0 → ∀ u : T, S ≤ ∑ i, ‖pairing (v i) z + u‖ ^ 2)
    (big : -Real.log b * 4 < 8 * (p * (1 - p)) * S) (y : B → T) :
    ∃ (z₀ : Grp t) (w : Grp t → ℂ),
      (sm p v y (fn p E vA yA) = fun ω => w ω + hat (fn p E vA yA) z₀ * fac p v y z₀ * e (-pairing ω z₀)) ∧
      (gr t)⁻¹ * ∑ ω, ‖w ω‖ ^ 2 ≤ b ^ 2 * U ∧ ∀ ω, ‖w ω‖ ≤ U + 1 := by
  obtain ⟨z₀, hz⟩ := one_character hp hp1 hb sep big y
  have g0 := gr_pos (t := t)
  set f := fn p E vA yA with hf
  have fU : ∀ ω, ‖f ω‖ ≤ U := fun ω => (fn_le hp.le hp1.le E vA yA ω).trans (hh ω)
  have f1 : (gr t)⁻¹ * ∑ ω, ‖f ω‖ ≤ 1 := by
    refine le_trans ?_ (ma_mean hp.le hp1.le E vA)
    gcongr
    exact fn_le hp.le hp1.le E vA yA _
  let a : Grp t → ℂ := fun z => if z = z₀ then 0 else hat f z * fac p v y z
  let w : Grp t → ℂ := fun ω => ∑ z, a z * e (-pairing ω z)
  have split : sm p v y f = fun ω => w ω + hat f z₀ * fac p v y z₀ * e (-pairing ω z₀) := by
    funext ω
    rw [inversion (sm p v y f) ω]
    simp only [hat_sm, w, a]
    rw [← add_sum_erase _ _ (mem_univ z₀), ← add_sum_erase (a := z₀) _ _ (mem_univ z₀)]
    simp only [ite_true, zero_mul, zero_add]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro z hz
    rw [ite_eq_right (ne_of_mem_erase hz)]
  refine ⟨z₀, w, split, ?_, ?_⟩
  · rw [← parseval w]
    calc _ = ∑ z, ‖a z‖ ^ 2 := by
          apply sum_congr rfl; intro z _
          rw [show hat w z = a z from hat_series a z]
      _ ≤ ∑ z, b ^ 2 * ‖hat f z‖ ^ 2 := by
          apply sum_le_sum
          intro z _
          simp only [a]
          split_ifs with h
          · simp; positivity
          · rw [norm_mul, mul_pow, mul_comm]
            gcongr
            rw [fac_norm]; exact hz z h
      _ = b ^ 2 * ((gr t)⁻¹ * ∑ ω, ‖f ω‖ ^ 2) := by rw [← mul_sum, parseval]
      _ ≤ b ^ 2 * ((gr t)⁻¹ * ∑ ω, U * ‖f ω‖) := by
          gcongr with ω _
          rw [sq]; gcongr; exact fU ω
      _ = b ^ 2 * (U * ((gr t)⁻¹ * ∑ ω, ‖f ω‖)) := by rw [← mul_sum]; ring
      _ ≤ b ^ 2 * (U * 1) := by gcongr
      _ = _ := by ring
  · intro ω
    have e1 : w ω = sm p v y f ω - hat f z₀ * fac p v y z₀ * e (-pairing ω z₀) := by
      rw [split]; ring
    rw [e1]
    refine (norm_sub_le _ _).trans (add_le_add (sm_sup hp.le hp1.le v y fU ω) ?_)
    rw [norm_mul, norm_mul, e_norm, mul_one, fac_norm]
    exact mul_le_one₀ ((hat_le f z₀).trans f1) (prodK_nonneg _ _) (prodK_le_one hp.le hp1.le _)

/-- The last block turns the mean square into a uniform bound. -/
theorem last_block {p b U c ν₀ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hU : 0 ≤ U) (hc : 0 < c)
    (atoms : ∀ x : C → Bool, bt p x ≤ ν₀) {s : ℕ} (large : 2 ^ (s + 1) * ν₀ ≤ c / (U + 1))
    {w : Grp t → ℂ} (mean : (gr t)⁻¹ * ∑ ω, ‖w ω‖ ^ 2 ≤ b ^ 2 * U) (sup : ∀ ω, ‖w ω‖ ≤ U + 1)
    (y : C → T) :
    pr (fun v : C → Grp t => ∃ ω, 2 * c ≤ ‖sm p v y w ω‖) ≤
      gr t * (2 * (b ^ 2 * U / c ^ 2) / (c / (U + 1))) ^ s := by
  apply pr_union (fun (v : C → Grp t) ω => 2 * c ≤ ‖sm p v y w ω‖)
  intro ω
  have g0 := gr_pos (t := t)
  set D : Finset (Grp t) := {ω' | c < ‖w (ω - ω')‖} with hD
  have dens : (#D : ℝ) / gr t ≤ b ^ 2 * U / c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ mean
    have : (#D : ℝ) * c ^ 2 ≤ ∑ ω, ‖w ω‖ ^ 2 := by
      rw [← (Equiv.subLeft ω).sum_comp fun ω => ‖w ω‖ ^ 2, ← nsmul_eq_mul, ← sum_const]
      calc _ ≤ ∑ ω' ∈ D, ‖w (ω - ω')‖ ^ 2 := sum_le_sum fun ω' h => by
            have := (mem_filter.1 h).2; gcongr
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    calc _ = (gr t)⁻¹ * (#D * c ^ 2) := by ring
      _ ≤ _ := by gcongr
  refine (pr_mono fun v hv => ?_).trans ((masks_pr (t := t) (bt p) (bt_nonneg hp hp1) (bt_sum p).le
    atoms (τ := c / (U + 1)) (by positivity) large D).trans ?_)
  · rw [div_le_iff₀ (by positivity)]
    have h1 := hv.trans (sm_le hp hp1 v y w ω)
    have h2 : ∑ x, bt p x * ‖w (ω - pk v x)‖ ≤
        c + (∑ x, if pk v x ∈ D then bt p x else 0) * (U + 1) := by
      calc _ ≤ ∑ x, (bt p x * c + (if pk v x ∈ D then bt p x else 0) * (U + 1)) := by
            apply sum_le_sum
            intro x _
            have b0 := bt_nonneg hp hp1 x
            by_cases h : pk v x ∈ D
            · simp only [h, ite_true]
              have := mul_le_mul_of_nonneg_left (sup (ω - pk v x)) b0
              have := mul_nonneg b0 hc.le
              linarith
            · simp only [h, ite_false, zero_mul, add_zero]
              have : ‖w (ω - pk v x)‖ ≤ c := by
                by_contra hh; push Not at hh
                exact h (mem_filter.2 ⟨mem_univ _, hh⟩)
              gcongr
        _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, bt_sum, one_mul]
    linarith
  · gcongr

/-- The event of the first block, for a column of all blocks. -/
def firstE (E : (A → Bool) → Prop) : ((A ⊕ B) ⊕ C → Bool) → Prop := fun c => E fun i => c (.inl (.inl i))

/-- All three blocks at fixed row phases. -/
theorem blocks_phase {p b S U c ν₀ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hU : 0 ≤ U)
    (hc : 0 < c) (E : (A → Bool) → Prop) (vA : A → Grp t) (hh : ∀ ω, ma p E vA ω ≤ U) {vB : B → Grp t}
    (sep : ∀ z : Grp t, z ≠ 0 → ∀ u : T, S ≤ ∑ i, ‖pairing (vB i) z + u‖ ^ 2)
    (big : -Real.log b * 4 < 8 * (p * (1 - p)) * S)
    (atoms : ∀ x : C → Bool, bt p x ≤ ν₀) {s : ℕ} (large : 2 ^ (s + 1) * ν₀ ≤ c / (U + 1))
    (y : (A ⊕ B) ⊕ C → T) :
    pr (fun vC : C → Grp t => ∃ ω, ∀ z,
        ∏ i, K p (y i + pairing (Sum.elim (Sum.elim vA vB) vC i) z) + ms p E + 2 * c ≤
          ‖fn p (firstE E) (Sum.elim (Sum.elim vA vB) vC) y ω‖) ≤
      gr t * (2 * (b ^ 2 * U / c ^ 2) / (c / (U + 1))) ^ s := by
  obtain ⟨z₀, w, split, mean, sup⟩ := middle hp hp1 hb hU E vA (fun i => y (.inl (.inl i))) hh sep big
    (fun i => y (.inl (.inr i)))
  refine (pr_mono fun vC hv => ?_).trans (last_block hp.le hp1.le hU hc atoms large mean sup
    (fun i => y (.inr i)))
  obtain ⟨ω, h⟩ := hv
  refine ⟨ω, ?_⟩
  have F : fn p (firstE E) (Sum.elim (Sum.elim vA vB) vC) y =
      sm p vC (fun i => y (.inr i)) (sm p vB (fun i => y (.inl (.inr i)))
        (fn p E vA (fun i => y (.inl (.inl i))))) := by
    have h1 := fn_sum p (fun c : A ⊕ B → Bool => E fun i => c (.inl i)) (Sum.elim (Sum.elim vA vB) vC) y
    have h2 := fn_sum p E (Sum.elim vA vB) (fun i => y (.inl i))
    simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
    rw [← h2]
    exact h1
  have h := h z₀
  rw [F, split, sm_add, sm_char] at h
  have tri := h.trans (norm_add_le _ _)
  have comp : ‖hat (fn p E vA fun i => y (.inl (.inl i))) z₀ * fac p vB (fun i => y (.inl (.inr i))) z₀ *
      e (-pairing ω z₀) * fac p vC (fun i => y (.inr i)) z₀‖ ≤
      ∏ i, K p (y i + pairing (Sum.elim (Sum.elim vA vB) vC i) z₀) + ms p E := by
    rw [norm_mul, norm_mul, norm_mul, e_norm, mul_one, fac_norm, fac_norm,
      Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : ‖hat (fn p E vA fun i => y (.inl (.inl i))) z₀‖ ≤
        ∏ i, K p (y (.inl (.inl i)) + pairing (vA i) z₀) + ms p E := by
      have := hat_fn hp.le hp1.le E vA (fun i => y (.inl (.inl i))) z₀
      have t := norm_le_norm_add_norm_sub' (hat (fn p E vA fun i => y (.inl (.inl i))) z₀)
        (fac p vA (fun i => y (.inl (.inl i))) z₀)
      rw [fac_norm] at t
      linarith
    have m0 : 0 ≤ ms p E := sum_nonneg fun x _ => by
      split_ifs <;> [exact le_rfl; exact bt_nonneg hp.le hp1.le x]
    have b0 := prodK_nonneg p fun i => y (.inl (.inr i)) + pairing (vB i) z₀
    have b1 := prodK_le_one hp.le hp1.le fun i => y (.inl (.inr i)) + pairing (vB i) z₀
    have c0 := prodK_nonneg p fun i => y (.inr i) + pairing (vC i) z₀
    have c1 := prodK_le_one hp.le hp1.le fun i => y (.inr i) + pairing (vC i) z₀
    have bc : (∏ i, K p (y (.inl (.inr i)) + pairing (vB i) z₀)) * ∏ i, K p (y (.inr i) + pairing (vC i) z₀) ≤ 1 :=
      mul_le_one₀ b1 c0 c1
    calc _ ≤ (∏ i, K p (y (.inl (.inl i)) + pairing (vA i) z₀) + ms p E) *
          (∏ i, K p (y (.inl (.inr i)) + pairing (vB i) z₀)) * ∏ i, K p (y (.inr i) + pairing (vC i) z₀) := by gcongr
      _ = (∏ i, K p (y (.inl (.inl i)) + pairing (vA i) z₀)) * (∏ i, K p (y (.inl (.inr i)) + pairing (vB i) z₀)) *
          (∏ i, K p (y (.inr i) + pairing (vC i) z₀)) + ms p E *
          ((∏ i, K p (y (.inl (.inr i)) + pairing (vB i) z₀)) * ∏ i, K p (y (.inr i) + pairing (vC i) z₀)) := by ring
      _ ≤ _ + ms p E * 1 := by gcongr
      _ = _ := by rw [mul_one]
  linarith

end MarginGood
