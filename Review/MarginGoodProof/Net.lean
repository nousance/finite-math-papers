module

public import Review.MarginGoodProof.Middle
public import Review.MarginGoodProof.Grid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! # All row phases at once

The transforms and the products are Lipschitz in the row phases, so it suffices to
test the phases in a finite grid. -/

noncomputable section
namespace MarginGood
open Finset MarginCost Smooth
open scoped Real Classical ComplexConjugate

variable {r : ℕ} {t : Fin r → ℕ} {A B C J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype J]

lemma e_lip (x x' : T) : ‖e x - e x'‖ ≤ 2 * π * ‖x - x'‖ := by
  have h1 : e x - e x' = e x' * (e (x - x') - 1) := by
    rw [mul_sub, ← e_add, add_sub_cancel, mul_one]
  rw [h1, norm_mul, e_norm, one_mul]
  generalize x - x' = z
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
  set b : ℝ := a - round a with hb
  have hx : ((a : ℝ) : T) = (b : T) := by
    rw [hb, AddCircle.coe_sub]
    have : ((round a : ℝ) : T) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨round a, by simp⟩
    rw [this, sub_zero]
  show ‖e ((a : ℝ) : T) - 1‖ ≤ 2 * π * ‖((a : ℝ) : T)‖
  have nb : ‖((a : ℝ) : T)‖ = |b| := by rw [UnitAddCircle.norm_eq]
  rw [nb, hx, e_coe, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]

lemma K_lip {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (x x' : T) : |K p x - K p x'| ≤ 2 * π * ‖x - x'‖ := by
  unfold K
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have : ((1 - p : ℝ) : ℂ) + (p : ℂ) * e x - (((1 - p : ℝ) : ℂ) + (p : ℂ) * e x') = p * (e x - e x') := by ring
  rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp]
  calc _ ≤ 1 * ‖e x - e x'‖ := by gcongr
    _ ≤ _ := by rw [one_mul]; exact e_lip x x'

/-- Products of factors in the unit ball. -/
lemma prod_lip {R : Type*} [NormedCommRing R] [NormOneClass R] (f h : J → R) (hf : ∀ i, ‖f i‖ ≤ 1)
    (hh : ∀ i, ‖h i‖ ≤ 1) : ‖∏ i, f i - ∏ i, h i‖ ≤ ∑ i, ‖f i - h i‖ := by
  have key : ∀ s : Finset J, ‖∏ i ∈ s, f i - ∏ i ∈ s, h i‖ ≤ ∑ i ∈ s, ‖f i - h i‖ := by
    have ub : ∀ (k : J → R), (∀ i, ‖k i‖ ≤ 1) → ∀ s : Finset J, ‖∏ i ∈ s, k i‖ ≤ 1 := by
      intro k hk s
      exact (norm_prod_le s k).trans (prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hk i)
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha, sum_insert ha]
      have : f a * ∏ i ∈ s, f i - h a * ∏ i ∈ s, h i =
          (f a - h a) * ∏ i ∈ s, f i + h a * (∏ i ∈ s, f i - ∏ i ∈ s, h i) := by ring
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_mul_le _ _).trans ?_
        exact mul_le_of_le_one_right (norm_nonneg _) (ub f hf s)
      · refine (norm_mul_le _ _).trans ?_
        exact (mul_le_of_le_one_left (norm_nonneg _) (hh a)).trans ih
  exact key univ

lemma ph_lip (y y' : J → T) (c : J → Bool) {β : ℝ} (h : ∀ i, ‖y i - y' i‖ ≤ β) :
    ‖ph y c - ph y' c‖ ≤ Fintype.card J * (2 * π * β) := by
  unfold ph
  refine (prod_lip _ _ ?_ ?_).trans ?_
  · intro i; split_ifs <;> simp [e_norm]
  · intro i; split_ifs <;> simp [e_norm]
  · rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    apply sum_le_sum
    intro i _
    have b0 : 0 ≤ 2 * π * β := by
      have := (norm_nonneg _).trans (h i); have := Real.pi_pos; positivity
    split_ifs
    · refine (e_lip _ _).trans ?_
      have := h i; have := Real.pi_pos; gcongr
    · simpa using b0

lemma fn_lip {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (E : (J → Bool) → Prop) (v : J → Grp t) (y y' : J → T)
    {β : ℝ} (h : ∀ i, ‖y i - y' i‖ ≤ β) (ω : Grp t) :
    ‖fn p E v y ω - fn p E v y' ω‖ ≤ Fintype.card J * (2 * π * β) * ma p E v ω := by
  unfold fn ma
  rw [← mul_sub, ← sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_of_nonneg gr_pos.le,
    mul_left_comm]
  gcongr
  · exact gr_pos.le
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
  split_ifs
  · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (bt_nonneg hp hp1 c), mul_comm]
    exact mul_le_mul_of_nonneg_right (ph_lip y y' c h) (bt_nonneg hp hp1 c)
  · simp

lemma prodK_lip {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (φ : J → T) (y y' : J → T)
    {β : ℝ} (h : ∀ i, ‖y i - y' i‖ ≤ β) :
    ∏ i, K p (y' i + φ i) ≤ ∏ i, K p (y i + φ i) + Fintype.card J * (2 * π * β) := by
  have h1 := prod_lip (fun i => K p (y' i + φ i)) (fun i => K p (y i + φ i))
    (fun i => by rw [Real.norm_of_nonneg (K_nonneg _ _)]; exact K_le_one hp hp1 _)
    (fun i => by rw [Real.norm_of_nonneg (K_nonneg _ _)]; exact K_le_one hp hp1 _)
  have h2 : ∑ i, ‖K p (y' i + φ i) - K p (y i + φ i)‖ ≤ Fintype.card J * (2 * π * β) := by
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    apply sum_le_sum
    intro i _
    refine (K_lip hp hp1 _ _).trans ?_
    have e : y' i + φ i - (y i + φ i) = -(y i - y' i) := by abel
    rw [e, norm_neg]
    have := h i; have := Real.pi_pos; gcongr
  have := (Real.norm_eq_abs _ ▸ le_abs_self _).trans (h1.trans h2)
  linarith

lemma ph_zero (c : J → Bool) : ph (fun _ => (0 : T)) c = 1 := by
  unfold ph; apply prod_eq_one; intro i _; split_ifs <;> simp [e_zero]

lemma ma_eq {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (E : (J → Bool) → Prop) (v : J → Grp t) (ω : Grp t) :
    ma p E v ω = ‖fn p E v (fun _ => 0) ω‖ := by
  have : fn p E v (fun _ => 0) ω = ((ma p E v ω : ℝ) : ℂ) := by
    unfold fn ma
    push_cast
    congr 1
    apply sum_congr rfl; intro c _
    rw [ph_zero]; split_ifs <;> simp
  rw [this, Complex.norm_real, Real.norm_of_nonneg]
  exact mul_nonneg gr_pos.le (sum_nonneg fun c _ => by
    split_ifs <;> [exact bt_nonneg hp hp1 c; exact le_rfl])

lemma ma_blocks {p U : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (E : (A → Bool) → Prop) (vA : A → Grp t)
    (hh : ∀ ω, ma p E vA ω ≤ U) (vB : B → Grp t) (vC : C → Grp t) (ω : Grp t) :
    ma p (firstE E) (Sum.elim (Sum.elim vA vB) vC) ω ≤ U := by
  have h1 := fn_sum p (fun c : A ⊕ B → Bool => E fun i => c (.inl i)) (Sum.elim (Sum.elim vA vB) vC)
    (fun _ => 0)
  have h2 := fn_sum p E (Sum.elim vA vB) (fun _ => 0)
  simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
  have h3 : fn p (firstE E) (Sum.elim (Sum.elim vA vB) vC) (fun _ => 0) = _ := h1.trans (by rw [h2])
  rw [ma_eq hp hp1, h3]
  refine sm_sup hp hp1 _ _ (sm_sup hp hp1 _ _ fun ω => ?_) ω
  exact (fn_le hp hp1 E vA _ ω).trans (hh ω)

/-- One character controls the transform at every phase and target. -/
def Fine (p : ℝ) (E : (J → Bool) → Prop) (b : ℝ) (v : J → Grp t) : Prop :=
  ∀ (y : J → T) (ω : Grp t), ∃ z : Grp t, ‖fn p E v y ω‖ ≤ ∏ i, K p (y i + pairing (v i) z) + b

/-- For a fixed first block of moderate height, few last blocks fail. -/
theorem fine_last {p b S U c ν₀ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hU : 0 ≤ U)
    (hc : 0 < c) (E : (A → Bool) → Prop) (vA : A → Grp t) (hh : ∀ ω, ma p E vA ω ≤ U) {vB : B → Grp t}
    (sep : ∀ z : Grp t, z ≠ 0 → ∀ u : T, S ≤ ∑ i, ‖pairing (vB i) z + u‖ ^ 2)
    (big : -Real.log b * 4 < 8 * (p * (1 - p)) * S)
    (atoms : ∀ x : C → Bool, bt p x ≤ ν₀) {s : ℕ} (large : 2 ^ (s + 1) * ν₀ ≤ c / (U + 1))
    (rare : ms p E ≤ c) (q : ℕ)
    (mesh : Fintype.card ((A ⊕ B) ⊕ C) * (2 * π * (1 / 2 / 2 ^ q)) * (U + 1) ≤ c) :
    pr (fun vC : C → Grp t => ¬ Fine p (firstE E) (4 * c) (Sum.elim (Sum.elim vA vB) vC)) ≤
      (2 ^ q) ^ Fintype.card ((A ⊕ B) ⊕ C) *
        (gr t * (2 * (b ^ 2 * U / c ^ 2) / (c / (U + 1))) ^ s) := by
  have : NeZero (2 ^ q) := ⟨by positivity⟩
  have net := pr_union (X := C → Grp t) (Y := ((A ⊕ B) ⊕ C) → ZMod (2 ^ q))
    (fun vC w => ∃ ω, ∀ z, ∏ i, K p (ZMod.toAddCircle (w i) + pairing (Sum.elim (Sum.elim vA vB) vC i) z) +
      ms p E + 2 * c ≤ ‖fn p (firstE E) (Sum.elim (Sum.elim vA vB) vC) (fun i => ZMod.toAddCircle (w i)) ω‖)
    (fun w => blocks_phase hp hp1 hb hU hc E vA hh sep big atoms large fun i => ZMod.toAddCircle (w i))
  have card : (Fintype.card (((A ⊕ B) ⊕ C) → ZMod (2 ^ q)) : ℝ) = (2 ^ q) ^ Fintype.card ((A ⊕ B) ⊕ C) := by
    rw [Fintype.card_fun, ZMod.card]; push_cast; rfl
  rw [card] at net
  refine (pr_mono fun vC hv => ?_).trans net
  by_contra hn
  push Not at hn
  apply hv
  intro y ω
  choose w hw using fun i => exists_grid q (y i)
  obtain ⟨z, hz⟩ := hn w ω
  refine ⟨z, ?_⟩
  set v := Sum.elim (Sum.elim vA vB) vC with hvdef
  set β : ℝ := 1 / 2 / 2 ^ q with hβ
  have l1 := fn_lip hp.le hp1.le (firstE E) v y (fun i => ZMod.toAddCircle (w i)) hw ω
  have l2 := prodK_lip hp.le hp1.le (fun i => pairing (v i) z) y (fun i => ZMod.toAddCircle (w i)) hw
  have h3 := ma_blocks hp.le hp1.le E vA hh vB vC ω
  have h4 := norm_le_norm_add_norm_sub' (fn p (firstE E) v y ω)
    (fn p (firstE E) v (fun i => ZMod.toAddCircle (w i)) ω)
  have n0 : 0 ≤ (Fintype.card ((A ⊕ B) ⊕ C) : ℝ) * (2 * π * β) := by have := Real.pi_pos; positivity
  have h5 := mul_le_mul_of_nonneg_left h3 n0
  linarith

/-- The finite form of the count of arrays that are not good. -/
theorem fine_most {p b S U c ν₀ ν₁ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hU : 0 < U)
    (hc : 0 < c) (E : (A → Bool) → Prop) (atomsA : ∀ c, E c → bt p c ≤ ν₁) (h1 : 0 ≤ ν₁) {s : ℕ}
    (largeA : 2 ^ (s + 1) * ν₁ ≤ U / gr t) {vB : B → Grp t}
    (sep : ∀ z : Grp t, z ≠ 0 → ∀ u : T, S ≤ ∑ i, ‖pairing (vB i) z + u‖ ^ 2)
    (big : -Real.log b * 4 < 8 * (p * (1 - p)) * S)
    (atoms : ∀ x : C → Bool, bt p x ≤ ν₀) (large : 2 ^ (s + 1) * ν₀ ≤ c / (U + 1))
    (rare : ms p E ≤ c) (q : ℕ)
    (mesh : Fintype.card ((A ⊕ B) ⊕ C) * (2 * π * (1 / 2 / 2 ^ q)) * (U + 1) ≤ c) :
    pr (fun v : (A → Grp t) × (C → Grp t) =>
        ¬ Fine p (firstE E) (4 * c) (Sum.elim (Sum.elim v.1 vB) v.2)) ≤
      gr t * (2 / U) ^ s + (2 ^ q) ^ Fintype.card ((A ⊕ B) ⊕ C) *
        (gr t * (2 * (b ^ 2 * U / c ^ 2) / (c / (U + 1))) ^ s) := by
  set R := (2 ^ q) ^ Fintype.card ((A ⊕ B) ⊕ C) *
        (gr t * (2 * (b ^ 2 * U / c ^ 2) / (c / (U + 1))) ^ s) with hR
  have R0 : 0 ≤ R := by have := gr_pos (t := t); positivity
  let bad := fun vA : A → Grp t => ∃ ω, U ≤ ma p E vA ω
  rw [pr_prod]
  refine le_trans (b := pr bad + R) ?_ (add_le_add_left (height hp.le hp1.le hU E atomsA h1 largeA) R)
  rw [pr, ← Fintype.expect_const (ι := A → Grp t) R, ← expect_add_distrib]
  apply expect_le_expect
  intro vA _
  by_cases h : bad vA
  · rw [flag, ite_eq_left h]
    exact (pr_le_one _).trans (le_add_of_nonneg_right R0)
  · rw [flag, ite_eq_right h, zero_add]
    exact fine_last hp hp1 hb hU.le hc E vA
      (fun ω => le_of_not_ge fun hω => h ⟨ω, hω⟩) sep big atoms large rare q mesh

end MarginGood
