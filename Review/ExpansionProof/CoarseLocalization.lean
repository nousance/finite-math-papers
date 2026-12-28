module

public import Review.ExpansionProof.CoarseAtom
public import Review.ExpansionProof.CompressDefs
public import Review.ExpansionProof.LawBridge

@[expose] public section

/-!
# Summing localization events for the retained rows

A right kernel of m rows of length n is a left kernel of the transposed
sample. In the zero target subspace the exceptional events of localization
therefore apply directly, with their exponential cost measured in n.
-/

noncomputable section
namespace FiniteMath.Boundary.Coarse

open Finset Filter FiniteMath.Review
open scoped Classical

variable {m n : ℕ} {ρ δ α ν : ℝ}

/-- Conversion from the column convention to the row convention of the
selected-normal calculation. -/
theorem model_block (ρ δ : ℝ) (P : Block m n → Prop) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x => P (optBlock m n x)) =
      Tikhomirov.prob (blockWeight ρ δ m n) P := by
  rw [prob_optBlock]
  simp only [ExpansionProjection.eventMass, ExpansionProjection.mass, ExpansionProjection.entry_eq]
  rfl

theorem badComp_le (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (α ν : ℝ) (m n : ℕ) :
    Tikhomirov.prob (blockWeight ρ δ m n) (badComp α ν) ≤
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n m => Compressible α ν ⊥ x) := by
  rw [← model_block, ← prob_transpose (fun x : Sample n m => Compressible α ν ⊥ x)]
  apply prob_mono hρ (pos_nonneg hρ' hδ) (neg_nonneg hρ' hδ)
  rintro x ⟨y, hy, hinc, hker⟩
  refine ⟨y, hy, hinc, ?_⟩
  rw [Submodule.mem_bot]
  ext j
  exact (Input_linear_row x y j).symm.trans (hker j)

/-- A polynomial upper bound for the number of possible sets of head rows. -/
theorem few_sets_card (n H : ℕ) (hn : 1 ≤ n) :
    ((univ : Finset (Finset (Fin n))).filter fun I => I.card ≤ H).card ≤
      (H + 1) * n ^ H := by
  let f (j : ℕ) := powersetCard j (univ : Finset (Fin n))
  have sub : ((univ : Finset (Finset (Fin n))).filter fun I => I.card ≤ H) ⊆
      (range (H + 1)).biUnion f := by
    intro I hI
    refine mem_biUnion.mpr ⟨I.card, mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hI).2), ?_⟩
    exact mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ range (H + 1), n ^ H := by
      refine sum_le_sum fun j hj => ?_
      unfold f
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      exact (Nat.choose_le_pow n j).trans
        (Nat.pow_le_pow_right hn (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

/-- Absorb a fixed polynomial against a strict gap between two positive bases. -/
theorem polynomial_absorb {a b : ℝ} (ha : 0 < a) (hab : a < b) (H : ℕ) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, D * (n : ℝ) ^ H * a ^ n ≤ b ^ n := by
  have hb := ha.trans hab
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one H (div_nonneg ha.le hb.le)
    ((div_lt_one hb).mpr hab)).const_mul D
  have hone : D * (0 : ℝ) < 1 := by simp
  refine (hlim.eventually (gt_mem_nhds hone)).mono ?_
  intro n hn
  rw [← div_le_one (pow_pos hb n)]
  change D * ((n : ℝ) ^ H * (a / b) ^ n) < 1 at hn
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc] at hn
  exact hn.le

/-- The residual plus all localized heads is one polynomial times the given base. -/
theorem sum_heads (hn : 1 ≤ n) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    {a : ℝ} (ha : 0 ≤ a) (H : ℕ) (P : Sample n m → Prop)
    (E : Finset (Fin n) → Sample n m → Prop)
    (hE : ∀ I, I.card ≤ H → prob ρ (pos ρ δ) (neg ρ δ) (E I) ≤ a ^ n)
    (hr : prob ρ (pos ρ δ) (neg ρ δ)
      (fun x => P x ∧ ¬∃ I, I.card ≤ H ∧ E I x) ≤ a ^ n) :
    prob ρ (pos ρ δ) (neg ρ δ) P ≤ ((H : ℝ) + 2) * n ^ H * a ^ n := by
  let s := (univ : Finset (Finset (Fin n))).filter fun I => I.card ≤ H
  let R (x : Sample n m) := P x ∧ ¬∃ I, I.card ≤ H ∧ E I x
  have hpos := pos_nonneg hρ' hδ
  have hneg := neg_nonneg hρ' hδ
  have hsub (x : Sample n m) (hx : P x) : R x ∨ ∃ I ∈ s, E I x := by
    by_cases h : ∃ I, I.card ≤ H ∧ E I x
    · obtain ⟨I, hi, hx'⟩ := h
      exact Or.inr ⟨I, mem_filter.mpr ⟨mem_univ _, hi⟩, hx'⟩
    exact Or.inl ⟨hx, h⟩
  refine (prob_mono hρ hpos hneg hsub).trans
    ((prob_or_le hρ hpos hneg R _).trans ?_)
  have hu : prob ρ (pos ρ δ) (neg ρ δ) (fun x => ∃ I ∈ s, E I x) ≤
      ((H : ℝ) + 1) * (n : ℝ) ^ H * a ^ n := by
    refine (prob_exists_mem_le hρ hpos hneg s E).trans ?_
    calc
      _ ≤ ∑ _ ∈ s, a ^ n := sum_le_sum fun I hI => hE I (mem_filter.mp hI).2
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg ha _)
        exact_mod_cast few_sets_card n H hn
  refine (add_le_add hr hu).trans ?_
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ H := one_le_pow₀ (by exact_mod_cast hn)
  linarith only [mul_le_mul_of_nonneg_right hpow (pow_nonneg ha n)]

/-- The compression estimate needed by the selected-normal bound. The
geometric parameters are independent of the number of missing rows. -/
theorem compression_of_localization (hComp : LocalizationTarget)
    {T b : ℝ} (hT : 0 ≤ T) (hb : 1/2 < b) :
    ∃ α ν : ℝ, 0 < α ∧ α ≤ 1/2 ∧ 0 < ν ∧ ν ≤ 1 ∧
    ∀ J : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n → n - m ≤ J →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ 1/4 → |δ| ≤ 1/2 → n * δ ^ 2 ≤ T →
      Tikhomirov.prob (blockWeight ρ δ m n) (badComp α ν) ≤ b ^ n := by
  obtain ⟨a, ha, hab⟩ := exists_between hb
  have ha' : 0 < a := by linarith
  obtain ⟨α, ν, H, hα, hα', hν, hν', hloc⟩ := hComp T a a hT ha ha'
  refine ⟨α, ν, hα, hα', hν, hν', fun J => ?_⟩
  obtain ⟨N, hN⟩ := hloc J 0
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N,
    polynomial_absorb ha' hab H ((H : ℝ) + 2)] with n hn hn' hpoly
  intro m hm hj ρ δ hρ hρ' hδ hd
  have hρ1 : ρ ≤ 1 := by linarith
  obtain ⟨E, hE, hres⟩ := hN n m hn' (by omega) (by omega) ρ δ hρ hρ' hδ hd ⊥ (by simp)
  exact (badComp_le hρ hρ1 hδ α ν m n).trans
    ((sum_heads hn hρ hρ1 hδ ha'.le H _ E (fun I hi => (hE I hi).1) hres).trans hpoly)

end FiniteMath.Boundary.Coarse
end
