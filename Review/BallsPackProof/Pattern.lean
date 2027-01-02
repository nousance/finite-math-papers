module

public import Review.BallsGroupsProof.Test
public import Review.BallsShapeProof.Final

@[expose] public section

/-! The pattern test fails with exponentially small probability. -/

noncomputable section
namespace BallsPack
open Finset Filter Topology
open scoped Classical

lemma few_sets (n k : ℕ) : #({A | #A ≤ k} : Finset (Finset (Fin n))) ≤ (n + 1) ^ k := by
  have sub : ({A | #A ≤ k} : Finset (Finset (Fin n))) ⊆ (univ : Finset (Fin k → Option (Fin n))).image fun g => univ.filter fun i => ∃ a, g a = some i := by
    intro A hA
    have hA := (mem_filter.1 hA).2
    refine mem_image.2 ⟨fun a => if h : a.1 < #A then some (A.equivFin.symm ⟨a.1, h⟩).1 else none, mem_univ _, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨a, ha⟩
      split_ifs at ha with h
      rw [← Option.some.inj ha]; exact (A.equivFin.symm ⟨a.1, h⟩).2
    · intro hi
      refine ⟨⟨(A.equivFin ⟨i, hi⟩).1, (A.equivFin ⟨i, hi⟩).2.trans_le hA⟩, ?_⟩
      simp
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp [Fintype.card_option]

theorem pattern_tail {η : ℝ} (hη : 0 < η) (k : ℕ) {γ : ℝ} (hγ : 0 < γ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n →
    (BallsStrip.tables n d).Nonempty → BallsNormal.prob n d (fun X => ¬ BallsShape.Pat k γ (d / n) X) ≤ Real.exp (-(c * n)) := by
  obtain ⟨C, κ, C0, k0, n₀, H⟩ := BallsGroup.rows_tail hη
  obtain ⟨g, g0, g1, g2⟩ : ∃ g : ℝ, 0 < g ∧ g ≤ γ ∧ g ≤ 1 := ⟨min γ 1, by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨g ^ 2 / 8, by positivity, ?_⟩
  have lim : Tendsto (fun n : ℕ => (Real.exp (C * k ^ 2) * 2) * (((n : ℝ) + 1) ^ (3 * k) * Real.exp (-(g ^ 2 / 8 * n)))) atTop (𝓝 0) := by
    have a := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (3 * k)).comp ((tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (show 0 < g ^ 2 / 8 by positivity))
    have b := a.const_mul ((Real.exp (C * k ^ 2) * 2) * (((g ^ 2 / 8) ^ (3 * k))⁻¹ * Real.exp (g ^ 2 / 8)))
    rw [mul_zero] at b
    refine b.congr fun n => ?_
    simp only [Function.comp]
    have e : Real.exp (-(g ^ 2 / 8 * ((n : ℝ) + 1))) = Real.exp (-(g ^ 2 / 8 * n)) * (Real.exp (g ^ 2 / 8))⁻¹ := by rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [e, mul_pow]; field_simp
  filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 1, lim.eventually_le_const one_pos, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (k / κ), (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (k / η)] with
    n hn n1 hl hk hk' d d1 d2 ne
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have k1 : (k : ℝ) ≤ κ * n := by rwa [div_le_iff₀' k0] at hk
  have k2 : k ≤ d := by
    rw [div_le_iff₀' hη] at hk'
    exact_mod_cast hk'.trans d1
  let S : Finset (Finset (Fin n) × Finset (Fin n)) := ({A | #A ≤ k} : Finset (Finset (Fin n))) ×ˢ ({A | #A ≤ k} : Finset (Finset (Fin n)))
  let zz : Finset (Fin n) → Fin n → Bool := fun B i => decide (i ∈ B)
  let E : Finset (Fin n) × Finset (Fin n) → (Fin n → Fin n → Bool) → Prop := fun a X =>
    g * n < |(#{j | ∀ i ∈ a.1, X i j = zz a.2 i} : ℝ) - n * ∏ i ∈ a.1, (if zz a.2 i then (d / n : ℝ) else 1 - d / n)|
  have one : ∀ a ∈ S, BallsNormal.prob n d (E a) ≤ Real.exp (C * k ^ 2) * (((n : ℝ) + 1) ^ k * (2 * Real.exp (-((g * n) ^ 2 / (4 * n))))) := by
    intro a ha
    have cA : #a.1 ≤ k := (mem_filter.1 (mem_product.1 ha).1).2
    have := H n d k hn n1 d1 d2 k1 k2 ne a.1 cA (fun x => if x = (fun i : a.1 => zz a.2 i) then 1 else 0) (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num) (g * n) (by positivity) (by nlinarith)
    refine le_trans (le_of_eq ?_) this
    congr 1; funext X
    simp only [E]
    have e1 : (#{j | ∀ i ∈ a.1, X i j = zz a.2 i} : ℝ) = ∑ j, (if (fun i : a.1 => X i j) = (fun i : a.1 => zz a.2 i) then (1 : ℝ) else 0) := by
      rw [card_filter]; push_cast
      refine sum_congr rfl fun j _ => ?_
      have : (∀ i ∈ a.1, X i j = zz a.2 i) ↔ (fun i : a.1 => X i j) = (fun i : a.1 => zz a.2 i) := by
        rw [funext_iff]; exact ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i, hi⟩⟩
      simp only [this]
    have e2 : ∏ i ∈ a.1, (if zz a.2 i then (d / n : ℝ) else 1 - d / n) = ∑ x : a.1 → Bool, BallsGroup.word (d / n) x * (if x = fun i : a.1 => zz a.2 i then (1 : ℝ) else 0) := by
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
      unfold BallsGroup.word
      rw [← prod_coe_sort]
    rw [e1, e2]
  have cS : (#S : ℝ) ≤ ((n : ℝ) + 1) ^ k * ((n : ℝ) + 1) ^ k := by
    simp only [S, card_product]
    have := few_sets n k
    exact_mod_cast Nat.mul_le_mul this this
  refine (BallsGroup.prob_union S E one (F := fun X => ¬ BallsShape.Pat k γ (d / n) X) fun X hX => ?_).trans ?_
  · by_contra q
    push Not at q
    refine hX fun A hA z => ?_
    have := q (A, {i ∈ A | z i = true}) (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hA⟩, mem_filter.2 ⟨mem_univ _, (card_filter_le _ _).trans hA⟩⟩)
    simp only [E, not_lt] at this
    have e : ∀ i ∈ A, zz {i ∈ A | z i = true} i = z i := fun i hi => by
      simp only [zz, mem_filter, hi, true_and]; cases z i <;> simp
    have e1 : (#({j | ∀ i ∈ A, X i j = zz {i ∈ A | z i = true} i} : Finset (Fin n)) : ℝ) = #({j | ∀ i ∈ A, X i j = z i} : Finset (Fin n)) := by
      congr 2; ext j; simp only [mem_filter, mem_univ, true_and]
      exact forall₂_congr fun i hi => by rw [e i hi]
    have e2 : ∏ i ∈ A, (if zz {i ∈ A | z i = true} i then (d / n : ℝ) else 1 - d / n) = ∏ i ∈ A, BallsEnt.bit (d / n) (z i) :=
      prod_congr rfl fun i hi => by rw [e i hi]; rfl
    rw [e1, e2] at this
    exact this.trans (by gcongr)
  · have e3 : (g * n) ^ 2 / (4 * n) = g ^ 2 / 8 * n + g ^ 2 / 8 * n := by field_simp; ring
    rw [e3, neg_add, Real.exp_add]
    calc _ ≤ (((n : ℝ) + 1) ^ k * ((n : ℝ) + 1) ^ k) * (Real.exp (C * k ^ 2) * (((n : ℝ) + 1) ^ k * (2 * (Real.exp (-(g ^ 2 / 8 * n)) * Real.exp (-(g ^ 2 / 8 * n)))))) := by gcongr
      _ = (Real.exp (C * k ^ 2) * 2 * (((n : ℝ) + 1) ^ (3 * k) * Real.exp (-(g ^ 2 / 8 * n)))) * Real.exp (-(g ^ 2 / 8 * n)) := by ring
      _ ≤ 1 * Real.exp (-(g ^ 2 / 8 * n)) := by gcongr
      _ = _ := one_mul _

end BallsPack
