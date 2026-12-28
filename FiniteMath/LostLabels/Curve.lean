module

public import FiniteMath.LostLabels.Average
public import FiniteMath.LostLabels.Waves
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.End

@[expose] public section

/-!
# A curve of types on which reports see few degrees

Inside a block of size b ≥ 2 the slots get the probabilities (1 + cos(θ + 2πs/b))/b.
A report for a group of size n is then a polynomial of degree at most n/b in cos(bθ).
-/

noncomputable section
open Finset Polynomial
open scoped Classical
namespace LostLabels

variable {ι κ : Type*} [Fintype ι]
set_option linter.unusedSectionVars false

theorem average_same {c : ι → κ} {n : ℕ} (y : Fin n → ι) {p q : ι → ℝ} (h : sameType c p q) :
    average c y p = average c y q := by
  obtain ⟨σ, hc, hp⟩ := h
  unfold average
  rw [← Equiv.sum_comp (Equiv.mulLeft (⟨σ, hc⟩ : renamings c))]
  refine Finset.sum_congr rfl fun τ _ => Finset.prod_congr rfl fun j _ => ?_
  rw [← hp]
  rfl

/-- The points of the curve, for any choice of phases and any set B of slots. -/
def point (B : Finset ι) (φ : ι → ℝ) (θ : ℝ) (i : ι) : ℝ :=
  if i ∈ B then (1 + Real.cos (θ + φ i))/B.card else 0

theorem product_waves (B : Finset ι) (φ : ι → ℝ) {n : ℕ} (y : Fin n → ι) :
    (fun θ => ∏ j, point B φ θ (y j)) ∈ waves n := by
  induction n with
  | zero => simpa using waves_one
  | succ n ih =>
    simp only [Fin.prod_univ_castSucc]
    by_cases h : y (Fin.last n) ∈ B
    · convert waves_mul (ih fun j => y j.castSucc) (1/B.card) (1/B.card) (φ (y (Fin.last n)))
        using 2 with θ
      simp only [point, ite_eq_left h]
      ring
    · convert waves_mul (ih fun j => y j.castSucc) 0 0 0 using 2 with θ
      simp only [point, ite_eq_right h]
      ring

theorem average_waves (c : ι → κ) (B : Finset ι) (φ : ι → ℝ) {n : ℕ} (y : Fin n → ι) :
    (fun θ => average c y (point B φ θ)) ∈ waves n := by
  have : (fun θ => average c y (point B φ θ)) =
      ∑ σ : renamings c, fun θ => ∏ j, point B φ θ (σ.1 (y j)) := by
    funext θ
    simp [average]
  rw [this]
  exact (waves n).sum_mem fun σ _ => product_waves B φ _

theorem cos_mod (b m : ℕ) (hb : 0 < b) (α : ℝ) :
    Real.cos (α + 2*Real.pi/b*((m % b : ℕ):ℝ)) = Real.cos (α + 2*Real.pi/b*m) := by
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have h : (m:ℝ) = b*((m/b : ℕ):ℝ) + ((m % b : ℕ):ℝ) := by exact_mod_cast (Nat.div_add_mod m b).symm
  have e : α + 2*Real.pi/b*m = α + 2*Real.pi/b*((m % b : ℕ):ℝ) + ((m/b : ℕ):ℝ)*(2*Real.pi) := by
    rw [h]
    field_simp
    ring
  rw [e, Real.cos_add_nat_mul_two_pi]

/-- A bijection of the block that matches the entries gives the same type. -/
theorem same_of_block (c : ι → κ) (i₀ : ι) {p q : ι → ℝ}
    (hp : ∀ i, c i ≠ c i₀ → p i = q i)
    (τ : Equiv.Perm {i // c i = c i₀}) (h : ∀ i, p (τ i) = q i) : sameType c p q := by
  refine ⟨Equiv.Perm.ofSubtype τ, fun i => ?_, fun i => ?_⟩
  · by_cases k : c i = c i₀
    · rw [Equiv.Perm.ofSubtype_apply_of_mem τ k, (τ ⟨i, k⟩).2, k]
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ k]
  · by_cases k : c i = c i₀
    · rw [Equiv.Perm.ofSubtype_apply_of_mem τ k]
      exact h ⟨i, k⟩
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ k, hp i k]

/-- Parameters in [0,1) that increase with k. -/
def step (k : ℕ) : ℝ := k/(k+1)

theorem step_mono : StrictMono step := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  unfold step
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

theorem step_mem (k : ℕ) : step k ∈ Set.Ico (0:ℝ) 1 := by
  refine ⟨by unfold step; positivity, ?_⟩
  unfold step
  rw [div_lt_one (by positivity)]
  linarith

theorem curve_exists (c : ι → κ) (hι : 2 ≤ Fintype.card ι) :
    0 < largest c ∧ ∃ (p : ℕ → ι → ℝ) (x : ℕ → ℝ), StrictAnti x ∧ (∀ k, p k ∈ simplex ι) ∧
      (∀ j k, sameType c (p j) (p k) → j = k) ∧
      ∀ (n : ℕ) (y : Fin n → ι), ∃ g : ℝ[X], g.natDegree ≤ n/largest c ∧
        ∀ k, average c y (p k) = g.eval (x k) := by
  have ne : (univ : Finset ι).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨i₀, _, h₀⟩ := Finset.exists_mem_eq_sup univ ne
    (fun i => (univ.filter fun j => c j = c i).card)
  change largest c = _ at h₀
  set b := largest c with hb
  have pos : 0 < b := by
    rw [h₀]
    exact Finset.card_pos.mpr ⟨i₀, by simp⟩
  refine ⟨pos, ?_⟩
  by_cases one : b = 1
  · -- every block has one slot
    have inj : Function.Injective c := by
      intro i j h
      have h1 : (univ.filter fun k => c k = c j).card ≤ 1 := by
        rw [← one, hb]
        exact Finset.le_sup (f := fun i => (univ.filter fun j => c j = c i).card) (Finset.mem_univ j)
      exact Finset.card_le_one.mp h1 i (by simp [h]) j (by simp)
    obtain ⟨i₁, h₁⟩ : ∃ i₁, i₁ ≠ i₀ := by
      have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      exact exists_ne i₀
    let l : ι → ℝ[X] := fun i => if i = i₀ then X else if i = i₁ then 1 - X else 0
    have dl (i : ι) : (l i).natDegree ≤ 1 := by
      dsimp only [l]
      split_ifs
      · exact natDegree_X_le
      · exact (natDegree_sub_le _ _).trans (by simp)
      · simp
    refine ⟨fun k i => (l i).eval (1 - step k), fun k => 1 - step k,
      fun j k h => sub_lt_sub_left (step_mono h) 1, fun k => ⟨fun i => ?_, ?_⟩, fun j k h => ?_,
      fun n y => ⟨∑ σ : renamings c, ∏ j, l (σ.1 (y j)), ?_, fun k => ?_⟩⟩
    · have := step_mem k
      dsimp only [l]
      split_ifs
      · simpa using this.2.le
      · simpa using this.1
      · simp
    · have e (i : ι) : (l i).eval (1 - step k) =
          (if i = i₀ then 1 - step k else 0) + (if i = i₁ then step k else 0) := by
        dsimp only [l]
        by_cases h : i = i₀
        · subst h
          simp [h₁.symm]
        · by_cases h' : i = i₁ <;> simp [h, h', h₁]
      simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    · obtain ⟨σ, hc, hp⟩ := h
      have := hp i₀
      rw [inj (hc i₀)] at this
      simp only [l, ite_true, eval_X] at this
      exact step_mono.injective (by linarith)
    · rw [one, Nat.div_one]
      refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
      refine (natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => dl _).trans (by simp)
    · simp [average, eval_finsetSum, eval_prod]
  · -- a block with at least two slots
    have two : 2 ≤ b := by omega
    have : NeZero b := ⟨pos.ne'⟩
    have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
    let B : Finset ι := univ.filter fun j => c j = c i₀
    have hB : B.card = b := h₀.symm
    have ε : {i // c i = c i₀} ≃ ZMod b := Fintype.equivOfCardEq (by
      rw [ZMod.card, Fintype.card_subtype]
      exact hB)
    let φ : ι → ℝ := fun i => if h : c i = c i₀ then 2*Real.pi/b*((ε ⟨i, h⟩).val : ℝ) else 0
    have hφ (i : {i // c i = c i₀}) : φ i = 2*Real.pi/b*((ε i).val : ℝ) := by
      simp [φ, i.2]
    have inB (i : {i // c i = c i₀}) (θ : ℝ) :
        point B φ θ i = (1 + Real.cos (θ + 2*Real.pi/b*((ε i).val : ℝ)))/b := by
      have : (i : ι) ∈ B := by simp [B, i.2]
      simp only [point, ite_eq_left this, hφ, hB]
    have outB (i : ι) (h : c i ≠ c i₀) (θ : ℝ) : point B φ θ i = 0 := by
      have : i ∉ B := by simp [B, h]
      simp only [point, ite_eq_right this]
    have turn (θ : ℝ) : sameType c (point B φ θ) (point B φ (θ + 2*Real.pi/b)) := by
      refine same_of_block c i₀ (fun i h => by rw [outB i h, outB i h])
        ((ε.trans (Equiv.addRight 1)).trans ε.symm) fun i => ?_
      rw [inB, inB]
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_addRight]
      have v : (ε i + 1).val = ((ε i).val + 1) % b := by
        have h1 := ZMod.val_add (ε i) 1
        rw [h1, Nat.add_mod, ZMod.val_one_eq_one_mod]
        simp
      rw [v, cos_mod b _ pos]
      congr 3
      push_cast
      ring
    have flip (θ : ℝ) : sameType c (point B φ θ) (point B φ (-θ)) := by
      refine same_of_block c i₀ (fun i h => by rw [outB i h, outB i h])
        ((ε.trans (Equiv.neg _)).trans ε.symm) fun i => ?_
      rw [inB, inB]
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.neg_apply]
      have v : (-(ε i)).val = (b - (ε i).val) % b := ZMod.neg_val' _
      rw [v, cos_mod b _ pos, Nat.cast_sub (ZMod.val_lt _).le]
      have e : θ + 2*Real.pi/b*((b:ℝ) - ((ε i).val : ℝ)) =
          -(-θ + 2*Real.pi/b*((ε i).val : ℝ)) + 2*Real.pi := by
        field_simp
        ring
      rw [e, Real.cos_add_two_pi, Real.cos_neg]
    refine ⟨fun k => point B φ (Real.pi*step k/b), fun k => Real.cos (Real.pi*step k), ?_, ?_, ?_, ?_⟩
    · intro j k h
      have hj := step_mem j
      have hk := step_mem k
      refine Real.strictAntiOn_cos ⟨by have := Real.pi_pos; nlinarith [hj.1], by
        have := Real.pi_pos; nlinarith [hj.2]⟩ ⟨by have := Real.pi_pos; nlinarith [hk.1], by
        have := Real.pi_pos; nlinarith [hk.2]⟩ ?_
      exact mul_lt_mul_of_pos_left (step_mono h) Real.pi_pos
    · intro k
      refine ⟨fun i => ?_, ?_⟩
      · change 0 ≤ point B φ (Real.pi*step k/b) i
        by_cases h : c i = c i₀
        · rw [inB ⟨i, h⟩]
          have := Real.neg_one_le_cos (Real.pi*step k/b + 2*Real.pi/b*((ε ⟨i, h⟩).val : ℝ))
          exact div_nonneg (by linarith) (Nat.cast_nonneg _)
        · rw [outB i h]
      · set θ := Real.pi*step k/b
        have e1 : ∑ i, point B φ θ i = ∑ i : {i // c i = c i₀}, point B φ θ i := by
          rw [← Finset.sum_subtype B (fun i => by simp [B]) (fun i => point B φ θ i)]
          symm
          refine Finset.sum_subset (Finset.subset_univ B) fun i _ h => ?_
          exact outB i (by simpa [B] using h) θ
        have e2 : ∑ i : {i // c i = c i₀}, point B φ θ i =
            ∑ s : ZMod b, (1 + Real.cos (θ + 2*Real.pi/b*(s.val : ℝ)))/b := by
          rw [← Equiv.sum_comp ε]
          exact Finset.sum_congr rfl fun i _ => inB i θ
        have e3 : ∑ s : ZMod b, (1 + Real.cos (θ + 2*Real.pi/b*(s.val : ℝ)))/b =
            ∑ s ∈ range b, (1 + Real.cos (θ + 2*Real.pi/b*(s : ℝ)))/b := by
          refine Finset.sum_nbij' (fun s => s.val) (fun s => (s : ZMod b)) ?_ ?_ ?_ ?_ ?_
          · intro s _
            exact Finset.mem_range.mpr (ZMod.val_lt s)
          · intro s _
            exact Finset.mem_univ _
          · intro s _
            exact ZMod.natCast_zmod_val s
          · intro s hs
            exact ZMod.val_cast_of_lt (Finset.mem_range.mp hs)
          · intro s _
            rfl
        rw [e1, e2, e3, ← Finset.sum_div, Finset.sum_add_distrib]
        have z := cos_sum_zero (k := 1) pos (by
          intro h
          have := Nat.le_of_dvd one_pos h
          omega) θ
        have z' : ∑ s ∈ range b, Real.cos (θ + 2*Real.pi/b*(s:ℝ)) = 0 := by
          rw [← z]
          refine Finset.sum_congr rfl fun s _ => ?_
          congr 1
          push_cast
          ring
        rw [z']
        simp [hb']
    · intro j k h
      obtain ⟨σ, hc, hp⟩ := h
      set θ := Real.pi*step j/b with hθ
      set θ' := Real.pi*step k/b with hθ'
      let a := ε.symm 0
      have h1 : point B φ θ (σ a) = point B φ θ' a := hp a
      have h2 : c (σ a) = c i₀ := (hc a).trans a.2
      rw [inB a, inB ⟨σ a, h2⟩, div_left_inj₀ hb', add_right_inj] at h1
      simp only [a, Equiv.apply_symm_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero] at h1
      obtain ⟨g, _, eg⟩ := cos_poly b
      have h3 : Real.cos (b*θ') = Real.cos (b*θ) := by
        rw [eg θ', ← h1, ← eg]
        have : b*(θ + 2*Real.pi/b*((ε ⟨σ (ε.symm 0), h2⟩).val : ℝ)) =
            b*θ + ((ε ⟨σ (ε.symm 0), h2⟩).val : ℝ)*(2*Real.pi) := by
          field_simp
        rw [this, Real.cos_add_nat_mul_two_pi]
      have bθ : b*θ = Real.pi*step j := by rw [hθ]; field_simp
      have bθ' : b*θ' = Real.pi*step k := by rw [hθ']; field_simp
      rw [bθ, bθ'] at h3
      have pi := Real.pi_pos
      have hj := step_mem j
      have hk := step_mem k
      have := Real.injOn_cos (x₁ := Real.pi*step k) (x₂ := Real.pi*step j)
        ⟨by nlinarith [hk.1], by nlinarith [hk.2]⟩ ⟨by nlinarith [hj.1], by nlinarith [hj.2]⟩ h3
      exact (step_mono.injective (mul_left_cancel₀ pi.ne' this)).symm
    · intro n y
      obtain ⟨g, hg, eg⟩ := symmetric_poly pos (average_waves c B φ y)
        (fun θ => (average_same y (turn θ)).symm) (fun θ => (average_same y (flip θ)).symm)
      refine ⟨g, hg, fun k => ?_⟩
      rw [eg]
      congr 2
      field_simp

end LostLabels
