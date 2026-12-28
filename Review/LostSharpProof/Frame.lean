module

public import FiniteMath.LostLabels.Curve

@[expose] public section

/-!
# Displacements from a common centre whose low moments are polynomials in one number
-/

noncomputable section
open Finset Polynomial
open scoped Classical
namespace LostSharp
open LostLabels

variable {ι κ : Type*} [Fintype ι]

/-- Displacement of slot i relative to the centre. -/
def wave (B : Finset ι) (φ : ι → ℝ) (θ : ℝ) (i : ι) : ℝ :=
  if i ∈ B then Real.cos (θ + φ i) else 0

omit [Fintype ι] in
theorem wave_products (B : Finset ι) (φ : ι → ℝ) {n : ℕ} (y : Fin n → ι) :
    (fun θ => ∏ j, wave B φ θ (y j)) ∈ waves n := by
  induction n with
  | zero => simpa using waves_one
  | succ n ih =>
    simp only [Fin.prod_univ_castSucc]
    by_cases h : y (Fin.last n) ∈ B
    · have := waves_mul (ih fun j => y j.castSucc) 0 1 (φ (y (Fin.last n)))
      simpa [wave, h] using this
    · have z : (fun _ : ℝ => (0:ℝ)) ∈ waves (n+1) := (waves (n+1)).zero_mem
      simpa [wave, h] using z

/-- The sum over all renamings of a product of displacements. -/
def sums (c : ι → κ) {n : ℕ} (y : Fin n → ι) (w : ι → ℝ) : ℝ :=
  ∑ σ : renamings c, ∏ t, w (σ.1 (y t))

theorem sums_same {c : ι → κ} {n : ℕ} (y : Fin n → ι) {p q : ι → ℝ} (h : sameType c p q) :
    sums c y p = sums c y q := average_same y h

theorem sums_waves (c : ι → κ) (B : Finset ι) (φ : ι → ℝ) {n : ℕ} (y : Fin n → ι) :
    (fun θ => sums c y (wave B φ θ)) ∈ waves n := by
  have : (fun θ => sums c y (wave B φ θ)) =
      ∑ σ : renamings c, fun θ => ∏ j, wave B φ θ (σ.1 (y j)) := by
    funext θ
    simp [sums]
  rw [this]
  exact Submodule.sum_mem _ fun σ _ => wave_products B φ fun j => σ.1 (y j)

/-- The angles of the points, and their parameters. -/
def angle (b k : ℕ) : ℝ := Real.pi*step k/b
def param (k : ℕ) : ℝ := Real.cos (Real.pi*step k)

theorem param_anti : StrictAnti param := by
  intro j k h
  have hj := step_mem j
  have hk := step_mem k
  have := Real.pi_pos
  exact Real.strictAntiOn_cos ⟨by nlinarith [hj.1], by nlinarith [hj.2]⟩
    ⟨by nlinarith [hk.1], by nlinarith [hk.2]⟩ (mul_lt_mul_of_pos_left (step_mono h) Real.pi_pos)

theorem param_angle {b : ℕ} (hb : 0 < b) (k : ℕ) : Real.cos (b * angle b k) = param k := by
  have : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold angle param
  congr 1
  field_simp

theorem param_one : param 1 = 0 := by
  rw [param, step, ← Real.cos_pi_div_two]
  congr 1
  push_cast
  ring

/-- Difference of two entries of two displacements. -/
def apart (b j k s : ℕ) : ℝ := |Real.cos (angle b j) - Real.cos (angle b k + 2*Real.pi/b*s)|/(2*b)

theorem apart_pos {b : ℕ} (hb : 0 < b) {j k : ℕ} (ne : j ≠ k) (s : ℕ) : 0 < apart b j k s := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  refine div_pos (abs_pos.mpr fun h => ne (param_anti.injective ?_)) (by positivity)
  obtain ⟨g, _, eg⟩ := cos_poly b
  rw [← param_angle hb, ← param_angle hb, eg, sub_eq_zero.mp h, ← eg]
  have : b*(angle b k + 2*Real.pi/b*s) = b*angle b k + (s:ℝ)*(2*Real.pi) := by field_simp
  rw [this, Real.cos_add_nat_mul_two_pi]

theorem gap_exists {b : ℕ} (hb : 0 < b) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j < N, ∀ k < N, j ≠ k → ∀ s < b, δ ≤ apart b j k s := by
  let T := ((range N ×ˢ range N) ×ˢ range b).filter fun z => z.1.1 ≠ z.1.2
  rcases T.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun j hj k hk ne s hs => ?_⟩
    have : ((j, k), s) ∈ T := by simp [T, hj, hk, hs, ne]
    rw [h] at this
    exact absurd this (Finset.notMem_empty _)
  · obtain ⟨z, hz, m⟩ := Finset.exists_min_image T (fun z => apart b z.1.1 z.1.2 z.2) h
    refine ⟨apart b z.1.1 z.1.2 z.2, apart_pos hb (Finset.mem_filter.mp hz).2 _, fun j hj k hk ne s hs => ?_⟩
    exact m ((j, k), s) (by simp [T, hj, hk, hs, ne])

theorem frame (c : ι → κ) (hι : 2 ≤ Fintype.card ι) :
    ∃ (p : ι → ℝ) (w : ℕ → ι → ℝ) (i₀ : ι), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ σ ∈ renamings c, ∀ i, p (σ i) = p i) ∧ (∀ k i, |w k i| ≤ 1) ∧
      (∀ k, ∑ i, p i * w k i = 0) ∧
      (∀ (n : ℕ) (y : Fin n → ι), ∃ g : ℝ[X], g.natDegree ≤ n/largest c ∧
        ∀ k, sums c y (w k) = g.eval (param k)) ∧
      (∀ j k, ∀ σ ∈ renamings c, ∃ s < largest c,
        apart (largest c) j k s ≤ |p i₀ * w j i₀ - p (σ i₀) * w k (σ i₀)|) ∧
      ((∀ k i, ∑ σ : renamings c, w k (σ.1 i) = 0) ∨ w 1 = 0) := by
  have ne : (univ : Finset ι).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨i₀, _, h₀⟩ := Finset.exists_mem_eq_sup univ ne
    (fun i => (univ.filter fun j => c j = c i).card)
  change largest c = _ at h₀
  set b := largest c with hb
  have pos : 0 < b := by
    rw [h₀]
    exact Finset.card_pos.mpr ⟨i₀, by simp⟩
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
    have fix (σ : Equiv.Perm ι) (hσ : σ ∈ renamings c) (i : ι) : σ i = i := inj (hσ i)
    let l : ι → ℝ := fun i => if i = i₀ then 1 else if i = i₁ then -1 else 0
    have la (i : ι) : |l i| ≤ 1 := by
      dsimp only [l]
      split_ifs <;> simp
    have pc (k) : |param k| ≤ 1 := Real.abs_cos_le_one _
    refine ⟨fun i => if i = i₀ then 1/2 else if i = i₁ then 1/2 else 0,
      fun k i => l i * param k, i₀, fun i => by dsimp only; split_ifs <;> norm_num, ?_, fun σ hσ i => by
        rw [fix σ hσ], fun k i => ?_, fun k => ?_, fun n y => ?_, fun j k σ hσ => ⟨0, pos, ?_⟩,
      .inr ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ {i₀, i₁}) (by
        intro i _ h; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; simp [h])]
      rw [Finset.sum_pair h₁.symm]
      simp [h₁]
      norm_num
    · rw [abs_mul]
      simpa using mul_le_mul (la i) (pc k) (abs_nonneg _) zero_le_one
    · rw [← Finset.sum_subset (Finset.subset_univ {i₀, i₁}) (by
        intro i _ h; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; simp [h])]
      rw [Finset.sum_pair h₁.symm]
      simp [l, h₁]
    · refine ⟨∑ σ : renamings c, ∏ j, (C (l (σ.1 (y j))) * X), ?_, fun k => ?_⟩
      · rw [one, Nat.div_one]
        refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
        refine (natDegree_prod_le _ _).trans ?_
        exact (Finset.sum_le_card_nsmul _ _ 1 fun j _ =>
          (natDegree_C_mul_le _ _).trans natDegree_X_le).trans (by simp)
      · simp [sums, eval_finsetSum, eval_prod]
    · rw [fix σ hσ, one, apart, angle, angle]
      simp only [l, ite_true, param, Nat.cast_one, div_one, Nat.cast_zero, mul_zero, add_zero, one_mul]
      rw [← mul_sub, abs_mul]
      norm_num
      exact le_of_eq (by ring)
    · funext i
      simp [param_one]
  · -- a block with at least two slots
    have two : 2 ≤ b := by omega
    have : NeZero b := ⟨pos.ne'⟩
    have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
    have hb0 : (0:ℝ) < b := by exact_mod_cast pos
    let B : Finset ι := univ.filter fun j => c j = c i₀
    have hB : B.card = b := h₀.symm
    have ε : {i // c i = c i₀} ≃ ZMod b := Fintype.equivOfCardEq (by
      rw [ZMod.card, Fintype.card_subtype]
      exact hB)
    let φ : ι → ℝ := fun i => if h : c i = c i₀ then 2*Real.pi/b*((ε ⟨i, h⟩).val : ℝ) else 0
    have hφ (i : {i // c i = c i₀}) : φ i = 2*Real.pi/b*((ε i).val : ℝ) := by
      simp [φ, i.2]
    have inB (i : {i // c i = c i₀}) (θ : ℝ) :
        wave B φ θ i = Real.cos (θ + 2*Real.pi/b*((ε i).val : ℝ)) := by
      have : (i : ι) ∈ B := by simp [B, i.2]
      simp only [wave, ite_eq_left this, hφ]
    have outB (i : ι) (h : c i ≠ c i₀) (θ : ℝ) : wave B φ θ i = 0 := by
      have : i ∉ B := by simp [B, h]
      simp only [wave, ite_eq_right this]
    have turn (θ : ℝ) : sameType c (wave B φ θ) (wave B φ (θ + 2*Real.pi/b)) := by
      refine same_of_block c i₀ (fun i h => by rw [outB i h, outB i h])
        ((ε.trans (Equiv.addRight 1)).trans ε.symm) fun i => ?_
      rw [inB, inB]
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_addRight]
      have v : (ε i + 1).val = ((ε i).val + 1) % b := by
        have h1 := ZMod.val_add (ε i) 1
        rw [h1, Nat.add_mod, ZMod.val_one_eq_one_mod]
        simp
      rw [v, cos_mod b _ pos]
      congr 1
      push_cast
      ring
    have flip (θ : ℝ) : sameType c (wave B φ θ) (wave B φ (-θ)) := by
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
    have zero (θ : ℝ) : ∑ s ∈ range b, Real.cos (θ + 2*Real.pi/b*(s:ℝ)) = 0 := by
      rw [← cos_sum_zero (k := 1) pos (by
          intro h
          have := Nat.le_of_dvd one_pos h
          omega) θ]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      push_cast
      ring
    refine ⟨fun i => if i ∈ B then 1/b else 0, fun k => wave B φ (angle b k), ε.symm 0,
      fun i => by dsimp only; split_ifs <;> positivity, ?_, fun σ hσ i => ?_, fun k i => ?_, fun k => ?_,
      fun n y => ?_, fun j k σ hσ => ?_, .inl fun k i => ?_⟩
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hB, nsmul_eq_mul]
      field_simp
    · have : σ i ∈ B ↔ i ∈ B := by simp [B, show c (σ i) = c i from hσ i]
      simp only [this]
    · change |wave B φ (angle b k) i| ≤ 1
      unfold wave
      split_ifs
      · exact Real.abs_cos_le_one _
      · simp
    · have e1 : ∑ i, (if i ∈ B then 1/(b:ℝ) else 0) * wave B φ (angle b k) i =
          ∑ i : {i // c i = c i₀}, 1/(b:ℝ) * wave B φ (angle b k) i := by
        simp only [ite_mul, zero_mul]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        exact Finset.sum_subtype B (fun i => by simp [B]) fun i => 1/(b:ℝ) * wave B φ (angle b k) i
      rw [e1, ← Finset.mul_sum]
      have e2 : ∑ i : {i // c i = c i₀}, wave B φ (angle b k) i =
          ∑ s : ZMod b, Real.cos (angle b k + 2*Real.pi/b*(s.val : ℝ)) := by
        rw [← Equiv.sum_comp ε]
        exact Finset.sum_congr rfl fun i _ => inB i _
      have e3 : ∑ s : ZMod b, Real.cos (angle b k + 2*Real.pi/b*(s.val : ℝ)) =
          ∑ s ∈ range b, Real.cos (angle b k + 2*Real.pi/b*(s : ℝ)) := by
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
      rw [e2, e3, zero, mul_zero]
    · obtain ⟨g, hg, eg⟩ := symmetric_poly pos (sums_waves c B φ y)
        (fun θ => (sums_same y (turn θ)).symm) (fun θ => (sums_same y (flip θ)).symm)
      exact ⟨g, hg, fun k => by rw [eg, param_angle pos]⟩
    · have a2 : c (ε.symm 0) = c i₀ := (ε.symm 0).2
      have h2 : c (σ (ε.symm 0)) = c i₀ := (hσ _).trans a2
      refine ⟨(ε ⟨σ (ε.symm 0), h2⟩).val, ZMod.val_lt _, ?_⟩
      have m1 : (ε.symm 0 : ι) ∈ B := by simp [B, a2]
      have m2 : σ (ε.symm 0) ∈ B := by simp [B, h2]
      simp only [ite_eq_left m1, ite_eq_left m2]
      rw [inB (ε.symm 0), inB ⟨σ (ε.symm 0), h2⟩, ← mul_sub, abs_mul, apart]
      simp only [Equiv.apply_symm_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
      rw [abs_of_pos (by positivity : (0:ℝ) < 1/b), one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hb0 (by linarith)
    · -- turning averages every slot to zero
      let F (θ : ℝ) : ℝ := sums c (fun _ : Fin 1 => i) (wave B φ θ)
      have turns (s : ℕ) (θ : ℝ) : F (θ + 2*Real.pi/b*(s:ℝ)) = F θ := by
        induction s with
        | zero => simp
        | succ s ih =>
          rw [← ih]
          have := sums_same (fun _ : Fin 1 => i) (turn (θ + 2*Real.pi/b*(s:ℝ)))
          change F _ = F _ at this
          rw [this]
          congr 1
          push_cast
          ring
      have e : ∑ σ : renamings c, wave B φ (angle b k) (σ.1 i) = F (angle b k) := by
        simp [F, sums]
      rw [e]
      have s1 : ∑ s ∈ range b, F (angle b k + 2*Real.pi/b*(s:ℝ)) = b * F (angle b k) := by
        simp [turns]
      have s2 : ∑ s ∈ range b, F (angle b k + 2*Real.pi/b*(s:ℝ)) = 0 := by
        simp only [F, sums, Fin.prod_univ_one]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun σ _ => ?_
        by_cases h : σ.1 i ∈ B
        · simp only [wave, ite_eq_left h]
          rw [← zero (angle b k + φ (σ.1 i))]
          refine Finset.sum_congr rfl fun s _ => ?_
          congr 1
          ring
        · simp [wave, h]
      rw [s2] at s1
      exact (mul_eq_zero.mp s1.symm).resolve_left hb'

end LostSharp
