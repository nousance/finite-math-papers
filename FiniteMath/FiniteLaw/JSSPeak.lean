module

public import FiniteMath.FiniteLaw.JSSBlock
public import FiniteMath.FiniteLaw.JSSReduce

@[expose] public section

/-!
# Maximum mass and restriction of precision

All three masks retain the same weights when reducing the graph. Each
old target fiber lies inside the new fiber of its image. In particular
the maximum unnormalized mass can only increase on reduction.
-/

noncomputable section
namespace JSS
open Finset
open scoped BigOperators Classical

variable {ι : Type} {q i j J r m b : ℕ}

/-- Restrict every nonpivot column to lower precision. -/
def reduceBlocks (h : i ≤ J) (V : Smooth.Blocks (G q J r) m b) :
    Smooth.Blocks (G q i r) m b :=
  (fun t => reduce h (V.1 t), fun t => reduce h (V.2.1 t), fun t => reduce h (V.2.2 t))

@[simp] theorem reduceBlocks_self (V : Smooth.Blocks (G q J r) m b) :
    reduceBlocks le_rfl V = V := by
  simp [reduceBlocks]

theorem reduceBlocks_comp (h : i ≤ j) (h' : j ≤ J) (V : Smooth.Blocks (G q J r) m b) :
    reduceBlocks h (reduceBlocks h' V) = reduceBlocks (h.trans h') V := by
  simp only [reduceBlocks, reduce_comp]

variable [Fact q.Prime]

theorem reduce_maskSum (h : i ≤ J) (a : ι → ℤ_[q]) (v : Fin b → G q J r)
    (x : Fin b → ι) :
    reduce h (maskSum a v x) = maskSum a (fun t => reduce h (v t)) x := by
  simp only [maskSum, map_sum, reduce_nsmul_toZModPow]

variable [Fintype ι] {w : ι → ℝ} {a : ι → ℤ_[q]} {μ : (Fin m → ι) → ℝ}
    {V : Smooth.Blocks (G q J r) m b}

/-- The largest retained mass of any unshifted nonpivot target. -/
def peakMass (w : ι → ℝ) (a : ι → ℤ_[q]) (μ : (Fin m → ι) → ℝ)
    (V : Smooth.Blocks (G q J r) m b) : ℝ :=
  (univ.image (blockMass w a μ V)).max' (univ_nonempty.image _)

theorem exists_peakMass (w : ι → ℝ) (a : ι → ℤ_[q]) (μ : (Fin m → ι) → ℝ)
    (V : Smooth.Blocks (G q J r) m b) :
    ∃ z, blockMass w a μ V z = peakMass w a μ V := by
  simpa [peakMass] using (mem_image.mp
    (max'_mem (univ.image (blockMass w a μ V)) (univ_nonempty.image _)))

theorem blockMass_le_peakMass (w : ι → ℝ) (a : ι → ℤ_[q]) (μ : (Fin m → ι) → ℝ)
    (V : Smooth.Blocks (G q J r) m b) (z : G q J r) :
    blockMass w a μ V z ≤ peakMass w a μ V :=
  le_max' _ _ (mem_image_of_mem _ (mem_univ z))

theorem peakMass_le {c : ℝ} (h : ∀ z, blockMass w a μ V z ≤ c) :
    peakMass w a μ V ≤ c := by
  obtain ⟨z, hz⟩ := exists_peakMass w a μ V
  exact hz ▸ h z

theorem blockMass_nonneg (hw : ∀ x, 0 ≤ w x) (hμ : ∀ x, 0 ≤ μ x)
    (a : ι → ℤ_[q]) (V : Smooth.Blocks (G q J r) m b) (z : G q J r) :
    0 ≤ blockMass w a μ V z :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun t _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hμ x) (maskWeight_nonneg hw y))
      (maskWeight_nonneg hw t)) (Smooth.flag_nonneg _)

theorem peakMass_nonneg (hw : ∀ x, 0 ≤ w x) (hμ : ∀ x, 0 ≤ μ x)
    (a : ι → ℤ_[q]) (V : Smooth.Blocks (G q J r) m b) : 0 ≤ peakMass w a μ V :=
  (blockMass_nonneg hw hμ a V 0).trans (blockMass_le_peakMass w a μ V 0)

theorem blockMass_sum (hsum : ∑ x, w x = 1) (a : ι → ℤ_[q]) (μ : (Fin m → ι) → ℝ)
    (V : Smooth.Blocks (G q J r) m b) :
    ∑ z, blockMass w a μ V z = ∑ x, μ x := by
  have hflag (z : G q J r) : ∑ y, flag (z = y) = 1 := by
    rw [sum_eq_single z]
    · simp [flag]
    · intro y _ hy
      simp [flag, Ne.symm hy]
    · simp
  unfold blockMass
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  have h : ∀ y : Fin b → ι, (∑ z, ∑ t, μ x * maskWeight w y * maskWeight w t *
      flag (maskSum a V.1 x + maskSum a V.2.1 y + maskSum a V.2.2 t = z)) =
      μ x * maskWeight w y := by
    intro y
    rw [sum_comm]
    simp_rw [← mul_sum, hflag, mul_one, ← mul_sum, maskWeight_sum hsum, mul_one]
  simp_rw [h, ← mul_sum, maskWeight_sum hsum, mul_one]

theorem peakMass_le_one (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x ≤ 1)
    (a : ι → ℤ_[q]) (V : Smooth.Blocks (G q J r) m b) :
    peakMass w a μ V ≤ 1 := by
  apply peakMass_le
  intro z
  exact (single_le_sum (f := blockMass w a μ V)
    (fun _ _ => blockMass_nonneg hw hμ a V _) (mem_univ z)).trans
      ((blockMass_sum hsum a μ V).le.trans hmass)

theorem blockExcess_iff_peakMass {θ ρ : ℝ} :
    blockExcess w a μ θ ρ V ↔
      Quiet w a ρ V.2.1 ∧ 1 + θ < Fintype.card (G q J r) * peakMass w a μ V := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    exact hz.trans_le (mul_le_mul_of_nonneg_left (blockMass_le_peakMass w a μ V z)
      (Nat.cast_nonneg _))
  · intro h
    obtain ⟨z, hz⟩ := exists_peakMass w a μ V
    exact ⟨z, by rw [hz]; exact h⟩

theorem blockMass_reduce (h : i ≤ J) (hw : ∀ x, 0 ≤ w x) (hμ : ∀ x, 0 ≤ μ x)
    (a : ι → ℤ_[q]) (V : Smooth.Blocks (G q J r) m b) (z : G q J r) :
    blockMass w a μ V z ≤ blockMass w a μ (reduceBlocks h V) (reduce h z) := by
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (mul_nonneg (hμ x) (maskWeight_nonneg hw y)) (maskWeight_nonneg hw t))
  apply Smooth.flag_mono
  intro he
  simpa only [reduceBlocks, map_add, reduce_maskSum] using congrArg (reduce h) he

theorem peakMass_reduce (h : i ≤ J) (hw : ∀ x, 0 ≤ w x) (hμ : ∀ x, 0 ≤ μ x)
    (a : ι → ℤ_[q]) (V : Smooth.Blocks (G q J r) m b) :
    peakMass w a μ V ≤ peakMass w a μ (reduceBlocks h V) :=
  peakMass_le fun z => (blockMass_reduce h hw hμ a V z).trans (blockMass_le_peakMass _ _ _ _ _)

end JSS
