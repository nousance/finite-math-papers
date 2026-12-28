module

public import Review.ExpansionProof.CompressScalar

@[expose] public section

noncomputable section
namespace FiniteMath.Review.Compression

open Finset Tikhomirov _root_.RareZero
open scoped Classical
open ExpansionInput

variable {ρ δ T : ℝ} {m l : ℕ}

open Filter Topology

theorem chernoff_parameters {p a : ℝ} (hp : 0 < p) (hpa : p < a) :
    ∃ θ ε : ℝ, 1 ≤ θ ∧ 0 < ε ∧ 1 + (θ-1)*p ≤ a * θ ^ (1-ε) := by
  let θ := 1 + 1/(a-p)
  have hθ : 1 ≤ θ := by
    unfold θ
    have : 0 < 1/(a-p) := by positivity
    linarith
  have hθ' : 0 < θ := by linarith
  have h : θ * (a-p) = (a-p)+1 := by
    unfold θ
    rw [add_mul, one_mul, one_div_mul_cancel (by linarith : a-p ≠ 0)]
  have hgap : 1 + (θ-1)*p < a * θ ^ (1-(0:ℝ)) := by
    rw [sub_zero, Real.rpow_one]
    nlinarith
  have hc : Continuous (fun x : ℝ => a * θ ^ (1-x)) :=
    continuous_const.mul ((Real.continuous_const_rpow hθ'.ne').comp
      (continuous_const.sub continuous_id))
  have he : ∀ᶠ x in 𝓝 (0:ℝ), 1 + (θ-1)*p < a * θ ^ (1-x) :=
    hc.continuousAt.eventually (lt_mem_nhds hgap)
  have he' : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨ε, heps, hle⟩ := (he'.and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨θ, ε, hθ, heps, hle.le⟩

def Tube (d : ℝ) (u : Fin m → ℝ) (z : Fin l → ℝ) (A : Block m l) : Prop :=
  l2norm ((ternaryRealMat A).mulVec u - z) ≤ d * Real.sqrt m

/-- A one-dimensional interval bound with slack tensorizes at any larger base.
The shift z may be arbitrary but must be fixed before testing the block. -/
theorem tube_radius {p a r : ℝ} (hp : 0 < p) (hpa : p < a) (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧
      ∀ m l : ℕ, m ≤ 2*l → ∀ ρ δ, 0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 →
      ∀ u : Fin m → ℝ, Small ρ δ u r p → ∀ z : Fin l → ℝ,
        prob (arr ρ δ m l) (Tube d u z) ≤ a ^ l := by
  obtain ⟨θ, ε, hθ, hε, hbase⟩ := chernoff_parameters hp hpa
  have hθ0 : 0 < θ := by linarith
  refine ⟨r * Real.sqrt (ε/2), by positivity, ?_⟩
  intro m l hl ρ δ hρ hρ' hδ u hu z
  have hl' : (m : ℝ) ≤ 2*l := by exact_mod_cast hl
  let ξ := fun j : Fin l => fun v => ternarySum u v - z j
  have h := tensorization_two_chernoff (μ := fun _ : Fin l => vec ρ δ m)
    (fun _ => law_vec hρ hρ' hδ _) ξ hr hθ hε.le (fun j => hu (z j))
  have hsub : ∀ A : Block m l, Tube (r * Real.sqrt (ε/2)) u z A →
      l2norm (fun j => ξ j (A j)) ≤ r * Real.sqrt (ε*l) := by
    intro A hA
    refine le_trans hA ?_
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hl' hε.le])) hr.le
  have ht := prob_mono (law_arr hρ hρ' hδ m l).nonneg hsub
  rw [show (l : ℝ)-ε*l = (1-ε)*l by ring, Real.rpow_mul_natCast hθ0.le] at h
  have hpos : 0 < θ ^ (1-ε) := Real.rpow_pos_of_pos hθ0 _
  apply le_of_mul_le_mul_right _ (pow_pos hpos l)
  refine ((mul_le_mul_of_nonneg_right ht (pow_pos hpos l).le).trans h).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg (by linarith) hp.le)) hbase _

end FiniteMath.Review.Compression
end
