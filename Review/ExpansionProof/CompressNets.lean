module

public import Review.ExpansionProof.CompressTube

@[expose] public section

noncomputable section
namespace FiniteMath.Review.Compression

open Finset Tikhomirov _root_.RareZero
open scoped Classical
open ExpansionInput

variable {ρ δ T : ℝ} {m l : ℕ}

open Tikhomirov.Compressible Tikhomirov.Nets NearFair.Compressible

abbrev Target (l : ℕ) := Submodule ℝ (EuclideanSpace ℝ (Fin l))

def Supported (I : Finset (Fin m)) (u : Fin m → ℝ) : Prop :=
  ∀ i, i ∉ I → u i = 0

theorem head_net {τ : ℝ} (hτ : 0 < τ) (I : Finset (Fin m)) :
    ∃ N : Finset (Fin m → ℝ),
      (N.card : ℝ) ≤ (1 + 4 / τ)^I.card ∧
      (∀ y ∈ N, Supported I y ∧ 1/2 ≤ l2norm y) ∧
      ∀ x, Supported I x → 1/2 ≤ l2norm x → l2norm x ≤ 2 →
        ∃ y ∈ N, l2norm (x-y) ≤ τ := by
  let S := {x : EuclideanSpace ℝ (Fin m) |
    x ∈ coordSubspace I ∧ 1/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  obtain ⟨N, hN, hcard, _, hcov⟩ := exists_net_of_mem (coordSubspace I) hτ
    (by norm_num : (0:ℝ) ≤ 2) S (fun _ hx => hx.1) (fun _ hx => hx.2.2)
  refine ⟨N.image (fun v => (WithLp.ofLp v : Fin m → ℝ)), ?_, ?_, ?_⟩
  · refine (Nat.cast_le.mpr card_image_le).trans (hcard.trans ?_)
    rw [show (2:ℝ)*2=4 by norm_num]
    exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
      (finrank_coordSubspace_le I)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [l2norm_eq_norm]
    exact ⟨(hN hx).1, (hN hx).2.1⟩
  · intro x hx hlow hup
    rw [l2norm_eq_norm] at hlow hup
    obtain ⟨y, hy, hd⟩ := hcov (WithLp.toLp 2 x) ⟨hx, hlow, hup⟩
    refine ⟨WithLp.ofLp y, mem_image_of_mem _ hy, ?_⟩
    rw [l2norm_eq_norm]
    exact hd.le

theorem image_net {K ν : ℝ} (hK : 0 < K) (hν : 0 < ν)
    (hm : 0 < m) (V : Target l) {k : ℕ} (hk : Module.finrank ℝ V ≤ k) :
    ∃ Z : Finset (Fin l → ℝ),
      (Z.card : ℝ) ≤ (1 + 2*K / ν)^k ∧
      ∀ x : Fin l → ℝ, WithLp.toLp 2 x ∈ V → l2norm x ≤ K * Real.sqrt m →
        ∃ z ∈ Z, l2norm (x-z) ≤ ν * Real.sqrt m := by
  let S := {x : EuclideanSpace ℝ (Fin l) | x ∈ V ∧ ‖x‖ ≤ K * Real.sqrt m}
  have hr : 0 < Real.sqrt (m:ℝ) := by positivity
  obtain ⟨Z, _, hc, _, hcov⟩ := exists_net_of_mem V (mul_pos hν hr) (mul_pos hK hr).le S
    (fun _ hx => hx.1) (fun _ hx => hx.2)
  refine ⟨Z.image (fun v => (WithLp.ofLp v : Fin l → ℝ)), ?_, ?_⟩
  · refine (Nat.cast_le.mpr card_image_le).trans (hc.trans ?_)
    rw [show 2 * (K * Real.sqrt m) / (ν * Real.sqrt m) = 2*K/ν by field_simp]
    exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hk
  · intro x hx hnorm
    rw [l2norm_eq_norm] at hnorm
    obtain ⟨z, hz, hd⟩ := hcov (WithLp.toLp 2 x) ⟨hx,hnorm⟩
    refine ⟨WithLp.ofLp z, mem_image_of_mem _ hz, ?_⟩
    rw [l2norm_eq_norm]
    exact hd.le

theorem comp_net {ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1) (m : ℕ) :
    ∃ N : Finset (Fin m → ℝ), (N.card : ℝ) ≤ 2^m ∧
      ∀ x ∈ Comp m (min (sparsity ν) (1/2)) ν, ∃ y ∈ N, l2norm (x-y) ≤ 2*ν := by
  obtain ⟨N,hN,hcov⟩ :=
    exists_compressible_approximating_net (n := m) (sparsity_le_one hν) hν hν'
  refine ⟨N, (hN.trans (sparse_net_cost_exp hν m)).trans ?_,
    fun x hx => hcov x (comp_mono_sparsity (min_le_left _ _) m hx)⟩
  rw [div_eq_mul_inv, ← one_div, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_small_le.trans (by norm_num)) _

end FiniteMath.Review.Compression
end
