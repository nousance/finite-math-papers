module

public import Review.ExpansionProof.CompressFinite

@[expose] public section

noncomputable section
namespace FiniteMath.Review.Compression

open Finset Tikhomirov _root_.RareZero
open scoped Classical
open ExpansionInput

variable {ρ δ T : ℝ} {m l : ℕ}

open NearFair.Compressible

/-- The scales precede both dimension offsets and target dimension.
The norm cost fixes K. Head tolerance then fixes H before we choose sparsity. -/
theorem eventually_localized (T c ζ : ℝ) (hT : 0 ≤ T) (hc : 1/2 < c) (hz : 0 < ζ) :
    ∃ α ν : ℝ, ∃ H : ℕ, 0 < α ∧ α ≤ 1/2 ∧ 0 < ν ∧ ν ≤ 1 ∧
    ∀ J k : ℕ, ∃ N : ℕ, ∀ m l : ℕ, N ≤ m → m ≤ l+J → l ≤ m+J →
    ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ 1/4 → |δ| ≤ 1/2 → m*δ^2 ≤ T →
    ∀ V : Target l, Module.finrank ℝ V ≤ k → Localized ρ δ c ζ α ν H m V := by
  obtain ⟨K,hK,hop⟩ := norm_choice hT (half_pos hz)
  have hK0 : 0 < K := by linarith
  obtain ⟨a,ha,hac⟩ := exists_between (lt_min hc (by norm_num : (1:ℝ)/2 < 1))
  obtain ⟨p,hp,hpa⟩ := exists_between ha
  have ha0 : 0 < a := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨r,hr,hs⟩ := head_radius T
  obtain ⟨d,hd,htube⟩ := tube_radius hp0 hpa hr
  let τ := min (1/8) (d / (4*K+1))
  have hτ : 0 < τ := by unfold τ; positivity
  have hτ' : τ ≤ 1/8 := min_le_left _ _
  have hnear : τ*(4*K+1) ≤ d := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let b := min 1 (ζ/8)
  have hb : 0 < b := by unfold b; positivity
  have hb1 : b ≤ 1 := min_le_left _ _
  have hb2 : b ≤ ζ/8 := min_le_right _ _
  obtain ⟨r',H,hr',hsplit⟩ := diffuse_radius T hτ (half_pos hb)
  obtain ⟨d',hd',htube'⟩ := tube_radius (half_pos hb) (half_lt_self hb) hr'
  let ν := min τ (d' / (2*K+1))
  have hν : 0 < ν := by unfold ν; positivity
  have hντ : ν ≤ τ := min_le_left _ _
  have hfar : ν*(2*K+1) ≤ d' := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨min (sparsity ν) (1/2),ν,H,lt_min (sparsity_pos hν) (by norm_num),
    min_le_right _ _,hν,by linarith,?_⟩
  intro J k
  obtain ⟨N₁,hN₁⟩ := bias_small hp T
  obtain ⟨N₂,hN₂⟩ := absorb (C := (1+4/τ)^H * (1+2*K/ν)^k)
    ha0 (lt_min_iff.mp hac).2.le zero_lt_one
    (show 1*a < c by simpa using (lt_min_iff.mp hac).1) (by positivity) J
  obtain ⟨N₃,hN₃⟩ := absorb (C := (1+2*K/ν)^k) hb hb1
    (by norm_num : (0:ℝ) < 2) (show 2*b < ζ/2 by linarith) (by positivity) J
  refine ⟨N₁+N₂+N₃+2*J+1,?_⟩
  intro m l hm hml hlm ρ δ hρ hρ' hδ ht V hk
  have hρ1 : ρ ≤ 1 := by linarith
  have hsmall : ∀ u : Fin m → ℝ, 1/2 ≤ l2norm u → Small ρ δ u r p := by
    intro u hu z
    exact (hs m ρ δ hρ hρ' hδ ht u hu z).trans (hN₁ m (by omega) δ ht)
  have hcost := hN₂ m l (by omega) hml
  rw [one_pow, mul_one] at hcost
  exact finite_bound (by omega) V hk hρ hρ' hδ hK0 hν hντ hτ'
    (show K*(4*τ)+ν ≤ d by linarith) (show K*(2*ν)+ν ≤ d' by linarith)
    ha0 hb hz (hop m l (by omega) ρ δ hρ hρ1 ht) hsmall
    (hsplit m ρ δ hρ hρ' ht) (htube m l (by omega) ρ δ hρ hρ1 hδ)
    (htube' m l (by omega) ρ δ hρ hρ1 hδ) hcost (hN₃ m l (by omega) hml)

end FiniteMath.Review.Compression
end
