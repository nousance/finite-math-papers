module

public import Review.DiagonalWideProof.Balanced
public import Review.DiagonalWideProof.Frame

@[expose] public section

/-! # An orthonormal basis of the edge space, of dimension m (m - 3) / 2 -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalWide
open Finset
open scoped Classical InnerProductSpace

variable {m : ℕ}

/-- The edge weights as vectors. -/
def we (e : Fin m × Fin m) : EuclideanSpace ℝ (Bal m) := WithLp.toLp 2 (Xe e.1 e.2)

theorem we_inner (e : Fin m × Fin m) (v : EuclideanSpace ℝ (Bal m)) : ⟪we e, v⟫_ℝ = ∑ x, Xe e.1 e.2 x * v x := by
  simp only [we, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact sum_congr rfl fun x _ => mul_comm _ _

theorem edges (hm : Even m) (h2 : 4 ≤ m) (N0 : 0 < Nb m) : ∃ o : Fin (m * (m - 3) / 2) → Bal m → ℝ,
    (∀ i j, ∑ x, o i x * o j x = if i = j then 1 else 0) ∧
    (∀ i, o i ∈ Submodule.span ℝ (Set.range fun e : Fin m × Fin m => Xe e.1 e.2)) ∧
    ∀ v : Bal m → ℝ, ∑ i, ∑ j, (∑ x, Xe i j x * v x) ^ 2 = 2 * (Nb m * gam m) * ∑ i, (∑ x, o i x * v x) ^ 2 := by
  have m4 : (4 : ℝ) ≤ m := by exact_mod_cast h2
  have g0 : 0 < gam m := by
    rw [gam]; have : (0 : ℝ) < m - 1 := by linarith
    have : (0 : ℝ) < m - 2 := by linarith
    have : (0 : ℝ) < m - 3 := by linarith
    positivity
  have ti : ∀ f, ∑ e, ⟪we e, we f⟫_ℝ • we (m := m) e = (2 * (Nb m * gam m)) • we f := by
    intro f
    ext x
    have := tight hm h2 f.1 f.2 x
    rw [← Fintype.sum_prod_type'] at this
    simp only [PiLp.smul_apply, smul_eq_mul, we_inner]
    refine Eq.trans ?_ this
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  set V := Submodule.span ℝ (Set.range (we (m := m))) with hV
  let b0 := stdOrthonormalBasis ℝ V
  have dm := frame_dim ti b0
  have nm := norms hm h2
  have e1 : ∑ e, ‖we (m := m) e‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin m, ∑ y : Bal m, Xe i j y * Xe i j y := by
    rw [← Fintype.sum_prod_type' (f := fun i j => ∑ y : Bal m, Xe i j y * Xe i j y)]
    refine sum_congr rfl fun e _ => ?_
    rw [← real_inner_self_eq_norm_sq, we_inner]; rfl
  rw [e1, nm, Fintype.card_fin] at dm
  have fd : Module.finrank ℝ V = m * (m - 3) / 2 := by
    have k : (m : ℝ) * (m - 3) / 2 = Module.finrank ℝ V := mul_left_cancel₀ (by positivity : 2 * (Nb m * gam m) ≠ 0) dm
    have k2 : ((m * (m - 3) : ℕ) : ℝ) = ((2 * Module.finrank ℝ V : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 3 ≤ m)]; linarith
    have k3 : m * (m - 3) = 2 * Module.finrank ℝ V := by exact_mod_cast k2
    omega
  let b := b0.reindex (finCongr fd)
  refine ⟨fun i x => (b i : EuclideanSpace ℝ (Bal m)) x, fun i j => ?_, fun i => ?_, fun v => ?_⟩
  · have := orthonormal_iff_ite.mp b.orthonormal i j
    rw [Submodule.coe_inner] at this
    rw [← this]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact sum_congr rfl fun x _ => mul_comm _ _
  · have h1 : (b i : EuclideanSpace ℝ (Bal m)) ∈ V := (b i).2
    have h2 := Submodule.mem_map_of_mem (f := (WithLp.linearEquiv 2 ℝ (Bal m → ℝ)).toLinearMap) h1
    have h3 : Submodule.map (WithLp.linearEquiv 2 ℝ (Bal m → ℝ)).toLinearMap V = Submodule.span ℝ (Set.range fun e : Fin m × Fin m => Xe e.1 e.2) := by
      rw [hV, Submodule.map_span, ← Set.range_comp]; rfl
    exact h3.le h2
  · have := frame_eq ti b (WithLp.toLp 2 v)
    rw [← Fintype.sum_prod_type' (f := fun i j => (∑ x, Xe i j x * v x) ^ 2)]
    refine Eq.trans (sum_congr rfl fun e _ => ?_) (this.trans ?_)
    · rw [we_inner]
    · congr 1; refine sum_congr rfl fun i _ => ?_
      congr 1
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact sum_congr rfl fun x _ => mul_comm _ _

end DiagonalWide
