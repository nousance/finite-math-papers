module

public import Review.DiagonalWideProof.Counts
public import Review.DiagonalWideProof.Gauss

@[expose] public section

/-! # The limit law for random sequences whose count vector lies in a lattice -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalWide
open Finset Filter Topology
open scoped Classical Nat

variable {B : Type} [Fintype B]

/-- The deviation of the counts from k. -/
def dev (k : ℕ) (c : Fin (Fintype.card B * k) → B) (x : B) : ℤ := cnt c x - k

/-- The sequences whose deviation lies in Λ. -/
def seqs (Λ : Submodule ℤ (B → ℤ)) (k : ℕ) : Finset (Fin (Fintype.card B * k) → B) := {c | dev k c ∈ Λ}

theorem sum_seqs {Λ : Submodule ℤ (B → ℤ)} (zero : ∀ h ∈ Λ, ∑ x, h x = 0) {D : ℕ} {a : Fin D → B → ℤ} (h1 : ∀ z, app a z ∈ Λ)
    (h2 : ∀ h ∈ Λ, ∃ z, app a z = h) (inj : Function.Injective (app a)) {k : ℕ} (hk : 1 ≤ k) (G : (B → ℤ) → ℝ) :
    (∑ c ∈ seqs Λ k, G (dev k c)) * (k ! : ℝ) ^ Fintype.card B = (Fintype.card B * k)! * ∑' z, Wt a k z * G (app a z) := by
  have e1 : ∀ c ∈ seqs Λ k, HasSum (fun z => if app a z = dev k c then G (app a z) else 0) (G (dev k c)) := by
    intro c hc
    obtain ⟨z0, hz⟩ := h2 _ (mem_filter.mp hc).2
    have : (fun z => if app a z = dev k c then G (app a z) else 0) = fun z => if z = z0 then G (dev k c) else 0 := by
      funext z
      by_cases q : z = z0
      · rw [if_pos q, q, if_pos hz, hz]
      · rw [if_neg q, if_neg fun h => q (inj (h.trans hz.symm))]
    rw [this]; exact hasSum_ite_eq z0 _
  have e2 := (hasSum_sum e1).tsum_eq
  rw [← e2, ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  have w := count_wt hk (app a z) (zero _ (h1 z))
  have e3 : ∑ c ∈ seqs Λ k, (if app a z = dev k c then G (app a z) else 0) =
      #{c : Fin (Fintype.card B * k) → B | ∀ x, (cnt c x : ℤ) = k + app a z x} * G (app a z) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    ext c
    simp only [seqs, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩ x; rw [h]; simp [dev]
    · intro h
      have : app a z = dev k c := by funext x; rw [dev, h x]; ring
      exact ⟨this ▸ h1 z, this⟩
  rw [e3, mul_right_comm, w, Wt, mul_assoc]

/-- The limit law. -/
theorem seq_limit [Nonempty B] {Λ : Submodule ℤ (B → ℤ)} (zero : ∀ h ∈ Λ, ∑ x, h x = 0) {D0 : ℕ} (o : Fin D0 → B → ℝ)
    (orth : ∀ i j, ∑ x, o i x * o j x = if i = j then 1 else 0)
    (mem : ∀ i, o i ∈ Submodule.span ℝ ((fun h x => ((h x : ℤ) : ℝ)) '' (Λ : Set (B → ℤ)))) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {M : ℝ}
    (hM : ∀ t, |ψ t| ≤ M) :
    Tendsto (fun k : ℕ => (∑ c ∈ seqs Λ (k + 1), ψ (Fintype.card B * ∑ i, (∑ x, o i x * ((dev (k + 1) c x : ℝ) / sq B (k + 1))) ^ 2)) / #(seqs Λ (k + 1)))
      atTop (𝓝 (chi D0 ψ)) := by
  obtain ⟨D, a, h1, h2, inj⟩ := coords Λ
  have mem' : ∀ i, ∃ y, appR a y = o i := by
    intro i
    have : Submodule.span ℝ ((fun h x => ((h x : ℤ) : ℝ)) '' (Λ : Set (B → ℤ))) ≤ LinearMap.range ((WithLp.linearEquiv 2 ℝ (B → ℝ)).toLinearMap ∘ₗ lin a) := by
      rw [Submodule.span_le]
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨z, rfl⟩ := h2 h hh
      exact ⟨fun j => (z j : ℝ), by funext x; exact (app_cast a z x).symm⟩
    obtain ⟨y, hy⟩ := this (mem i)
    exact ⟨y, hy⟩
  have t := to_chi (fun z => zero _ (h1 z)) (fun z hz => inj (hz.trans (by funext x; simp [app]))) o orth mem' hψ hM
  refine t.congr fun k => ?_
  have hk : 1 ≤ k + 1 := by omega
  have q1 := sum_seqs zero h1 h2 inj hk fun h => ψ (Fintype.card B * ∑ i, (∑ x, o i x * (((h x : ℤ) : ℝ) / sq B (k + 1))) ^ 2)
  have q2 := sum_seqs zero h1 h2 inj hk fun _ => 1
  simp only [mul_one, sum_const, nsmul_eq_mul] at q2
  have f1 : (((k + 1)! : ℕ) : ℝ) ^ Fintype.card B ≠ 0 := by positivity
  have f2 : (((Fintype.card B * (k + 1))! : ℕ) : ℝ) ≠ 0 := by positivity
  symm; rw [← mul_div_mul_right _ _ f1, q1, q2, mul_div_mul_left _ _ f2]

end DiagonalWide
