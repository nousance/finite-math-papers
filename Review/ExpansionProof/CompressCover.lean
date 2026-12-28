module

public import Review.ExpansionProof.CompressBounds

@[expose] public section

noncomputable section
namespace FiniteMath.Review.Compression

open Finset Tikhomirov _root_.RareZero
open scoped Classical
open ExpansionInput

variable {ρ δ T : ℝ} {m l : ℕ}

open Tikhomirov.Compressible NearFair.Compressible

def Hit (d : ℝ) (N : Finset (Fin m → ℝ)) (Z : Finset (Fin l → ℝ)) (A : Block m l) : Prop :=
  ∃ y ∈ N, ∃ z ∈ Z, Tube d y z A

/-- A fixed head test remains true for every replacement of the other rows. -/
theorem hit_supported {I : Finset (Fin m)} {N : Finset (Fin m → ℝ)}
    (hs : ∀ y ∈ N, Supported I y) (d : ℝ) (Z : Finset (Fin l → ℝ))
    (A B : Block m l) (hAB : ∀ j i, i ∈ I → A j i = B j i)
    (hA : Hit d N Z A) : Hit d N Z B := by
  obtain ⟨y, hy, z, hz, ht⟩ := hA
  have h : (ternaryRealMat A).mulVec y = (ternaryRealMat B).mulVec y := by
    ext j
    rw [ternaryRealMat_mulVec, ternaryRealMat_mulVec]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ I
    · rw [hAB j i hi]
    · simp [hs y hy i hi]
  refine ⟨y,hy,z,hz,?_⟩
  unfold Tube
  rw [← h]
  exact ht

theorem hit_prob {a d : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (N : Finset (Fin m → ℝ)) (Z : Finset (Fin l → ℝ))
    (hb : ∀ y ∈ N, ∀ z : Fin l → ℝ, prob (arr ρ δ m l) (Tube d y z) ≤ a^l) :
    prob (arr ρ δ m l) (Hit d N Z) ≤ (N.card : ℝ) * Z.card * a^l := by
  have hl := (law_arr hρ hρ' hδ m l).nonneg
  calc
    _ ≤ ∑ y ∈ N, prob (arr ρ δ m l) (fun A => ∃ z ∈ Z, Tube d y z A) :=
      prob_exists_le hl N _
    _ ≤ ∑ _y ∈ N, ∑ _z ∈ Z, a^l := by
      apply sum_le_sum
      intro y hy
      exact (prob_exists_le hl Z (Tube d y)).trans (sum_le_sum fun z _ => hb y hy z)
    _ = _ := by rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_assoc]

theorem hit_of_close {K ν e d : ℝ} (hK : 0 < K)
    {N : Finset (Fin m → ℝ)} {Z : Finset (Fin l → ℝ)} {V : Target l}
    (hz : ∀ x : Fin l → ℝ, WithLp.toLp 2 x ∈ V → l2norm x ≤ K * Real.sqrt m →
      ∃ z ∈ Z, l2norm (x-z) ≤ ν * Real.sqrt m)
    {A : Block m l} (hop : Op K A) {u : Fin m → ℝ} (hu : l2norm u = 1)
    (hfit : WithLp.toLp 2 ((ternaryRealMat A).mulVec u) ∈ V)
    (hclose : ∃ y ∈ N, l2norm (u-y) ≤ e) (hd : K*e + ν ≤ d) :
    Hit d N Z A := by
  obtain ⟨y,hy,hclose⟩ := hclose
  have hbound := hop u
  rw [hu,mul_one] at hbound
  obtain ⟨z, hz, hdist⟩ := hz _ hfit hbound
  refine ⟨y,hy,z,hz,?_⟩
  have hvec : l2norm ((ternaryRealMat A).mulVec y - (ternaryRealMat A).mulVec u) ≤
      K * Real.sqrt m * e := by
    rw [← Matrix.mulVec_sub]
    rw [l2norm_sub_comm] at hclose
    exact (hop _).trans (mul_le_mul_of_nonneg_left hclose (by positivity))
  refine (l2norm_triangle _ _ _).trans ((add_le_add hvec hdist).trans ?_)
  rw [mul_right_comm, ← add_mul]
  exact mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)

def FitsComp (α ν : ℝ) (V : Target l) (A : Block m l) : Prop :=
  ∃ u ∈ Comp m α ν, WithLp.toLp 2 ((ternaryRealMat A).mulVec u) ∈ V

theorem cover {K α ν τ p r d d' : ℝ} {H : ℕ} (hK : 0 < K) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ 1/8)
    (hhead : K*(4*τ)+ν ≤ d) (hfar : K*(2*ν)+ν ≤ d')
    (N : Finset (Fin m → ℝ)) (Z : Finset (Fin l → ℝ))
    (P : Finset (Fin m) → Finset (Fin m → ℝ)) (V : Target l)
    (hN : ∀ x ∈ Comp m α ν, ∃ y ∈ N, l2norm (x-y) ≤ 2*ν)
    (hZ : ∀ x : Fin l → ℝ, WithLp.toLp 2 x ∈ V → l2norm x ≤ K * Real.sqrt m →
      ∃ z ∈ Z, l2norm (x-z) ≤ ν * Real.sqrt m)
    (hP : ∀ I, ∀ x, Supported I x → 1/2 ≤ l2norm x → l2norm x ≤ 2 →
      ∃ y ∈ P I, l2norm (x-y) ≤ τ)
    (hsplit : ∀ y : Fin m → ℝ, l2norm y ≤ 2 →
      Small ρ δ y r p ∨ ∃ I : Finset (Fin m), I.card ≤ H ∧ l2norm (y-restrictTo I y) ≤ τ)
    (A : Block m l) (hA : FitsComp α ν V A ∧ ¬∃ I, I.card ≤ H ∧ Hit d (P I) Z A) :
    ¬Op K A ∨ Hit d' (N.filter fun y => Small ρ δ y r p) Z A := by
  by_cases hop : Op K A
  · obtain ⟨⟨u,hu,hfit⟩, hnone⟩ := hA
    have hu1 := mem_sphere_iff.mp hu.1
    obtain ⟨y, hy, hdist⟩ := hN u hu
    have habs := (abs_l2norm_sub_le u y).trans hdist
    rw [hu1, abs_le] at habs
    have hy2 : l2norm y ≤ 2 := by linarith
    rcases hsplit y hy2 with hsm | ⟨I,hI,hclose⟩
    · exact Or.inr (hit_of_close hK hZ hop hu1 hfit
        ⟨y, mem_filter.mpr ⟨hy,hsm⟩, hdist⟩ hfar)
    have he := (abs_le.mp ((abs_l2norm_sub_le y _).trans hclose)).2
    have hs : Supported I (restrictTo I y) := fun i hi => by simp [restrictTo, hi]
    obtain ⟨w,hw,hdist'⟩ := hP I _ hs (by linarith) ((l2norm_restrict_le I y).trans hy2)
    exfalso
    apply hnone
    refine ⟨I,hI,hit_of_close hK hZ hop hu1 hfit ⟨w,hw,?_⟩ hhead⟩
    have h1 := (l2norm_triangle y _ w).trans (add_le_add hclose hdist')
    exact (l2norm_triangle u y w).trans ((add_le_add hdist h1).trans (by linarith))
  · exact Or.inl hop

end FiniteMath.Review.Compression
end
