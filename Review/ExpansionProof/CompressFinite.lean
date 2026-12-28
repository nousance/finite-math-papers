module

public import Review.ExpansionProof.CompressCover

@[expose] public section

noncomputable section
namespace FiniteMath.Review.Compression

open Finset Tikhomirov _root_.RareZero
open scoped Classical
open ExpansionInput

variable {ρ δ T : ℝ} {m l : ℕ}

open NearFair.Compressible

def Localized (ρ δ c ζ α ν : ℝ) (H : ℕ) (m : ℕ) (V : Target l) : Prop :=
  ∃ E : Finset (Fin m) → Block m l → Prop,
    (∀ I, I.card ≤ H → prob (arr ρ δ m l) (E I) ≤ c^m ∧
      ∀ A B : Block m l, (∀ j i, i ∈ I → A j i = B j i) → E I A → E I B) ∧
    prob (arr ρ δ m l)
      (fun A => FitsComp α ν V A ∧ ¬∃ I, I.card ≤ H ∧ E I A) ≤ ζ^m

/-- A deterministic net covering implication, with all tests paid unconditionally.
For a fixed I only the bounded head test needs to survive later conditioning. -/
theorem finite_bound {K τ ν c ζ a b p q r r' d d' : ℝ} {H k : ℕ}
    (hm : 0 < m) (V : Target l) (hk : Module.finrank ℝ V ≤ k)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/4) (hδ : |δ| ≤ 1/2)
    (hK : 0 < K) (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ 1/8)
    (hhead : K*(4*τ)+ν ≤ d) (hfar : K*(2*ν)+ν ≤ d')
    (ha : 0 < a) (hb : 0 < b) (hz : 0 < ζ)
    (hop : prob (arr ρ δ m l) (fun A => ¬Op K A) ≤ (ζ/2)^m)
    (hsmall : ∀ u : Fin m → ℝ, 1/2 ≤ l2norm u → Small ρ δ u r p)
    (hsplit : ∀ y : Fin m → ℝ, l2norm y ≤ 2 →
      Small ρ δ y r' q ∨ ∃ I : Finset (Fin m), I.card ≤ H ∧ l2norm (y-restrictTo I y) ≤ τ)
    (htube : ∀ u : Fin m → ℝ, Small ρ δ u r p → ∀ z : Fin l → ℝ,
      prob (arr ρ δ m l) (Tube d u z) ≤ a ^ l)
    (htube' : ∀ u : Fin m → ℝ, Small ρ δ u r' q → ∀ z : Fin l → ℝ,
      prob (arr ρ δ m l) (Tube d' u z) ≤ b ^ l)
    (hcost : (1+4/τ)^H * (1+2*K/ν)^k * a^l ≤ c^m)
    (hcost' : (1+2*K/ν)^k * 2^m * b^l ≤ (ζ/2)^m) :
    Localized ρ δ c ζ (min (sparsity ν) (1/2)) ν H m V := by
  have hτ0 := hν.trans_le hντ
  obtain ⟨N,hNc,hN⟩ := comp_net hν (by linarith) m
  obtain ⟨Z,hZc,hZ⟩ := image_net hK hν hm V hk
  choose P hPc hPs hP using (fun I : Finset (Fin m) => head_net hτ0 I)
  have hρ1 : ρ ≤ 1 := by linarith
  refine ⟨fun I => Hit d (P I) Z, ?_, ?_⟩
  · intro I hi
    refine ⟨?_,hit_supported (I := I) (fun y hy => (hPs I y hy).1) d Z⟩
    have hcard := (hPc I).trans (pow_le_pow_right₀
      (le_add_of_nonneg_right (by positivity)) hi)
    have hh := hit_prob hρ hρ1 hδ (P I) Z
      (fun u hu => htube u (hsmall _ (hPs I u hu).2))
    exact hh.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul hcard hZc (by positivity) (by positivity)) (pow_pos ha _).le).trans hcost)
  · let D := N.filter (fun y => Small ρ δ y r' q)
    have hlaw := law_arr hρ hρ1 hδ m l
    have hcard : (D.card : ℝ) ≤ 2^m := (Nat.cast_le.mpr (card_filter_le _ _)).trans hNc
    have hh := hit_prob hρ hρ1 hδ D Z
      (fun u hu => htube' u (mem_filter.mp hu).2)
    have hbounded : prob (arr ρ δ m l) (Hit d' D Z) ≤ (ζ/2)^m := by
      rw [mul_comm ((1+2*K/ν)^k)] at hcost'
      exact hh.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul hcard hZc (by positivity) (by positivity)) (pow_pos hb _).le).trans hcost')
    have hcov := cover hK hν hντ hτ hhead hfar N Z P V hN hZ hP hsplit
    refine (prob_mono hlaw.nonneg hcov).trans ((prob_or_le hlaw.nonneg _ _).trans
      ((add_le_add hop hbounded).trans ?_))
    rw [← two_mul]
    have ht : (2:ℝ) ≤ 2^m := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm
    refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (ζ/2)^m)).trans ?_
    rw [← mul_pow, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end FiniteMath.Review.Compression
end
