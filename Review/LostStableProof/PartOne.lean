module

public import Review.LostStableProof.StableOne

@[expose] public section

/-!
# Stability for two mixtures with at most h types
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace LostTypes
open LostStable

variable {ι : Type*} [Fintype ι] {κ : Type*} {c : ι → κ}

/-- Points at which the cut polynomial is exact. -/
theorem cut_exact (hb : 0 < LostLabels.largest c) {A B : Finset (Types (LostLabels.renamings c))}
    {s : ℝ} (s0 : 0 < s) (s1 : s ≤ 1)
    (cross : ∀ a ∈ A, ∀ b ∈ B, s ≤ typeDist _ a b) :
    (s/(4*LostLabels.largest c))^LostLabels.largest c ≤ 1 ∧
    ∀ a ∈ A, ∀ b ∈ B, (s/(4*LostLabels.largest c))^LostLabels.largest c ≤ far (coordinate c) a b := by
  set b := LostLabels.largest c
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have q0 : 0 ≤ s/(4*b) := by positivity
  have q1 : s/(4*b) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨pow_le_one₀ q0 q1, fun x hx y hy => ?_⟩
  have h1 := (cross x hx y hy).trans (far_bound hb x y)
  have h2 : s/(4*b) ≤ (far (coordinate c) x y)^(1/(b:ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc _ ≤ ((far (coordinate c) x y)^(1/(b:ℝ)))^b := pow_le_pow_left₀ q0 h2 b
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (far_nonneg _ _), one_div_mul_cancel (by positivity),
        Real.rpow_one]

theorem stable_bounded (hb : 0 < LostLabels.largest c) {h : ℕ} (hh : 1 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (μ ν : Measure (Types (LostLabels.renamings c))) (ε : ℝ),
      LostLabels.largest c * (2*h-1) ≤ n → IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      LostPrinciple.atMost h μ → LostPrinciple.atMost h ν → variation _ n μ ν ≤ ε →
      wasserstein _ μ ν ≤ ENNReal.ofReal (C * ε^(1/((LostLabels.largest c * (2*h-1) : ℕ):ℝ))) := by
  obtain ⟨C₀, C0, hC⟩ := words_bound c (2*h-1)
  set b := LostLabels.largest c with hbdef
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  let D : ℝ := (5*(4*b)^b)^(2*h-1)
  have D0 : 0 ≤ D := by positivity
  refine ⟨K (2*h) * (1 + D*C₀), mul_nonneg (K_nonneg _) (by positivity),
    fun n μ ν ε hn pμ pν aμ aν hε => ?_⟩
  set L := b*(2*h-1) with hL
  have L0 : 0 < L := Nat.mul_pos hb (by omega)
  have var0 : 0 ≤ variation (LostLabels.renamings c) n μ ν :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have ε0 : 0 ≤ ε := var0.trans hε
  set θ := ε^(1/(L:ℝ)) with hθ
  have θ0 : 0 ≤ θ := Real.rpow_nonneg ε0 _
  have θL : θ^L = ε := by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul ε0, one_div_mul_cancel (by positivity),
      Real.rpow_one]
  have sing := singletons (block_separates (c := c) hb)
  obtain ⟨s₁, c₁, h₁⟩ := aμ
  obtain ⟨s₂, c₂, h₂⟩ := aν
  let S := s₁ ∪ s₂
  have hμ : ∀ᵐ x ∂μ, x ∈ S := h₁.mono fun x hx => Finset.mem_union_left _ hx
  have hν : ∀ᵐ x ∂ν, x ∈ S := h₂.mono fun x hx => Finset.mem_union_right _ hx
  have cS : S.card ≤ 2*h := (Finset.card_union_le _ _).trans (by omega)
  have Λ (f : C(Types (LostLabels.renamings c), ℝ)) :
      difference μ ν f = ∑ x ∈ S, (μ.real {x} - ν.real {x}) * f x := by
    change ∫ t, f t ∂μ - ∫ t, f t ∂ν = _
    rw [LostPrinciple.integral_atoms hμ, LostPrinciple.integral_atoms hν, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have tot (ρ : Measure (Types (LostLabels.renamings c))) [IsProbabilityMeasure ρ]
      (hρ : ∀ᵐ x ∂ρ, x ∈ S) : ∑ x ∈ S, ρ.real {x} = 1 := by
    have := LostPrinciple.integral_atoms hρ 1
    simpa using this.symm
  have M0 : 0 ≤ (1 + D*C₀) * θ := by positivity
  have bal : Balanced (typeDist (LostLabels.renamings c)) S (fun x => μ.real {x})
      (fun x => ν.real {x}) ((1 + D*C₀) * θ) := by
    intro A hA Ane Bne s s0 cross
    have mass (ρ : Measure (Types (LostLabels.renamings c))) [IsProbabilityMeasure ρ]
        (hρ : ∀ᵐ x ∂ρ, x ∈ S) : 0 ≤ ∑ x ∈ A, ρ.real {x} ∧ ∑ x ∈ A, ρ.real {x} ≤ 1 :=
      ⟨Finset.sum_nonneg fun _ _ => measureReal_nonneg, by
        rw [← tot ρ hρ]
        exact Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => measureReal_nonneg⟩
    have w1 : |∑ a ∈ A, (μ.real {a} - ν.real {a})| ≤ 1 := by
      rw [Finset.sum_sub_distrib, abs_le]
      have h1 := mass μ hμ
      have h2 := mass ν hν
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rcases le_or_gt s θ with le | lt
    · calc _ ≤ θ * 1 := mul_le_mul le w1 (abs_nonneg _) θ0
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg D0 C0) θ0]
    have sp : 0 < s := θ0.trans_lt lt
    have s1 : s ≤ 1 := by
      obtain ⟨a, ha⟩ := Ane
      obtain ⟨x, hx⟩ := Bne
      exact (cross a ha x hx).trans (typeDist_le_one _ _)
    obtain ⟨g1, sep⟩ := cut_exact hb sp s1 cross
    set g := (s/(4*b))^b with hg
    have g0 : 0 < g := by positivity
    obtain ⟨P, tP, vP⟩ := cut g0 g1 coordinate_box _ A.toList (S \ A).toList rfl
      fun a ha x hx => sep a (Finset.mem_toList.mp ha) x (Finset.mem_toList.mp hx)
    have len : A.toList.length + (S \ A).toList.length = S.card := by
      rw [Finset.length_toList, Finset.length_toList, Finset.card_sdiff_of_subset hA]
      have := Finset.card_le_card hA
      omega
    rw [len] at tP
    have zero (L : List (Types (LostLabels.renamings c))) (x) (hx : x ∈ L) :
        (L.map fun a => far (coordinate c) x a / g).prod = 0 := by
      refine List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, ?_⟩)
      simp [far]
    have PA (x) (hx : x ∈ A) : P x = 1 := by
      have := (vP x).1
      rw [zero _ x (Finset.mem_toList.mpr hx), zero_mul, mul_zero] at this
      exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
    have PB (x) (hx : x ∈ S \ A) : P x = 0 := by
      have := (vP x).2
      rw [zero _ x (Finset.mem_toList.mpr hx), mul_zero, mul_zero] at this
      exact abs_nonpos_iff.mp this
    have ΛP : difference μ ν P = ∑ a ∈ A, (μ.real {a} - ν.real {a}) := by
      rw [Λ, ← Finset.sum_sdiff hA, Finset.sum_eq_zero fun x hx => by rw [PB x hx, mul_zero], zero_add]
      exact Finset.sum_congr rfl fun x hx => by rw [PA x hx, mul_one]
    have b1 := tP (difference μ ν) (C₀ * ε) fun w hw =>
      (hC n μ ν pμ pν hn w (hw.trans (by omega))).trans (mul_le_mul_of_nonneg_left hε C0)
    rw [ΛP] at b1
    have five : 1 ≤ 5/g := by rw [le_div_iff₀ g0]; linarith
    have b2 : (5/g)^(S.card-1) ≤ D/s^L := by
      refine (pow_le_pow_right₀ five (by omega : S.card-1 ≤ 2*h-1)).trans (le_of_eq ?_)
      rw [hL, pow_mul, ← div_pow, hg, div_pow s]
      congr 1
      field_simp
    have b3 : |∑ a ∈ A, (μ.real {a} - ν.real {a})| ≤ D/s^L * (C₀*θ^L) := by
      rw [θL]
      exact b1.trans (mul_le_mul_of_nonneg_right b2 (mul_nonneg C0 ε0))
    have b4 : s * (θ^L/s^L) ≤ θ := by
      obtain ⟨l, hl⟩ : ∃ l, L = l+1 := ⟨L-1, by omega⟩
      rw [hl, pow_succ, pow_succ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ θ0 lt.le l
      calc s * (θ^l * θ) = θ^l * (s*θ) := by ring
        _ ≤ s^l * (s*θ) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    calc _ ≤ s * (D/s^L * (C₀*θ^L)) := mul_le_mul_of_nonneg_left b3 s0
      _ = D*C₀ * (s * (θ^L/s^L)) := by ring
      _ ≤ D*C₀ * θ := mul_le_mul_of_nonneg_left b4 (mul_nonneg D0 C0)
      _ ≤ _ := by linarith
  obtain ⟨π, plan, cost⟩ := exists_plan typeDist_nonneg typeDist_self typeDist_comm
    typeDist_triangle S.card S rfl (fun x => μ.real {x}) (fun x => ν.real {x}) _ M0
    (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_nonneg)
    ((tot μ hμ).trans (tot ν hν).symm) bal
  refine (wasserstein_le hμ hν plan).trans (ENNReal.ofReal_le_ofReal (cost.trans ?_))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (K_mono cS) M0

end LostTypes
