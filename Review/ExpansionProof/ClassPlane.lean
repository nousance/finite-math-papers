module

public import Review.ExpansionProof.ClassDefs
public import Review.ExpansionProof.SixthDefs
public import Review.ExpansionProof.Support

@[expose] public section

/-!
# Activity, defect and sign closure of the two-equation presentations
-/

noncomputable section
namespace FiniteMath.Boundary.Classes

open Finset Module Expansion
open scoped Classical

variable {s : ℕ} {f g : Fin s → Fin 3} {b c : Fin s → Bool}

theorem total_single (f : Fin s → Fin 3) (b : Fin s → Bool) (j : Fin 3)
    (i : Fin s) (a : ℝ) :
    total f b j (Pi.single i a) = if f i = j then Core.sign (b i) * a else 0 := by
  simp [total, Pi.single_apply, mul_ite]

theorem total_sub (f : Fin s → Fin 3) (b : Fin s → Bool) (j : Fin 3)
    (x y : Fin s → ℝ) : total f b j (x - y) = total f b j x - total f b j y := by
  simp [total, mul_sub, sum_sub_distrib]

theorem mem_plane_iff_const {x : Fin s → ℝ} :
    x ∈ plane f b ↔ ∀ j k, total f b j x = total f b k x := by
  rw [mem_plane]
  constructor
  · rintro ⟨h₀,h₁⟩ j k
    fin_cases j <;> fin_cases k <;> simp [h₀,h₁]
  · exact fun h => ⟨h 0 2,h 1 2⟩

theorem active_plane (f : Fin s → Fin 3) (b : Fin s → Bool) :
    active (plane f b) = univ := by
  apply eq_univ_of_forall
  intro i
  rw [mem_active,mem_plane,total_single,total_single,total_single]
  generalize f i = j
  fin_cases j <;> simp [Ne.symm (Core.sign_ne_zero (b i))]

private def equations (f : Fin s → Fin 3) (b : Fin s → Bool) :
    (Fin s → ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun x := (total f b 0 x - total f b 2 x, total f b 1 x - total f b 2 x)
  map_add' x y := by
    ext <;> simp [total_add] <;> ring
  map_smul' a x := by
    ext <;> simp [total_smul,mul_sub]

theorem dim_plane (hf : present f) (b : Fin s → Bool) :
    finrank ℝ (plane f b) + 2 = s := by
  have hk : LinearMap.ker (equations f b) = plane f b := by
    ext x
    simp [equations,sub_eq_zero]
  have hr : LinearMap.range (equations f b) = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨x,y⟩
    obtain ⟨i,hi⟩ := hf.1
    obtain ⟨j,hj⟩ := hf.2
    rw [mem_block] at hi hj
    refine ⟨Pi.single i (Core.sign (b i) * x) + Pi.single j (Core.sign (b j) * y),?_⟩
    simp [equations,total_add,total_single,hi,hj,← mul_assoc]
  have hd := LinearMap.finrank_range_add_finrank_ker (equations f b)
  rw [hk,hr,finrank_top,finrank_prod,finrank_self,finrank_pi,Fintype.card_fin,add_comm] at hd
  exact hd

private theorem half_length : ell 1 ≤ 2 := by
  have h : ∀ n : Fin (4^1), 2^n.val ≤ n.val.choose (n.val/2) * 2^1 → n.val ≤ 2 :=
    by decide +kernel
  exact h ⟨ell 1, ell_lt_four_pow 1⟩ (le_mu_iff.mp (ell_isGreatest (by decide : 1 ≤ 1)).1.2)

/-- A non-spanning sign section at this cutoff has defect three after
taking its span. Its support then has at most six labels. -/
theorem closed_if_large {V : Core.Space s} (hd : finrank ℝ V + 2 = s)
    (ha : active V = univ) (hm : 1/8 ≤ fair V) (hx : 1/8 < fair V ∨ 6 < s) :
    closed false V := by
  rw [Sixth.closed_sign]
  by_contra hn
  have hs := Core.signSpan_le V
  have hl : finrank ℝ (Core.signSpan V) < finrank ℝ V := by
    exact lt_of_not_ge (fun h => hn (Submodule.eq_of_le_of_finrank_le hs h))
  have he : fair (Core.signSpan V) = fair V := by rw [fair,fair,Core.accepted_signSpan]
  have hm' : 1/8 ≤ fair (Core.signSpan V) := by rwa [he]
  have hh := Sixth.defect_le hm'
  have hc : s - finrank ℝ (Core.signSpan V) = 3 := by omega
  rcases hx with hx|hx
  · have hc' : closed false (Core.signSpan V) := by
      rw [Sixth.closed_sign, Core.signSpan, Core.accepted_signSpan]
      rfl
    have h3 : Core.signSpan V ∈ Sixth.planes s 3 :=
      Sixth.mem_planes.mpr ⟨hc',by omega,hm'⟩
    exact hx.ne ((Sixth.fair_three h3).symm.trans he)
  · have hb := active_card_le (h := 3) (V := Core.signSpan V) (by norm_num; exact hm')
    have he' : active (Core.signSpan V) = univ := by
      apply eq_univ_of_forall
      intro i
      exact mem_active.mpr (fun h => mem_active.mp (ha.symm ▸ mem_univ i) (hs h))
    rw [he',card_univ,Fintype.card_fin,hc] at hb
    have h' : s ≤ 3 * 2 := hb.trans (Nat.mul_le_mul_left _ half_length)
    omega

end FiniteMath.Boundary.Classes
end
