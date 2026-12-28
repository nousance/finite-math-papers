module

public import Review.LostMoveProof.Separate

@[expose] public section

/-!
# Mass across a separation, and a plan for the truncated distance
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostMove
open LostSample LostTypes LostRisk LostStable

variable {ι κ : Type*} [Fintype ι] {c : ι → κ}

/-- The distance in units of n^(-1/2), cut off at 1. -/
def short {G : Subgroup (Equiv.Perm ι)} (n : ℕ) (s t : Types G) : ℝ := min 1 (√n * typeDist G s t)

section
variable {G : Subgroup (Equiv.Perm ι)} (n : ℕ)
theorem short_nonneg (s t : Types G) : 0 ≤ short n s t :=
  le_min zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (typeDist_nonneg _ _))
theorem short_self (s : Types G) : short n s s = 0 := by simp [short, typeDist_self]
theorem short_comm (s t : Types G) : short n s t = short n t s := by rw [short, short, typeDist_comm]
theorem short_triangle (s t u : Types G) : short n s u ≤ short n s t + short n t u := by
  have h := mul_le_mul_of_nonneg_left (typeDist_triangle s t u) (Real.sqrt_nonneg (n:ℝ))
  have a := mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (typeDist_nonneg s t)
  have b := mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (typeDist_nonneg t u)
  unfold short
  rcases le_total 1 (√n * typeDist _ s t) with h1 | h1
  · rw [min_eq_left h1]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one b))
  · rcases le_total 1 (√n * typeDist _ t u) with h2 | h2
    · rw [min_eq_left h2]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min zero_le_one a))
    · rw [min_eq_right h1, min_eq_right h2]
      exact (min_le_right _ _).trans (by linarith)
end

theorem root_ge {n L : ℕ} (hL : 0 < L) (hn : L ≤ n) : √(n:ℝ) ≤ √(2*L) * √((n/L : ℕ):ℝ) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have h1 := Nat.div_pos hn hL
  have h2 := Nat.div_add_mod n L
  have h3 := Nat.mod_lt n hL
  have : n ≤ 2 * L * (n/L) := by nlinarith
  exact_mod_cast this

/-- Mass moved across a gap. -/
theorem cut_mass (c : ι → κ) (hb : 0 < LostLabels.largest c) {h : ℕ} (hh : 1 ≤ h) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ), LostLabels.largest c * (2*h-1) ≤ n →
    ∀ (μ ν : Measure (Types (LostLabels.renamings c))) (_ : IsProbabilityMeasure μ)
      (_ : IsProbabilityMeasure ν) (S A : Finset (Types (LostLabels.renamings c))),
      S.card ≤ 2*h → (∀ᵐ x ∂μ, x ∈ S) → (∀ᵐ x ∂ν, x ∈ S) → A ⊆ S →
      ∀ s : ℝ, 0 < s → s ≤ 1 → (∀ a ∈ A, ∀ x ∈ S \ A, s ≤ short n a x) →
        |∑ a ∈ A, (μ.real {a} - ν.real {a})| ≤
          C * discrepancy _ n (law μ n) (law ν n) / s^(LostLabels.largest c * (2*h-1)) := by
  obtain ⟨C₀, C0, hC⟩ := twisted_words c (2*h-1)
  set b := LostLabels.largest c with hbdef
  set L := b*(2*h-1) with hL
  have L0 : 0 < L := Nat.mul_pos hb (by omega)
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  let r : ℕ := 2*h*Fintype.card ι
  -- constant relating the truncated distance to the coordinates
  let B : ℝ := √(2*L) * (64 * (r * Fintype.card ι) * b) + 1
  have B1 : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have B0 : 0 < B := by linarith
  refine ⟨(5*B^b)^(2*h-1) * (C₀ * 2^L), by positivity,
    fun n hn μ ν pμ pν S A cS hμ hν hA s s0 s1 cross => ?_⟩
  have sing := singletons (block_separates (c := c) hb)
  have K1 : 1 ≤ n/L := Nat.div_pos hn L0
  obtain ⟨F, mono, box', vis⟩ := visible hb K1 S (r := r) (Nat.mul_le_mul_right _ cS)
  have box (B) : 0 ≤ F B ∧ F B ≤ 1 := ⟨(box' B).1, (box' B).2.trans (by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with z | z
    · simp [z]
    · exact div_le_one_of_le₀ (by exact_mod_cast z) (Nat.cast_nonneg _))⟩
  set e := twisted c (response (n/L) F) (response_continuous _ _) with he
  set g := (s/B)^b with hg
  have q0 : 0 < s/B := by positivity
  have q1 : s/B ≤ 1 := by rw [div_le_one B0]; linarith
  have g0 : 0 < g := by positivity
  have g1 : g ≤ 1 := pow_le_one₀ q0.le q1
  have L2 : 1 ≤ √(2*(L:ℝ)) := by
    rw [Real.one_le_sqrt]
    have : (1:ℝ) ≤ L := by exact_mod_cast L0
    linarith
  have sep (a) (ha : a ∈ A) (x) (hx : x ∈ S \ A) : g ≤ LostStable.far e a x := by
    have h1 := cross a ha x hx
    have h2 := vis a (hA ha) x (Finset.mem_sdiff.mp hx).1
    set E := (LostStable.far e a x)^(1/(b:ℝ)) with hE
    have E0 : 0 ≤ E := Real.rpow_nonneg (LostStable.far_nonneg _ _) _
    have h3 : short n a x ≤ √(2*L) * min 1 (√((n/L : ℕ):ℝ) * typeDist _ a x) := by
      rcases le_total 1 (√((n/L : ℕ):ℝ) * typeDist _ a x) with k | k
      · rw [min_eq_left k, mul_one]
        exact (min_le_left _ _).trans L2
      · rw [min_eq_right k, ← mul_assoc]
        exact (min_le_right _ _).trans
          (mul_le_mul_of_nonneg_right (root_ge L0 hn) (typeDist_nonneg _ _))
    have h4 : s ≤ B * E := by
      have := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (2*(L:ℝ)))
      have e' : B * E = √(2*L) * (64 * (r * Fintype.card ι) * b * E) + E := by simp only [B]; ring
      rw [e']
      linarith
    have h5 : s/B ≤ E := by rw [div_le_iff₀ B0, mul_comm]; exact h4
    calc g ≤ E^b := pow_le_pow_left₀ q0.le h5 b
      _ = _ := by
        rw [hE, ← Real.rpow_natCast, ← Real.rpow_mul (LostStable.far_nonneg _ _),
          one_div_mul_cancel b0.ne', Real.rpow_one]
  have box1 (i) (t : Types (LostLabels.renamings c)) : |e i t| ≤ 1 := by
    obtain ⟨p, rfl⟩ := typeOf_surjective _ t
    rw [he, twisted, twist_apply, blockPoly_eval]
    have f0 (i : ι) := (response_mem (n/L) box (simplex_le_one p i)).1
    have f1 (i : ι) := response_le (n/L) (fun B => (box' B).2) (simplex_le_one p i)
    obtain ⟨h0, h1⟩ := esymm_bound (LostLabels.block c i.1) (fun i => response (n/L) F (p.1 i)) f0 (i.2+1)
    rw [abs_of_nonneg h0]
    refine h1.trans (pow_le_one₀ (Finset.sum_nonneg fun i _ => f0 i) ?_)
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => f1 i).trans ?_
    rw [nsmul_eq_mul, mul_one_div]
    exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (Nat.cast_nonneg _)
  obtain ⟨P, tP, vP⟩ := LostStable.cut g0 g1 box1 _ A.toList (S \ A).toList rfl
    fun a ha x hx => sep a (Finset.mem_toList.mp ha) x (Finset.mem_toList.mp hx)
  have len : A.toList.length + (S \ A).toList.length = S.card := by
    rw [Finset.length_toList, Finset.length_toList, Finset.card_sdiff_of_subset hA]
    have := Finset.card_le_card hA
    omega
  rw [len] at tP
  have zero (L : List (Types (LostLabels.renamings c))) (x) (hx : x ∈ L) :
      (L.map fun a => LostStable.far e x a / g).prod = 0 := by
    refine List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, ?_⟩)
    simp [LostStable.far]
  have PA (x) (hx : x ∈ A) : P x = 1 := by
    have := (vP x).1
    rw [zero _ x (Finset.mem_toList.mpr hx), zero_mul, mul_zero] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  have PB (x) (hx : x ∈ S \ A) : P x = 0 := by
    have := (vP x).2
    rw [zero _ x (Finset.mem_toList.mpr hx), mul_zero, mul_zero] at this
    exact abs_nonpos_iff.mp this
  have ΛP : difference μ ν P = ∑ a ∈ A, (μ.real {a} - ν.real {a}) := by
    change ∫ t, P t ∂μ - ∫ t, P t ∂ν = _
    rw [LostPrinciple.integral_atoms hμ, LostPrinciple.integral_atoms hν, ← Finset.sum_sub_distrib,
      ← Finset.sum_sdiff hA, Finset.sum_eq_zero fun x hx => by rw [PB x hx]; ring, zero_add]
    exact Finset.sum_congr rfl fun x hx => by rw [PA x hx]; ring
  set D := discrepancy _ n (law μ n) (law ν n) with hD
  have D0 : 0 ≤ 2^L * D := (abs_nonneg _).trans (discrepancy_ge L0 hn (law μ n) (law ν n) fun _ _ => 0)
  have b1 := tP (difference μ ν) (C₀ * (2^L * D)) fun w hw =>
    hC n L L0 hn le_rfl F mono box μ ν pμ pν w (hw.trans (by omega))
  rw [ΛP] at b1
  have five : 1 ≤ 5/g := by rw [le_div_iff₀ g0]; linarith
  have b2 : (5/g)^(S.card-1) ≤ (5*B^b)^(2*h-1) / s^L := by
    refine (pow_le_pow_right₀ five (by omega : S.card-1 ≤ 2*h-1)).trans (le_of_eq ?_)
    rw [hL, pow_mul, ← div_pow, hg, div_pow s]
    congr 1
    field_simp
  refine (b1.trans (mul_le_mul_of_nonneg_right b2 (mul_nonneg C0 D0))).trans (le_of_eq ?_)
  ring

end LostMove
