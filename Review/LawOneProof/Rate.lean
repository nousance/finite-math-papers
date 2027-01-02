module

public import Review.LawOneProof.Specialization

/-! Absorb the polynomial factors and transfer the estimate back to
the original field. The only further estimate used here is an exponential
bound on exceptional rectangles in an integral alphabet. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper.SquareProof

open Matrix Finset Filter NumberField JSS.Sparse JSS.Moving JSS.Shannon
open scoped Classical Topology

variable {q n : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] {w : ι → ℝ}
  {A : ι → ℤ_[q]} {K : Type*} [Field K] [NumberField K] {c : ι → K}
  {F : Type*} [Field F] {a : ι → F}

def Rare (w : ι → ℝ) (R : (n : ℕ) → Matrix (Fin (n-1)) (Fin ((n-1)+1)) ι → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ p in moving w, mass p.1 (R p.2) ≤ (δ^2)^p.2

def RectEstimate (c : ι → K) (w : ι → ℝ) : Prop :=
  ∀ ρ : ℝ, 1 < ρ → Rare w (fun n => bad c (ρ^n))

theorem box_le (K : Type*) [Field K] [NumberField K] {C ρ : ℝ} (hC : 0 ≤ C)
    (hρ : 1 < ρ) (n : ℕ) :
    boxSize K C (ρ^n) n ≤
      ((4*C+3)^((2 * Fintype.card (K →+* ℂ))) * ((n:ℝ)+1)^((2 * Fintype.card (K →+* ℂ)))) *
        ((ρ^2)^((2 * Fintype.card (K →+* ℂ))))^n := by
  have hρn := one_le_pow₀ hρ.le (n := n)
  unfold boxSize
  let D := 2 * Fintype.card (K →+* ℂ)
  have e : ((ρ^2)^D)^n = (ρ^n * ρ^n)^D := by rw [← sq]; ring
  rw [e,← mul_pow (4*C+3),← mul_pow _ _ D]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [show 0 ≤ (n:ℝ) * (ρ^n)^2 by positivity,show 0 ≤ C * (ρ^n)^2 by positivity,
    one_le_pow₀ hρn (n := 2)]

theorem rates (law : Law w) (two : Two w)
    (a : ι → F) (D : ℕ) (hrect : RectEstimate c w) :
    ∃ ρ δ α : ℝ, 1 < ρ ∧ 0 < δ ∧ Real.exp (-entropy w) < α ∧
      max (α^2) (max (δ*α) ((ρ^2)^D * α^2)) < Exact.base a w 1 ∧
      ∀ᶠ p in moving w, mass p.1 (bad (n := p.2-1) c (ρ^p.2)) ≤ (δ^2)^p.2 := by
  let p := Real.exp (-entropy w)
  have hp : 0 < p := Real.exp_pos _
  have hp1 : p < 1 := exp_entropy_lt_one law two
  have hpM : p ≤ Exact.base a w 1 := by
    simpa only [base_zero law,Nat.sub_zero,pow_one,one_mul] using
      weak_gap (k := 1) law two a (Nat.zero_le _)
  have h2 : p^2 < Exact.base a w 1 := (by nlinarith : p^2 < p).trans_le hpM
  have hρ : ∀ᶠ ρ : ℝ in 𝓝[>] 1, (ρ^2)^D * p^2 < Exact.base a w 1 :=
    ((show Continuous (fun ρ : ℝ => (ρ^2)^D * p^2) by fun_prop).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually_lt_const (by simpa using h2)
  obtain ⟨ρ,hr,hρ⟩ := (hρ.and eventually_mem_nhdsWithin).exists
  obtain ⟨δ,hδ,hδ1,hR⟩ := hrect ρ hρ
  let f (x : ℝ) := max (x^2) (max (δ*x) ((ρ^2)^D * x^2))
  have hf : f p < Exact.base a w 1 :=
    max_lt h2 (max_lt ((mul_lt_of_lt_one_left hp hδ1).trans_le hpM) hr)
  have hα : ∀ᶠ α : ℝ in 𝓝[>] p, f α < Exact.base a w 1 :=
    ((show Continuous f by unfold f; fun_prop).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually_lt_const hf
  obtain ⟨α,hα,hpα⟩ := (hα.and eventually_mem_nhdsWithin).exists
  exact ⟨ρ,δ,α,hρ,hδ,hpα,hα,hR⟩

theorem test_eventually (law : Law w) (two : Two w) (flat : Flat w)
    (hb : Function.Injective (fun i => PadicInt.toZMod (A i))) {α : ℝ}
    (hα : Real.exp (-entropy w) < α) :
    ∃ W₀ : ℕ, ∀ W ≥ W₀, ∀ᶠ p in moving w, TestBound p.1 A W p.2 ((α^2)^p.2) := by
  obtain ⟨δ,ε,hδ,hδα,hε,hexp⟩ := slack_entropy hα
  obtain ⟨W₀,h⟩ := extra_rows_flat (r := 1) law two flat hb hε one_pos 1
  refine ⟨W₀,fun W hW => ?_⟩
  filter_upwards [h W hW] with p hp
  intro U
  have h1 := hp (p.2+1) (by omega) le_rfl U
  rw [← mass_eq,hexp,show 1+(p.2+1-p.2) = 2 by omega] at h1
  exact h1.trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hδ.le hδα.le _) _)

theorem absorb {x y z t s β : ℝ} {D : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hxs : x ≤ s) (hys : y ≤ s) (hzs : z ≤ s)
    (hβ : s < β) :
    ∀ᶠ n : ℕ in atTop,
      2 * ((n:ℝ)+1)^1 * x^n + ((n:ℝ) * (2*y^n) + t * ((n:ℝ)+1)^D * z^n) ≤ β^n := by
  have hs := hx.trans hxs
  filter_upwards [polynomial_absorption hs hβ (C := 4+t) (by positivity) (D+1)] with n hn
  have h1 : (n:ℝ)+1 ≤ ((n:ℝ)+1)^(D+1) :=
    le_self_pow₀ (by simp) (by omega)
  have h2 : ((n:ℝ)+1)^D ≤ ((n:ℝ)+1)^(D+1) :=
    pow_le_pow_right₀ (by simp) (by omega)
  have hn' : (n:ℝ) ≤ ((n:ℝ)+1)^(D+1) := (by linarith : (n:ℝ) ≤ (n:ℝ)+1).trans h1
  rw [pow_one]
  calc
    _ ≤ 2 * ((n:ℝ)+1)^(D+1) * s^n + (((n:ℝ)+1)^(D+1) * (2*s^n) +
        t * ((n:ℝ)+1)^(D+1) * s^n) := by
      gcongr
    _ = (4+t) * ((n:ℝ)+1)^(D+1) * s^n := by ring
    _ ≤ _ := hn

theorem dense_one (law : Law w) (two : Two w) (flat : Flat w)
    (φ : K →+* ℚ_[q]) (hφ : ∀ i, φ (c i) = A i)
    (hb : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (hc : ∀ i, IsIntegral ℤ (c i))
    (hrank : ∀ m n (M : Matrix (Fin m) (Fin n) ι), (M.map c).rank ≤ (M.map a).rank)
    (hrect : RectEstimate c w) :
    DenseGap a 1 w (fun i => PadicInt.toZMod (A i)) := by
  let C := ∑ i, house (c i)
  have hC : 0 ≤ C := sum_nonneg fun _ _ => house_nonneg _
  have hA (i : ι) (σ : K →+* ℂ) : ‖σ (c i)‖ ≤ C :=
    (norm_embedding_le_house _ _).trans (single_le_sum (fun j _ => house_nonneg (c j)) (mem_univ i))
  let D := 2 * Fintype.card (K →+* ℂ)
  obtain ⟨ρ,δ,α,hρ,hδ,hα,hM,hR⟩ := rates law two a D hrect
  have ha := (Real.exp_pos _).trans hα
  have hp : 0 < ρ := zero_lt_one.trans hρ
  let s := max (α^2) (max (δ*α) ((ρ^2)^D * α^2))
  obtain ⟨β,hsβ,hβ⟩ := exists_between hM
  have hs : 0 < s := (pow_pos ha 2).trans_le (le_max_left _ _)
  obtain ⟨W₁,h₁⟩ := test_eventually law two flat hb hα
  obtain ⟨W₂,h₂⟩ := zero_case (A := A) law two flat hb (rank_embed φ hφ) hα 1
  have habs := absorb (D := D) (x := α^2) (y := δ*α) (z := (ρ^2)^D * α^2)
    (t := (4*C+3)^D) (by positivity) (by positivity) (by positivity) (by positivity)
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) hsβ
  refine ⟨β,hs.trans hsβ,hβ,max W₁ W₂,fun W hW => ?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_positive w),h₁ W ((le_max_left _ _).trans hW),
    h₂ W ((le_max_right _ _).trans hW),hR,tendsto_snd.eventually habs,
    tendsto_snd.eventually (eventually_ge_atTop 1)] with p hv h₁ h₂ hR hnum hn
  rcases p with ⟨v,_|n⟩
  · dsimp only at hn
    omega
  dsimp only at hv h₁ h₂ hR hnum ⊢
  have hcost : mass v (bad (n := n) c (ρ^(n+1))) * (α^2)^(n+1) ≤ ((δ*α)^(n+1))^2 := by
    refine (mul_le_mul_of_nonneg_right hR (by positivity)).trans_eq ?_
    simp only [mul_pow]
    ring
  have h3 := dense_cost hv.1 hv.2 φ hφ hc hC hA h₁ (by positivity) hcost
  have h4 := mul_le_mul_of_nonneg_right (box_le K hC hρ (n+1)) (pow_nonneg (sq_nonneg α) (n+1))
  rw [mul_assoc _ (((ρ^2)^D)^(n+1)),← mul_pow ((ρ^2)^D) (α^2)] at h4
  refine le_trans ?_ hnum
  refine (mass_mono hv.1 ?_).trans ((mass_or_le hv.1 _ _).trans
    (add_le_add h₂ (h3.trans (add_le_add le_rfl h4))))
  intro X hX
  have h : (X.map c).rank + 1 ≤ n+1 :=
    (Nat.add_le_add_right (hrank _ _ X) 1).trans hX.2.2.1
  by_cases hm : Minor (n+1-1) (X.map c)
  · exact Or.inl ⟨hX.1,hX.2.1,h,hm⟩
  · exact Or.inr ⟨hX.1,hX.2.1,h,hm⟩

universe u

theorem uniform_one {F : Type u} [Field F] [Algebra ℚ F] {a : ι → F}
    (ha : Function.Injective a) {η : ℝ} (hη : 0 < η)
    (hrect : ∀ (K : Type u) [Field K] [NumberField K] (c : ι → K),
      Function.Injective c → (∀ i, IsIntegral ℤ (c i)) →
      ∀ w ∈ laws ι η, Flat w → RectEstimate c w) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ laws ι η,
      Both a v 1 n (2 * (Exact.base a v 1 ^ n * Real.exp (-γ * n))) := by
  obtain ⟨K,hK,hK',c,hc,hI,hz,hm,hrank⟩ := integral_image a ha
  obtain ⟨q,hq,hcard,A,φ,hφ,hb,ref⟩ := padic_image c hc
  have ref' : SameProducts a (fun i => PadicInt.toZMod (A i)) :=
    ⟨fun i => (ref.zero i).trans (hz i),fun i j l m => (ref.prod i j l m).trans (hm i j l m)⟩
  refine uniform_of_flat ha one_pos hη ?_
  intro v hv hf
  have ht := laws_two hη hv
  exact gap_of_dense (A := A) hv.1 ht ha one_pos hcard hb ref'
    (fun m n X => (rank_embed φ hφ m n X).trans (hrank m n X))
    (dense_one hv.1 ht hf φ hφ hb hI hrank (hrect K c hc hI v hv hf))

end JSS.Proper.SquareProof
