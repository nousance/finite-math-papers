module

public import Review.ExpansionProof.CompressLaw
public import Review.RareZero.Multivariate.Diffuse
public import Review.RareZero.Multivariate.Coordinate
public import Review.RareZero.Compressible.TailSmallBall

@[expose] public section

noncomputable section
namespace FiniteMath.Review.Compression

open Finset Tikhomirov _root_.RareZero
open scoped Classical
open ExpansionInput

variable {ρ δ T : ℝ} {m l : ℕ}

open NearFair.Compressible
open Tikhomirov.Compressible

/-- The scalar bound needed for tests against a prescribed vector of centers. -/
def Small (ρ δ : ℝ) (u : Fin m → ℝ) (r p : ℝ) : Prop :=
  ∀ z : ℝ, prob (vec ρ δ m) (fun v => |ternarySum u v - z| ≤ r) ≤ p

theorem entry_upper (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/4) (hδ : |δ| ≤ 1/2)
    (a : Option Bool) : entry ρ δ a ≤ 1/2 + |δ| := by
  have h := abs_le.mp hδ
  cases a with
  | none => change ρ ≤ _; linarith [abs_nonneg δ]
  | some a =>
    cases a <;> simp only [entry] <;>
      exact (mul_le_of_le_one_left (by linarith) (by linarith)).trans
        (by linarith [le_abs_self δ, neg_le_abs δ])

theorem small_of_pivot (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/4) (hδ : |δ| ≤ 1/2)
    (u : Fin m → ℝ) (i : Fin m) {r : ℝ} (hi : 2*r < |u i|) :
    Small ρ δ u r (1/2 + |δ|) := by
  intro z
  let G := fun v => |ternarySum u v - z| ≤ r
  let H := fun _ : Fin m → Option Bool => True
  have hl := law_entry hρ (by linarith) hδ
  have hb : 0 ≤ 1/2 + |δ| := by positivity
  have htest := NearFair.prob_piW_and_le_of_unique_coordinate
    (fun _ : Fin m => entry ρ δ) (fun _ => hl) i H G hb
    (entry_upper hρ hρ' hδ) (fun _ _ => Iff.rfl)
    (Multivariate.ternary_interval_unique_update hi u i le_rfl z)
  have hl' := law_vec hρ (by linarith) hδ m
  exact (prob_mono hl'.nonneg (fun _ h => And.intro trivial h)).trans
    (htest.trans (mul_le_of_le_one_right hb (hl'.prob_le_one H)))

theorem small_of_diffuse (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/4) (hT : m * δ^2 ≤ T)
    (u : Fin m → ℝ) (S : Finset (Fin m)) {τ R r p : ℝ}
    (hτ : 0 < τ) (hR : 0 < R) (hr : r ≤ 2*R) (hp : 0 < p)
    (hsize : 64 * R * Real.exp (4*T) ≤ p^2 * τ)
    (hsmall : ∀ i, |restrictTo S u i| ≤ R) (hu : τ ≤ l2norm (restrictTo S u)) :
    Small ρ δ u r p := by
  intro z
  have hρ1 : ρ ≤ 1 := by linarith
  let E := fun v => |ternarySum u v - z| ≤ r
  have hn := prob_nonneg (isLaw_ternaryVec hρ hρ1 (Fin m)).nonneg E
  have hlev : prob (ternaryVec ρ (Fin m)) E ≤ ternaryLevy ρ (restrictTo S u) r :=
    (prob_le_levy _ (ternarySum u) r z).trans
      (RareZero.Compressible.ternaryLevy_le_restrict hρ hρ1 u S r)
  have hb := (mul_le_mul hlev hu hτ.le (hn.trans hlev)).trans
    (Multivariate.ternaryLevy_mul_norm_le hρ hρ' _ hR hr hsmall)
  refine le_of_sq_le_sq ?_ hp.le
  refine (vec_comparison hρ hρ1 hT E).trans ?_
  apply le_of_mul_le_mul_right _ hτ
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans hsize

/-- A fixed interval radius gives the sharp upper base on any near-unit direction. -/
theorem head_radius (T : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ m : ℕ, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ 1/4 → |δ| ≤ 1/2 →
      m * δ^2 ≤ T → ∀ u : Fin m → ℝ, 1/2 ≤ l2norm u →
      Small ρ δ u r (1/2 + |δ|) := by
  let R := 1 / (512 * Real.exp (4*T))
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R/2, by positivity, ?_⟩
  intro m ρ δ hρ hρ' hδ ht u hu
  by_cases hpiv : ∃ i, R < |u i|
  · obtain ⟨i, hi⟩ := hpiv
    exact small_of_pivot hρ hρ' hδ u i (by linarith)
  push Not at hpiv
  have he : restrictTo univ u = u := by ext i; simp [restrictTo]
  refine small_of_diffuse hρ hρ' ht u univ (by norm_num : (0 : ℝ) < 1/2)
    hR (by linarith) (by positivity) ?_ (by rw [he]; exact hpiv) (by rwa [he])
  have he' : 64 * R * Real.exp (4*T) = 1/8 := by unfold R; field_simp; ring
  rw [he']
  nlinarith [abs_nonneg δ, sq_nonneg |δ|]

theorem large_card (u : Fin m → ℝ) (hu : l2norm u ≤ 2) {r : ℝ} (hr : 0 < r) :
    (univ.filter (fun i => r < |u i|)).card ≤ ⌈4 / r^2⌉₊ := by
  let I := univ.filter (fun i => r < |u i|)
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil (4 / r^2))
  rw [le_div_iff₀ (by positivity)]
  have he : l2norm u ^ 2 = ∑ i, u i ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  calc
    (I.card : ℝ) * r ^ 2 = ∑ _i ∈ I, r ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ I, u i ^ 2 := sum_le_sum fun i hi => by
      rw [← sq_abs (u i)]
      exact pow_le_pow_left₀ hr.le (mem_filter.mp hi).2.le _
    _ ≤ ∑ i, u i ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => sq_nonneg _)
    _ ≤ 4 := by rw [← he]; nlinarith [show 0 ≤ l2norm u from Real.sqrt_nonneg _]

/-- A direction whose interval bound fails is near a bounded coordinate set.
The bound on that set is fixed before the dimensions or the law. -/
theorem diffuse_radius (T : ℝ) {τ p : ℝ} (hτ : 0 < τ) (hp : 0 < p) :
    ∃ r : ℝ, ∃ H : ℕ, 0 < r ∧
      ∀ m : ℕ, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ 1/4 → m * δ^2 ≤ T →
      ∀ u : Fin m → ℝ, l2norm u ≤ 2 →
        Small ρ δ u r p ∨ ∃ I : Finset (Fin m), I.card ≤ H ∧
          l2norm (u - restrictTo I u) ≤ τ := by
  let r := p^2 * τ / (64 * Real.exp (4*T))
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r, ⌈4 / r^2⌉₊, hr, ?_⟩
  intro m ρ δ hρ hρ' ht u hu
  let I := univ.filter (fun i => r < |u i|)
  by_cases hnear : l2norm (u - restrictTo I u) ≤ τ
  · exact Or.inr ⟨I, large_card u hu hr, hnear⟩
  have he : restrictTo (univ \ I) u = u - restrictTo I u := by
    ext i
    by_cases hi : i ∈ I <;> simp [restrictTo, hi]
  refine Or.inl (small_of_diffuse hρ hρ' ht u (univ \ I) hτ hr (by linarith) hp ?_ ?_
    (by rw [he]; exact (not_le.mp hnear).le))
  · unfold r
    exact le_of_eq (by field_simp)
  · intro i
    by_cases hi : i ∈ I
    · simp [restrictTo, hi, hr.le]
    · have hnot : |u i| ≤ r := by simpa [I] using hi
      simpa [restrictTo, hi] using hnot

end FiniteMath.Review.Compression
end
