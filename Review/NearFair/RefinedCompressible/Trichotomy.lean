module

public import Review.NearFair.RefinedCompressible.SmallBall

@[expose] public section

/-! # The finite scale trichotomy used at the second and third scales -/

namespace NearFair.RefinedCompressible

open Finset Tikhomirov Compressible TailSmallBall

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def scaleLambda (K : ℝ) : ℝ := 1 / (20 * K)
def scaleOmega (K : ℝ) : ℝ := scaleLambda K / 144
def scaleNu (K : ℝ) (M : ℕ) : ℝ := scaleLambda K * scaleOmega K ^ M / (1000 * K)
def scaleLarge (τ : ℝ) (y : ι → ℝ) : Finset ι := univ.filter fun i => τ ≤ |y i|

def ScaleA (M : ℕ) (K : ℝ) (y : ι → ℝ) : Prop :=
  M ≤ (scaleLarge (scaleOmega K ^ M) y).card

def ScaleB (M : ℕ) (K : ℝ) (y : ι → ℝ) : Prop :=
  ∃ i < M, (scaleLarge (scaleOmega K ^ i) y).card =
      (scaleLarge (scaleOmega K ^ (i + 1)) y).card ∧
    l2norm (restrictTo (scaleLarge (scaleOmega K ^ i) y)ᶜ y) >
      scaleLambda K * scaleOmega K ^ i

def ScaleC (M : ℕ) (K : ℝ) (y : ι → ℝ) : Prop :=
  ∃ S : Finset ι, S.Nonempty ∧ S.card < M ∧ ∃ τ : ℝ, 0 < τ ∧
    (∀ i ∈ S, τ ≤ |y i|) ∧ l2norm (restrictTo Sᶜ y) ≤ scaleLambda K * τ

theorem scale_parameters {K : ℝ} (hK : 64 ≤ K) :
    0 < scaleLambda K ∧ scaleLambda K < 1 ∧ 0 < scaleOmega K ∧ scaleOmega K ≤ 1 := by
  have hK0 : 0 < K := by linarith
  have hlambda0 : 0 < scaleLambda K := by unfold scaleLambda; positivity
  have hlambda1 : scaleLambda K < 1 := by
    unfold scaleLambda
    apply (div_lt_one (by positivity)).mpr
    linarith
  refine ⟨hlambda0, hlambda1, ?_, ?_⟩
  · unfold scaleOmega
    positivity
  · unfold scaleOmega
    linarith

theorem scaleNu_pos {K : ℝ} (hK : 64 ≤ K) (M : ℕ) : 0 < scaleNu K M := by
  obtain ⟨hlambda, _, hω, _⟩ := scale_parameters hK
  unfold scaleNu
  have hK0 : 0 < K := by linarith
  positivity

omit [DecidableEq ι] in
theorem scaleLarge_subset {a b : ℝ} (hab : a ≤ b) (y : ι → ℝ) :
    scaleLarge b y ⊆ scaleLarge a y := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, hab.trans (mem_filter.mp hi).2⟩

omit [DecidableEq ι] in
theorem scaleLarge_mono {K : ℝ} (hK : 64 ≤ K) (y : ι → ℝ) :
    Monotone (fun i : ℕ => scaleLarge (scaleOmega K ^ i) y) := by
  intro i j hij
  obtain ⟨_, _, hω, hω1⟩ := scale_parameters hK
  exact scaleLarge_subset (pow_le_pow_of_le_one hω.le hω1 hij) y

theorem exists_scale_plateau (M : ℕ) (f : ℕ → ℕ) (hf : Monotone f) (hM : f M < M) :
    ∃ i < M, f i = f (i + 1) := by
  by_contra hn
  push Not at hn
  have hbound : ∀ i : ℕ, i ≤ M → i ≤ f i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have hpre := ih (show i ≤ M by omega)
      have hmono := hf (show i ≤ i + 1 by omega)
      have hne := hn i (show i < M by omega)
      omega
  have h := hbound M le_rfl
  omega

/-- The trichotomy follows from a plateau among the nested large-coordinate sets.
It is deterministic and applies in every finite dimension. -/
theorem scale_trichotomy {K : ℝ} (hK : 64 ≤ K) (M : ℕ)
    (y : ι → ℝ) (hy : l2norm y = 1) : ScaleA M K y ∨ ScaleB M K y ∨ ScaleC M K y := by
  by_cases hA : ScaleA M K y
  · exact Or.inl hA
  · have hM : (scaleLarge (scaleOmega K ^ M) y).card < M := by
      unfold ScaleA at hA
      omega
    have hmono := scaleLarge_mono hK y
    obtain ⟨i, hi, he⟩ := exists_scale_plateau M
      (fun i => (scaleLarge (scaleOmega K ^ i) y).card)
      (fun a b hab => card_le_card (hmono hab)) hM
    by_cases htail : scaleLambda K * scaleOmega K ^ i <
        l2norm (restrictTo (scaleLarge (scaleOmega K ^ i) y)ᶜ y)
    · exact Or.inr (Or.inl ⟨i, hi, he, htail⟩)
    · obtain ⟨hlambda, hlambda1, hω, hω1⟩ := scale_parameters hK
      have hτ0 : 0 < scaleOmega K ^ i := pow_pos hω i
      have hτ1 : scaleOmega K ^ i ≤ 1 := pow_le_one₀ hω.le hω1
      have htail' := le_of_not_gt htail
      have hS : (scaleLarge (scaleOmega K ^ i) y).Nonempty := by
        by_contra hn
        have hempty : scaleLarge (scaleOmega K ^ i) y = ∅ := not_nonempty_iff_eq_empty.mp hn
        have hy' : restrictTo (scaleLarge (scaleOmega K ^ i) y)ᶜ y = y := by
          funext j
          simp [hempty, restrictTo]
        rw [hy', hy] at htail'
        have h := mul_le_mul_of_nonneg_left hτ1 hlambda.le
        linarith
      refine Or.inr (Or.inr ⟨scaleLarge (scaleOmega K ^ i) y, hS,
        (card_le_card (hmono hi.le)).trans_lt hM, scaleOmega K ^ i, hτ0, ?_, htail'⟩)
      intro j hj
      exact (mem_filter.mp hj).2

theorem scale_tail_coordinates {K : ℝ} (hK : 64 ≤ K) (i : ℕ) (y : ι → ℝ)
    (he : (scaleLarge (scaleOmega K ^ i) y).card =
      (scaleLarge (scaleOmega K ^ (i + 1)) y).card) :
    ∀ j ∈ (scaleLarge (scaleOmega K ^ i) y)ᶜ,
      |y j| ≤ (scaleLambda K * scaleOmega K ^ i) / 144 := by
  have hset : scaleLarge (scaleOmega K ^ i) y = scaleLarge (scaleOmega K ^ (i + 1)) y :=
    eq_of_subset_of_card_le (scaleLarge_mono hK y (by omega)) he.ge
  intro j hj
  have hnot := mem_compl.mp hj
  rw [hset] at hnot
  have hlt : |y j| < scaleOmega K ^ (i + 1) := by
    simpa only [scaleLarge, mem_filter, mem_univ, true_and, not_le] using hnot
  have heq : scaleOmega K ^ (i + 1) = (scaleLambda K * scaleOmega K ^ i) / 144 := by
    rw [pow_succ, scaleOmega]
    ring
  exact (hlt.trans_eq heq).le

theorem scaleNu_le_tail {K : ℝ} (hK : 64 ≤ K) {i M : ℕ} (hi : i ≤ M) :
    scaleNu K M ≤ (scaleLambda K * scaleOmega K ^ i) / (1000 * K) := by
  obtain ⟨hlambda, _, hω, hω1⟩ := scale_parameters hK
  unfold scaleNu
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hω.le hω1 hi) hlambda.le) (by linarith)

theorem scaleNu_head_separation {K : ℝ} (hK : 64 ≤ K) (M : ℕ) :
    (22 * K + 2) * scaleNu K M < scaleOmega K ^ M := by
  obtain ⟨hlambda, hlambda1, hω, _⟩ := scale_parameters hK
  have hK0 : 0 < K := by linarith
  have hτ0 := pow_pos hω M
  have hcoeff : (22 * K + 2) * scaleLambda K < 1000 * K := by
    have h := mul_lt_mul_of_pos_left hlambda1 (show 0 < 22 * K + 2 by linarith)
    nlinarith
  unfold scaleNu
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (show 0 < 1000 * K by positivity)).mpr
  have h := mul_lt_mul_of_pos_right hcoeff hτ0
  nlinarith

theorem scaleB_small_ball {p K : ℝ} (hp0 : (99 : ℝ) / 200 ≤ p)
    (hp1 : p ≤ (101 : ℝ) / 200) (hK : 64 ≤ K) (M : ℕ)
    (y y' : ι → ℝ) (hB : ScaleB M K y) (hd : l2norm (y - y') ≤ 2 * scaleNu K M) :
    signLevy p y' (22 * K * scaleNu K M) ≤ 1 / 4 := by
  obtain ⟨i, hi, he, htail⟩ := hB
  obtain ⟨hlambda, _, hω, _⟩ := scale_parameters hK
  exact scale_typeB_net_point hp0 hp1 (by linarith) (mul_pos hlambda (pow_pos hω i))
    (scaleNu_pos hK M).le (scaleNu_le_tail hK hi.le) y y'
    (scaleLarge (scaleOmega K ^ i) y)ᶜ hd (scale_tail_coordinates hK i y he) htail.le

theorem scaleA_small_ball {p K : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK : 64 ≤ K) {M : ℕ} (hM : 0 < M) (y y' : ι → ℝ) (hA : ScaleA M K y)
    (hd : l2norm (y - y') ≤ 2 * scaleNu K M) :
    signLevy p y' (22 * K * scaleNu K M) ≤ (M.choose (M / 2) : ℝ) * max p (1 - p) ^ M := by
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hA
  have hn : S.Nonempty := card_pos.mp (hcard.symm ▸ hM)
  have h := scale_typeA_net_point hp0 hp1 (scaleNu_head_separation hK M) y y' S hn
    (fun i hi => (mem_filter.mp (hS hi)).2) hd
  simpa only [hcard] using h

end

end NearFair.RefinedCompressible
