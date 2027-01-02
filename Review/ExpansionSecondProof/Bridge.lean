module

public import Review.ExpansionSecondProof.SplitOrder
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.LiminfLimsup

@[expose] public section

/-! # Samples with three letters -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Filter Topology Matrix
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight)

variable {m N : ℕ}

/-- The masses of 0, 1 and −1. -/
def entry3 (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]
def letter3 : Fin 3 → ℤ := ![0, 1, -1]
def mat3 (X : Fin N → Fin m → Fin 3) : Matrix (Fin m) (Fin N) ℤ := of fun i j => letter3 (X j i)
/-- The probability of an event on an array of columns. -/
def prob3 (m N : ℕ) (ρ δ : ℝ) (E : (Fin N → Fin m → Fin 3) → Prop) : ℝ :=
  ∑ X, if E X then ∏ j, ∏ i, entry3 ρ δ (X j i) else 0

/-- The three letters among five. -/
def emb : Fin 3 → Fin 5 := ![0, 1, 2]

theorem emb_injective : Function.Injective emb := by decide

theorem val_emb (a : Fin 3) : val (emb a) = letter3 a := by
  fin_cases a <;> simp [val, emb, letter3]

theorem orig_emb (ρ δ : ℝ) (a : Fin 3) : orig ρ δ (emb a) = entry3 ρ δ a := by
  fin_cases a <;> simp [orig, emb, entry3]

def embA (X : Fin N → Fin m → Fin 3) : Fin N → Fin m → Fin 5 := fun j i => emb (X j i)

theorem mat_embA (X : Fin N → Fin m → Fin 3) : matZ (tr (embA X)) = mat3 X := by
  ext i j
  exact val_emb _

theorem prob3_le_mass {ρ δ : ℝ} (hl : Law (orig ρ δ)) (E : (Fin N → Fin m → Fin 3) → Prop)
    (F : (Fin N → Fin m → Fin 5) → Prop) (h : ∀ X, E X → F (embA X)) :
    prob3 m N ρ δ E ≤ mass (weight fun _ : Fin N => origCol ρ δ m) F := by
  have hlaw := Law.weight (ι := Fin N) fun _ => Law.weight (ι := Fin m) fun _ => hl
  have hinj : Function.Injective (embA : (Fin N → Fin m → Fin 3) → _) := by
    intro X Y hXY
    funext j i
    exact emb_injective (congrFun (congrFun hXY j) i)
  have hw (X : Fin N → Fin m → Fin 3) : ∏ j, ∏ i, entry3 ρ δ (X j i) =
      weight (fun _ : Fin N => origCol ρ δ m) (embA X) := by
    unfold origCol weight
    exact prod_congr rfl fun j _ => prod_congr rfl fun i _ => (orig_emb ρ δ _).symm
  unfold prob3 mass
  calc _ ≤ ∑ X : Fin N → Fin m → Fin 3, (if F (embA X) then
          weight (fun _ : Fin N => origCol ρ δ m) (embA X) else 0) := by
        refine sum_le_sum fun X _ => ?_
        rw [hw]
        by_cases hX : E X
        · rw [ite_eq_left hX, ite_eq_left (h X hX)]
        · rw [ite_eq_right hX]
          split
          · exact hlaw.nonneg _
          · exact le_rfl
    _ = ∑ x ∈ univ.image (embA : (Fin N → Fin m → Fin 3) → _), (if F x then
          weight (fun _ : Fin N => origCol ρ δ m) x else 0) :=
        (sum_image (f := fun x => if F x then weight (fun _ : Fin N => origCol ρ δ m) x else 0)
          fun a _ b _ h => hinj h).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => by
        split
        · exact hlaw.nonneg _
        · exact le_rfl

theorem prob3_nonneg {ρ δ : ℝ} (hl : Law (orig ρ δ)) (E : (Fin N → Fin m → Fin 3) → Prop) :
    0 ≤ prob3 m N ρ δ E :=
  sum_nonneg fun X _ => by
    split
    · exact prod_nonneg fun j _ => prod_nonneg fun i _ => by rw [← orig_emb]; exact hl.nonneg _
    · exact le_rfl

theorem prob3_le_one {ρ δ : ℝ} (hl : Law (orig ρ δ)) (E : (Fin N → Fin m → Fin 3) → Prop) :
    prob3 m N ρ δ E ≤ 1 :=
  (prob3_le_mass hl E (fun _ => True) fun _ _ => trivial).trans
    (mass_le_one (Law.weight fun _ => Law.weight fun _ => hl) _)

/-- Real rank m means that the rows are independent, also over the rationals. -/
theorem full_of_rank {A : Matrix (Fin m) (Fin N) ℤ} (h : (A.map ((↑) : ℤ → ℝ)).rank = m) :
    FiniteMath.Boundary.full A := by
  have hli : LinearIndependent ℝ (A.map ((↑) : ℤ → ℝ)).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    rw [← finrank_span_range_row] at h
    exact h.symm
  have hinj := Matrix.vecMul_injective_iff.mpr hli
  intro u u' huu
  have h₁ : (fun i => (u i : ℝ)) = fun i => (u' i : ℝ) := by
    apply hinj
    funext j
    have := congrArg ((↑) : ℚ → ℝ) (congrFun huu j)
    simpa [vecMul, dotProduct] using this
  funext i
  exact_mod_cast congrFun h₁ i

/-- The least common denominator. -/
def denom3 (A : Matrix (Fin m) (Fin N) ℤ) : ℕ :=
  sInf {h : ℕ | 0 < h ∧ ∀ i : Fin m, ∃ u : Fin N → ℤ, A *ᵥ u = Pi.single i (h : ℤ)}

theorem largeExponent_of_denom {A : Matrix (Fin m) (Fin N) ℤ} {κ : ℝ}
    (h : (A.map ((↑) : ℤ → ℝ)).rank = m) (hE : Real.exp (κ * m) ≤ denom3 A) :
    FiniteMath.Boundary.largeExponent κ A := by
  refine ⟨full_of_rank h, fun h hh hc => hE.trans ?_⟩
  exact_mod_cast Nat.sInf_le (show h ∈ {h : ℕ | 0 < h ∧ ∀ i : Fin m,
    ∃ u : Fin N → ℤ, A *ᵥ u = Pi.single i (h : ℤ)} from ⟨hh, hc⟩)

/-- The denominator bound for samples of three letters. -/
theorem denominator_window {η : ℝ} (hη : 0 < η) : ∃ w > 0, ∀ᶠ m : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ →
    ρ ≤ w → |δ| ≤ w →
      prob3 m (m+1) ρ δ (fun X => ((mat3 X).map ((↑) : ℤ → ℝ)).rank = m ∧
        Real.exp (0.66 * m) ≤ denom3 (mat3 X)) ≤ Real.exp (-((cost - η) * m)) := by
  obtain ⟨w, hw, h⟩ := big_denominator hη
  refine ⟨min w (1/2), lt_min hw (by norm_num), ?_⟩
  filter_upwards [h] with m h ρ δ hρ hρ' hδ
  have hl : Law (orig ρ δ) := law_orig hρ (by linarith [hρ'.trans (min_le_right _ _)])
    (hδ.trans (min_le_right _ _))
  refine (prob3_le_mass hl _ BigDenominator fun X hX => ?_).trans
    (h ρ δ hρ (hρ'.trans (min_le_left _ _)) (hδ.trans (min_le_left _ _)))
  unfold BigDenominator
  rw [mat_embA]
  exact largeExponent_of_denom hX.1 hX.2

/-- The upper exponential base. -/
def base3 (a : ℕ → ℝ) : ℝ := limsup (fun n => a n ^ (1 / (n : ℝ))) atTop

/-- An eventual exponential bound for every larger base bounds the upper base. -/
theorem base3_le {a : ℕ → ℝ} {c : ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : ∀ η > 0, ∀ᶠ n : ℕ in atTop, a n ≤ Real.exp (-((c - η) * n))) :
    base3 a ≤ Real.exp (-c) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, Real.exp (-(c - η)) ≤ Real.exp (-c) + ε := by
    have hcont : Tendsto (fun η : ℝ => Real.exp (-(c - η))) (𝓝 0) (𝓝 (Real.exp (-(c - 0)))) :=
      (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).tendsto 0
    have h₁ : ∀ᶠ η in 𝓝 (0:ℝ), Real.exp (-(c - η)) < Real.exp (-c) + ε := by
      refine hcont.eventually (gt_mem_nhds ?_)
      rw [sub_zero]; linarith
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h₁
    refine ⟨r/2, by linarith, (hball ?_).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  refine le_trans ?_ hηε
  refine limsup_le_of_le ?_ ?_
  · exact isCoboundedUnder_le_of_le atTop (x := 0) fun n => Real.rpow_nonneg (ha n) _
  · filter_upwards [h η hη, eventually_gt_atTop 0] with n hn hn₀
    have hn₁ : (0:ℝ) < n := by exact_mod_cast hn₀
    calc a n ^ (1 / (n:ℝ)) ≤ Real.exp (-((c - η) * n)) ^ (1 / (n:ℝ)) :=
          Real.rpow_le_rpow (ha n) hn (by positivity)
      _ = _ := by rw [← Real.exp_mul]; congr 1; field_simp

/-- A sequence of laws with vanishing zero density and bounded nδ² enters every window. -/
theorem eventually_window {ρ δ : ℕ → ℝ} {T : ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hδ : ∀ n : ℕ, (n : ℝ) * δ n ^ 2 ≤ T) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ n in atTop, ρ n ≤ w ∧ |δ n| ≤ w := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (T / w^2)
  filter_upwards [hρ.eventually (ge_mem_nhds hw), eventually_gt_atTop n₀, eventually_gt_atTop 0]
    with n h₁ h₂ h₃
  refine ⟨h₁, ?_⟩
  have hn : (0:ℝ) < n := by exact_mod_cast h₃
  have h₄ : T / w^2 < n := hn₀.trans (by exact_mod_cast h₂)
  rw [div_lt_iff₀ (by positivity)] at h₄
  have h₅ : (n:ℝ) * δ n ^ 2 < n * w^2 := (hδ n).trans_lt h₄
  have h₆ : δ n ^ 2 < w ^ 2 := lt_of_mul_lt_mul_left h₅ hn.le
  exact (abs_lt_of_sq_lt_sq h₆ hw.le).le

/-- Theorem (denominator bound). -/
theorem denominator_base {ρ δ : ℕ → ℝ} {T : ℝ} (hρ₀ : ∀ n, 0 ≤ ρ n) (hρ₁ : ∀ n, ρ n ≤ 1)
    (hδ₁ : ∀ n, |δ n| ≤ 1/2)
    (hρ : Tendsto ρ atTop (𝓝 0)) (hδ : ∀ n : ℕ, (n : ℝ) * δ n ^ 2 ≤ T) (n : ℕ → ℕ) (J : ℕ)
    (hn : ∀ m, m ≤ n m + J) :
    base3 (fun m => prob3 m (m+1) (ρ (n m)) (δ (n m)) (fun X =>
      ((mat3 X).map ((↑) : ℤ → ℝ)).rank = m ∧ Real.exp (0.66 * m) ≤ denom3 (mat3 X))) ≤
        Real.exp (-cost) := by
  apply base3_le
  · exact fun m => prob3_nonneg (law_orig (hρ₀ _) (hρ₁ _) (hδ₁ _)) _
  · intro η hη
    obtain ⟨w, hw, h⟩ := denominator_window hη
    have hnt : Tendsto n atTop atTop := by
      apply tendsto_atTop_mono (f := fun m => m - J) fun m => by have := hn m; omega
      exact tendsto_sub_atTop_nat J
    filter_upwards [h, hnt.eventually (eventually_window hρ hδ hw)] with m h hm
    exact h _ _ (hρ₀ _) hm.1 hm.2

end FiniteMath.SecondTerm
end
