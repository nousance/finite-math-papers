module

public import Review.LostFitProof.Fit

@[expose] public section

/-!
# The error of the fit when the observations are typical
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostFit
open LostSample LostTypes LostRisk LostStable LostMove

section general
variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}

/-- Discrepancy between the observed reports and the law of reports for a list of types. -/
def misfit {n N : ℕ} (d : Fin N → Quotient (reportSetoid G n)) (q : Fin N → Types G) : ℝ :=
  discrepancy G n (frequency d) (law (equal q) n)

/-- How many different types a list has. -/
def variety {N : ℕ} (q : Fin N → Types G) : ℕ := (univ.image q).card

/-- What the estimator does with the reports d. -/
structure Fits {n N : ℕ} (hn : 1 ≤ n) (ρ t ε : ℝ) (d : Fin N → Quotient (reportSetoid G n))
    (q : Fin N → Types G) : Prop where
  close : ∀ i, typeDist G (seen G hn (d i)) (q i) ≤ ρ
  best : ∀ p : Fin N → Types G, (∀ i, typeDist G (seen G hn (d i)) (p i) ≤ ρ) → misfit d p ≤ t →
    variety q ≤ variety p ∧ misfit d q ≤ t ∧ (variety q = variety p → misfit d q ≤ misfit d p + ε)

theorem fits_exists {n N : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) {ε : ℝ} (hε : 0 < ε)
    (d : Fin N → Quotient (reportSetoid G n)) : ∃ q, Fits hn ρ t ε d q := by
  obtain ⟨q, g, b⟩ := exists_fit (fun q : Fin N → Types G => ∀ i, typeDist G (seen G hn (d i)) (q i) ≤ ρ)
    variety (misfit d) (fun q => disc_nonneg _ _ _) (q₀ := fun i => seen G hn (d i))
    (fun i => by rw [typeDist_self]; exact hρ) t hε
  exact ⟨q, g, b⟩

theorem weights_restrict [MeasurableSingletonClass (Types G)] {N : ℕ} {p : Fin N → Types G}
    {S T : Finset (Types G)} (TS : T ⊆ S) (hp : ∀ i, p i ∈ T) {μ : Measure (Types G)}
    (hμ : ∀ᵐ x ∂μ, x ∈ T) : ∑ s ∈ S, |(equal p).real {s} - μ.real {s}| =
      ∑ s ∈ T, |(equal p).real {s} - μ.real {s}| := by
  symm
  refine Finset.sum_subset TS fun s _ hs => ?_
  have z {ν : Measure (Types G)} (hν : ∀ᵐ x ∂ν, x ∈ T) : ν.real {s} = 0 := by
    have : ν {s} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hν)
      rintro x rfl
      exact hs
    rw [Measure.real, this]; rfl
  rw [z (equal_mem hp), z hμ, sub_self, abs_zero]

end general

variable {ι κ : Type*} [Fintype ι]

/-- The error of the fit on typical observations. -/
theorem good_error (c : ι → κ) (hb : 0 < LostLabels.largest c) {h : ℕ} (hh : 1 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n N : ℕ) (hn : 1 ≤ n), LostLabels.largest c * (2*h-1) ≤ n → 1 ≤ N →
    ∀ (ρ t ε : ℝ), 0 ≤ ρ → 0 < ε →
    ∀ (μ : Measure (Types (LostLabels.renamings c))) (_ : IsProbabilityMeasure μ)
      (T : Finset (Types (LostLabels.renamings c))), T.card ≤ h → (∀ᵐ x ∂μ, x ∈ T) →
    ∀ (d : Fin N → Quotient (reportSetoid (LostLabels.renamings c) n))
      (p q : Fin N → Types (LostLabels.renamings c)), (∀ i, p i ∈ T) →
      (∀ i, typeDist _ (seen _ hn (d i)) (p i) ≤ ρ) → misfit d p ≤ t → Fits hn ρ t ε d q →
      wasserstein _ (equal q) μ ≤ ENNReal.ofReal (C * (∑ s ∈ T, |(equal p).real {s} - μ.real {s}| +
        (if h = 1 then ρ*t^2 else ρ*t) + 1/√n * ((2*misfit d p + ε)^(1/((LostLabels.largest c * (2*h-1) : ℕ):ℝ)) +
          ∑ k ∈ Finset.Ico 1 h, (2*t)^(1/((LostLabels.largest c * (2*k) : ℕ):ℝ))))) := by
  set b := LostLabels.largest c with hbdef
  obtain ⟨C₁, C10, hC₁⟩ := cut_mass c hb hh
  have H2 (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (1 ≤ k ∧ k < h → ∀ (n : ℕ), b * (2*h-1) ≤ n →
      ∀ (μ ν : Measure (Types (LostLabels.renamings c))) (_ : IsProbabilityMeasure μ)
      (_ : IsProbabilityMeasure ν) (S S₁ A : Finset (Types (LostLabels.renamings c))),
      S.card ≤ 2*h → S₁ ⊆ S → S₁.card ≤ k → (∀ᵐ x ∂μ, x ∈ S₁) → (∀ᵐ x ∂ν, x ∈ S) → A ⊆ S →
      ∀ s : ℝ, 0 < s → s ≤ 1 → (∀ a ∈ A, ∀ x ∈ S \ A, s ≤ short n a x) →
        |∑ a ∈ A, (μ.real {a} - ν.real {a})| ≤
          C * discrepancy _ n (law μ n) (law ν n) / s^(b * (2*k))) := by
    by_cases hk : 1 ≤ k ∧ k < h
    · obtain ⟨C, C0, hC⟩ := cut_mass_any c hb hk.1 hk.2
      exact ⟨C, C0, fun _ => hC⟩
    · exact ⟨0, le_rfl, fun h => absurd h hk⟩
  choose C₂ C20 hC₂ using H2
  set C := C₁ + ∑ k ∈ Finset.Ico 1 h, C₂ k with hCdef
  have C0 : 0 ≤ C := add_nonneg C10 (Finset.sum_nonneg fun k _ => C20 k)
  have K0 := K_nonneg (2*h)
  refine ⟨K (2*h) * (1 + 4*C + 8*C^2), by positivity,
    fun n N hn hbn hN ρ t ε ρ0 ε0 μ pμ T cT hμ d p q hp close pt fit => ?_⟩
  have sing := singletons (block_separates (c := c) hb)
  have pq := equal_prob hN q
  have pp := equal_prob hN p
  obtain ⟨vqp, qt, near⟩ := fit.best p close pt
  have vp : variety p ≤ h := (Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ => hp i)).trans cT
  have vq : 1 ≤ variety q := Finset.card_pos.mpr ⟨q ⟨0, hN⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let S := T ∪ univ.image q
  have cS : S.card ≤ 2*h := (Finset.card_union_le _ _).trans (by
    have : (univ.image q).card ≤ h := vqp.trans vp
    omega)
  have qS (i) : q i ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have pS (i) : p i ∈ S := Finset.mem_union_left _ (hp i)
  have μS : ∀ᵐ x ∂μ, x ∈ S := hμ.mono fun x hx => Finset.mem_union_left _ hx
  set D := discrepancy _ n (law (equal q) n) (law (equal p) n) with hD
  have D0 : 0 ≤ D := disc_nonneg _ _ _
  have t0 : 0 ≤ t := (disc_nonneg _ _ _).trans pt
  have Dle : D ≤ misfit d q + misfit d p := by
    refine (disc_triangle hn _ _ (frequency d)).trans (add_le_add ?_ le_rfl)
    rw [disc_comm]; exact le_rfl
  have D2 : D ≤ 2*t := by linarith
  have qp (i) : typeDist _ (q i) (p i) ≤ 2*ρ := by
    have := typeDist_triangle (q i) (seen _ hn (d i)) (p i)
    rw [typeDist_comm (q i) (seen _ hn (d i))] at this
    linarith [close i, fit.close i]
  -- the mass bound in both cases
  obtain ⟨E, E0, powle, mass⟩ : ∃ E : ℕ, 0 < E ∧ D^(1/(E:ℝ)) ≤
      (2*misfit d p + ε)^(1/((b * (2*h-1) : ℕ):ℝ)) +
          ∑ k ∈ Finset.Ico 1 h, (2*t)^(1/((b * (2*k) : ℕ):ℝ)) ∧
      ∀ A ⊆ S, ∀ s : ℝ, 0 < s → s ≤ 1 → (∀ a ∈ A, ∀ x ∈ S \ A, s ≤ short n a x) →
        |∑ a ∈ A, ((equal q).real {a} - (equal p).real {a})| ≤ C * D / s^E := by
    have m0 : 0 ≤ misfit d p := disc_nonneg _ _ _
    have P1 : 0 ≤ (2*misfit d p + ε)^(1/((b * (2*h-1) : ℕ):ℝ)) := Real.rpow_nonneg (by linarith) _
    have P2 (k : ℕ) : 0 ≤ (2*t)^(1/((b * (2*k) : ℕ):ℝ)) := Real.rpow_nonneg (by linarith) _
    rcases lt_or_ge (variety q) h with lt | ge
    · have mem := Finset.mem_Ico.mpr ⟨vq, lt⟩
      refine ⟨b * (2*variety q), Nat.mul_pos hb (by omega), ?_, fun A hA s s0 s1 cr => ?_⟩
      · refine (Real.rpow_le_rpow D0 D2 (by positivity)).trans (le_trans ?_ (le_add_of_nonneg_left P1))
        exact Finset.single_le_sum (f := fun k => (2*t)^(1/((b * (2*k) : ℕ):ℝ))) (fun k _ => P2 k) mem
      · refine (hC₂ (variety q) ⟨vq, lt⟩ n hbn (equal q) (equal p) pq pp S (univ.image q) A cS
          Finset.subset_union_right le_rfl
          (equal_mem fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) (equal_mem pS) hA s s0 s1 cr).trans ?_
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ D0) (by positivity)
        exact (Finset.single_le_sum (f := C₂) (fun k _ => C20 k) mem).trans (le_add_of_nonneg_left C10)
    · have e : variety q = variety p := by omega
      refine ⟨b * (2*h-1), Nat.mul_pos hb (by omega), ?_, fun A hA s s0 s1 cr => ?_⟩
      · refine (Real.rpow_le_rpow D0 ?_ (by positivity)).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => P2 k))
        linarith [near e]
      · refine (hC₁ n hbn (equal q) (equal p) pq pp S A cS (equal_mem qS) (equal_mem pS) hA s s0 s1 cr).trans ?_
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ D0) (by positivity)
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => C20 k)
  have CD : C * D ≤ C * (2*t) := mul_le_mul_of_nonneg_left D2 C0
  have big1 (A) (hA : A ⊆ S) (cr : ∀ a ∈ A, ∀ x ∈ S \ A, 1 ≤ short n a x) :
      |∑ a ∈ A, ((equal q).real {a} - (equal p).real {a})| ≤ C * (2*t) := by
    have := mass A hA 1 one_pos le_rfl cr
    rw [one_pow, div_one] at this
    exact this.trans CD
  have Z0 : 0 ≤ (if h = 1 then (C*(2*t))^2 else C*(2*t)) := by split_ifs <;> positivity
  have res := fit_close hn hN E0 qS pS ρ0 qp μS C0 D0 Z0 mass fun A hA cr => by
    have b1 := big1 A hA cr
    split_ifs with h1
    · -- one type: the mass difference is 0 or 1
      have one (v : Fin N → Types (LostLabels.renamings c)) (hv : variety v ≤ 1) :
          ∑ a ∈ A, frequency v a = 0 ∨ ∑ a ∈ A, frequency v a = 1 := by
        have N0 : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        have same (i j) : v i = v j := Finset.card_le_one.mp hv _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        rw [frequency_mass]
        by_cases k : v ⟨0, hN⟩ ∈ A
        · right
          rw [Finset.filter_true_of_mem fun i _ => by rw [same i ⟨0, hN⟩]; exact k, Finset.card_univ,
            Fintype.card_fin, div_self N0]
        · left
          rw [Finset.filter_false_of_mem fun i _ => by rw [same i ⟨0, hN⟩]; exact k]
          simp
      have ct : 0 ≤ C*(2*t) := by positivity
      rw [Finset.sum_sub_distrib] at b1 ⊢
      simp only [equal_real] at b1 ⊢
      generalize C*(2*t) = u at b1 ct ⊢
      rcases one q (by omega) with e1 | e1 <;> rcases one p (by omega) with e2 | e2 <;>
        rw [e1, e2] at b1 ⊢ <;> norm_num at b1 ⊢ <;>
          first | nlinarith | (rw [abs_of_nonneg ct]; exact b1)
    · exact b1
  refine res.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [weights_restrict Finset.subset_union_left hp hμ]
  set B := ∑ s ∈ T, |(equal p).real {s} - μ.real {s}| with hB
  have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Q := (2*misfit d p + ε)^(1/((b * (2*h-1) : ℕ):ℝ)) +
          ∑ k ∈ Finset.Ico 1 h, (2*t)^(1/((b * (2*k) : ℕ):ℝ)) with hQ
  have Q0 : 0 ≤ Q := (Real.rpow_nonneg D0 _).trans powle
  have δ0 : 0 ≤ 1/√(n:ℝ) := by positivity
  have r1 : 1/√(n:ℝ) * ((1+C) * D^(1/(E:ℝ))) ≤ (1+C) * (1/√n * Q) := by
    calc _ = (1+C) * (1/√n * D^(1/(E:ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left powle δ0) (by linarith)
  have r2 : 2*ρ*(if h = 1 then (C*(2*t))^2 else C*(2*t)) ≤ (4*C + 8*C^2) * (if h = 1 then ρ*t^2 else ρ*t) := by
    split_ifs
    · have : 0 ≤ 4*C*(ρ*t^2) := by positivity
      nlinarith
    · have : 0 ≤ 8*C^2*(ρ*t) := by positivity
      nlinarith
  have r0 : 0 ≤ (if h = 1 then ρ*t^2 else ρ*t) := by split_ifs <;> positivity
  refine (mul_le_mul_of_nonneg_right (K_mono cS) (by positivity)).trans ?_
  rw [mul_assoc (K (2*h))]
  refine mul_le_mul_of_nonneg_left ?_ K0
  have a1 : 0 ≤ (4*C + 8*C^2) * B := by positivity
  have a2 : 0 ≤ (3*C + 8*C^2) * (1/√n * Q) := by positivity
  nlinarith

end LostFit
