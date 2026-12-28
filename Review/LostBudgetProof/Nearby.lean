module

public import Review.LostBudgetProof.Select

@[expose] public section

/-!
# The error of a fit on the candidate types, for given data
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostBudget
open LostSample LostTypes LostRisk LostStable LostMove LostFit

variable {ι κ : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}

/-- The law μ with every atom s in S moved to near s. -/
def moved (μ : Measure (Types G)) (S : Finset (Types G)) (near : Types G → Types G) : Measure (Types G) :=
  ∑ s ∈ S, ENNReal.ofReal (μ.real {s}) • Measure.dirac (near s)

section
variable [MeasurableSingletonClass (Types G)] {μ : Measure (Types G)} [IsProbabilityMeasure μ]
  {S : Finset (Types G)} (near : Types G → Types G)

theorem atoms_total (hμ : ∀ᵐ x ∂μ, x ∈ S) : ∑ s ∈ S, μ.real {s} = 1 := by
  have := LostPrinciple.integral_atoms hμ 1
  simpa using this.symm

theorem moved_prob (hμ : ∀ᵐ x ∂μ, x ∈ S) : IsProbabilityMeasure (moved μ S near) := by
  refine ⟨?_⟩
  simp only [moved, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg, atoms_total hμ, ENNReal.ofReal_one]

omit [IsProbabilityMeasure μ] in
theorem moved_mem : ∀ᵐ x ∂moved μ S near, x ∈ S.image near := by
  rw [ae_iff]
  change moved μ S near (((S.image near : Finset (Types G)) : Set (Types G))ᶜ) = 0
  simp only [moved, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Measure.dirac_apply' _ (Finset.measurableSet _).compl, Set.indicator_of_notMem (by
    simpa using ⟨s, hs, rfl⟩), mul_zero]

omit [IsProbabilityMeasure μ] in
theorem moved_real (x : Types G) :
    (moved μ S near).real {x} = ∑ s ∈ S, if near s = x then μ.real {s} else 0 := by
  simp only [moved, Measure.real, sum_apply, smul_apply, smul_eq_mul]
  have e (s : Types G) : ENNReal.ofReal (μ {s}).toReal * Measure.dirac (near s) {x} =
      ENNReal.ofReal (if near s = x then (μ {s}).toReal else 0) := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton x)]
    by_cases h : near s = x <;> simp [h]
  simp only [e]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by split_ifs <;> positivity, ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)]

omit [MeasurableSingletonClass (Types G)] [IsProbabilityMeasure μ] in
theorem real_zero (hμ : ∀ᵐ x ∂μ, x ∈ S) {x : Types G} (hx : x ∉ S) : μ.real {x} = 0 := by
  have : μ {x} = 0 := by
    refine measure_mono_null (fun y hy => ?_) (ae_iff.mp hμ)
    rw [Set.mem_singleton_iff.mp hy]; exact hx
  rw [Measure.real, this]; rfl

/-- The cost of moving the atoms. -/
theorem moved_cost (hμ : ∀ᵐ x ∂μ, x ∈ S) : wasserstein G μ (moved μ S near) ≤
    ENNReal.ofReal (∑ s ∈ S, μ.real {s} * typeDist G s (near s)) := by
  have := moved_prob near hμ
  let T := S ∪ S.image near
  have sub : S ⊆ T := Finset.subset_union_left
  have nT {s} (hs : s ∈ S) : near s ∈ T := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
  let π (x y : Types G) : ℝ := if x ∈ S ∧ near x = y then μ.real {x} else 0
  have ext (F : Types G → ℝ) (h : ∀ x ∉ S, F x = 0) : ∑ x ∈ T, F x = ∑ x ∈ S, F x :=
    (Finset.sum_subset sub fun x _ hx => h x hx).symm
  have plan : Plan T (fun x => μ.real {x}) (fun x => (moved μ S near).real {x}) π := by
    refine ⟨fun x y => by simp only [π]; split_ifs <;> positivity, fun x hx => ?_, fun y hy => ?_,
      fun x y h => ?_⟩
    · by_cases k : x ∈ S
      · simp only [π, k, true_and]
        rw [Finset.sum_ite_eq, ite_eq_left (nT k)]
      · simp [π, k, real_zero hμ k]
    · rw [moved_real, ext _ fun x hx => by simp [π, hx]]
      exact Finset.sum_congr rfl fun x hx => by simp [π, hx]
    · simp only [π]
      refine ite_eq_right fun ⟨k1, k2⟩ => h ⟨sub k1, k2 ▸ nT k1⟩
  refine (wasserstein_le (hμ.mono fun x hx => sub hx)
    ((moved_mem (μ := μ) near).mono fun x hx => Finset.mem_union_right _ hx) plan).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [ext _ fun x hx => by simp [π, hx]]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [π, hx, true_and, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (nT hx)]

omit [IsProbabilityMeasure μ] in
/-- Mass changes across a gap cost at most the moves. -/
theorem moved_mass (hμ : ∀ᵐ x ∂μ, x ∈ S) {T A : Finset (Types G)} (ST : S ⊆ T) (NT : S.image near ⊆ T)
    {s : ℝ} (s0 : 0 ≤ s) (cross : ∀ a ∈ A, ∀ x ∈ T \ A, s ≤ typeDist G a x) :
    s * |∑ a ∈ A, ((moved μ S near).real {a} - μ.real {a})| ≤
      ∑ s ∈ S, μ.real {s} * typeDist G s (near s) := by
  have e1 : ∑ a ∈ A, (moved μ S near).real {a} = ∑ y ∈ S, if near y ∈ A then μ.real {y} else 0 := by
    simp only [moved_real]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_ite_eq]
  have e2 : ∑ a ∈ A, μ.real {a} = ∑ y ∈ S, if y ∈ A then μ.real {y} else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_comm, ← Finset.sum_inter_add_sum_sdiff A S fun a => μ.real {a},
      Finset.sum_eq_zero (s := A \ S) fun x hx => real_zero hμ (Finset.mem_sdiff.mp hx).2, add_zero]
  rw [Finset.sum_sub_distrib, e1, e2, ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) s0).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  have m0 : 0 ≤ μ.real {y} := measureReal_nonneg
  have yT := ST hy
  have nT := NT (Finset.mem_image_of_mem near hy)
  have R0 : 0 ≤ μ.real {y} * typeDist G y (near y) := mul_nonneg m0 (typeDist_nonneg _ _)
  by_cases h1 : near y ∈ A <;> by_cases h2 : y ∈ A
  · simpa [h1, h2] using R0
  · simp only [h1, h2, ite_true, ite_false, sub_zero, abs_of_nonneg m0]
    have := cross _ h1 y (Finset.mem_sdiff.mpr ⟨yT, h2⟩)
    rw [typeDist_comm] at this
    linarith [mul_le_mul_of_nonneg_left this m0]
  · simp only [h1, h2, ite_true, ite_false, zero_sub, abs_neg, abs_of_nonneg m0]
    have := cross _ h2 (near y) (Finset.mem_sdiff.mpr ⟨nT, h1⟩)
    linarith [mul_le_mul_of_nonneg_left this m0]
  · simpa [h1, h2] using R0
end

/-- A law on candidate types nearly as good as every law on at most h of them, for the data F. -/
def Fitted (h L J : ℕ) (P : Finset (Types G)) (F : ∀ l, Quotient (reportSetoid G (L*4^(J-l))) → ℝ)
    (ν : Measure (Types G)) : Prop :=
  IsProbabilityMeasure ν ∧ (∃ S ⊆ P, S.card ≤ h ∧ ∀ᵐ x ∂ν, x ∈ S) ∧
  ∀ (ν' : Measure (Types G)) (_ : IsProbabilityMeasure ν') (S : Finset (Types G)), S ⊆ P → S.card ≤ h → (∀ᵐ x ∂ν', x ∈ S) →
    ∀ X : ℝ, 0 ≤ X → (∀ l ≤ J, Selected P J l →
      acc J l * discrepancy G (L*4^(J-l)) (F l) (smoothLaw ν' (L*4^(J-l))) ≤ X) →
    ∀ l ≤ J, Selected P J l →
      acc J l * discrepancy G (L*4^(J-l)) (F l) (smoothLaw ν (L*4^(J-l))) ≤ X + 1/2^J

theorem fitted_exists [MeasurableSingletonClass (Types G)] {h : ℕ} (hh : 1 ≤ h) (L J : ℕ)
    {P : Finset (Types G)} (hP : P.Nonempty) (F : ∀ l, Quotient (reportSetoid G (L*4^(J-l))) → ℝ) :
    ∃ ν, Fitted h L J P F ν := by
  let Θ : Type _ := {ν : Measure (Types G) // IsProbabilityMeasure ν ∧ ∃ S ⊆ P, S.card ≤ h ∧ ∀ᵐ x ∂ν, x ∈ S}
  let V (ν : Measure (Types G)) : ℝ := ⨆ l : Fin (J+1), if Selected P J l then
    acc J l * discrepancy G (L*4^(J-l)) (F l) (smoothLaw ν (L*4^(J-l))) else 0
  have t0 (ν : Measure (Types G)) (l : Fin (J+1)) : 0 ≤ if Selected P J l then
    acc J l * discrepancy G (L*4^(J-l)) (F l) (smoothLaw ν (L*4^(J-l))) else 0 := by
    split_ifs
    · exact mul_nonneg (acc_pos _ _).le (disc_nonneg _ _ _)
    · exact le_rfl
  obtain ⟨p, hp⟩ := hP
  have ne : Nonempty Θ := ⟨⟨Measure.dirac p, inferInstance, {p}, by simpa using hp, by simpa using hh, by
    simp [ae_dirac_eq]⟩⟩
  obtain ⟨⟨ν, pν, S, SP, cS, hS⟩, lt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf fun ν : Θ => V ν.1)
    (by positivity : (0:ℝ) < 1/2^J))
  refine ⟨ν, pν, ⟨S, SP, cS, hS⟩, fun ν' pν' S' SP' cS' hS' X X0 hX l hl sel => ?_⟩
  have a := ciInf_le (f := fun ν : Θ => V ν.1) ⟨0, by
    rintro _ ⟨ν, rfl⟩; exact Real.iSup_nonneg fun l => t0 _ l⟩ ⟨ν', pν', S', SP', cS', hS'⟩
  have b : V ν' ≤ X := ciSup_le fun l => by
    split_ifs with k
    · exact hX l (by omega) k
    · exact X0
  have d := LostSample.le_sup (fun l : Fin (J+1) => if Selected P J l then
    acc J l * discrepancy G (L*4^(J-l)) (F l) (smoothLaw ν (L*4^(J-l))) else 0) ⟨l, by omega⟩
  simp only [sel, ite_true] at d
  change _ ≤ V ν at d
  simp only at a lt
  linarith

/-- The error for given data. -/
theorem fitted_close (c : ι → κ) (hb : 0 < LostLabels.largest c) {h : ℕ} (hh : 1 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ) (P S : Finset (Types (LostLabels.renamings c)))
      (F : ∀ l, Quotient (reportSetoid (LostLabels.renamings c)
        (LostLabels.largest c * (2*h-1) * 4^(J-l))) → ℝ)
      (ν μ : Measure (Types (LostLabels.renamings c))) (_ : IsProbabilityMeasure μ)
      (near : Types (LostLabels.renamings c) → Types (LostLabels.renamings c)),
      Fitted h (LostLabels.largest c * (2*h-1)) J P F ν → S.card ≤ h → (∀ᵐ x ∂μ, x ∈ S) →
      (∀ s, near s ∈ P) →
      wasserstein _ ν μ ≤ ENNReal.ofReal (C * (1/2^J + ∑ s ∈ S, μ.real {s} * typeDist _ s (near s) +
        ∑ l : Fin (J+1), if Selected P J l then
          acc J l * discrepancy _ (LostLabels.largest c * (2*h-1) * 4^(J-l))
            (F l)
            (smoothLaw μ (LostLabels.largest c * (2*h-1) * 4^(J-l))) else 0)) := by
  obtain ⟨C₁, C0, hC⟩ := mass_close c hb hh
  set L := LostLabels.largest c * (2*h-1) with hL
  have L1 : 1 ≤ L := Nat.mul_pos hb (by omega)
  set Z := 4 * (√(L:ℝ) * Fintype.card ι) with hZ
  have Z0 : 0 ≤ Z := by positivity
  refine ⟨K (3*h) * (2 + C₁*(3 + 2*Z)), mul_nonneg (K_nonneg _) (by positivity),
    fun J P S F ν μ pμ near ⟨pν, ⟨S₁, S₁P, c₁, h₁⟩, best⟩ cS hμ hnear => ?_⟩
  have sing := singletons (block_separates (c := c) hb)
  set w := ∑ s ∈ S, μ.real {s} * typeDist _ s (near s) with hw
  set f : Fin (J+1) → ℝ := fun l => if Selected P J l then acc J l * discrepancy _ (L * 4^(J-l))
    (F l) (smoothLaw μ (L * 4^(J-l))) else 0 with hf
  have f0 (l) : 0 ≤ f l := by
    simp only [hf]
    split_ifs
    · exact mul_nonneg (acc_pos _ _).le (disc_nonneg _ _ _)
    · exact le_rfl
  set E := ∑ l, f l with hE
  have E0 : 0 ≤ E := Finset.sum_nonneg fun l _ => f0 l
  have w0 : 0 ≤ w := Finset.sum_nonneg fun s _ => mul_nonneg measureReal_nonneg (typeDist_nonneg _ _)
  have ε0 : (0:ℝ) < 1/2^J := by positivity
  set μ' := moved μ S near with hμ'
  have pμ' : IsProbabilityMeasure μ' := moved_prob near hμ
  have imP : S.image near ⊆ P := fun x hx => by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx; exact hnear s
  have mem' := moved_mem (μ := μ) (S := S) near
  -- μ and the moved law after the replacement
  have shift (l) (hl : l ≤ J) : acc J l * discrepancy _ (L * 4^(J-l)) (smoothLaw μ (L * 4^(J-l)))
      (smoothLaw μ' (L * 4^(J-l))) ≤ Z * w := by
    have n1 : 1 ≤ L * 4^(J-l) := Nat.mul_pos L1 (by positivity)
    have a := (smooth_discrepancy n1 (μ := μ) (ν := μ')).trans (mul_le_mul_right (moved_cost near hμ) _)
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at a
    refine (mul_le_mul_of_nonneg_left a (acc_pos J l).le).trans (le_of_eq ?_)
    have := root_len_eq (L := L) hl
    rw [hZ, ← this]
    ring
  have X1 (l) (hl : l ≤ J) (sel : Selected P J l) : acc J l * discrepancy _ (L * 4^(J-l))
      (F l) (smoothLaw μ' (L * 4^(J-l))) ≤ E + Z*w := by
    have n1 : 1 ≤ L * 4^(J-l) := Nat.mul_pos L1 (by positivity)
    have t := mul_le_mul_of_nonneg_left (disc_triangle n1 (F l) (smoothLaw μ' (L * 4^(J-l)))
      (smoothLaw μ (L * 4^(J-l)))) (acc_pos J l).le
    rw [mul_add] at t
    have e : f ⟨l, by omega⟩ ≤ E := Finset.single_le_sum (fun l _ => f0 l) (Finset.mem_univ _)
    simp only [hf, sel, ite_true] at e
    linarith [shift l hl]
  have X0 : 0 ≤ E + Z*w := by positivity
  have X2 := best μ' pμ' _ imP (Finset.card_image_le.trans cS) mem' _ X0 X1
  have X3 (l) (hl : l ≤ J) (sel : Selected P J l) : acc J l * discrepancy _ (L * 4^(J-l))
      (smoothLaw ν (L * 4^(J-l))) (smoothLaw μ' (L * 4^(J-l))) ≤ 2*(E + Z*w) + 1/2^J := by
    have n1 : 1 ≤ L * 4^(J-l) := Nat.mul_pos L1 (by positivity)
    have t := mul_le_mul_of_nonneg_left (disc_triangle n1 (smoothLaw ν (L * 4^(J-l)))
      (smoothLaw μ' (L * 4^(J-l))) (F l)) (acc_pos J l).le
    rw [mul_add, disc_comm _ (smoothLaw ν _) (F _)] at t
    linarith [X1 l hl sel, X2 l hl sel]
  let Q := S₁ ∪ S.image near
  let T := Q ∪ S
  have cQ : Q.card ≤ 2*h := (Finset.card_union_le _ _).trans (by
    have := (Finset.card_image_le (s := S) (f := near)).trans cS; omega)
  have cT : T.card ≤ 3*h := (Finset.card_union_le _ _).trans (by omega)
  have QT : Q ⊆ T := Finset.subset_union_left
  have ST : S ⊆ T := Finset.subset_union_right
  have hνQ : ∀ᵐ x ∂ν, x ∈ Q := h₁.mono fun x hx => Finset.mem_union_left _ hx
  have hμQ : ∀ᵐ x ∂μ', x ∈ Q := mem'.mono fun x hx => Finset.mem_union_right _ hx
  have hνT : ∀ᵐ x ∂ν, x ∈ T := hνQ.mono fun x hx => QT hx
  have hμT : ∀ᵐ x ∂μ, x ∈ T := hμ.mono fun x hx => ST hx
  obtain ⟨π, plan, cost⟩ := exists_plan typeDist_nonneg typeDist_self typeDist_comm typeDist_triangle T.card
    T rfl (fun x => ν.real {x}) (fun x => μ.real {x}) ((1/2^J + C₁*(2*(E + Z*w) + 1/2^J)) + w)
    (by positivity) (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_nonneg)
    ((atoms_total hνT).trans (atoms_total hμT).symm) (by
      intro A hA _ _ s s0 cross
      have split : ∑ a ∈ A, (ν.real {a} - μ.real {a}) =
          ∑ a ∈ A ∩ Q, (ν.real {a} - μ'.real {a}) + ∑ a ∈ A, (μ'.real {a} - μ.real {a}) := by
        have : ∑ a ∈ A ∩ Q, (ν.real {a} - μ'.real {a}) = ∑ a ∈ A, (ν.real {a} - μ'.real {a}) :=
          Finset.sum_subset Finset.inter_subset_left fun x hx k => by
            have : x ∉ Q := fun q => k (Finset.mem_inter.mpr ⟨hx, q⟩)
            rw [real_zero hνQ this, real_zero hμQ this, sub_zero]
        rw [this, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [split]
      have a1 := hC J P Q (A ∩ Q) ν μ' pν pμ' (Finset.union_subset S₁P imP) cQ hνQ hμQ
        Finset.inter_subset_right _ (by positivity) X3 s s0 fun a ha x hx =>
          cross a (Finset.mem_inter.mp ha).1 x (Finset.mem_sdiff.mpr ⟨QT (Finset.mem_sdiff.mp hx).1, fun k =>
            (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨k, (Finset.mem_sdiff.mp hx).1⟩)⟩)
      have a2 := moved_mass near hμ ST (Finset.subset_union_right.trans QT) s0 cross
      calc _ ≤ s * (|∑ a ∈ A ∩ Q, (ν.real {a} - μ'.real {a})| + |∑ a ∈ A, (μ'.real {a} - μ.real {a})|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) s0
        _ ≤ _ := by rw [mul_add]; exact add_le_add a1 a2)
  refine (wasserstein_le hνT hμT plan).trans (ENNReal.ofReal_le_ofReal (cost.trans ?_))
  refine (mul_le_mul_of_nonneg_right (K_mono cT) (by positivity)).trans ?_
  change _ ≤ K (3*h) * (2 + C₁*(3 + 2*Z)) * (1/2^J + w + E)
  rw [mul_assoc (K (3*h))]
  refine mul_le_mul_of_nonneg_left ?_ (K_nonneg _)
  have h1 : 0 ≤ C₁ * w := by positivity
  have h2 : 0 ≤ C₁ * E := by positivity
  have h3 : 0 ≤ C₁ * (1/2^J) := by positivity
  have h4 : 0 ≤ C₁ * Z * (1/2^J) := by positivity
  have h5 : 0 ≤ C₁ * Z * E := by positivity
  nlinarith

end LostBudget
