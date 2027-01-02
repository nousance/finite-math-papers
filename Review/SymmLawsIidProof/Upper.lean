module

public import Review.SymmLawsWeightsProof.Upper
public import Review.SymmLawsGroupProof.Hollow

@[expose] public section

/-! # The weighted bound for independent letters -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open FiniteMath.SymmCount (omega FreimanRuzsa)
open scoped Classical

variable {k : ℕ}

theorem transpose_kind (l : Fin k → ℂ) (T : Kind) {n : ℕ} (ω : Fin n × Fin n → Fin k) :
    (matrixOf l T ω)ᵀ = T.sign • matrixOf l T ω := by
  ext i j
  rw [transpose_apply, Matrix.smul_apply, smul_eq_mul]
  rcases lt_trichotomy i j with h | h | h
  · exact matrixOf_lower l T ω h
  · subst h; cases T <;> simp [Kind.sign, matrixOf]
  · rw [matrixOf_lower l T ω h]; cases T <;> simp [Kind.sign]

theorem diag_kind (l : Fin k → ℂ) (T : Kind) {n : ℕ} (ω : Fin n × Fin n → Fin k) (i : Fin n) :
    matrixOf l T ω i i ∈ insert 0 (univ.image l) := by
  cases T <;> simp [matrixOf]

theorem independent_upper {pr₀ cf : ℕ} [Fact pr₀.Prime] (hFR : FreimanRuzsa pr₀ cf) (l : Fin k → ℂ) (hl : Function.Injective l)
    (hk : 2 ≤ k) {p : Fin k → ℝ} (hp : ∀ a, 0 < p a) (h1 : ∑ a, p a = 1) (c : Fin k) (hc : ∀ a, p a ≤ p c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n t : ℕ) (T : Kind) (ex : Bool), 2 ≤ t → t ≤ n → 0 < rankPr p l T n t ex →
      ((n:ℝ)*(n-1)/2 - lead n t) * lg (1/p c) - K*((n:ℝ)*t*omega t) ≤ -lg (rankPr p l T n t ex) := by
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  set q := p c with hq
  have q0 : 0 < q := hp c
  have q1 : q < 1 := by
    obtain ⟨d, hd⟩ := exists_ne c
    have : p c + p d ≤ ∑ a, p a := by
      rw [← sum_pair hd.symm]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (hp i).le
    linarith [hp d]
  have a1 : 1 < 1/q := (one_lt_div q0).2 q1
  obtain ⟨K, hK⟩ := SymmGrid.weighted_upper pr₀ cf hFR (univ.image l) (1/q) (1/q) a1
  have Lq : 0 < lg (1/q) := Real.logb_pos one_lt_two a1
  refine ⟨max K 0 * lg (1/q), by positivity, ?_⟩
  intro n t T ex ht htn hP
  have X0 : 0 ≤ (n:ℝ)*t*omega t := by have := linear_absorb (n := n) (t := t) (by omega); have : (0:ℝ) ≤ n := Nat.cast_nonneg _; linarith
  set X := (n:ℝ)*t*omega t with hX
  set wt : ℂ → ℝ := fun x => ∑ s, if l s = x then p s/q else 0 with hwt
  have wl : ∀ s, wt (l s) = p s/q := by intro s; simp [hwt, hl.eq_iff]
  have wok : ∀ i j : Fin n, i < j → (∀ x ∈ univ.image l, 0 ≤ wt x ∧ wt x ≤ 1) ∧ ∑ x ∈ univ.image l, wt x ≤ 1/q := by
    intro i j _
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨s, -, rfl⟩ := mem_image.1 hx
      rw [wl]; exact ⟨(div_pos (hp s) q0).le, (div_le_one q0).2 (hc s)⟩
    · rw [sum_image fun _ _ _ _ h => hl h, sum_congr rfl fun s _ => wl s, ← sum_div, h1]
  have sgn : T.sign = 1 ∨ T.sign = -1 := by cases T <;> simp [Kind.sign]
  obtain ⟨fin, h3, -⟩ := hK (1/q) le_rfl le_rfl T.sign sgn n t (fun _ _ => wt) (fun _ => insert 0 (univ.image l)) wok
    (fun _ => Subset.refl _) htn
  have h3 := h3 ht
  rw [finsum_mem_eq_finite_toFinset_sum _ fin] at h3
  have mem : ∀ ω : Fin n × Fin n → Fin k, (matrixOf l T ω).rank ≤ t → matrixOf l T ω ∈ fin.toFinset := by
    intro ω h
    refine (Set.Finite.mem_toFinset _).2 ⟨⟨transpose_kind l T ω, fun i j hij => ?_, diag_kind l T ω⟩, h⟩
    rw [matrixOf_upper l T ω hij]; exact mem_image_of_mem _ (mem_univ _)
  set U := (univ : Finset (Fin n × Fin n)).filter fun q => q.1 < q.2 with hU
  have w0 : ∀ ω : Fin n × Fin n → Fin k, 0 ≤ ∏ e, p (ω e) := fun ω => prod_nonneg fun e _ => (hp _).le
  have cell : ∀ A : Matrix (Fin n) (Fin n) ℂ, (∃ ω₀, matrixOf l T ω₀ = A) →
      ∑ ω ∈ univ.filter (fun ω : Fin n × Fin n → Fin k => matrixOf l T ω = A), ∏ e, p (ω e) ≤
        q^U.card * SymmGrid.weight (fun _ _ => wt) A := by
    rintro A ⟨ω₀, rfl⟩
    have e1 : q^U.card * SymmGrid.weight (fun _ _ => wt) (matrixOf l T ω₀) = ∏ e ∈ (Uᶜ)ᶜ, p (ω₀ e) := by
      unfold SymmGrid.weight
      rw [compl_compl, ← prod_const, ← hU, ← prod_mul_distrib]
      refine prod_congr rfl fun e he => ?_
      rw [matrixOf_upper l T ω₀ (mem_filter.1 he).2]
      change q * wt (l (ω₀ (e.1, e.2))) = _
      rw [wl]; field_simp
    rw [e1, ← sum_agree h1 (Uᶜ) ω₀, sum_filter]
    refine Finset.sum_le_sum (N := ℝ) fun ω _ => ?_
    split
    · next h =>
      rw [ite_eq_left]
      intro e he
      have h4 : e.1 < e.2 := (mem_filter.1 (show e ∈ U by simpa using he)).2
      have := congrFun (congrFun h e.1) e.2
      rw [matrixOf_upper l T ω h4, matrixOf_upper l T ω₀ h4] at this
      exact hl this
    · split
      · exact w0 ω
      · exact le_rfl
  have key : rankPr p l T n t false ≤ q^U.card * (1/q)^(SymmCount.lead n t + K*X) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (pow_nonneg q0.le _))
    unfold rankPr pr
    simp only [Bool.false_eq_true, ite_false]
    rw [← sum_filter, ← sum_fiberwise_of_maps_to (g := matrixOf l T) (t := fin.toFinset) (fun ω hω => mem ω (mem_filter.1 hω).2), mul_sum]
    refine Finset.sum_le_sum (N := ℝ) fun A hA => ?_
    by_cases hx : ∃ ω₀, matrixOf l T ω₀ = A
    · refine le_trans (sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => w0 ω) (cell A hx)
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hω).2⟩
    · rw [sum_eq_zero fun ω hω => absurd ⟨ω, (mem_filter.1 hω).2⟩ hx]
      refine mul_nonneg (pow_nonneg q0.le _) (prod_nonneg fun q _ => sum_nonneg fun s _ => ?_)
      split
      · exact (div_pos (hp s) q0).le
      · exact le_rfl
  have mono : rankPr p l T n t ex ≤ rankPr p l T n t false := by
    cases ex
    · exact le_rfl
    · exact rankPr_mono (fun a => (hp a).le) l T le_rfl
  have l1 := lg_mono hP (mono.trans key)
  have cU : (U.card : ℝ) = (n:ℝ)*(n-1)/2 := by rw [hU, upper_card, choose_real]
  have e2 : lg (q^U.card * (1/q)^(SymmCount.lead n t + K*X)) = -((n:ℝ)*(n-1)/2 - lead n t - K*X) * lg (1/q) := by
    have : lg q = -lg (1/q) := by unfold lg; rw [one_div, Real.logb_inv, neg_neg]
    unfold lg at this ⊢
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos (by positivity), this, cU]
    change _ = -((n:ℝ)*(n-1)/2 - SymmCount.lead n t - K*X) * _
    ring
  rw [e2] at l1
  have : K*X*lg (1/q) ≤ max K 0*X*lg (1/q) := by gcongr; exact le_max_left _ _
  linarith

end FiniteMath.SymmLaws
