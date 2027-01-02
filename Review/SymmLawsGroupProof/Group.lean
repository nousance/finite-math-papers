module

public import Review.SymmLawsGroupProof.Zero

@[expose] public section

/-! # The first two estimates of the cost of grouping, for both rank relations -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open scoped Classical

variable {κ : Type} [Fintype κ]

theorem rankPr_mono {p : κ → ℝ} (p0 : ∀ a, 0 ≤ p a) (val : κ → ℂ) (k : Kind) {n s t : ℕ} (hst : s ≤ t) :
    rankPr p val k n s true ≤ rankPr p val k n t false := by
  unfold rankPr pr
  refine Finset.sum_le_sum (N := ℝ) fun ω _ => ?_
  have w0 : 0 ≤ ∏ e, p (ω e) := prod_nonneg fun e _ => p0 _
  simp only [ite_true, Bool.false_eq_true, ite_false]
  by_cases h : (matrixOf val k ω).rank = s
  · rw [ite_eq_left h, ite_eq_left (h.le.trans hst)]
  · rw [ite_eq_right h]; split
    · exact w0
    · exact le_rfl

theorem lead_pred {n t : ℕ} (h1 : 1 ≤ t) (htn : t ≤ n) : lead n t ≤ lead n ((t-1 : ℕ):ℝ) + n := by
  have ntr : (t:ℝ) ≤ n := by exact_mod_cast htn
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast h1
  unfold lead
  rw [Nat.cast_sub h1, Nat.cast_one]
  refine max_le ?_ ?_
  · exact le_trans (by nlinarith) (add_le_add (le_max_left _ _) le_rfl)
  · exact le_trans (by nlinarith) (add_le_add (le_max_right _ _) le_rfl)

/-- Pass from an exact rank `s ∈ {t-1, t}` to the event wanted at `t`. -/
theorem pass {p : κ → ℝ} (p0 : ∀ a, 0 ≤ p a) (val : κ → ℂ) (k : Kind) {n s t : ℕ} {e : Bool} {q E : ℝ} (q0 : 0 ≤ q)
    (h1 : 1 ≤ t) (htn : t ≤ n) (hs : s = t ∨ (s = t-1 ∧ e = false))
    (h : 0 < rankPr p val k n s true ∧ -lg (rankPr p val k n s true) ≤ ((n:ℝ)*(n-1)/2 - lead n s) * q + E) :
    0 < rankPr p val k n t e ∧ -lg (rankPr p val k n t e) ≤ ((n:ℝ)*(n-1)/2 - lead n t) * q + E + n*q := by
  have m : rankPr p val k n s true ≤ rankPr p val k n t e := by
    rcases hs with rfl | ⟨rfl, rfl⟩
    · cases e
      · exact rankPr_mono p0 val k le_rfl
      · exact le_rfl
    · exact rankPr_mono p0 val k (Nat.sub_le _ _)
  have l : lead n t ≤ lead n s + n := by
    rcases hs with rfl | ⟨rfl, -⟩
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · exact lead_pred h1 htn
  refine ⟨lt_of_lt_of_le h.1 m, ?_⟩
  have h2 := lg_mono h.1 m
  have h3 := mul_le_mul_of_nonneg_right l q0
  linarith [h.2]

/-- First sentence of Proposition 7.1. -/
theorem group_free {p : κ → ℝ} (hp : ∀ a, 0 < p a) (h1 : ∑ a, p a = 1) (val : κ → ℂ) (hv : Function.Injective val)
    (h2 : 2 ≤ Fintype.card κ) (k : Kind) (c : κ) (hz : k = .free ∨ val c = 0) :
    ∃ K : ℝ, ∀ (n t : ℕ) (e : Bool), 2 ≤ t → t ≤ n → (k = .alternating → e = true → Even t) →
      0 < rankPr p val k n t e ∧
      -lg (rankPr p val k n t e) ≤ ((n:ℝ)*(n-1)/2 - lead n t) * lg (1/p c) + K*n := by
  haveI : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨d, hd⟩ := exists_ne c
  have hcd : val d ≠ val c := fun h => hd (hv h)
  obtain ⟨a₀, ha₀⟩ := Finite.exists_min p
  set δ := p a₀
  have p1 : ∀ a, p a ≤ 1 := fun a => by rw [← h1]; exact single_le_sum (fun b _ => (hp b).le) (mem_univ a)
  have q0 : 0 ≤ lg (1/p c) := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ (hp c)]; linarith [p1 c])
  have Lδ : 0 ≤ lg (1/δ) := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ (hp a₀)]; linarith [p1 a₀])
  refine ⟨15*lg (1/δ) + lg (1/p c), ?_⟩
  intro n t e ht htn hpar
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have fin : ∀ s : ℕ, (s = t ∨ (s = t-1 ∧ e = false)) → (0 < rankPr p val k n s true ∧ -lg (rankPr p val k n s true) ≤
      ((n:ℝ)*(n-1)/2 - lead n s) * lg (1/p c) + ((n:ℝ)*6 + 9) * lg (1/δ)) →
      0 < rankPr p val k n t e ∧
      -lg (rankPr p val k n t e) ≤ ((n:ℝ)*(n-1)/2 - lead n t) * lg (1/p c) + (15*lg (1/δ) + lg (1/p c))*n := by
    intro s hs h
    obtain ⟨g1, g2⟩ := pass (fun a => (hp a).le) val k (e := e) q0 (by omega) htn hs h
    refine ⟨g1, g2.trans ?_⟩
    have : ((n:ℝ)*6+9)*lg (1/δ) ≤ (15*n)*lg (1/δ) := by gcongr; linarith
    linarith
  by_cases hk : k = .free
  · subst hk
    exact fin t (Or.inl rfl) (free_exact (hp a₀) ha₀ (p1 a₀) h1 val c d hcd ht htn)
  · have hc := hz.resolve_left hk
    have hd0 : val d ≠ 0 := by rwa [hc] at hcd
    by_cases hs : k = .alternating → Even t
    · exact fin t (Or.inl rfl) (zero_exact (hp a₀) ha₀ (p1 a₀) h1 val hk c d hc hd0 ht htn hs)
    · push Not at hs
      obtain ⟨hka, ho⟩ := hs
      have he : e = false := by
        cases e
        · rfl
        · exact absurd (hpar hka rfl) (Nat.not_even_iff_odd.2 ho)
      have ho' : ∃ q, t = 2*q+1 := ho
      obtain ⟨q, hq⟩ := ho'
      exact fin (t-1) (Or.inr ⟨rfl, he⟩) (zero_exact (hp a₀) ha₀ (p1 a₀) h1 val hk c d hc hd0 (by omega) (by omega)
        fun _ => ⟨q, by omega⟩)

/-- Second sentence of Proposition 7.1. -/
theorem group_parts {p : κ → ℝ} (hp : ∀ a, 0 < p a) (h1 : ∑ a, p a = 1) (val : κ → ℂ) (hv : Function.Injective val)
    {k : Kind} (hk : k ≠ .free) (c z : κ) (hz : val z = 0) (hzc : p z < p c) :
    ∃ K : ℝ, ∀ (n t h : ℕ) (e : Bool), 2 ≤ h → h ≤ t → t ≤ n → (e = true → Even (t-h)) → (k = .alternating → Even h) →
      0 < rankPr p val k n t e ∧
      -lg (rankPr p val k n t e) ≤ ((n:ℝ)*(n-1)/2 - lead n t) * lg (1/p c) + K*((n:ℝ)*h + (n:ℝ)^2/h) := by
  have hc : val c ≠ 0 := fun h => by rw [hv (h.trans hz.symm)] at hzc; exact lt_irrefl _ hzc
  obtain ⟨a₀, ha₀⟩ := @Finite.exists_min κ ℝ _ ⟨c⟩ _ p
  set δ := p a₀
  have p1 : ∀ a, p a ≤ 1 := fun a => by rw [← h1]; exact single_le_sum (fun b _ => (hp b).le) (mem_univ a)
  have q0 : 0 ≤ lg (1/p c) := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ (hp c)]; linarith [p1 c])
  have Lδ : 0 ≤ lg (1/δ) := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ (hp a₀)]; linarith [p1 a₀])
  refine ⟨4*lg (1/δ) + lg (1/p c), ?_⟩
  intro n t h e h2 ht htn hpar ha
  have hr2 : (2:ℝ) ≤ h := by exact_mod_cast h2
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have dv : ((n*(n/h) : ℕ):ℝ) ≤ (n:ℝ)^2/h := by
    have : ((n/h : ℕ):ℝ)*h ≤ n := by exact_mod_cast Nat.div_mul_le_self n h
    rw [le_div_iff₀ (by linarith)]; push_cast; nlinarith
  have fin : ∀ s : ℕ, (s = t ∨ (s = t-1 ∧ e = false)) → (0 < rankPr p val k n s true ∧ -lg (rankPr p val k n s true) ≤
      ((n:ℝ)*(n-1)/2 - lead n s) * lg (1/p c) + ((n:ℝ)*(h+3) + (n*(n/h) : ℕ)) * lg (1/δ)) →
      0 < rankPr p val k n t e ∧
      -lg (rankPr p val k n t e) ≤ ((n:ℝ)*(n-1)/2 - lead n t) * lg (1/p c) + (4*lg (1/δ) + lg (1/p c))*((n:ℝ)*h + (n:ℝ)^2/h) := by
    intro s hs hh
    obtain ⟨g1, g2⟩ := pass (fun a => (hp a).le) val k (e := e) q0 (by omega) htn hs hh
    refine ⟨g1, g2.trans ?_⟩
    have s0 : 0 ≤ (n:ℝ)^2/h := by positivity
    have nh : 2*(n:ℝ) ≤ n*h := by nlinarith
    have a1 : ((n:ℝ)*(h+3) + (n*(n/h) : ℕ))*lg (1/δ) ≤ (4*((n:ℝ)*h + (n:ℝ)^2/h))*lg (1/δ) := by gcongr; linarith
    have a2 : (n:ℝ)*lg (1/p c) ≤ ((n:ℝ)*h + (n:ℝ)^2/h)*lg (1/p c) := by gcongr; linarith
    linarith
  by_cases hs : Even (t-h)
  · exact fin t (Or.inl rfl) (parts_exact (hp a₀) ha₀ (p1 a₀) h1 val hk c z hz hc h2 ht htn hs ha)
  · have he : e = false := by
      cases e
      · rfl
      · exact absurd (hpar rfl) hs
    have ho' : ∃ q, t-h = 2*q+1 := Nat.not_even_iff_odd.1 hs
    obtain ⟨q, hq⟩ := ho'
    exact fin (t-1) (Or.inr ⟨rfl, he⟩) (parts_exact (hp a₀) ha₀ (p1 a₀) h1 val hk c z hz hc h2 (by omega) (by omega) ⟨q, by omega⟩ ha)

end FiniteMath.SymmLaws
