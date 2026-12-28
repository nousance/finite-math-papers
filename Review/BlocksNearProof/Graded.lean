module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Review.BlocksErrorProof.Degree

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Polynomials by degree -/

noncomputable section
open Finset
open scoped Classical
namespace ChangingBlocks
namespace Near

variable {ι : Type*} [Fintype ι]

/-- The span of the monomials whose exponents satisfy a condition. -/
def Sp (p : (ι →₀ ℕ) → Prop) : Submodule ℝ (MvPolynomial ι ℝ) :=
  Submodule.span ℝ {f | ∃ m, p m ∧ f = MvPolynomial.monomial m 1}

theorem expand (f : MvPolynomial ι ℝ) :
    f = ∑ m ∈ f.support, f.coeff m • MvPolynomial.monomial m (1:ℝ) := by
  conv_lhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

theorem mem_Sp {p : (ι →₀ ℕ) → Prop} {f : MvPolynomial ι ℝ} (h : ∀ m ∈ f.support, p m) :
    f ∈ Sp p := by
  rw [expand f]
  exact Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, h m hm, rfl⟩)

theorem Sp_support {p : (ι →₀ ℕ) → Prop} {f : MvPolynomial ι ℝ} (h : f ∈ Sp p) :
    ∀ m ∈ f.support, p m := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m, hm, rfl⟩ := hf
    intro m' hm'
    have := MvPolynomial.support_monomial_subset hm'
    rwa [Finset.mem_singleton.mp this]
  | zero => intro m hm; simp at hm
  | add f g _ _ h1 h2 =>
    intro m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with k | k
    · exact h1 m k
    · exact h2 m k
  | smul c f _ h1 => intro m hm; exact h1 m (MvPolynomial.support_smul hm)

theorem Sp_mono {p q : (ι →₀ ℕ) → Prop} (h : ∀ m, p m → q m) : Sp p ≤ Sp q :=
  Submodule.span_mono fun _ ⟨m, hm, e⟩ => ⟨m, h m hm, e⟩

theorem Sp_mul {p q r : (ι →₀ ℕ) → Prop} (h : ∀ m m', p m → q m' → r (m + m'))
    {f g : MvPolynomial ι ℝ} (hf : f ∈ Sp p) (hg : g ∈ Sp q) : f * g ∈ Sp r := by
  have : Sp p * Sp q ≤ Sp r := by
    unfold Sp
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨m, hm, rfl⟩, _, ⟨m', hm', rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨m + m', h m m' hm hm', ?_⟩
    change MvPolynomial.monomial m (1:ℝ) * MvPolynomial.monomial m' 1 = _
    rw [MvPolynomial.monomial_mul_monomial, one_mul]
  exact this (Submodule.mul_mem_mul hf hg)

/-- A functional that is zero on the monomials is zero on the span. -/
theorem Sp_zero {p : (ι →₀ ℕ) → Prop} (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (h : ∀ m, p m → L (MvPolynomial.monomial m 1) = 0) {f : MvPolynomial ι ℝ} (hf : f ∈ Sp p) :
    L f = 0 := by
  have : Sp p ≤ LinearMap.ker L := by
    unfold Sp
    rw [Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    exact h m hm
  exact this hf

/-- Degree less than s. -/
def Low (s : ℕ) : Submodule ℝ (MvPolynomial ι ℝ) := Sp fun m => ∑ i, m i < s

/-- Forms of degree s. -/
def Hom (s : ℕ) : Submodule ℝ (MvPolynomial ι ℝ) := Sp fun m => ∑ i, m i = s

theorem Low_mono {s t : ℕ} (h : s ≤ t) : (Low s : Submodule ℝ (MvPolynomial ι ℝ)) ≤ Low t :=
  Sp_mono fun _ hm => lt_of_lt_of_le hm h

theorem Hom_low (s : ℕ) : (Hom s : Submodule ℝ (MvPolynomial ι ℝ)) ≤ Low (s+1) :=
  Sp_mono fun _ hm => Nat.lt_succ_of_le hm.le

theorem Low_mul {s t : ℕ} {f g : MvPolynomial ι ℝ} (hf : f ∈ Low s) (hg : g ∈ Low (t+1)) :
    f * g ∈ Low (s+t) := Sp_mul (fun m m' h h' => by
  simp only [add_apply, Finset.sum_add_distrib]; omega) hf hg

theorem Low_mul' {s t : ℕ} {f g : MvPolynomial ι ℝ} (hf : f ∈ Low (s+1)) (hg : g ∈ Low t) :
    f * g ∈ Low (s+t) := by
  rw [mul_comm, add_comm]; exact Low_mul hg hf

theorem Hom_mul {s t : ℕ} {f g : MvPolynomial ι ℝ} (hf : f ∈ Hom s) (hg : g ∈ Hom t) :
    f * g ∈ Hom (s+t) := Sp_mul (fun m m' h h' => by
  simp only [add_apply, Finset.sum_add_distrib]; omega) hf hg

theorem X_hom (i : ι) : (MvPolynomial.X i : MvPolynomial ι ℝ) ∈ Hom 1 :=
  Submodule.subset_span ⟨Finsupp.single i 1, by simp [Finsupp.single_apply], rfl⟩

theorem one_hom : (1 : MvPolynomial ι ℝ) ∈ Hom 0 :=
  Submodule.subset_span ⟨0, by simp, rfl⟩

/-- Products of powers in a graded family. -/
theorem graded_prod {G : ℕ → Submodule ℝ (MvPolynomial ι ℝ)} (one : 1 ∈ G 0)
    (mul : ∀ s t f g, f ∈ G s → g ∈ G t → f * g ∈ G (s+t)) {y : ι → MvPolynomial ι ℝ}
    (hy : ∀ i, y i ∈ G 1) (c : ι → ℕ) : ∏ i, y i ^ c i ∈ G (∑ i, c i) := by
  have pw : ∀ i k, y i ^ k ∈ G k := by
    intro i k
    induction k with
    | zero => simpa using one
    | succ k ih => rw [pow_succ]; exact mul _ _ _ _ ih (hy i)
  have : ∀ s : Finset ι, ∏ i ∈ s, y i ^ c i ∈ G (∑ i ∈ s, c i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact mul _ _ _ _ (pw i _) ih
  exact this univ

theorem monomial_prod (m : ι →₀ ℕ) :
    MvPolynomial.monomial m (1:ℝ) = ∏ i, MvPolynomial.X i ^ m i := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

theorem peel {m : ι →₀ ℕ} {t : ℕ} (hm : ∑ i, m i = t + 1) :
    ∃ (i : ι) (m' : ι →₀ ℕ), m = m' + Finsupp.single i 1 ∧ ∑ i, m' i = t := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i, m i ≠ 0)
  have e : m = (m - Finsupp.single i 1 : ι →₀ ℕ) + Finsupp.single i 1 := by
    ext j
    rw [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with k
    · subst k; omega
    · omega
  refine ⟨i, _, e, ?_⟩
  have h1 : ∑ j, m j = ∑ j, (m - Finsupp.single i 1 : ι →₀ ℕ) j + 1 := by
    conv_lhs => rw [e]
    simp only [add_apply, Finset.sum_add_distrib]
    simp [Finsupp.single_apply]
  omega

/-- The limit of a sequence of violations, as far as the algebra needs it. -/
structure Limit (ι : Type*) [Fintype ι] (b h n : ℕ) where
  L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ
  E : Submodule ℝ (MvPolynomial ι ℝ)
  deg : E ≤ Low h
  vis : ∀ m : ι →₀ ℕ, ∑ i, m i ≤ n → (∃ B : Finset ι, B.card = b ∧ ∀ i ∈ B, m i = 0) →
    L (MvPolynomial.monomial m 1) = 0
  sum : ∀ f ∈ Low n, L ((∑ i, MvPolynomial.X i - 1) * f) = 0
  cs : ∀ f ∈ E, ∀ g ∈ E, ∀ t ≤ 1, 2*h-2+t ≤ n → ∀ q ∈ Low (t+1), L (f*f) = 0 → L (f*g*q) = 0
  mul : ∀ i, ∀ f ∈ E, f ∈ Low (h-1) → MvPolynomial.X i * f ∈ E
  dim : ∃ w : Fin h → MvPolynomial ι ℝ →ₗ[ℝ] ℝ, ∀ f ∈ Low h, (∀ k, w k f = 0) → f ∈ E
  sumE : ∑ i, MvPolynomial.X i - 1 ∈ E
  nz : ∃ m : ι →₀ ℕ, ∑ i, m i ≤ n ∧ L (MvPolynomial.monomial m 1) ≠ 0
  proper : ∃ q ∈ Hom (h-1), ¬ ∃ f ∈ E, f - q ∈ Low (h-1)

namespace Limit

variable {b h n : ℕ} (D : Limit ι b h n)

/-- The leading parts in degree s. -/
def Lead (s : ℕ) : Submodule ℝ (MvPolynomial ι ℝ) where
  carrier := {q | q ∈ Hom s ∧ ∃ f ∈ D.E, f - q ∈ Low s}
  zero_mem' := ⟨Submodule.zero_mem _, 0, D.E.zero_mem, by rw [sub_zero]; exact Submodule.zero_mem _⟩
  add_mem' := by
    rintro p q ⟨hp, f, hf, lf⟩ ⟨hq, g, hg, lg⟩
    refine ⟨Submodule.add_mem _ hp hq, f + g, D.E.add_mem hf hg, ?_⟩
    rw [add_sub_add_comm]; exact Submodule.add_mem _ lf lg
  smul_mem' := by
    rintro c p ⟨hp, f, hf, lf⟩
    refine ⟨Submodule.smul_mem _ c hp, c • f, D.E.smul_mem c hf, ?_⟩
    rw [← smul_sub]; exact Submodule.smul_mem _ c lf

theorem lead_X {s : ℕ} (hs : s + 1 ≤ h - 1) {q : MvPolynomial ι ℝ} (hq : q ∈ D.Lead s) (i : ι) :
    q * MvPolynomial.X i ∈ D.Lead (s+1) := by
  obtain ⟨hq, f, hf, lf⟩ := hq
  have low : f ∈ Low (s+1) := by
    have := Submodule.add_mem _ (Low_mono (Nat.le_succ s) lf) (Hom_low s hq)
    rwa [sub_add_cancel] at this
  refine ⟨Hom_mul hq (X_hom i), MvPolynomial.X i * f, D.mul i f hf (Low_mono hs low), ?_⟩
  have : MvPolynomial.X i * f - q * MvPolynomial.X i = (f - q) * MvPolynomial.X i := by ring
  rw [this]
  exact Low_mul lf (Hom_low 1 (X_hom i))

theorem lead_mul {s t : ℕ} (hs : s + t ≤ h - 1) {q r : MvPolynomial ι ℝ} (hq : q ∈ D.Lead s)
    (hr : r ∈ Hom t) : q * r ∈ D.Lead (s+t) := by
  have mono : ∀ t, s + t ≤ h - 1 → ∀ m : ι →₀ ℕ, ∑ i, m i = t →
      q * MvPolynomial.monomial m 1 ∈ D.Lead (s+t) := by
    intro t
    induction t with
    | zero =>
      intro _ m hm
      have : m = 0 := by ext i; exact (Finset.sum_eq_zero_iff.mp hm) i (mem_univ i)
      subst this
      simpa using hq
    | succ t ih =>
      intro hs m hm
      obtain ⟨i, m, rfl, c⟩ := peel hm
      have := D.lead_X (by omega : (s+t)+1 ≤ h-1) (ih (by omega) _ c) i
      rw [mul_assoc, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul] at this
      exact this
  rw [expand r, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [mul_smul_comm]
  exact Submodule.smul_mem _ _ (mono t hs m (Sp_support hr m hm))

/-- In no degree are all forms leading parts. -/
theorem exists_not_lead {s : ℕ} (hs : s ≤ h - 1) : ∃ q ∈ Hom s, q ∉ D.Lead s := by
  by_contra full
  push Not at full
  have step : ∀ t, s + t ≤ h - 1 → ∀ q ∈ Hom (s+t), q ∈ D.Lead (s+t) := by
    intro t
    induction t with
    | zero => exact fun _ => full
    | succ t ih =>
      intro hs q hq
      rw [expand q]
      refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
      have hm := Sp_support hq m hm
      obtain ⟨i, m, rfl, c⟩ := peel (hm : ∑ i, m i = (s+t)+1)
      have := D.lead_X (by omega : (s+t)+1 ≤ h-1)
        (ih (by omega) _ (Submodule.subset_span ⟨_, c, rfl⟩)) i
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul] at this
      exact this
  obtain ⟨q, hq, no⟩ := D.proper
  have := step (h-1-s) (by omega) q (by rwa [Nat.add_sub_cancel' hs])
  rw [Nat.add_sub_cancel' hs] at this
  exact no this.2

/-- The leading linear forms have codimension at most one. -/
theorem lead_one (hh : 2 ≤ h) {l l' : MvPolynomial ι ℝ} (hl : l ∈ Hom 1) (hl' : l' ∈ Hom 1) :
    ∃ c c' : ℝ, (c ≠ 0 ∨ c' ≠ 0) ∧ c • l + c' • l' ∈ D.Lead 1 := by
  by_contra no
  push Not at no
  choose! q0 hq0 nq0 using fun s (hs : s ≤ h - 1) => D.exists_not_lead hs
  let q : ℕ → MvPolynomial ι ℝ := fun s => if s = 1 then l else q0 s
  have hq : ∀ s ≤ h - 1, q s ∈ Hom s := by
    intro s hs
    by_cases e : s = 1
    · subst e; simpa [q] using hl
    · simpa [q, e] using hq0 s hs
  obtain ⟨w, hw⟩ := D.dim
  let part : (Option (Fin h) → ℝ) → ℕ → MvPolynomial ι ℝ := fun c s =>
    (if k : s < h then c (some ⟨s, k⟩) else 0) • q s + (if s = 1 then c none else 0) • l'
  let F : (Option (Fin h) → ℝ) →ₗ[ℝ] MvPolynomial ι ℝ :=
    { toFun := fun c => ∑ s ∈ range h, part c s
      map_add' := fun c e => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs => ?_
        simp only [part, Finset.mem_range.mp hs, dite_true, Pi.add_apply]
        split_ifs <;> module
      map_smul' := fun a c => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        simp only [part, Finset.mem_range.mp hs, dite_true, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        split_ifs <;> module }
  let T : (Option (Fin h) → ℝ) →ₗ[ℝ] (Fin h → ℝ) := LinearMap.pi fun k => w k ∘ₗ F
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) (by simp))
  have hom : ∀ s < h, part c s ∈ Hom s := by
    intro s hs
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hq s (by omega))) ?_
    split_ifs with e
    · subst e; exact Submodule.smul_mem _ _ hl'
    · rw [zero_smul]; exact Submodule.zero_mem _
  have low : F c ∈ Low h := Submodule.sum_mem _ fun s hs =>
    Low_mono (Finset.mem_range.mp hs) (Hom_low s (hom s (Finset.mem_range.mp hs)))
  have mem : F c ∈ D.E := hw _ low fun k => congrFun (LinearMap.mem_ker.mp hc) k
  let act : ℕ → Prop := fun s => (∃ k : s < h, c (some ⟨s, k⟩) ≠ 0) ∨ (s = 1 ∧ c none ≠ 0)
  have ex : ((range h).filter act).Nonempty := by
    obtain ⟨o, ho⟩ := Function.ne_iff.mp c0
    cases o with
    | none => exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inr ⟨rfl, ho⟩⟩⟩
    | some s => exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr s.2, Or.inl ⟨s.2, ho⟩⟩⟩
  obtain ⟨s, hs, top⟩ := ((range h).filter act).exists_max_image id ex
  obtain ⟨hs, as⟩ := Finset.mem_filter.mp hs
  have hs := Finset.mem_range.mp hs
  have zero : ∀ t ∈ range h, s < t → part c t = 0 := by
    intro t ht lt
    have ht' := Finset.mem_range.mp ht
    have na : ¬ act t := fun a => absurd (top t (Finset.mem_filter.mpr ⟨ht, a⟩)) (not_le.mpr lt)
    simp only [act, not_or, not_exists, not_and, not_not] at na
    simp only [part, dite_eq_left ht', na.1 ht', zero_smul, zero_add]
    split_ifs with e
    · rw [na.2 e, zero_smul]
    · rw [zero_smul]
  have lead : part c s ∈ D.Lead s := by
    refine ⟨hom s hs, F c, mem, ?_⟩
    have : F c - part c s = ∑ t ∈ (range h).erase s, part c t := by
      change ∑ t ∈ range h, part c t - part c s = _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hs), add_sub_cancel_left]
    rw [this]
    refine Submodule.sum_mem _ fun t ht => ?_
    obtain ⟨ne, ht⟩ := Finset.mem_erase.mp ht
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact Low_mono lt (Hom_low t (hom t (Finset.mem_range.mp ht)))
    · rw [zero t ht gt]; exact Submodule.zero_mem _
  by_cases e : s = 1
  · subst e
    simp only [part, dite_eq_left hs, ite_true, q] at lead
    refine no _ _ ?_ lead
    rcases as with ⟨_, a⟩ | ⟨_, a⟩
    · exact Or.inl a
    · exact Or.inr a
  · have a : c (some ⟨s, hs⟩) ≠ 0 := by
      rcases as with ⟨_, a⟩ | ⟨a, _⟩
      · exact a
      · exact absurd a e
    simp only [part, dite_eq_left hs, ite_eq_right e, zero_smul, add_zero, q] at lead
    have := Submodule.smul_mem _ (c (some ⟨s, hs⟩))⁻¹ lead
    rw [smul_smul, inv_mul_cancel₀ a, one_smul] at this
    exact nq0 s (by omega) this

end Limit
end Near
end ChangingBlocks
