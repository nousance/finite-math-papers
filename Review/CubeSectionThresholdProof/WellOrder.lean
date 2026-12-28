module

public import Review.CubeSectionThresholdProof.Constraints

@[expose] public section

/-! # The probabilities of constraints of bounded width are well-ordered

`Σ_w` (here `Probs w`) is the set of the numbers `Pr(I)` for the finite sets `I` of constraints of
width at most `w`, on all finite sets of variables. It has no infinite strictly increasing sequence,
and every nonempty subset has a largest element (Section 12.2; the paper cites Tantau [Tan,
Theorem 1.1] for this). The proof is by induction on `w`. For `α > 0` and `Pr(I) ≥ α`, a maximal
family of disjoint constraints that do not hold everywhere has fewer than `q` members, where
`(1 - 2^(-(w+1)))^q < α`, so the union `H` of their variables has at most `(w+1) q` elements, and
`Pr(I)` is the average of the numbers `Pr(I|β) ∈ Σ_w` over the assignments `β` of `H`. Dickson's lemma
(`Set.PartiallyWellOrderedOn.pi`) then applies to these vectors. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionThresholds.Thr

open Finset
open scoped Classical

/-- `Σ_w`: the probabilities of the finite sets of constraints of width at most `w`. -/
def Probs (w : ℕ) : Set ℝ :=
  {p | ∃ (Ω : Type) (_ : Fintype Ω) (I : Finset (Constraint Ω)), (∀ c ∈ I, #c.vars ≤ w) ∧
    prob I = p}

theorem mem_probs {Ω : Type} [Fintype Ω] {w : ℕ} {I : Finset (Constraint Ω)}
    (h : ∀ c ∈ I, #c.vars ≤ w) : prob I ∈ Probs w :=
  ⟨Ω, inferInstance, I, h, rfl⟩

theorem probs_mono {w w' : ℕ} (h : w ≤ w') : Probs w ⊆ Probs w' := by
  rintro p ⟨Ω, _, I, hI, rfl⟩
  exact mem_probs fun c hc => (hI c hc).trans h

theorem probs_nonneg {w : ℕ} {p : ℝ} (hp : p ∈ Probs w) : 0 ≤ p := by
  obtain ⟨Ω, _, I, _, rfl⟩ := hp
  exact prob_nonneg I

theorem probs_le_one {w : ℕ} {p : ℝ} (hp : p ∈ Probs w) : p ≤ 1 := by
  obtain ⟨Ω, _, I, _, rfl⟩ := hp
  exact prob_le_one I

/-- A constraint without variables that holds nowhere has probability zero. -/
theorem zero_mem_probs (w : ℕ) : (0:ℝ) ∈ Probs w := by
  let c : Constraint Unit := ⟨∅, ∅⟩
  have h : prob ({c} : Finset (Constraint Unit)) = 0 := by
    rw [prob_eq]
    have : count ({c} : Finset (Constraint Unit)) = 0 := by
      unfold count
      rw [card_eq_zero]
      exact filter_false_of_mem fun x _ h => h c (mem_singleton_self c)
    simp [this]
  rw [← h]
  exact mem_probs fun d hd => by rw [mem_singleton.mp hd]; simp [c]

theorem one_mem_probs (w : ℕ) : (1:ℝ) ∈ Probs w := by
  rw [← prob_empty (Ω := Unit)]
  exact mem_probs fun c hc => absurd hc (notMem_empty c)

/-- `Σ_0 = {0, 1}`: a constraint without variables holds everywhere or nowhere. -/
theorem probs_zero : Probs 0 ⊆ {0, 1} := by
  rintro p ⟨Ω, _, I, hI, rfl⟩
  by_cases h : ∀ x, ∀ c ∈ I, c.Holds x
  · right
    rw [prob_eq]
    have : count I = 2 ^ Fintype.card Ω := by
      rw [← card_assignments, ← card_univ]
      unfold count
      congr 1
      exact filter_true_of_mem fun x _ => h x
    rw [this]
    push_cast
    exact div_self (by positivity)
  · left
    push Not at h
    obtain ⟨x₀, c, hc, hx₀⟩ := h
    have hv : c.vars = ∅ := card_eq_zero.mp (Nat.le_zero.mp (hI c hc))
    rw [prob_eq]
    have : count I = 0 := by
      unfold count
      rw [card_eq_zero]
      exact filter_false_of_mem fun x _ hx => hx₀ ((holds_of_vars_empty hv x x₀).mp (hx c hc))
    simp [this]

/-- `≥` is a preorder on `ℝ`. -/
instance geIsPreorder : IsPreorder ℝ (· ≥ ·) where
  refl a := le_refl a
  trans _ _ _ h₁ h₂ := le_trans h₂ h₁

/-- The average of a vector indexed by the assignments of `Fin h`. -/
def avg (h : ℕ) (u : (Fin h → Bool) → ℝ) : ℝ := (∑ γ, u γ) / 2 ^ h

/-- For `α > 0` the numbers of `Σ_(w+1)` that are at least `α` are averages of vectors with
coordinates in `Σ_w`, of boundedly many lengths. -/
theorem probs_succ_subset (w : ℕ) {α : ℝ} {q : ℕ} (hq : (1 - 1 / 2 ^ (w + 1) : ℝ) ^ q < α) :
    Probs (w + 1) ∩ Set.Ici α ⊆
      ⋃ h ∈ range ((w + 1) * q + 1), avg h '' Set.univ.pi fun _ => Probs w := by
  rintro p ⟨⟨Ω, _, I, hI, rfl⟩, hp⟩
  rw [Set.mem_Ici] at hp
  rcases decompose w q I hI with ⟨J, hJI, hJ, hJp⟩ | ⟨I₀, -, H, hpr, hH, hw⟩
  · exfalso
    have := prob_anti hJI
    linarith
  · rw [Set.mem_iUnion₂]
    refine ⟨#H, mem_range.mpr (by omega), ?_⟩
    let σ : (Fin #H → Bool) ≃ (H → Bool) := (Equiv.arrowCongr H.equivFin (Equiv.refl Bool)).symm
    refine ⟨fun γ => prob (restrSet I₀ H (σ γ)),
      Set.mem_univ_pi.mpr fun γ => mem_probs (width_restrSet hw _), ?_⟩
    simp only [avg]
    rw [← hpr, prob_average I₀ H, Equiv.sum_comp σ (fun β => prob (restrSet I₀ H β))]

theorem probs_succ_pwo (w : ℕ) (ih : (Probs w).PartiallyWellOrderedOn (· ≥ ·)) {α : ℝ}
    (hα : 0 < α) : (Probs (w + 1) ∩ Set.Ici α).PartiallyWellOrderedOn (· ≥ ·) := by
  have hρ : (1 - 1 / 2 ^ (w + 1) : ℝ) < 1 := by
    have : (0:ℝ) < 1 / 2 ^ (w + 1) := by positivity
    linarith
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one hα hρ
  refine Set.PartiallyWellOrderedOn.mono ?_ (probs_succ_subset w hq)
  rw [Finset.partiallyWellOrderedOn_bUnion]
  intro h _
  refine (Set.PartiallyWellOrderedOn.pi fun _ => ih).image_of_monotone_on ?_
  intro a _ b _ hab
  simp only [avg, ge_iff_le]
  gcongr with i
  exact hab i

/-- `Σ_w` is partially well-ordered by `≥`: every sequence has `m < n` with `f m ≥ f n`. -/
theorem probs_pwo (w : ℕ) : (Probs w).PartiallyWellOrderedOn (· ≥ ·) := by
  induction w with
  | zero => exact ((Set.toFinite _).subset probs_zero).partiallyWellOrderedOn
  | succ w ih =>
    rw [Set.partiallyWellOrderedOn_iff_exists_lt]
    intro f hf
    by_cases h1 : f 0 ≥ f 1
    · exact ⟨0, 1, by omega, h1⟩
    by_cases h2 : ∃ n, f 1 ≥ f (n + 2)
    · obtain ⟨n, hn⟩ := h2
      exact ⟨1, n + 2, by omega, hn⟩
    push Not at h1 h2
    have hα : 0 < f 1 := lt_of_le_of_lt (probs_nonneg (hf 0)) h1
    obtain ⟨m, n, hmn, h⟩ := (probs_succ_pwo w ih hα).exists_lt (f := fun n => f (n + 2))
      fun n => ⟨hf (n + 2), (h2 n).le⟩
    exact ⟨m + 2, n + 2, by omega, h⟩

/-- `Σ_w` contains no infinite strictly increasing sequence. -/
theorem no_strictMono (w : ℕ) (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Probs w) : ¬ StrictMono f := by
  intro hs
  obtain ⟨m, n, hmn, h⟩ := (probs_pwo w).exists_lt hf
  exact absurd (hs hmn) (not_lt.mpr h)

/-- Every nonempty subset of `Σ_w` has a largest element. -/
theorem exists_max (w : ℕ) {S : Set ℝ} (hS : S ⊆ Probs w) (hne : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, b ≤ a := by
  by_contra hno
  push Not at hno
  choose! g hgS hg using hno
  obtain ⟨a₀, ha₀⟩ := hne
  let f : ℕ → ℝ := fun n => g^[n] a₀
  have hfS : ∀ n, f n ∈ S := by
    intro n
    induction n with
    | zero => exact ha₀
    | succ n ih =>
      simp only [f, Function.iterate_succ_apply']
      exact hgS _ ih
  have hmono : StrictMono f := strictMono_nat_of_lt_succ fun n => by
    simp only [f, Function.iterate_succ_apply']
    exact hg _ (hfS n)
  exact no_strictMono w f (fun n => hS (hfS n)) hmono

/-- The largest element of `Σ_w` below `α > 0`. -/
theorem exists_max_below (w : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ α' ∈ Probs w, α' < α ∧ ∀ p ∈ Probs w, p < α → p ≤ α' := by
  obtain ⟨a, ha, hmax⟩ := exists_max w (S := Probs w ∩ Set.Iio α) Set.inter_subset_left
    ⟨0, zero_mem_probs w, hα⟩
  exact ⟨a, ha.1, ha.2, fun p hp hpα => hmax p ⟨hp, hpα⟩⟩

end FiniteMath.Verification.CubeSectionThresholds.Thr
