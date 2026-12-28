module

public import Review.BlocksErrorProof.Gap
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Fewer trials show no more -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι] {μ ν : Measure (ι → ℝ)}

/-- Sequences with equal counts are rearrangements of each other. -/
theorem exists_perm {κ : Type*} {n : ℕ} (x y : Fin n → κ)
    (h : ∀ k, (univ.filter fun j => x j = k).card = (univ.filter fun j => y j = k).card) :
    ∃ π : Equiv.Perm (Fin n), ∀ j, y (π j) = x j := by
  have e : ∀ k, Nonempty ({j // x j = k} ≃ {j // y j = k}) := fun k => by
    refine Fintype.card_eq.mp ?_
    rw [Fintype.card_subtype, Fintype.card_subtype, h k]
  exact ⟨Equiv.ofFiberEquiv fun k => (e k).some, fun j => Equiv.ofFiberEquiv_map _ j⟩

/-- Dropping trial j lowers one count by one. -/
theorem card_drop {κ : Type*} {n : ℕ} (x : Fin (n+1) → κ) (j : Fin (n+1)) (k : κ) :
    (univ.filter fun i => x (j.succAbove i) = k).card + (if x j = k then 1 else 0) =
      (univ.filter fun i => x i = k).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ j, add_comm]

/-- Kinds of reports for which a report without one trial can be read off the report,
up to the choice of the trial. -/
def Drops (R : Kind ι) : Prop := ∀ (B : Finset ι) (n : ℕ) (x y : Fin (n+1) → ι), R B (n+1) x y →
  ∃ π : Equiv.Perm (Fin (n+1)), ∀ j,
    R B n (fun i => x (j.succAbove i)) (fun i => y ((π j).succAbove i))

theorem kept_drops : Drops (kept (ι := ι)) := by
  intro B n x y h
  obtain ⟨π, hπ⟩ := exists_perm x y h
  refine ⟨π, fun j k => ?_⟩
  have h1 := card_drop x j k
  have h2 := card_drop y (π j) k
  have h3 := h k
  rw [hπ j] at h2
  unfold count at *
  beta_reduce at *
  omega

theorem lost_drops : Drops (lost (ι := ι)) := by
  rintro B n x y ⟨σ, out, h⟩
  have flip : ∀ (m : ℕ) (z : Fin m → ι) k,
      (univ.filter fun j => σ (z j) = σ k).card = count z k := fun m z k => by
    simp only [count, σ.apply_eq_iff_eq]
  obtain ⟨π, hπ⟩ := exists_perm x (fun j => σ (y j)) (by
    intro k
    obtain ⟨k, rfl⟩ := σ.surjective k
    rw [flip]; exact h k)
  refine ⟨π, fun j => ⟨σ, out, fun k => ?_⟩⟩
  have h1 := card_drop x j (σ k)
  have h2 := card_drop y (π j) k
  have h3 := h k
  rw [← hπ j] at h1
  simp only [σ.apply_eq_iff_eq] at h1
  unfold count at *
  beta_reduce at *
  omega

theorem pooled_drops : Drops (pooled (ι := ι)) := by
  intro B n x y h
  obtain ⟨π, hπ⟩ := exists_perm (fun j => merge B (x j)) (fun j => merge B (y j)) (by
    have := (alike_id _ _).mp ((pooled_alike B x y).mpr h)
    exact this)
  refine ⟨π, fun j k hk => ?_⟩
  have h1 := card_drop x j k
  have h2 := card_drop y (π j) k
  have h3 := h k hk
  have h4 : ∀ a, a = k ↔ merge B a = some k :=
    fun a => ⟨fun h => by rw [h]; exact merge_some hk, fun h => (merge_eq_some h).1⟩
  have h5 : x j = k ↔ y (π j) = k := by
    have := hπ j
    rw [h4, h4, this]
  have h6 : (if x j = k then 1 else 0) = if y (π j) = k then 1 else 0 := by
    split_ifs with u v v
    · rfl
    · exact absurd (h5.mp u) v
    · exact absurd (h5.mpr v) u
    · rfl
  rw [h6] at h1
  unfold count at *
  beta_reduce at *
  omega

theorem sum_drop (hμ : isLaw μ) (hν : isLaw ν) {n : ℕ} (E : Finset (Fin n → ι)) (j : Fin (n+1)) :
    ∑ x : Fin (n+1) → ι with (fun i => x (j.succAbove i)) ∈ E, moment μ ν (count x) =
      ∑ x ∈ E, moment μ ν (count x) := by
  rw [Finset.sum_filter, ← (Fin.insertNthEquiv (fun _ : Fin (n+1) => ι) j).sum_comp,
    Fintype.sum_prod_type_right]
  simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]
  have each : ∀ x : Fin n → ι, ∑ i, moment μ ν (count (Fin.insertNth (α := fun _ => ι) j i x)) =
      moment μ ν (count x) := by
    intro x
    rw [← seq_moment, ← gap_congr hμ hν (f := fun p => ∑ i, p i * ∏ j, p (x j))
      (fun p hp => by rw [← Finset.sum_mul, hp.2, one_mul]), gap_sum hμ hν _ (by fun_prop)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← seq_moment]
    congr 1
    funext p
    rw [Fin.prod_univ_succAbove _ j]
    simp
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ E)]
  rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i _ =>
    ite_eq_left (Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr (s₁ := univ.filter fun x => x ∉ E) rfl fun x hx =>
    Finset.sum_congr rfl fun i _ => ite_eq_right (Finset.mem_filter.mp hx).2]
  simp only [each, Finset.sum_const_zero, add_zero]
  congr 1
  ext x; simp

/-- One more trial does not make the distance smaller. -/
theorem distance_succ {R : Kind ι} (hR : Drops R) (hμ : isLaw μ) (hν : isLaw ν) (B : Finset ι)
    (n : ℕ) : distance R B n μ ν ≤ distance R B (n+1) μ ν := by
  refine distance_le (distance_nonneg _ _ _) fun E hE => ?_
  rw [eventChance_sub hμ hν]
  -- how many trials can be dropped to land in E
  let d : (Fin (n+1) → ι) → ℕ := fun x =>
    (univ.filter fun j : Fin (n+1) => (fun i => x (j.succAbove i)) ∈ E).card
  have hd : ∀ x y, R B (n+1) x y → d x = d y := by
    intro x y h
    obtain ⟨π, hπ⟩ := hR B n x y h
    refine Finset.card_bij (fun j _ => π j) (fun j hj => ?_) (fun _ _ _ _ h => π.injective h)
      fun j hj => ?_
    · simpa [← hE _ _ (hπ j)] using hj
    · refine ⟨π.symm j, ?_, by simp⟩
      have := hπ (π.symm j)
      rw [π.apply_symm_apply] at this
      simpa [hE _ _ this] using hj
  let F : ℕ → Finset (Fin (n+1) → ι) := fun t => univ.filter fun x => t < d x
  have hF : ∀ t, readable R B (F t) := fun t x y h => by simp [F, hd x y h]
  have hle : ∀ x, d x ≤ n+1 := fun x => (Finset.card_le_univ _).trans (by simp)
  have key : ((n+1 : ℕ) : ℝ) * ∑ x ∈ E, moment μ ν (count x) =
      ∑ t ∈ range (n+1), ∑ x ∈ F t, moment μ ν (count x) := by
    calc _ = ∑ j : Fin (n+1), ∑ x : Fin (n+1) → ι with (fun i => x (j.succAbove i)) ∈ E,
          moment μ ν (count x) := by
          rw [Finset.sum_congr rfl fun j _ => sum_drop hμ hν E j]; simp
      _ = ∑ x : Fin (n+1) → ι, (d x : ℝ) * moment μ ν (count x) := by
          simp only [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = _ := by
          simp only [F, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 2
          have : (range (n+1)).filter (fun t => t < d x) = range (d x) := by
            ext t; have := hle x; simp; omega
          rw [this, card_range]
  have bd : |∑ t ∈ range (n+1), ∑ x ∈ F t, moment μ ν (count x)| ≤
      ((n+1 : ℕ) : ℝ) * distance R B (n+1) μ ν := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun t _ => ?_).trans
      (by rw [card_range, nsmul_eq_mul]))
    rw [← eventChance_sub hμ hν]
    exact le_distance (hF t)
  rw [← key, abs_mul, Nat.abs_cast] at bd
  exact le_of_mul_le_mul_left bd (by positivity)

theorem distance_mono {R : Kind ι} (hR : Drops R) (hμ : isLaw μ) (hν : isLaw ν) (B : Finset ι) :
    Monotone fun n => distance R B n μ ν :=
  monotone_nat_of_le_succ (distance_succ hR hμ hν B)

theorem worst_mono {R : Kind ι} (hR : Drops R) (hμ : isLaw μ) (hν : isLaw ν) (b : ℕ) :
    Monotone fun n => worst R b n μ ν := fun _ n h =>
  Real.iSup_le (fun B => (distance_mono hR hμ hν B.1 h).trans (distance_le_worst R B.2 n))
    (worst_nonneg _ _ _)

end ChangingBlocks
