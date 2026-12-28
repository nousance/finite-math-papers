module

public import Review.SymmSharpProof.Stage

@[expose] public section

/-! # Sparse steps and the extraction of one label pair -/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Matrix FiniteMath.SymmCount
open scoped Classical

variable {s R q : ℕ} {a H A η : ℝ} {u : Fin s → Bool → ℝ} {U : Board s}

def neighbours (U : Board s) (u : Fin s → Bool → ℝ) (q : ℕ) (X : State s R) (x : Cube s) :=
  ∑ i, mass (wgt u) ((active q (X i)).filter (Compatible U x))

def heavyAt (U : Board s) (u : Fin s → Bool → ℝ) (q : ℕ) (η : ℝ) (X : State s R) (i : Fin R) :=
  (active q (X i)).filter fun x => η * total u q X < neighbours U u q X x

def keep (X Y : Finset (Cube s)) (q : ℕ) := if q < dim X then X ∩ Y else X

theorem keep_sub (X Y : Finset (Cube s)) (q : ℕ) : keep X Y q ⊆ X := by
  unfold keep; split
  · exact inter_subset_left
  · exact Subset.rfl

theorem kept_active (X Y : Finset (Cube s)) (q : ℕ) : active q (keep X Y q) ⊆ Y := by
  by_cases hi : q < dim X
  · refine (active_sub _ _).trans ?_
    rw [keep, ite_eq_left hi]
    exact inter_subset_right
  · have low := (dim_le (keep_sub X Y q)).trans (not_lt.1 hi)
    rw [active, ite_eq_right (not_lt.2 low)]
    exact empty_subset _

theorem keep_mem {X Y : Finset (Cube s)} {x : Cube s} (h : x ∈ X)
    (h' : q < dim X → x ∈ Y) : x ∈ keep X Y q := by
  unfold keep; split
  · exact mem_inter.2 ⟨h, h' ‹_›⟩
  · exact h

/-- Either restrict every active label to its heavy choices or record
one light choice and restrict all the others to its neighbours. -/
theorem sparse_step (hu : IsGrid a u) (rs : R ≤ s) {X : State s R}
    (sparse : (∑ i, mass (wgt u) (heavyAt U u q η X i)) ≤ η * total u q X) :
    Shrinks U u η q X := by
  let heavy : State s R := fun i => keep (X i) (heavyAt U u q η X i) q
  let light : Fin R × Cube s → State s R := fun z i =>
    if i = z.1 then {z.2} else keep (X i) ((active q (X i)).filter (Compatible U z.2)) q
  let I := (univ : Finset (Fin R × Cube s)).filter fun z =>
    z.2 ∈ X z.1 ∧ neighbours U u q X z.2 ≤ η * total u q X
  refine ⟨insert heavy (I.image light), ?_, ?_, ?_⟩
  · have h : I.card ≤ s*2^s := by
      refine (card_le_univ I).trans ?_
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
      exact Nat.mul_le_mul_right _ rs
    have c := card_image_le (f := light) (s := I)
    have k := card_insert_le heavy (I.image light)
    omega
  · intro Y hY
    rcases mem_insert.1 hY with rfl | hy
    · exact ⟨fun _ => keep_sub _ _ _, (sum_le_sum (fun _ _ =>
        mass_mono hu.wgt_nonneg (kept_active _ _ _))).trans sparse⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.1 hy
    obtain ⟨-,x,h⟩ := mem_filter.1 hz
    refine ⟨fun i => ?_, le_trans (sum_le_sum fun i _ => ?_) h⟩
    · by_cases hi : i = z.1
      · subst i; simp [light,x]
      · simp only [light, ite_eq_right hi]; exact keep_sub _ _ _
    · refine mass_mono hu.wgt_nonneg ?_
      by_cases hi : i = z.1
      · simp [light, hi, active, dim_singleton]
      · simp only [light, ite_eq_right hi]; exact kept_active _ _ _
  · intro z hz
    obtain ⟨z₀,z₁,z₂⟩ := mem_filter.1 hz
    by_cases h : ∀ i, q < dim (X i) → η * total u q X < neighbours U u q X (z i)
    · refine ⟨heavy, mem_insert_self _ _, mem_filter.2 ⟨z₀, fun i =>
        keep_mem (z₁ i) (fun hi => mem_filter.2 ⟨?_, h i hi⟩), z₂⟩⟩
      rw [active, ite_eq_left hi]; exact z₁ _
    push Not at h
    obtain ⟨i, -, small⟩ := h
    refine ⟨light (i,z i), mem_insert_of_mem (mem_image_of_mem _ (mem_filter.2
      ⟨mem_univ _, z₁ i, small⟩)), mem_filter.2 ⟨z₀, fun j => ?_, z₂⟩⟩
    by_cases hi : j = i
    · subst j; simp [light]
    · simp only [light, ite_eq_right hi]
      refine keep_mem (z₁ j) (fun hj => mem_filter.2 ⟨?_, z₂ _ _ (Ne.symm hi)⟩)
      rw [active, ite_eq_left hj]; exact z₁ _

/-- Acceptance mass between two unlabelled sets. -/
def successes (U : Board s) (u : Fin s → Bool → ℝ) (S T : Finset (Cube s)) :=
  ∑ x ∈ S, wgt u x * mass (wgt u) (T.filter (Compatible U x))

theorem successes_pair (U : Board s) (u : Fin s → Bool → ℝ) (S T : Finset (Cube s)) :
    successes U u S T = ∑ z ∈ S ×ˢ T, when
      (cubeTable U z.1 z.2 = 0 ∨ cubeTable U z.1 z.2 = 1) (wgt u z.1 * wgt u z.2) := by
  rw [sum_product]
  refine sum_congr rfl fun x _ => ?_
  unfold mass
  rw [mul_sum, sum_filter]
  exact sum_congr rfl fun y _ => by rw [cubeTable_apply]; rfl

theorem pair_labels (hu : IsGrid a u) (hs : 1 ≤ s) (rs : R ≤ s) {X : State s R}
    (η0 : 0 < η) (w0 : 0 < total u q X)
    (dense : η * total u q X < ∑ i, mass (wgt u) (heavyAt U u q η X i)) :
    ∃ i j, ∃ S ⊆ active q (X i), ∃ T ⊆ active q (X j),
      η * total u q X ≤ 2*s*mass (wgt u) S ∧ η * total u q X ≤ 2*s*mass (wgt u) T ∧
      η/2 * (mass (wgt u) S * mass (wgt u) T) ≤ successes U u S T := by
  set w := total u q X
  have s0 : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
  have rs' : (R:ℝ) ≤ s := by exact_mod_cast rs
  have big : ∃ i, η*w < s*mass (wgt u) (heavyAt U u q η X i) := by
    by_contra! h
    have h₁ := sum_le_sum (s := univ) fun i _ => h i
    rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h₁
    exact (not_lt.2 (h₁.trans (mul_le_mul_of_nonneg_right rs' (by positivity))))
      (mul_lt_mul_of_pos_left dense s0)
  obtain ⟨i,bi⟩ := big
  let S := heavyAt U u q η X i
  let T := fun j => active q (X j)
  have S0 : 0 < mass (wgt u) S := pos_of_mul_pos_right ((mul_pos η0 w0).trans bi) s0.le
  have key : η*w*mass (wgt u) S < ∑ j, successes U u S (T j) := by
    calc
      _ = ∑ x ∈ S, η*w*wgt u x := mul_sum _ _ _
      _ < ∑ x ∈ S, wgt u x * neighbours U u q X x := by
        have ex : ∃ x ∈ S, 0 < wgt u x := by
          by_contra! h
          exact (not_le.2 S0) (sum_nonpos h)
        obtain ⟨x,hx,x0⟩ := ex
        refine sum_lt_sum (fun y hy => ?_) ⟨x,hx, ?_⟩
        · rw [mul_comm (η*w)]
          exact mul_le_mul_of_nonneg_left (mem_filter.1 hy).2.le (hu.wgt_nonneg _)
        · rw [mul_comm (η*w)]
          exact mul_lt_mul_of_pos_left (mem_filter.1 hx).2 x0
      _ = _ := by simp only [neighbours, mul_sum, successes, T]; rw [sum_comm]
  refine ⟨i, ?_⟩
  by_contra! hn
  have each : ∀ j, successes U u S (T j) ≤
      η/2 * (mass (wgt u) S * mass (wgt u) (T j)) + η*w/(2*s)*mass (wgt u) S := by
    intro j
    have T0 := mass_nonneg hu.wgt_nonneg (T j)
    by_cases bt : η*w ≤ 2*s*mass (wgt u) (T j)
    · have no := hn j S (filter_subset _ _) (T j) Subset.rfl
        (by change η*w < s*mass (wgt u) S at bi; nlinarith) bt
      exact no.le.trans (le_add_of_nonneg_right (by positivity))
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [show η*w/(2*s)*mass (wgt u) S = ∑ x ∈ S, η*w/(2*s)*wgt u x from mul_sum _ _ _]
      refine sum_le_sum fun x _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((mass_mono hu.wgt_nonneg (filter_subset _ _)).trans
        ((le_div_iff₀ (by positivity)).2 (by linarith))) (hu.wgt_nonneg x)
  have h₁ := sum_le_sum (s := univ) fun j _ => each j
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right rs' (show 0 ≤ η*w/(2*s)*mass (wgt u) S by positivity)
  have h₃ : (s:ℝ)*(η*w/(2*s)*mass (wgt u) S) = η*w*mass (wgt u) S/2 := by field_simp
  change _ ≤ η/2 * (mass (wgt u) S * w) + _ at h₁
  linarith

end FiniteMath.SymmWeight.Sharp
