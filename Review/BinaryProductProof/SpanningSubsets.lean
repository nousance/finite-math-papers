module

public import Review.BinaryProductProof.SpanningPairs

@[expose] public section

/-! # Spanning subsets of one domain -/

noncomputable section
namespace SignProjection.Spanning

open Finset
open scoped Classical

variable {r : ℕ}

/-- A set that does not span lies in a hyperplane. -/
theorem exists_zero {P : Finset (Space r)} (h : ¬ Spans P) :
    ∃ f : Space r, f ≠ 0 ∧ ∀ x ∈ P, f ⬝ᵥ x = 0 := by
  obtain ⟨φ, nz, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  have dot : ∀ x, φ x = (fun i => φ (Pi.single i 1)) ⬝ᵥ x := by
    intro x
    conv_lhs => rw [show x = ∑ i, x i • Pi.single i (1 : ℝ) by funext j; simp [Pi.single_apply]]
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun i => φ (Pi.single i 1), fun e => nz ?_, fun x hx => ?_⟩
  · ext x
    simpa using congrFun e x
  · rw [← dot]
    exact hφ (Submodule.subset_span hx)

theorem not_spans {P : Finset (Space r)} {f : Space r} (nz : f ≠ 0) (h : ∀ x ∈ P, f ⬝ᵥ x = 0) :
    ¬ Spans P := by
  intro sp
  apply nz
  have all : ∀ x : Space r, f ⬝ᵥ x = 0 := by
    intro x
    have hx : x ∈ Submodule.span ℝ (P : Set (Space r)) := by
      rw [show Submodule.span ℝ (P : Set (Space r)) = ⊤ from sp]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]
  funext i
  simpa using all (Pi.single i 1)

theorem half_sub {x : Space r} (h : x ∈ half r) : x ∈ cube (Fin r) := mem_cube.mpr (mem_half.mp h).1

/-- The projective half-cube of one equality. -/
def slice (p : Fin r × Fin r × Bool) : Finset (Space r) :=
  (half r).filter fun x => x p.1 = (if p.2.2 then 1 else -1) * x p.2.1

theorem bit_sign (b : Bool) : IsSign (if b then 1 else -1) := by cases b <;> simp [IsSign]

theorem slice_double (pos : 1 ≤ r) (p : Fin r × Fin r × Bool) :
    #(side p.1 p.2.1 (if p.2.2 then 1 else -1)) = 2 * #(slice p) :=
  card_half pos _ fun x h => by simp [h]

theorem slice_card (hr : 2 ≤ r) {p : Fin r × Fin r × Bool} (lt : p.1 < p.2.1) :
    #(slice p) = 2^(r-1)/2 := by
  have a := slice_double (by omega) p
  have b := side_card lt.ne (bit_sign p.2.2)
  rw [card_cube, Fintype.card_fin] at b
  obtain ⟨s, rfl⟩ : ∃ s, r = s+2 := ⟨r-2, by omega⟩
  simp only [show s+2-1 = s+1 by omega, pow_succ] at b ⊢
  omega

theorem slice_inter (hr : 2 ≤ r) {p q : Fin r × Fin r × Bool} (lt : p.1 < p.2.1)
    (lt' : q.1 < q.2.1) (ne : p ≠ q) : 4 * #((slice p).filter fun x => x ∈ slice q) ≤ 2^(r-1) := by
  have h := side_inter lt lt' (bit_sign p.2.2) (bit_sign q.2.2) (by
    intro e
    simp only [Prod.mk.injEq] at e
    apply ne
    refine Prod.ext e.1 (Prod.ext e.2.1 ?_)
    have := e.2.2
    cases a : p.2.2 <;> cases b : q.2.2 <;> simp [a, b] at this ⊢ <;> norm_num at this)
  obtain ⟨Q, hQ⟩ : ∃ Q : Space r → Prop, ∀ x, Q x ↔
      (x p.1 = (if p.2.2 then 1 else -1) * x p.2.1 ∧ x q.1 = (if q.2.2 then 1 else -1) * x q.2.1) :=
    ⟨_, fun _ => Iff.rfl⟩
  have e : (side p.1 p.2.1 (if p.2.2 then 1 else -1)).filter
      (fun x => x ∈ side q.1 q.2.1 (if q.2.2 then 1 else -1)) = (cube (Fin r)).filter Q := by
    ext x
    simp only [side, mem_filter, hQ]
    tauto
  have e' : (slice p).filter (fun x => x ∈ slice q) = (half r).filter Q := by
    ext x
    simp only [slice, mem_filter, hQ]
    tauto
  rw [e, card_half (by omega) _ (fun x h => (hQ _).mpr (by simp [(hQ x).mp h])), card_cube,
    Fintype.card_fin] at h
  rw [e']
  obtain ⟨s, rfl⟩ : ∃ s, r = s+1 := ⟨r-1, by omega⟩
  rw [pow_succ] at h
  simp only [Nat.add_sub_cancel]
  omega

/-- The equalities that `halves` counts. -/
def full (F : Finset (Space r)) : Finset (Fin r × Fin r × Bool) :=
  {p | p.1 < p.2.1 ∧ ∀ x ∈ half r, x p.1 = (if p.2.2 then 1 else -1) * x p.2.1 → x ∈ domain F}

theorem mem_full {F : Finset (Space r)} {p : Fin r × Fin r × Bool} :
    p ∈ full F ↔ p.1 < p.2.1 ∧ slice p ⊆ domain F := by
  simp only [full, mem_filter, mem_univ, true_and, slice, subset_iff, and_imp]

theorem deficient {a : ℕ} (hr : 2 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) (F : Finset (Space r)) :
    ((domain F).powersetCard a).filter (fun P => ¬ Spans P) =
      (full F).biUnion fun p => (slice p).powersetCard a := by
  have pos : 0 < 2^(r-1) := by positivity
  have total : #(cube (Fin r)) = 2 * 2^(r-1) := by
    rw [card_cube, Fintype.card_fin, ← pow_succ', show r-1+1 = r by omega]
  ext P
  simp only [mem_filter, mem_powersetCard, mem_biUnion, mem_full]
  constructor
  · rintro ⟨⟨sub, card⟩, no⟩
    obtain ⟨f, nz, zero⟩ := exists_zero no
    have inHalf : ∀ x ∈ P, x ∈ half r := fun x hx => (mem_filter.mp (sub hx)).1
    rcases zeros_cases nz with small | ⟨i, j, b, lt, all⟩
    · exfalso
      rw [card_half (by omega) _ (fun x h => by simp [h]), total] at small
      have : #P ≤ #((half r).filter fun x => f ⬝ᵥ x = 0) :=
        card_le_card fun x hx => mem_filter.mpr ⟨inHalf x hx, zero x hx⟩
      omega
    · have inSlice : P ⊆ slice (i, j, b) := fun x hx =>
        mem_filter.mpr ⟨inHalf x hx, all x (half_sub (inHalf x hx)) (zero x hx)⟩
      refine ⟨(i, j, b), ⟨lt, ?_⟩, inSlice, card⟩
      by_contra h
      obtain ⟨y, hy, out⟩ := not_subset.mp h
      have hy' := mem_filter.mp hy
      have : ∃ g ∈ F, ¬ IsSign (g ⬝ᵥ y) := by
        by_contra! h
        exact out (mem_filter.mpr ⟨hy'.1, h⟩)
      obtain ⟨g, hg, fails⟩ := this
      have bound := side_signs (s := if b then 1 else -1) lt.ne
        ⟨y, mem_filter.mpr ⟨half_sub hy'.1, hy'.2⟩, fails⟩
      have e : (side i j (if b then 1 else -1)).filter (fun x => IsSign (g ⬝ᵥ x)) =
          (cube (Fin r)).filter fun x => x i = (if b then 1 else -1) * x j ∧ IsSign (g ⬝ᵥ x) := by
        rw [side, filter_filter]
      have half := side_card lt.ne (bit_sign b)
      rw [e, card_half (by omega) _ (fun x h => ⟨by simp [h.1], by
        rw [dotProduct_neg]; exact h.2.opp⟩)] at bound
      have : #P ≤ #((Spanning.half r).filter fun x =>
          x i = (if b then 1 else -1) * x j ∧ IsSign (g ⬝ᵥ x)) :=
        card_le_card fun x hx => mem_filter.mpr
          ⟨inHalf x hx, (mem_filter.mp (inSlice hx)).2, (mem_filter.mp (sub hx)).2 g hg⟩
      omega
  · rintro ⟨p, ⟨lt, inside⟩, sub, card⟩
    refine ⟨⟨sub.trans inside, card⟩, ?_⟩
    refine not_spans (f := Pi.single p.1 1 - (if p.2.2 then (1 : ℝ) else -1) • Pi.single p.2.1 1)
      (fun e => ?_) fun x hx => ?_
    · have := congrFun e p.1
      rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne lt.ne] at this
      simp at this
    · rw [sub_dotProduct, smul_dotProduct, single_one_dotProduct, single_one_dotProduct,
        smul_eq_mul, sub_eq_zero]
      exact (mem_filter.mp (sub hx)).2

theorem spanning_subsets {a : ℕ} (hr : 2 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) (F : Finset (Space r)) :
    #{P ∈ (domain F).powersetCard a | Spans P} + halves F * (2^(r-1)/2).choose a =
      (domain F).card.choose a := by
  have pos : 0 < 2^(r-1) := by positivity
  have h := card_filter_add_card_filter_not (s := (domain F).powersetCard a) Spans
  rw [deficient hr ha, card_powersetCard, card_biUnion] at h
  · rw [← h]
    congr 1
    rw [sum_congr rfl fun p hp => by
      rw [card_powersetCard, slice_card hr (mem_full.mp hp).1], sum_const, smul_eq_mul]
    rfl
  · intro p hp q hq ne
    refine disjoint_left.mpr fun P hP hP' => ?_
    rw [mem_powersetCard] at hP hP'
    have := slice_inter hr (mem_full.mp hp).1 (mem_full.mp hq).1 ne
    have : #P ≤ #((slice p).filter fun x => x ∈ slice q) :=
      card_le_card fun x hx => mem_filter.mpr ⟨hP.1 hx, hP'.1 hx⟩
    omega

/-- Small domains contribute nothing. -/
theorem small_domain {a : ℕ} (hr : 2 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) {F : Finset (Space r)}
    (small : 32 * (domain F).card < 15*2^(r-1)) :
    (domain F).card.choose a = 0 ∧ halves F * (2^(r-1)/2).choose a = 0 := by
  have h := spanning_subsets hr ha F
  rw [Nat.choose_eq_zero_of_lt (show (domain F).card < a by omega)] at h ⊢
  omega

end SignProjection.Spanning
