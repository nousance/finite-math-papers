module

public import Review.BinaryProductProof.SpanningTable

@[expose] public section

/-! # Marking a basis of the column span

Each table comes from one pair (points, forms) for every ordered, oriented basis of sign
vectors in its column span. -/

noncomputable section
namespace SignProjection.Spanning

open Finset
open scoped Classical Nat

variable {r a b q : ℕ}

abbrev Mark (r a b : ℕ) := (_ : Fin a → Space r) × (Fin b → Space r)

/-- Pairs whose points have `q` compatible forms. -/
def marks (r a b q : ℕ) : Finset (Mark r a b) :=
  ((points r a).filter fun W => #(forms W) = q).sigma fun W => lists W b

theorem mem_marks {p : Mark r a b} :
    p ∈ marks r a b q ↔ (p.1 ∈ points r a ∧ #(forms p.1) = q) ∧ p.2 ∈ lists p.1 b := by
  rw [marks, mem_sigma, mem_filter]

/-- The number of pairs with a given table. -/
theorem fibre (hr : 1 ≤ r) {p : Mark r a b} (hp : p ∈ marks r a b q) :
    #((marks r a b q).filter fun p' => table p'.1 p'.2 = table p.1 p.2) = #(lists p.1 r) := by
  obtain ⟨W, C⟩ := p
  obtain ⟨⟨hW, size⟩, hC⟩ := mem_marks.mp hp
  simp only at hW size hC ⊢
  have hW' := (mem_points hr).mp hW
  have hC' := (mem_lists hr hW'.2.2).mp hC
  have exA : ∀ D : Fin r → Space r, ∃ (A S : Space r ≃ₗ[ℝ] Space r), Full D →
      (∀ w k, A w k = D k ⬝ᵥ w) ∧ ∀ c w, S c ⬝ᵥ A w = c ⬝ᵥ w := by
    intro D
    by_cases h : Full D
    · obtain ⟨A, hA⟩ := exists_coordinates h
      obtain ⟨S, hS⟩ := exists_adjoint A
      exact ⟨A, S, fun _ => ⟨hA, hS⟩⟩
    · exact ⟨LinearEquiv.refl _ _, LinearEquiv.refl _ _, fun e => (h e).elim⟩
  choose A S hAS using exA
  symm
  refine card_nbij (fun D => ⟨fun x => A D (W x), fun y => S D (C y)⟩) ?_ ?_ ?_
  · intro D hD
    have hD' := (mem_lists hr hW'.2.2).mp (mem_coe.mp hD)
    obtain ⟨hA, hS⟩ := hAS D hD'.2.2
    have tab : table (fun x => A D (W x)) (fun y => S D (C y)) = table W C := by
      funext x y
      exact hS _ _
    have pts : (fun x => A D (W x)) ∈ points r a :=
      (mem_points hr).mpr ⟨fun x k => by rw [hA]; exact hD'.1 k x, hW'.2.1.map _, hW'.2.2.map _⟩
    rw [mem_coe, mem_filter, mem_marks]
    refine ⟨⟨⟨pts, ?_⟩, ?_⟩, tab⟩
    · have e := cap_table hr (hW'.2.2.map (A D)) (hC'.2.2.map (S D))
      rw [tab, cap_table hr hW'.2.2 hC'.2.2, size] at e
      change #(forms fun x => A D (W x)) = q
      omega
    · refine (mem_lists hr (hW'.2.2.map _)).mpr ⟨fun y x => ?_, hC'.2.1.map _, hC'.2.2.map _⟩
      change IsSign (S D (C y) ⬝ᵥ A D (W x))
      rw [hS]
      exact hC'.1 y x
  · intro D hD D' hD' e
    have hD := (mem_lists hr hW'.2.2).mp (mem_coe.mp hD)
    have hD' := (mem_lists hr hW'.2.2).mp (mem_coe.mp hD')
    funext k
    refine hW'.2.2.ext' fun x => ?_
    have h := congrFun (congrFun (congrArg Sigma.fst e) x) k
    simpa only [(hAS D hD.2.2).1, (hAS D' hD'.2.2).1] using h
  · rintro ⟨W', C'⟩ h
    rw [mem_coe, mem_filter, mem_marks] at h
    obtain ⟨⟨⟨h1, -⟩, h2⟩, h3⟩ := h
    simp only at h1 h2 h3
    have g1 := (mem_points hr).mp h1
    have g2 := (mem_lists hr g1.2.2).mp h2
    obtain ⟨B, hB⟩ := exists_change hW'.2.2 hC'.2.2 g1.2.2 g2.2.2
      fun x y => congrFun (congrFun h3 x) y
    obtain ⟨D, hD⟩ := exists_row B
    have full := coordinates_full B hD
    have AB : ∀ w, A D w = B w := fun w => funext fun k => by rw [(hAS D full).1, hD]
    refine ⟨D, mem_coe.mpr ((mem_lists hr hW'.2.2).mpr ⟨fun k x => ?_, coordinates_dis B hD, full⟩), ?_⟩
    · rw [← hD, hB]
      exact g1.1 x k
    · have fst : (fun x => A D (W x)) = W' := funext fun x => by rw [AB, hB]
      have snd : (fun y => S D (C y)) = C' := by
        funext y
        refine g1.2.2.ext' fun x => ?_
        rw [← hB, ← AB, (hAS D full).2, AB, hB]
        exact (congrFun (congrFun h3 x) y).symm
      simp only [fst, snd]

theorem tables_eq (hr : 1 ≤ r) :
    tables r a b q = ((marks r a b q).image fun p => table p.1 p.2 : Finset (Fin a → Fin b → ℝ)) := by
  ext X
  rw [mem_coe, mem_image]
  constructor
  · intro h
    obtain ⟨W, hW, C, hC, size, tab⟩ := exists_table hr h
    exact ⟨⟨W, C⟩, mem_marks.mpr ⟨⟨hW, size⟩, hC⟩, tab⟩
  · rintro ⟨⟨W, C⟩, h, rfl⟩
    obtain ⟨⟨hW, size⟩, hC⟩ := mem_marks.mp h
    simp only at hW size hC
    rw [← size]
    exact table_mem hr hW hC

theorem number_pos (hr : 1 ≤ r) {W : Fin a → Space r} (hW : W ∈ points r a) :
    0 < number r (testsOf W) := by
  have hW' := (mem_points hr).mp hW
  have ax : (fun k => Pi.single k 1 : Fin r → Space r) ∈ lists W r := by
    refine (mem_lists hr hW'.2.2).mpr ⟨fun k x => ?_, ?_, ?_⟩
    · rw [single_one_dotProduct]; exact hW'.1 x k
    · exact coordinates_dis (LinearEquiv.refl _ _) fun w k => by
        rw [single_one_dotProduct]; rfl
    · exact coordinates_full (LinearEquiv.refl _ _) fun w k => by
        rw [single_one_dotProduct]; rfl
  have h := lists_card hW'.2.2 r
  by_contra no
  rw [show number r (testsOf W) = 0 by omega, Nat.cast_zero, mul_zero, Nat.cast_eq_zero,
    card_eq_zero] at h
  rw [h] at ax
  exact notMem_empty _ ax

/-- The count of reduced sign tables. -/
theorem tables_card (hr : 1 ≤ r) :
    ((tables r a b q).ncard : ℚ) * (2^r * r !) = (2^a * a !) * (2^b * b !) *
      ∑ P ∈ (half r).powersetCard a with Spans P ∧ (tests P).ncard = q,
        (number b (tests P) : ℚ) / number r (tests P) := by
  have weights : ((tables r a b q).ncard : ℚ) =
      ∑ p ∈ marks r a b q, 1 / (#(lists p.1 r) : ℚ) := by
    rw [tables_eq hr, Set.ncard_coe_finset, ← sum_fiberwise_of_maps_to
      (g := fun p : Mark r a b => table p.1 p.2) (t := (marks r a b q).image fun p => table p.1 p.2)
      fun p hp => mem_image_of_mem _ hp, card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun X hX => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hX
    have same : ∀ p' ∈ (marks r a b q).filter (fun p' => table p'.1 p'.2 = table p.1 p.2),
        1 / (#(lists p'.1 r) : ℚ) = 1 / #(lists p.1 r) := by
      intro p' hp'
      obtain ⟨hp', e⟩ := mem_filter.mp hp'
      rw [← fibre hr hp', ← fibre hr hp, e]
    rw [sum_congr rfl same, sum_const, fibre hr hp, nsmul_eq_mul, Nat.cast_one]
    have : (#(lists p.1 r) : ℚ) ≠ 0 := by
      rw [← fibre hr hp, Nat.cast_ne_zero, card_ne_zero]
      exact ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
    field_simp
  let ψ : Finset (Space r) → ℚ := fun P => if Spans P ∧ (tests P).ncard = q then
    (number b (tests P) : ℚ) / number r (tests P) else 0
  have total := sum_signed (b := a) (half_proj hr) ψ
  have left : ∑ W ∈ signed (half r) a, ψ (trace (half r) W) =
      ∑ W ∈ (points r a).filter (fun W => #(forms W) = q),
        (number b (testsOf W) : ℚ) / number r (testsOf W) := by
    rw [points, filter_filter, sum_filter]
    refine sum_congr rfl fun W _ => ?_
    simp only [ψ, tests_trace, span_trace]
    by_cases h : Full W
    · have e : (testsOf W).ncard = #(forms W) := by rw [← coe_forms h, Set.ncard_coe_finset]
      rw [e]
      rfl
    · rw [ite_eq_right fun e => h e.1, ite_eq_right fun e => h e.1]
  have right : ∑ P ∈ (half r).powersetCard a, ψ P =
      ∑ P ∈ (half r).powersetCard a with Spans P ∧ (tests P).ncard = q,
        (number b (tests P) : ℚ) / number r (tests P) := (sum_filter _ _).symm
  rw [left, right] at total
  rw [weights, marks, sum_sigma, mul_comm ((2 : ℚ)^a * a !), mul_assoc]
  push_cast at total
  rw [← total, sum_mul, mul_sum]
  refine sum_congr rfl fun W hW => ?_
  have hW' := (mem_filter.mp hW).1
  have full := ((mem_points hr).mp hW').2.2
  have nz : (number r (testsOf W) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (number_pos hr hW').ne'
  simp only [sum_const, nsmul_eq_mul, lists_card full]
  have : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  push_cast
  field_simp

end SignProjection.Spanning
