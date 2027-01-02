module

public import Review.BinaryProductProof.GrowFrame

@[expose] public section

/-! # The formula with observed pivots -/

noncomputable section
namespace SignProjection.Grow

open Finset Spanning
open scoped Classical Nat

variable {r a b q : ℕ}

theorem pivots_independent (C : Fin b → Space r) : LinearIndepOn ℝ id (pivots C : Set (Space r)) := by
  induction b with
  | zero =>
    have : pivots C = ∅ := by ext f; rw [mem_pivots]; simp
    rw [this, coe_empty]
    exact linearIndepOn_empty ℝ id
  | succ b ih =>
    obtain ⟨C', c, rfl⟩ : ∃ (C' : Fin b → Space r) (c : Space r), C = Fin.snoc C' c :=
      ⟨Fin.init C, C (Fin.last b), (Fin.snoc_init_self (α := fun _ => Space r) C).symm⟩
    rw [pivots_snoc]
    split
    · exact ih C'
    · rw [coe_insert]
      refine (ih C').id_insert ?_
      rwa [show Submodule.span ℝ (pivots C' : Set (Space r)) = _ from span_pivots C']

theorem pivots_card {C : Fin b → Space r} (h : Full C) : #(pivots C) = r := by
  have ind := pivots_independent C
  have sp : Submodule.span ℝ (pivots C : Set (Space r)) = ⊤ := (span_pivots C).trans h
  have e := finrank_span_finset_eq_card (s := pivots C) ind
  rw [sp, finrank_top, Module.finrank_fin_fun] at e
  exact e.symm

theorem pivots_proj {C : Fin b → Space r} (dis : Dis C) : ∀ x ∈ pivots C, -x ∉ pivots C := by
  intro x hx hx'
  obtain ⟨y, hy, rfl⟩ := mem_pivots.mp hx
  obtain ⟨y', -, e⟩ := mem_pivots.mp hx'
  by_cases h : y' = y
  · subst h
    have : C y' = 0 := self_eq_neg.mp e
    exact hy (this ▸ Submodule.zero_mem _)
  · exact (dis y' y h).2 e

theorem frame_hits {C : Fin b → Space r} (h : Frame C) (j : Fin r) :
    Pi.single j 1 ∈ pivots C ∨ -Pi.single j 1 ∈ pivots C := by
  by_contra no
  rw [not_or] at no
  have zero : ∀ f ∈ pivots C, f j = 0 := by
    intro f hf
    obtain ⟨y, hy, rfl⟩ := mem_pivots.mp hf
    obtain ⟨i, e⟩ := h.2 y hy
    have ne : j ≠ i := by
      rintro rfl
      exact e.elim (fun e => no.1 (e ▸ hf)) fun e => no.2 (e ▸ hf)
    rcases e with e | e <;> rw [e]
    · exact Pi.single_eq_of_ne ne _
    · rw [Pi.neg_apply, Pi.single_eq_of_ne ne, neg_zero]
  have all : ∀ f ∈ spanP (pivots C), f j = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact zero x hx
    | zero => rfl
    | add x y _ _ hx hy => rw [Pi.add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [Pi.smul_apply, hx, smul_zero]
  have := all (Pi.single j 1) (by rw [span_pivots, show _ = _ from h.1]; trivial)
  rw [Pi.single_eq_same] at this
  norm_num at this

/-- Every table comes from `2^r r!` pairs with the axes as pivots. -/
theorem frame_fibre (hr : 1 ≤ r) {p : Mark r a b} (hp : p ∈ marks r a b q) :
    #((marks r a b q).filter fun p' => Frame p'.2 ∧ table p'.1 p'.2 = table p.1 p.2) = 2^r * r ! := by
  obtain ⟨W, C⟩ := p
  obtain ⟨⟨hW, size⟩, hC⟩ := mem_marks.mp hp
  simp only at hW size hC ⊢
  have hW' := (mem_points hr).mp hW
  have hC' := (mem_lists hr hW'.2.2).mp hC
  set S := pivots C with hS
  have card : #S = r := pivots_card hC'.2.2
  have proj : ∀ x ∈ S, -x ∉ S := pivots_proj hC'.2.1
  have only : ∀ D ∈ signed S r, trace S D = S := fun D hD => by
    obtain ⟨sub, c⟩ := mem_powersetCard.mp (trace_mem hD)
    exact eq_of_subset_of_card_le sub (by rw [c, card])
  have count : #(signed S r) = 2^r * r ! := by
    rw [← fibre_card (b := r) proj (P := S) (mem_powersetCard.mpr ⟨Subset.rfl, card⟩), filter_true_of_mem only]
  have inS : ∀ x ∈ S, ∃ y, C y = x := fun x hx => by
    obtain ⟨y, -, e⟩ := mem_pivots.mp hx; exact ⟨y, e⟩
  -- each choice of signed pivots is a basis of forms
  have good : ∀ D ∈ signed S r, D ∈ lists W r := by
    intro D hD
    obtain ⟨m, dis⟩ := mem_signed.mp hD
    refine (mem_lists hr hW'.2.2).mpr ⟨fun k x => ?_, dis, ?_⟩
    · rcases m k with h | h <;> obtain ⟨y, e⟩ := inS _ h
      · rw [← e]; exact hC'.1 y x
      · have := hC'.1 y x
        rwa [e, neg_dotProduct, isSign_neg] at this
    · refine (span_trace (S := S) D).mp ?_
      rw [only D hD]
      exact (span_pivots C).trans hC'.2.2
  have exA : ∀ D : Fin r → Space r, ∃ (A S : Space r ≃ₗ[ℝ] Space r), Full D →
      (∀ w k, A w k = D k ⬝ᵥ w) ∧ ∀ c w, S c ⬝ᵥ A w = c ⬝ᵥ w := by
    intro D
    by_cases h : Full D
    · obtain ⟨A, hA⟩ := exists_coordinates h
      obtain ⟨S, hS⟩ := exists_adjoint A
      exact ⟨A, S, fun _ => ⟨hA, hS⟩⟩
    · exact ⟨LinearEquiv.refl _ _, LinearEquiv.refl _ _, fun e => (h e).elim⟩
  choose A T hAT using exA
  have axis : ∀ D, Full D → ∀ k, T D (D k) = Pi.single k 1 := by
    intro D h k
    obtain ⟨hA, hT⟩ := hAT D h
    funext i
    have := hT (D k) ((A D).symm (Pi.single i 1))
    rw [LinearEquiv.apply_symm_apply, ← hA, LinearEquiv.apply_symm_apply, dotProduct_single_one] at this
    rw [this, Pi.single_comm]
  rw [← count]
  symm
  refine card_nbij (fun D => ⟨fun x => A D (W x), fun y => T D (C y)⟩) ?_ ?_ ?_
  · intro D hD
    have hD := mem_coe.mp hD
    have hD' := (mem_lists hr hW'.2.2).mp (good D hD)
    obtain ⟨hA, hT⟩ := hAT D hD'.2.2
    have tab : table (fun x => A D (W x)) (fun y => T D (C y)) = table W C := by
      funext x y
      exact hT _ _
    have pts : (fun x => A D (W x)) ∈ points r a :=
      (mem_points hr).mpr ⟨fun x k => by rw [hA]; exact hD'.1 k x, hW'.2.1.map _, hW'.2.2.map _⟩
    rw [mem_coe, mem_filter, mem_marks]
    refine ⟨⟨⟨pts, ?_⟩, ?_⟩, ⟨hC'.2.2.map _, fun y hy => ?_⟩, tab⟩
    · have e := cap_table hr (hW'.2.2.map (A D)) (hC'.2.2.map (T D))
      rw [tab, cap_table hr hW'.2.2 hC'.2.2, size] at e
      change #(forms fun x => A D (W x)) = q
      omega
    · refine (mem_lists hr (hW'.2.2.map _)).mpr ⟨fun y x => ?_, hC'.2.1.map _, hC'.2.2.map _⟩
      change IsSign (T D (C y) ⬝ᵥ A D (W x))
      rw [hT]
      exact hC'.1 y x
    · have mem : C y ∈ trace S D := by
        rw [only D hD]
        exact mem_pivots.mpr ⟨y, (pivot_equiv (T D) C y).mp hy, rfl⟩
      obtain ⟨k, -, e⟩ := mem_image.mp mem
      refine ⟨k, ?_⟩
      change T D (C y) = _ ∨ T D (C y) = _
      rcases pick_eq (S := S) (D k) with h | h <;> rw [h] at e <;> rw [← e]
      · exact Or.inl (axis D hD'.2.2 k)
      · exact Or.inr (by rw [map_neg, axis D hD'.2.2 k])
  · intro D hD D' hD' e
    have hD := (mem_lists hr hW'.2.2).mp (good D (mem_coe.mp hD))
    have hD' := (mem_lists hr hW'.2.2).mp (good D' (mem_coe.mp hD'))
    funext k
    refine hW'.2.2.ext' fun x => ?_
    have h := congrFun (congrFun (congrArg Sigma.fst e) x) k
    simpa only [(hAT D hD.2.2).1, (hAT D' hD'.2.2).1] using h
  · rintro ⟨W', C'⟩ h
    rw [mem_coe, mem_filter, mem_marks] at h
    obtain ⟨⟨⟨h1, -⟩, h2⟩, fr, h3⟩ := h
    simp only at h1 h2 h3 fr
    have g1 := (mem_points hr).mp h1
    have g2 := (mem_lists hr g1.2.2).mp h2
    obtain ⟨B, hB⟩ := exists_change hW'.2.2 hC'.2.2 g1.2.2 g2.2.2
      fun x y => congrFun (congrFun h3 x) y
    obtain ⟨D, hD⟩ := exists_row B
    have full := coordinates_full B hD
    have AB : ∀ w, A D w = B w := fun w => funext fun k => by rw [(hAT D full).1, hD]
    have fst : (fun x => A D (W x)) = W' := funext fun x => by rw [AB, hB]
    have snd : (fun y => T D (C y)) = C' := by
      funext y
      refine g1.2.2.ext' fun x => ?_
      rw [← hB, ← AB, (hAT D full).2, AB, hB]
      exact (congrFun (congrFun h3 x) y).symm
    refine ⟨D, mem_coe.mpr (mem_signed.mpr ⟨fun k => ?_, coordinates_dis B hD⟩), ?_⟩
    · have back : ∀ y, Pivot C' y → C y ∈ S := fun y hy => by
        rw [← snd] at hy
        exact mem_pivots.mpr ⟨y, (pivot_equiv (T D) C y).mp hy, rfl⟩
      rcases frame_hits fr k with h | h <;> obtain ⟨y, hy, e⟩ := mem_pivots.mp h <;>
        have m := back y hy <;> rw [← snd] at e <;> simp only at e <;> rw [← axis D full k] at e
      · rw [(T D).injective e] at m
        exact Or.inl m
      · rw [← map_neg] at e
        rw [(T D).injective e] at m
        exact Or.inr m
    · simp only [fst, snd]

theorem frames_card (hr : 1 ≤ r) : #((marks r a b q).filter fun p => Frame p.2) =
    (tables r a b q).ncard * (2^r * r !) := by
  rw [tables_eq hr, Set.ncard_coe_finset]
  rw [card_eq_sum_card_fiberwise (f := fun p : Mark r a b => table p.1 p.2)
    (t := (marks r a b q).image fun p => table p.1 p.2)
    fun p hp => mem_coe.mpr (mem_image_of_mem _ (mem_filter.mp (mem_coe.mp hp)).1), ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun X hX => ?_
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hX
  rw [filter_filter]
  exact frame_fibre hr hp

theorem frames_lists (hr : 1 ≤ r) {W : Fin a → Space r} (hW : Full W) (t : ℕ) :
    #((lists W (r+t)).filter Frame) = 2^(r+t) * A (tests (trace (half r) W)) univ t := by
  rw [← oriented_eq hr ((span_trace W).mpr hW), ← Set.ncard_coe_finset]
  congr 1
  ext C
  rw [mem_coe, mem_filter, mem_lists hr hW]
  have sg : (∀ y, Good (C y) (trace (half r) W)) ↔ ∀ y x, IsSign (C y ⬝ᵥ W x) := by
    refine forall_congr' fun y => ?_
    constructor
    · intro h x
      have := h _ (mem_image_of_mem _ (mem_univ x))
      rcases pick_eq (S := half r) (W x) with e | e <;> rw [e] at this
      · exact this
      · rwa [dotProduct_neg, isSign_neg] at this
    · intro h x hx
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      rcases pick_eq (S := half r) (W i) with e | e <;> rw [e]
      · exact h i
      · rw [dotProduct_neg]; exact (h i).opp
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h4⟩
    exact ⟨sg.mpr h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩
    exact ⟨⟨sg.mp h1, h2, h4.1⟩, h4⟩

/-- The formula as a sum over all sets of `a` points. -/
theorem pivot_sum (hr : 1 ≤ r) (ha : 1 ≤ a) (t q : ℕ) :
    (J (r-1) a (r+t) q : ℚ) * (2^(r-1) * r !) = a ! *
      ∑ P ∈ (half r).powersetCard a, if Spans P ∧ (tests P).ncard = q then (A (tests P) univ t : ℚ) else 0 := by
  let ψ : Finset (Space r) → ℚ := fun P => if Spans P ∧ (tests P).ncard = q then (A (tests P) univ t : ℚ) else 0
  have total := sum_signed (b := a) (half_proj hr) ψ
  have left : ∑ W ∈ signed (half r) a, ψ (trace (half r) W) =
      ∑ W ∈ (points r a).filter (fun W => #(forms W) = q), (A (tests (trace (half r) W)) univ t : ℚ) := by
    rw [points, filter_filter, sum_filter]
    refine sum_congr rfl fun W _ => ?_
    simp only [ψ, tests_trace, span_trace]
    by_cases h : Full W
    · have e : (testsOf W).ncard = #(forms W) := by rw [← coe_forms h, Set.ncard_coe_finset]
      rw [e]
      rfl
    · rw [ite_eq_right fun e => h e.1, ite_eq_right fun e => h e.1]
  have count := frames_card (r := r) (a := a) (b := r+t) (q := q) hr
  have fib : #((marks r a (r+t) q).filter fun p => Frame p.2) =
      ∑ W ∈ (points r a).filter (fun W => #(forms W) = q), 2^(r+t) * A (tests (trace (half r) W)) univ t := by
    have e : (marks r a (r+t) q).filter (fun p => Frame p.2) =
        ((points r a).filter fun W => #(forms W) = q).sigma fun W => (lists W (r+t)).filter Frame := by
      ext p
      rw [mem_filter, mem_marks, mem_sigma, mem_filter, mem_filter, and_assoc]
    rw [e, card_sigma]
    refine sum_congr rfl fun W hW => ?_
    exact frames_lists hr ((mem_points hr).mp (mem_filter.mp hW).1).2.2 t
  rw [fib, tables_ncard hr ha (by omega), ← mul_sum] at count
  have count' : (2^(r+t) : ℚ) * ∑ W ∈ (points r a).filter (fun W => #(forms W) = q),
      (A (tests (trace (half r) W)) univ t : ℚ) = 2^(a+(r+t)-1) * J (r-1) a (r+t) q * (2^r * r !) := by
    exact_mod_cast count
  rw [← left, total] at count'
  obtain ⟨d, rfl⟩ : ∃ d, r = d+1 := ⟨r-1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, a = i+1 := ⟨a-1, by omega⟩
  rw [show i+1+(d+1+t)-1 = i+(d+1+t) by omega] at count'
  push_cast at count'
  apply mul_left_cancel₀ (show ((2 : ℚ)^(i+(d+1+t)+1)) ≠ 0 by positivity)
  simp only [Nat.add_sub_cancel]
  rw [pow_add _ _ 1, pow_add _ i, pow_one]
  rw [pow_add _ i 1, pow_add _ i, pow_one, pow_add _ d 1, pow_one] at count'
  simp only [ψ] at count'
  linear_combination -count'

/-- The weight of a completion. -/
def columnWeight (q t : ℕ) (P : Finset (Space r)) : ℚ :=
  if Spans P ∧ (tests P).ncard = q then (A (tests P) univ t : ℚ) else 0

theorem columnWeight_invariant (hr : 1 ≤ r) (q t : ℕ) : Invariant (columnWeight (r := r) q t) := by
  intro D E _ _ h
  unfold columnWeight
  by_cases sp : Spans D
  · rw [A_invariant hr sp h t, tests_ncard_invariant hr sp h, spans_congr h]
  · rw [ite_eq_right fun e => sp e.1, ite_eq_right fun e => sp ((spans_congr h).mpr e.1)]

theorem pivot_total (hr : 1 ≤ r) (ha : 1 ≤ a) (t q : ℕ) :
    (J (r-1) a (r+t) q : ℚ) * (2^(r-1) * r !) = a ! * total r a (columnWeight q t) := by
  rw [pivot_sum hr ha, total]
  congr 1
  refine sum_congr rfl fun P hP => ?_
  have sub := (mem_powersetCard.mp hP).1
  rw [columnWeight, spans_cl sub, tests_cl sub]

theorem few_columns (hr : 1 ≤ r) (ha : 1 ≤ a) {b : ℕ} (hb : 1 ≤ b) (h : b < r) (q : ℕ) :
    J (r-1) a b q = 0 := by
  have h' := tables_ncard (q := q) hr ha hb
  have empty : tables r a b q = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun X hX => ?_
    obtain ⟨W, hW, C, hC, -, -⟩ := exists_table hr hX
    have full := ((mem_lists hr ((mem_points hr).mp hW).2.2).mp hC).2.2
    have := pivots_card full
    have c : #(pivots C) ≤ b := by
      refine (card_le_card (image_subset_image (filter_subset _ _))).trans ?_
      exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])
    omega
  rw [empty, Set.ncard_empty] at h'
  exact (Nat.mul_eq_zero.mp h'.symm).resolve_left (pow_ne_zero _ (by norm_num))

variable {R : Finset (Finset (Space r))}

theorem pivot_formula (hr : 1 ≤ r) (hR : Representatives R) {a : ℕ} (ha : 1 ≤ a) (q : ℕ) :
    (∀ t, (J (r-1) a (r+t) q : ℚ) = (a ! : ℚ) / (2^(r-1) * r !) *
      ∑ D ∈ R with Spans D ∧ (tests D).ncard = q, (L a D * A (tests D) univ t : ℚ)) ∧
    ∀ b, 1 ≤ b → b < r → J (r-1) a b q = 0 := by
  refine ⟨fun t => ?_, fun b hb h => few_columns hr ha hb h q⟩
  have h := pivot_total hr ha t q
  rw [sum_orbits hR (columnWeight_invariant hr q t)] at h
  have : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), h, sum_filter]
  congr 1
  refine sum_congr rfl fun D _ => ?_
  unfold columnWeight
  split <;> simp

end SignProjection.Grow
