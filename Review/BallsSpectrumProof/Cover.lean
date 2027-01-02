module

public import Review.BallsSpectrumProof.Marks

@[expose] public section

/-! # A cover by few lines -/

noncomputable section
namespace BallsSpec
open Finset BallsRect BallsConc
open scoped Classical

variable {r a b : ℕ} {S T : Finset (Fin r → ℕ)}

lemma largest (H : Finset (Fin a × Fin b)) : ∃ M ⊆ H, Set.InjOn Prod.fst (M : Set (Fin a × Fin b)) ∧
    Set.InjOn Prod.snd (M : Set (Fin a × Fin b)) ∧
    ∀ e ∈ H, e.1 ∈ M.image Prod.fst ∨ e.2 ∈ M.image Prod.snd := by
  set 𝒞 := H.powerset.filter fun M : Finset (Fin a × Fin b) => Set.InjOn Prod.fst (M : Set (Fin a × Fin b)) ∧ Set.InjOn Prod.snd (M : Set (Fin a × Fin b))
  have ne : 𝒞.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp, by simp⟩⟩
  obtain ⟨M, hM, eq⟩ := exists_mem_eq_sup 𝒞 ne card
  obtain ⟨sub, i1, i2⟩ := mem_filter.mp hM
  rw [mem_powerset] at sub
  refine ⟨M, sub, i1, i2, fun e he => ?_⟩
  by_contra c
  push Not at c
  have new : e ∉ M := fun h => c.1 (mem_image_of_mem _ h)
  have big : insert e M ∈ 𝒞 := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he sub), ?_, ?_⟩
    · rw [coe_insert, Set.injOn_insert (by exact_mod_cast new)]
      exact ⟨i1, fun h => c.1 (by obtain ⟨x, hx, h⟩ := h; exact mem_image.mpr ⟨x, hx, h⟩)⟩
    · rw [coe_insert, Set.injOn_insert (by exact_mod_cast new)]
      exact ⟨i2, fun h => c.2 (by obtain ⟨x, hx, h⟩ := h; exact mem_image.mpr ⟨x, hx, h⟩)⟩
  have := le_sup (f := card) big
  rw [eq, card_insert_of_notMem new] at this
  omega

/-- Probability of one edge. -/
def edge (S T : Finset (Fin r → ℕ)) : ℝ := (∑ y ∈ T, (#{x ∈ S | x ⬝ᵥ y = 0} : ℝ) / #S) / #T

lemma edge_nonneg (S T : Finset (Fin r → ℕ)) : 0 ≤ edge S T := by unfold edge; positivity

lemma edge_lt (h : Alph S T) : edge S T < 1 := by
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast card_pos.mpr ⟨0, h.s0⟩
  have t0 : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr ⟨0, h.t0⟩
  unfold edge
  rw [div_lt_one t0]
  obtain ⟨x, hx, y, hy, hxy⟩ := h.pair
  calc _ < ∑ y ∈ T, (1 : ℝ) := by
        refine sum_lt_sum (fun y _ => div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _)) hS0.le) ⟨y, hy, ?_⟩
        rw [div_lt_one hS0]
        exact_mod_cast card_lt_card (filter_ssubset.mpr ⟨x, hx, hxy⟩)
    _ = _ := by simp

lemma diag (h : Alph S T) (m : ℕ) : compatible S T (univ.image fun i : Fin m => (i, i)) = edge S T ^ m := by
  rw [reveal]
  have : ∀ q : Fin m → Fin r → ℕ, ∏ i, gg S (univ.image fun i : Fin m => (i, i)) i q =
      ∏ i, (#{x ∈ S | x ⬝ᵥ q i = 0} : ℝ) / #S := fun q => prod_congr rfl fun i _ => by
    unfold gg; congr 3; ext x; simp [eq_comm]
  simp_rw [this]
  rw [split_columns ⟨0, h.t0⟩ fun _ y => (#{x ∈ S | x ⬝ᵥ y = 0} : ℝ) / #S, prod_const, card_univ, Fintype.card_fin]
  rfl

lemma cover (h : Alph S T) (H : Finset (Fin a × Fin b)) : ∃ (m : ℕ) (K : Finset (Fin a)) (K' : Finset (Fin b)),
    #K ≤ m ∧ #K' ≤ m ∧ (∀ i j, (i, j) ∈ H → i ∈ K ∨ j ∈ K') ∧ compatible S T H ≤ edge S T ^ m ∧
      compatible T S H ≤ edge T S ^ m := by
  obtain ⟨M, sub, i1, i2, cov⟩ := largest H
  let g := M.equivFin.symm
  have e1 : Function.Injective fun k => (g k).1.1 := fun k k' hk => g.injective (Subtype.ext (i1 (g k).2 (g k').2 hk))
  have e2 : Function.Injective fun k => (g k).1.2 := fun k k' hk => g.injective (Subtype.ext (i2 (g k).2 (g k').2 hk))
  have pl : place (univ.image fun i : Fin #M => (i, i)) (fun k => (g k).1.1) (fun k => (g k).1.2) = M := by
    unfold place; rw [image_image]; ext x
    simp only [mem_image, mem_univ, true_and, Function.comp]
    constructor
    · rintro ⟨k, rfl⟩; exact (g k).2
    · intro hx; exact ⟨g.symm ⟨x, hx⟩, by simp⟩
  have h' : Alph T S := ⟨h.t0, h.s0, by
    obtain ⟨x, hx, y, hy, hh⟩ := h.pair; exact ⟨y, hy, x, hx, by rwa [dotProduct_comm]⟩⟩
  have mono {S T : Finset (Fin r → ℕ)} (h : Alph S T) : compatible S T H ≤ edge S T ^ #M := by
    rw [← diag h, ← compat_place h _ e1 e2, pl]
    rcases sub.eq_or_ssubset with rfl | hs
    · exact le_rfl
    · exact (extra h hs).le
  exact ⟨#M, M.image Prod.fst, M.image Prod.snd, card_image_le, card_image_le, fun i j hij => cov (i, j) hij,
    mono h, mono h'⟩

/-! The two alphabets. -/

lemma mem_A (x : Fin r → ℕ) : x ∈ A r ↔ x = 0 ∨ ∃ a, x = Pi.single a 1 := by simp [A, eq_comm]
lemma mem_Q (x : Fin r → ℕ) : x ∈ Q r ↔ ∀ a, x a = 0 ∨ x a = 1 := by simp [Q, Fintype.mem_piFinset]

lemma full_A : ∀ x ∈ A r, x ≠ 0 → ∃ y ∈ Q r, x ⬝ᵥ y ≠ 0 := by
  intro x hx h
  obtain ⟨i, rfl⟩ := ((mem_A x).mp hx).resolve_left h
  exact ⟨fun _ => 1, (mem_Q _).mpr fun _ => .inr rfl, by simp⟩

lemma full_Q : ∀ x ∈ Q r, x ≠ 0 → ∃ y ∈ A r, x ⬝ᵥ y ≠ 0 := by
  intro x _ h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact ⟨Pi.single i 1, (mem_A _).mpr (.inr ⟨i, rfl⟩), by simpa using hi⟩

/-- One constant for everything. -/
lemma theta (hr : 1 ≤ r) : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ 1 - 1 / (#(A r) : ℝ) ≤ θ ∧ 1 - 1 / (#(Q r) : ℝ) ≤ θ ∧
    1 / (#(A r) : ℝ) ≤ θ ∧ 1 / (#(Q r) : ℝ) ≤ θ ∧ edge (A r) (Q r) ≤ θ ∧ edge (Q r) (A r) ≤ θ := by
  have ha : (2 : ℝ) ≤ #(A r) := by rw [card_A]; exact_mod_cast (by omega : 2 ≤ r + 1)
  have hq : (2 : ℝ) ≤ #(Q r) := by
    rw [card_Q]; exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0 < 2) hr : 2 ^ 1 ≤ 2 ^ r)
  have e1 := edge_lt (alph_A hr); have e2 := edge_lt (alph_Q hr)
  have p1 : 0 < 1 / (#(A r) : ℝ) := by positivity
  have p2 : 0 < 1 / (#(Q r) : ℝ) := by positivity
  have p3 : 1 / (#(A r) : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have p4 : 1 / (#(Q r) : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  refine ⟨max (max (max (1 - 1 / (#(A r) : ℝ)) (1 - 1 / (#(Q r) : ℝ))) (max (1 / (#(A r) : ℝ)) (1 / (#(Q r) : ℝ))))
    (max (edge (A r) (Q r)) (edge (Q r) (A r))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_max_of_lt_left (lt_max_of_lt_right (lt_max_of_lt_left p1))
  · simp only [max_lt_iff]; refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
  all_goals simp only [le_max_iff, le_refl, true_or, or_true]

end BallsSpec
