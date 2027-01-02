module

public import Review.BallsLeadersProof.Same

@[expose] public section

/-! Which families of centers keep a positive fraction of the largest ball (end of Section 3). -/

noncomputable section
namespace BallsFamilies
open Finset BallsWeights BallsLeaders
open BallsSigns (Table)
open BallsConc (HalfFull errs Best mem_errs)
open scoped Classical

variable {r n : ℕ}

/-- Covering lines bound the matching number. -/
theorem matching_le (H : Finset (Fin n × Fin n)) (R C : Finset (Fin n)) (h : ∀ e ∈ H, e.1 ∈ R ∨ e.2 ∈ C) :
    matching H ≤ #R + #C := by
  obtain ⟨M, sub, i1, i2, eq, -⟩ := largest H
  rw [← eq]
  calc #M ≤ #({e ∈ M | e.1 ∈ R} ∪ {e ∈ M | e.2 ∈ C}) := card_le_card fun e he => by
        rcases h e (sub he) with g | g
        · exact mem_union_left _ (mem_filter.mpr ⟨he, g⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨he, g⟩)
    _ ≤ #{e ∈ M | e.1 ∈ R} + #{e ∈ M | e.2 ∈ C} := card_union_le _ _
    _ ≤ _ := Nat.add_le_add
        (card_le_card_of_injOn Prod.fst (fun e he => (mem_filter.mp he).2) (i1.mono fun e he => (mem_filter.mp he).1))
        (card_le_card_of_injOn Prod.snd (fun e he => (mem_filter.mp he).2) (i2.mono fun e he => (mem_filter.mp he).1))

theorem matching_le_order (H : Finset (Fin n × Fin n)) : matching H ≤ n := by
  have := matching_le H univ ∅ fun _ _ => .inl (mem_univ _); simpa using this

/-- Few differences between two sign products, up to a common reversal. -/
theorem few_changes {u v : Fin n → Bool} {D : ℕ} (hD : #{c : Fin n × Fin n | u c.1 ≠ v c.2} ≤ D * n) (n8 : 4 * D < n) :
    ∃ b : Bool, #{i | u i ≠ b} ≤ 2 * D ∧ #{j | v j ≠ b} ≤ 2 * D := by
  have cell (b : Bool) : #{i | u i = b} * #{j | v j = !b} ≤ D * n := by
    refine le_trans ?_ hD
    rw [← card_product]
    refine card_le_card fun c hc => ?_
    obtain ⟨h1, h2⟩ := mem_product.mp hc
    have h1 := (mem_filter.mp h1).2; have h2 := (mem_filter.mp h2).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [h1, h2]; cases b <;> simp⟩
  have a1 := BallsConc.split_card u (univ : Finset (Fin n)) true
  have a2 := BallsConc.split_card v (univ : Finset (Fin n)) true
  rw [card_univ, Fintype.card_fin] at a1 a2
  have c1 := cell true; have c2 := cell false
  simp only [Bool.not_true, Bool.not_false] at a1 a2 c1 c2
  have e (w : Fin n → Bool) (b : Bool) : #{i | w i ≠ b} = #{i | w i = !b} := by
    congr 1; ext i; simp only [mem_filter, mem_univ, true_and]; cases w i <;> cases b <;> simp
  -- one half of the rows has sign b
  rcases le_total (#{i | u i = false}) (#{i | u i = true}) with h | h
  · refine ⟨true, ?_⟩
    rw [e, e, Bool.not_true]
    have v1 : #{j | v j = false} ≤ 2 * D := by
      by_contra hc; push Not at hc
      have : n ≤ 2 * #{i | u i = true} := by omega
      nlinarith
    refine ⟨?_, v1⟩
    by_contra hc; push Not at hc
    have : n ≤ 2 * #{j | v j = true} := by omega
    nlinarith
  · refine ⟨false, ?_⟩
    rw [e, e, Bool.not_false]
    have v1 : #{j | v j = true} ≤ 2 * D := by
      by_contra hc; push Not at hc
      have : n ≤ 2 * #{i | u i = false} := by omega
      nlinarith
    refine ⟨?_, v1⟩
    by_contra hc; push Not at hc
    have : n ≤ 2 * #{j | v j = false} := by omega
    nlinarith

/-- If the table is a sign product off k lines then the best signs have a small matching number. -/
theorem matching_of_block {X : Table n} {s t : Fin n → Bool} (hb : Best X s t) (R C : Finset (Fin n)) (s' t' : Fin n → Bool)
    (hS : ∀ i ∉ R, ∀ j ∉ C, X i j = xor (s' i) (t' j)) : matching (errs X s t) ≤ 9 * (#R + #C) := by
  set k := #R + #C
  by_cases big : 8 * k < n
  swap
  · have := matching_le_order (errs X s t); omega
  have e' : #(errs X s' t') ≤ k * n := by
    calc _ ≤ #(R ×ˢ (univ : Finset (Fin n)) ∪ (univ : Finset (Fin n)) ×ˢ C) := card_le_card fun ⟨i, j⟩ hc => by
          rw [mem_union, mem_product, mem_product]
          by_contra g
          simp only [mem_univ, and_true, true_and, not_or] at g
          exact mem_errs.mp hc (hS i g.1 j g.2)
      _ ≤ _ := card_union_le _ _
      _ = _ := by rw [card_product, card_product, card_univ, Fintype.card_fin]; ring
  have e := (hb s' t').trans e'
  obtain ⟨b, h1, h2⟩ := few_changes (u := fun i => xor (s i) (s' i)) (v := fun j => xor (t j) (t' j)) (D := 2 * k) (by
    calc _ ≤ #(errs X s t ∪ errs X s' t') := card_le_card fun ⟨i, j⟩ hc => by
          have hc := (mem_filter.mp hc).2
          rw [mem_union, mem_errs, mem_errs]
          revert hc
          cases X i j <;> cases s i <;> cases s' i <;> cases t j <;> cases t' j <;> simp
      _ ≤ _ := card_union_le _ _
      _ ≤ 2 * k * n := by nlinarith) (by omega)
  obtain ⟨U, hU⟩ : ∃ U : Finset (Fin n), U = ({i | xor (s i) (s' i) ≠ b} : Finset (Fin n)) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset (Fin n), V = ({j | xor (t j) (t' j) ≠ b} : Finset (Fin n)) := ⟨_, rfl⟩
  have h1 : #U ≤ 2 * (2 * k) := hU ▸ h1
  have h2 : #V ≤ 2 * (2 * k) := hV ▸ h2
  have key : matching (errs X s t) ≤ #(R ∪ U) + #(C ∪ V) := by
    refine matching_le _ (R ∪ U) (C ∪ V) fun ⟨i, j⟩ he => ?_
    by_contra g
    rw [not_or, mem_union, mem_union, not_or, not_or] at g
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := g
    have g2 : xor (s i) (s' i) = b := by by_contra q; exact g2 (hU ▸ mem_filter.mpr ⟨mem_univ _, q⟩)
    have g4 : xor (t j) (t' j) = b := by by_contra q; exact g4 (hV ▸ mem_filter.mpr ⟨mem_univ _, q⟩)
    have a := hS i g1 j g3
    have he := mem_errs.mp he
    rw [a] at he
    revert he g2 g4
    cases s i <;> cases s' i <;> cases t j <;> cases t' j <;> cases b <;> simp
  have u1 := card_union_le R U
  have u2 := card_union_le C V
  have : k = #R + #C := rfl
  omega

/-- Off some k lines the table is a sign product. -/
def Near (k : ℕ) (X : Table n) : Prop := ∃ (R C : Finset (Fin n)) (s t : Fin n → Bool), #R + #C ≤ k ∧
  ∀ i ∉ R, ∀ j ∉ C, X i j = xor (s i) (t j)

theorem family (hr : 1 ≤ r) (F : ∀ n, Set (Table n)) (hF : ∀ n, ∀ X ∈ F n, 1 ≤ n ∧ Even n ∧ HalfFull X) :
    (∃ c : ℝ, 0 < c ∧ ∀ n, ∀ X ∈ F n, c * #(ball r (center n)) ≤ (#(ball r X) : ℝ)) ↔
      ∃ k : ℕ, ∀ n, ∀ X ∈ F n, Near k X := by
  obtain ⟨c, C, c0, C0, H⟩ := (answer hr).2
  have pos (n : ℕ) : (0 : ℝ) < #(ball r (center n)) := by exact_mod_cast ball_pos (r := r) _
  constructor
  · rintro ⟨ε, e0, h⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.log (C / ε) / c)
    refine ⟨2 * m, fun n X hX => ?_⟩
    obtain ⟨n1, ev, half⟩ := hF n X hX
    obtain ⟨s, t, hb⟩ := best_exists X
    have u := (H n n1 ev X half _ _ (rs_min hb)).2
    rw [rs_errors] at u
    obtain ⟨M, sub, i1, i2, eq, cover⟩ := largest (errs X s t)
    have small : matching (errs X s t) ≤ m := by
      by_contra hc; push Not at hc
      have hc' : (m : ℝ) ≤ matching (errs X s t) := by exact_mod_cast hc.le
      have l : ε ≤ (#(ball r X) : ℝ) / #(ball r (center n)) := (le_div_iff₀ (pos n)).mpr (h n X hX)
      have w := l.trans u
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at w
      rw [div_lt_iff₀ c0] at hm
      have : C / ε < Real.exp (c * matching (errs X s t)) := by
        rw [← Real.exp_log (show 0 < C / ε by positivity)]
        exact Real.exp_lt_exp.mpr (by nlinarith)
      rw [div_lt_iff₀ e0] at this
      linarith
    refine ⟨M.image Prod.fst, M.image Prod.snd, s, t, ?_, fun i hi j hj => ?_⟩
    · rw [card_image_of_injOn i1, card_image_of_injOn i2]; omega
    · by_contra g
      exact (cover (i, j) (mem_errs.mpr g)).elim hi hj
  · rintro ⟨k, h⟩
    refine ⟨c * Real.exp (-(C * (9 * k : ℕ))), by positivity, fun n X hX => ?_⟩
    obtain ⟨n1, ev, half⟩ := hF n X hX
    obtain ⟨s, t, hb⟩ := best_exists X
    obtain ⟨R, D, s', t', hk, hS⟩ := h n X hX
    have m := (matching_of_block hb R D s' t' hS).trans (Nat.mul_le_mul_left 9 hk)
    have l := (H n n1 ev X half _ _ (rs_min hb)).1
    rw [rs_errors] at l
    rw [← le_div_iff₀ (pos n)]
    refine le_trans ?_ l
    have m' : (matching (errs X s t) : ℝ) ≤ (9 * k : ℕ) := by exact_mod_cast m
    gcongr

end BallsFamilies
