module

public import Review.BallsConcentrateProof.Gap

@[expose] public section

/-! # Marked lines, which receive the letter zero -/

noncomputable section
namespace BallsSpec
open Finset BallsRect BallsConc
open scoped Classical

variable {r a b : ℕ} {S T : Finset (Fin r → ℕ)}

/-- Number of letters x_i ∈ F i, y_j ∈ F' j with product zero on H. -/
def W (F : Fin a → Finset (Fin r → ℕ)) (F' : Fin b → Finset (Fin r → ℕ)) (H : Finset (Fin a × Fin b)) : ℕ :=
  #{p ∈ Fintype.piFinset F ×ˢ Fintype.piFinset F' | ∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0}

def held (R : Finset (Fin a)) (S : Finset (Fin r → ℕ)) (i : Fin a) : Finset (Fin r → ℕ) := if i ∈ R then {0} else S

def swp (H : Finset (Fin a × Fin b)) : Finset (Fin b × Fin a) := H.map (Equiv.prodComm _ _).toEmbedding

lemma mem_swp {H : Finset (Fin a × Fin b)} {i : Fin a} {j : Fin b} : (j, i) ∈ swp H ↔ (i, j) ∈ H := by
  simp [swp]

lemma W_rows (F : Fin a → Finset (Fin r → ℕ)) (F' : Fin b → Finset (Fin r → ℕ)) (H : Finset (Fin a × Fin b)) :
    W F F' H = ∑ q ∈ Fintype.piFinset F', ∏ i, #{x ∈ F i | ∀ j, (i, j) ∈ H → x ⬝ᵥ q j = 0} := by
  unfold W
  rw [card_filter, sum_product_right]
  refine sum_congr rfl fun q _ => ?_
  rw [← card_filter, ← Fintype.card_piFinset]
  congr 1; ext p
  simp only [mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩ i; exact ⟨h1 i, fun j hj => h2 (i, j) hj⟩
  · intro h; exact ⟨fun i => (h i).1, fun e he => (h e.1).2 e.2 he⟩

lemma W_swap (F : Fin a → Finset (Fin r → ℕ)) (F' : Fin b → Finset (Fin r → ℕ)) (H : Finset (Fin a × Fin b)) :
    W F F' H = W F' F (swp H) := by
  unfold W
  refine card_equiv (Equiv.prodComm _ _) fun p => ?_
  simp only [mem_filter, mem_product, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Prod.forall, mem_swp]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, fun j i he => by rw [dotProduct_comm]; exact h2 i j he⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, fun i j he => by rw [dotProduct_comm]; exact h2 j i he⟩

lemma W_held (R : Finset (Fin a)) (F' : Fin b → Finset (Fin r → ℕ)) (H : Finset (Fin a × Fin b)) :
    W (held R S) F' H * #S ^ #R = W (fun _ => S) F' (H.filter fun e => e.1 ∉ R) := by
  rw [W_rows, W_rows, sum_mul]
  refine sum_congr rfl fun q _ => ?_
  have : #S ^ #R = ∏ i : Fin a, if i ∈ R then #S else 1 := by
    rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]
  rw [this, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ R
  · simp only [held, h, if_true, mem_filter, not_true, and_false, false_imp_iff, implies_true]
    rw [filter_true_of_mem (by simp), filter_true_of_mem (by simp)]; simp
  · simp only [held, h, if_false, mem_filter, not_false_iff, and_true, mul_one]

/-- The edges away from the marks. -/
def rest (G : Finset (Fin a × Fin b)) (R : Finset (Fin a)) (C : Finset (Fin b)) : Finset (Fin a × Fin b) :=
  G.filter fun e => e.1 ∉ R ∧ e.2 ∉ C

lemma mem_rest {G : Finset (Fin a × Fin b)} {R : Finset (Fin a)} {C : Finset (Fin b)} {i : Fin a} {j : Fin b} :
    (i, j) ∈ rest G R C ↔ (i, j) ∈ G ∧ i ∉ R ∧ j ∉ C := by simp [rest]

lemma swp_rest (G : Finset (Fin a × Fin b)) (R : Finset (Fin a)) (C : Finset (Fin b)) :
    swp (rest G R C) = rest (swp G) C R := by
  ext ⟨j, i⟩; rw [mem_swp, mem_rest, mem_rest, mem_swp]; tauto

lemma rest_union (G : Finset (Fin a × Fin b)) (R R' : Finset (Fin a)) (C C' : Finset (Fin b)) :
    rest (rest G R C) R' C' = rest G (R ∪ R') (C ∪ C') := by
  ext ⟨i, j⟩; simp only [mem_rest, mem_union]; tauto

/-- The marked probability for one orientation. -/
def mc (S T : Finset (Fin r → ℕ)) (G : Finset (Fin a × Fin b)) (R : Finset (Fin a)) (C : Finset (Fin b)) : ℝ :=
  (#{p ∈ Fintype.piFinset (fun _ : Fin a => S) ×ˢ Fintype.piFinset (fun _ : Fin b => T) |
      (∀ e ∈ G, p.1 e.1 ⬝ᵥ p.2 e.2 = 0) ∧ (∀ i ∈ R, p.1 i = 0) ∧ ∀ j ∈ C, p.2 j = 0} : ℝ) /
    ((#S : ℝ) ^ a * (#T : ℝ) ^ b)

def PP (r : ℕ) (G : Finset (Fin a × Fin b)) (R : Finset (Fin a)) (C : Finset (Fin b)) : ℝ :=
  (mc (A r) (Q r) G R C + mc (Q r) (A r) G R C) / 2

lemma held_mem (s : 0 ∈ S) (R : Finset (Fin a)) (p : Fin a → Fin r → ℕ) :
    p ∈ Fintype.piFinset (held R S) ↔ p ∈ Fintype.piFinset (fun _ : Fin a => S) ∧ ∀ i ∈ R, p i = 0 := by
  simp only [Fintype.mem_piFinset, held]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i hi => by have := h i; rw [if_pos hi] at this; exact mem_singleton.mp this⟩
    have := h i; split_ifs at this
    · rw [mem_singleton.mp this]; exact s
    · exact this
  · rintro ⟨h1, h2⟩ i; split_ifs with h
    · rw [h2 i h]; exact mem_singleton_self _
    · exact h1 i

lemma mc_W (h : Alph S T) (G : Finset (Fin a × Fin b)) (R : Finset (Fin a)) (C : Finset (Fin b)) :
    mc S T G R C = W (held R S) (held C T) G / ((#S : ℝ) ^ a * (#T : ℝ) ^ b) := by
  unfold mc W; congr 3
  ext p; simp only [mem_filter, mem_product, held_mem h.s0, held_mem h.t0]; tauto

/-- First pay for the zero letters, then delete the marked lines. -/
lemma price (h : Alph S T) (G : Finset (Fin a × Fin b)) (R : Finset (Fin a)) (C : Finset (Fin b)) :
    mc S T G R C = (1 / (#S : ℝ)) ^ #R * (1 / (#T : ℝ)) ^ #C * compatible S T (rest G R C) := by
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast card_pos.mpr ⟨0, h.s0⟩
  have t0 : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr ⟨0, h.t0⟩
  have e : (W (held R S) (held C T) G : ℝ) * #S ^ #R * #T ^ #C = W (fun _ : Fin a => S) (fun _ : Fin b => T) (rest G R C) := by
    have h1 := W_held (S := S) R (held C T) G
    have h2 := W_held (S := T) C (fun _ : Fin a => S) (swp (G.filter fun e => e.1 ∉ R))
    rw [← W_swap] at h2
    have h3 : (swp (G.filter fun e => e.1 ∉ R)).filter (fun e => e.1 ∉ C) = swp (rest G R C) := by
      ext ⟨j, i⟩; rw [mem_filter, mem_swp, mem_swp, mem_filter, mem_rest]; tauto
    rw [h3, ← W_swap, ← h1] at h2
    exact_mod_cast h2
  rw [mc_W h]
  have e2 : compatible S T (rest G R C) = W (fun _ : Fin a => S) (fun _ : Fin b => T) (rest G R C) /
    ((#S : ℝ) ^ a * (#T : ℝ) ^ b) := rfl
  rw [e2, ← e, one_div, one_div, inv_pow, inv_pow]
  field_simp

lemma mc_swap (S T : Finset (Fin r → ℕ)) (G : Finset (Fin a × Fin b)) (R : Finset (Fin a)) (C : Finset (Fin b)) :
    mc T S (swp G) C R = mc S T G R C := by
  unfold mc
  rw [mul_comm ((#T : ℝ) ^ b)]
  congr 2
  refine card_equiv (Equiv.prodComm _ _) fun p => ?_
  simp only [mem_filter, mem_product, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Prod.forall, mem_swp]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, fun i j he => by rw [dotProduct_comm]; exact h2 j i he, h3.symm⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, fun i j he => by rw [dotProduct_comm]; exact h2 j i he, h3.symm⟩

lemma PP_swap (r : ℕ) (G : Finset (Fin a × Fin b)) (R : Finset (Fin a)) (C : Finset (Fin b)) :
    PP r (swp G) C R = PP r G R C := by unfold PP; rw [mc_swap, mc_swap, add_comm]

lemma compat_nonneg (S T : Finset (Fin r → ℕ)) (H : Finset (Fin a × Fin b)) : 0 ≤ compatible S T H := by
  unfold compatible; positivity

lemma compat_one (S T : Finset (Fin r → ℕ)) (H : Finset (Fin a × Fin b)) : compatible S T H ≤ 1 := by
  unfold compatible
  refine div_le_one_of_le₀ ?_ (by positivity)
  have := card_filter_le (Fintype.piFinset (fun _ : Fin a => S) ×ˢ Fintype.piFinset (fun _ : Fin b => T))
    fun p => ∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0
  rw [card_product, Fintype.card_piFinset_const, Fintype.card_piFinset_const] at this
  exact_mod_cast this

/-- One nonzero letter at a row is unlikely to suit many neighbours. -/
lemma row_loss (h : Alph S T) (full : ∀ x ∈ S, x ≠ 0 → ∃ y ∈ T, x ⬝ᵥ y ≠ 0) (H : Finset (Fin a × Fin b)) (i : Fin a)
    {θ : ℝ} (hθ : 1 - 1 / (#T : ℝ) ≤ θ) :
    (#{p ∈ Fintype.piFinset (fun _ : Fin a => S) ×ˢ Fintype.piFinset (fun _ : Fin b => T) |
      (∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0) ∧ p.1 i ≠ 0} : ℝ) ≤
      (#S : ℝ) ^ a * (#T : ℝ) ^ b * θ ^ #{j | (i, j) ∈ H} := by
  have t0 : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr ⟨0, h.t0⟩
  have e : ({p ∈ Fintype.piFinset (fun _ : Fin a => S) ×ˢ Fintype.piFinset (fun _ : Fin b => T) |
      (∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0) ∧ p.1 i ≠ 0}) ⊆
      (((Fintype.piFinset fun _ : Fin a => S).filter fun p => p i ≠ 0).sigma fun p =>
        Fintype.piFinset fun j : Fin b => if (i, j) ∈ H then T.filter fun y => p i ⬝ᵥ y = 0 else T).image
          fun s => (s.1, s.2) := by
    rintro ⟨p, q⟩ hp
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hp
    obtain ⟨h1, h4⟩ := mem_product.mp h1
    refine mem_image.mpr ⟨⟨p, q⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨h1, h3⟩, ?_⟩, rfl⟩
    rw [Fintype.mem_piFinset] at h4 ⊢
    intro j; split_ifs with c
    · exact mem_filter.mpr ⟨h4 j, h2 _ c⟩
    · exact h4 j
  have θ0 : 0 ≤ θ := by
    refine le_trans ?_ hθ
    rw [sub_nonneg, div_le_one t0]
    exact_mod_cast card_pos.mpr ⟨0, h.t0⟩
  calc _ ≤ (∑ p ∈ (Fintype.piFinset fun _ : Fin a => S).filter fun p => p i ≠ 0,
        ∏ j : Fin b, (#(if (i, j) ∈ H then T.filter fun y => p i ⬝ᵥ y = 0 else T) : ℝ)) := by
        have := (card_le_card e).trans card_image_le
        rw [card_sigma] at this
        simp_rw [Fintype.card_piFinset] at this
        exact_mod_cast this
    _ ≤ ∑ p ∈ (Fintype.piFinset fun _ : Fin a => S).filter fun p => p i ≠ 0, (#T : ℝ) ^ b * θ ^ #{j | (i, j) ∈ H} := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨h1, h2⟩ := mem_filter.mp hp
        have e3 : (#T : ℝ) ^ b * θ ^ #{j | (i, j) ∈ H} = ∏ j : Fin b, (#T : ℝ) * if (i, j) ∈ H then θ else 1 := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite, prod_const, prod_const_one, mul_one]
        rw [e3]
        refine prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) fun j _ => ?_
        split_ifs with c
        · obtain ⟨y, hy, hxy⟩ := full _ (Fintype.mem_piFinset.mp h1 i) h2
          have : #(T.filter fun y => p i ⬝ᵥ y = 0) + 1 ≤ #T :=
            card_lt_card (filter_ssubset.mpr ⟨y, hy, hxy⟩)
          have : (#(T.filter fun y => p i ⬝ᵥ y = 0) : ℝ) + 1 ≤ #T := by exact_mod_cast this
          have : (#T : ℝ) * (1 - 1 / #T) ≤ #T * θ := mul_le_mul_of_nonneg_left hθ t0.le
          have e4 : (#T : ℝ) * (1 - 1 / #T) = #T - 1 := by field_simp
          linarith
        · rw [mul_one]
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := card_filter_le (Fintype.piFinset fun _ : Fin a => S) fun p => p i ≠ 0
        rw [Fintype.card_piFinset_const] at this
        exact_mod_cast this

/-- Forcing zeros at lines of large degree changes little. -/
lemma loss (h : Alph S T) (f1 : ∀ x ∈ S, x ≠ 0 → ∃ y ∈ T, x ⬝ᵥ y ≠ 0) (f2 : ∀ x ∈ T, x ≠ 0 → ∃ y ∈ S, x ⬝ᵥ y ≠ 0)
    (H : Finset (Fin a × Fin b)) (R : Finset (Fin a)) (C : Finset (Fin b))
    {θ : ℝ} (h1 : 1 - 1 / (#T : ℝ) ≤ θ) (h2 : 1 - 1 / (#S : ℝ) ≤ θ) (θ1 : θ ≤ 1) {D : ℕ}
    (dR : ∀ i ∈ R, D ≤ #{j | (i, j) ∈ H}) (dC : ∀ j ∈ C, D ≤ #{i | (i, j) ∈ H}) :
    mc S T H R C ≤ compatible S T H ∧ compatible S T H ≤ mc S T H R C + (#R + #C) * θ ^ D := by
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast card_pos.mpr ⟨0, h.s0⟩
  have t0 : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr ⟨0, h.t0⟩
  have θ0 : 0 ≤ θ := by
    refine le_trans ?_ h1
    rw [sub_nonneg, div_le_one t0]
    exact_mod_cast card_pos.mpr ⟨0, h.t0⟩
  set Ω := Fintype.piFinset (fun _ : Fin a => S) ×ˢ Fintype.piFinset (fun _ : Fin b => T)
  constructor
  · unfold mc compatible
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun p hp => ?_)) (by positivity)
    obtain ⟨x, y, _⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨x, y⟩
  · have sub : {p ∈ Ω | ∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0} ⊆
        {p ∈ Ω | (∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0) ∧ (∀ i ∈ R, p.1 i = 0) ∧ ∀ j ∈ C, p.2 j = 0} ∪
        (R.biUnion fun i => {p ∈ Ω | (∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0) ∧ p.1 i ≠ 0}) ∪
        (C.biUnion fun j => {p ∈ Ω | (∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0) ∧ p.2 j ≠ 0}) := by
      intro p hp
      obtain ⟨x, y⟩ := mem_filter.mp hp
      simp only [mem_union, mem_biUnion, mem_filter]
      by_cases c1 : ∀ i ∈ R, p.1 i = 0
      · by_cases c2 : ∀ j ∈ C, p.2 j = 0
        · exact .inl (.inl ⟨x, y, c1, c2⟩)
        · push Not at c2; obtain ⟨j, hj, hh⟩ := c2; exact .inr ⟨j, hj, x, y, hh⟩
      · push Not at c1; obtain ⟨j, hj, hh⟩ := c1; exact .inl (.inr ⟨j, hj, x, y, hh⟩)
    have cnt := (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add (card_union_le _ _) le_rfl))
    have small {d : ℕ} (hd : D ≤ d) : θ ^ d ≤ θ ^ D := pow_le_pow_of_le_one θ0 θ1 hd
    have b1 : (#(R.biUnion fun i => {p ∈ Ω | (∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0) ∧ p.1 i ≠ 0}) : ℝ) ≤
        #R * ((#S : ℝ) ^ a * (#T : ℝ) ^ b * θ ^ D) := by
      refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
      push_cast
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun i hi => (row_loss h f1 H i h1).trans ?_
      exact mul_le_mul_of_nonneg_left (small (dR i hi)) (by positivity)
    have b2 : (#(C.biUnion fun j => {p ∈ Ω | (∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0) ∧ p.2 j ≠ 0}) : ℝ) ≤
        #C * ((#S : ℝ) ^ a * (#T : ℝ) ^ b * θ ^ D) := by
      refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
      push_cast
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun j hj => ?_
      have h' : Alph T S := ⟨h.t0, h.s0, by
        obtain ⟨x, hx, y, hy, hh⟩ := h.pair; exact ⟨y, hy, x, hx, by rwa [dotProduct_comm]⟩⟩
      have := row_loss h' f2 (swp H) j h2
      have e1 : #{i | (j, i) ∈ swp H} = #{i | (i, j) ∈ H} := by simp_rw [mem_swp]
      rw [e1] at this
      have e2 : #{p ∈ Ω | (∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0) ∧ p.2 j ≠ 0} =
          #{p ∈ Fintype.piFinset (fun _ : Fin b => T) ×ˢ Fintype.piFinset (fun _ : Fin a => S) |
            (∀ e ∈ swp H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0) ∧ p.1 j ≠ 0} := by
        refine card_equiv (Equiv.prodComm _ _) fun p => ?_
        simp only [Ω, mem_filter, mem_product, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Prod.forall, mem_swp]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, fun j i he => by rw [dotProduct_comm]; exact h2 i j he, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, fun i j he => by rw [dotProduct_comm]; exact h2 j i he, h3⟩
      rw [e2, mul_comm ((#S : ℝ) ^ a)]
      exact this.trans (mul_le_mul_of_nonneg_left (small (dC j hj)) (by positivity))
    unfold mc compatible
    have pos : (0 : ℝ) < (#S : ℝ) ^ a * (#T : ℝ) ^ b := by positivity
    rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
    have cnt' : (#{p ∈ Ω | ∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0} : ℝ) ≤ _ := Nat.cast_le.mpr cnt
    push_cast at cnt'
    linarith

end BallsSpec
