module

public import Review.BallsConcentrateProof.Basic
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! # Stars, and patterns made of two or three cycles -/

noncomputable section
namespace BallsConc
open Finset BallsRect
open scoped Classical

variable {r a b : ℕ} {S T : Finset (Fin r → ℕ)}

/-- The letters allowed by one letter. -/
def pp (S : Finset (Fin r → ℕ)) (y : Fin r → ℕ) : ℝ := (#{x ∈ S | x ⬝ᵥ y = 0} : ℝ) / #S

lemma pp_nonneg (S : Finset (Fin r → ℕ)) (y : Fin r → ℕ) : 0 ≤ pp S y :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- E p(Y)^j. -/
def m1 (S T : Finset (Fin r → ℕ)) (j : ℕ) : ℝ := (∑ y ∈ T, pp S y ^ j) / #T

lemma m1_nonneg (S T : Finset (Fin r → ℕ)) (j : ℕ) : 0 ≤ m1 S T j :=
  div_nonneg (sum_nonneg fun y _ => pow_nonneg (pp_nonneg S y) _) (Nat.cast_nonneg _)

/-- Monotonicity of probability norms. -/
lemma norms (hT : T.Nonempty) {e j : ℕ} (he : e ≤ j) : m1 S T e ^ j ≤ m1 S T j ^ e := by
  have t0 : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr hT
  rcases Nat.eq_zero_or_pos e with rfl | e0
  · have : m1 S T 0 = 1 := by unfold m1; simp [t0.ne']
    rw [this]; simp
  have e0' : (0 : ℝ) < e := by exact_mod_cast e0
  have h := Real.rpow_arith_mean_le_arith_mean_rpow T (fun _ => (#T : ℝ)⁻¹) (fun y => pp S y ^ e)
    (fun _ _ => by positivity) (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ t0.ne'])
    (fun y _ => pow_nonneg (pp_nonneg S y) _) (p := (j : ℝ) / e)
    (by rw [one_le_div e0']; exact_mod_cast he)
  rw [← mul_sum, ← mul_sum, ← div_eq_inv_mul, ← div_eq_inv_mul] at h
  have e1 (y) : (pp S y ^ e) ^ ((j : ℝ) / e) = pp S y ^ j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (pp_nonneg S y), mul_div_cancel₀ _ e0'.ne',
      Real.rpow_natCast]
  simp_rw [e1] at h
  have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (m1_nonneg S T e) _) h e
  have e2 : (m1 S T e ^ ((j : ℝ) / e)) ^ e = m1 S T e ^ j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (m1_nonneg S T e), div_mul_cancel₀ _ e0'.ne',
      Real.rpow_natCast]
  rw [← e2]; exact h2

/-- E over all column letters of a product of factors for single columns. -/
lemma split_columns (hT : T.Nonempty) (φ : Fin b → (Fin r → ℕ) → ℝ) :
    (∑ q ∈ Fintype.piFinset (fun _ : Fin b => T), ∏ k, φ k (q k)) / (#T : ℝ) ^ b =
      ∏ k, ((∑ y ∈ T, φ k y) / #T) := by
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, prod_univ_sum]

/-- The second moment is larger: (E p(Y)^j)² < E c(Y₁, Y₂)^j. -/
lemma variance (h : Alph S T) {j : ℕ} (hj : 1 ≤ j) : m1 S T j ^ 2 < mm S T j := by
  have s0 : (0 : ℝ) < #S := by exact_mod_cast card_pos.mpr ⟨0, h.s0⟩
  have t0 : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr ⟨0, h.t0⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := h.pair
  let Ω := Fintype.piFinset fun _ : Fin j => S
  let f (w : Fin j → Fin r → ℕ) (y : Fin r → ℕ) : ℝ := if ∀ i, w i ⬝ᵥ y = 0 then 1 else 0
  let F (w : Fin j → Fin r → ℕ) : ℝ := ∑ y ∈ T, f w y
  have cΩ : (#Ω : ℝ) = (#S : ℝ) ^ j := by
    simp only [Ω]; rw [Fintype.card_piFinset_const]; push_cast; rfl
  have one (y : Fin r → ℕ) : ∑ w ∈ Ω, f w y = (#{x ∈ S | x ⬝ᵥ y = 0} : ℝ) ^ j := by
    simp only [f]
    rw [← Nat.cast_pow, ← Fintype.card_piFinset_const, sum_boole]
    congr 2; ext w; simp only [Ω, mem_filter, Fintype.mem_piFinset]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  have two (y y' : Fin r → ℕ) : ∑ w ∈ Ω, f w y * f w y' = (both S y y' : ℝ) ^ j := by
    simp only [f, both]
    rw [← Nat.cast_pow, ← Fintype.card_piFinset_const]
    simp_rw [mul_ite, mul_one, mul_zero, ← ite_and]
    rw [sum_boole]
    congr 2; ext w; simp only [Ω, mem_filter, Fintype.mem_piFinset]
    exact ⟨fun h i => ⟨h.1 i, h.2.2 i, h.2.1 i⟩,
      fun h => ⟨fun i => (h i).1, fun i => (h i).2.2, fun i => (h i).2.1⟩⟩
  have sF : ∑ w ∈ Ω, F w = m1 S T j * (#S : ℝ) ^ j * #T := by
    simp only [F]; rw [sum_comm]; simp_rw [one]
    unfold m1 pp
    simp_rw [div_pow]; rw [← sum_div]; field_simp
  have sF2 : ∑ w ∈ Ω, F w ^ 2 = mm S T j * (#S : ℝ) ^ j * (#T : ℝ) ^ 2 := by
    simp only [F]; simp_rw [sq, sum_mul_sum]
    rw [sum_comm]; simp_rw [sum_comm (s := Ω), two]
    unfold mm
    simp_rw [div_pow, ← sum_div]; field_simp
  set M := m1 S T j * #T with hM
  have key : 0 < ∑ w ∈ Ω, (F w - M) ^ 2 := by
    have F0 : F 0 = #T := by simp [F, f]
    have F1 : F (fun _ => x) < #T := by
      simp only [F, f]; rw [sum_boole]
      refine Nat.cast_lt.mpr (card_lt_card (filter_ssubset.mpr ⟨y, hy, ?_⟩))
      intro h; exact hxy (h ⟨0, hj⟩)
    have m0 : (0 : Fin j → Fin r → ℕ) ∈ Ω := Fintype.mem_piFinset.mpr fun _ => h.s0
    have mx : (fun _ => x : Fin j → Fin r → ℕ) ∈ Ω := Fintype.mem_piFinset.mpr fun _ => hx
    by_contra hn
    have z := (sum_eq_zero_iff_of_nonneg fun w _ => sq_nonneg (F w - M)).mp
      (le_antisymm (not_lt.mp hn) (sum_nonneg fun w _ => sq_nonneg _))
    have a1 := pow_eq_zero_iff two_ne_zero |>.mp (z _ m0)
    have a2 := pow_eq_zero_iff two_ne_zero |>.mp (z _ mx)
    linarith
  have ex : ∑ w ∈ Ω, (F w - M) ^ 2 = (mm S T j - m1 S T j ^ 2) * ((#S : ℝ) ^ j * (#T : ℝ) ^ 2) := by
    have : ∀ w ∈ Ω, (F w - M) ^ 2 = F w ^ 2 - 2 * M * F w + M ^ 2 := fun w _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sF, sF2, sum_const,
      nsmul_eq_mul, cΩ, hM]; ring
  rw [ex] at key
  by_contra hn
  exact absurd key (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))

/-- Rows with one error each, no column having too many of them. -/
lemma stars (h : Alph S T) (H : Finset (Fin a × Fin b)) {j : ℕ} (hj : 1 ≤ j) (E : Finset (Fin a))
    (hE : #E = 2 * j) (u : Fin a → Fin b) (hu : ∀ i ∈ E, (i, u i) ∈ H)
    (load : ∀ k, #{i ∈ E | u i = k} ≤ j) : compatible S T H < mm S T j := by
  have hT : T.Nonempty := ⟨0, h.t0⟩
  have t0 : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr hT
  have st (q : Fin b → Fin r → ℕ) : ∏ i, gg S H i q ≤ ∏ k, pp S (q k) ^ #{i ∈ E | u i = k} := by
    have e : ∏ k, pp S (q k) ^ #{i ∈ E | u i = k} = ∏ i ∈ E, pp S (q (u i)) := by
      rw [← prod_fiberwise (s := E) (g := u)]
      refine prod_congr rfl fun k _ => ?_
      rw [← prod_const]
      exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [e, ← prod_sdiff (subset_univ E)]
    calc _ ≤ 1 * ∏ i ∈ E, gg S H i q := by
          refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => gg_nonneg S H i q)
          exact prod_le_one₀ (fun i _ => gg_nonneg S H i q) fun i _ => gg_one S H i q
      _ ≤ _ := by
          rw [one_mul]
          refine prod_le_prod₀ (fun i _ => gg_nonneg S H i q) fun i hi => ?_
          refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun x hx => ?_))
            (Nat.cast_nonneg _)
          obtain ⟨h1, h2⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨h1, h2 _ (hu i hi)⟩
  refine lt_of_le_of_lt ?_ (variance h hj)
  rw [reveal]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun q _ => st q) (by positivity)).trans ?_
  rw [split_columns hT (fun k y => pp S y ^ #{i ∈ E | u i = k})]
  have j0 : j ≠ 0 := by omega
  refine (pow_le_pow_iff_left₀ (prod_nonneg fun k _ => m1_nonneg S T _)
    (pow_nonneg (m1_nonneg S T j) 2) j0).mp ?_
  rw [← prod_pow]
  calc ∏ k, m1 S T #{i ∈ E | u i = k} ^ j ≤ ∏ k, m1 S T j ^ #{i ∈ E | u i = k} :=
        prod_le_prod₀ (fun k _ => pow_nonneg (m1_nonneg S T _) _) fun k _ => norms hT (load k)
    _ = (m1 S T j ^ 2) ^ j := by
        rw [prod_pow_eq_pow_sum, ← card_eq_sum_card_fiberwise (fun i _ => mem_univ (u i)), hE,
          pow_mul]

/-! ## Patterns with four columns -/

lemma sum_cons (n : ℕ) (f : (Fin (n + 1) → Fin r → ℕ) → ℝ) :
    ∑ q ∈ Fintype.piFinset (fun _ : Fin (n + 1) => T), f q =
      ∑ y ∈ T, ∑ q ∈ Fintype.piFinset (fun _ : Fin n => T), f (Fin.cons y q) := by
  rw [← sum_product (s := T) (t := Fintype.piFinset (fun _ : Fin n => T))
    (f := fun p => f (Fin.cons p.1 p.2))]
  refine sum_bij' (fun q _ => (q 0, Fin.tail q)) (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Fintype.mem_piFinset] at hq
    exact mem_product.mpr ⟨hq 0, Fintype.mem_piFinset.mpr fun i => hq i.succ⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    rw [Fintype.mem_piFinset] at h2 ⊢
    intro i; refine Fin.cases ?_ (fun i => ?_) i
    · simpa using h1
    · simpa using h2 i
  · intro q _; exact Fin.cons_self_tail q
  · intro p _; simp
  · intro q _; simp

lemma sum_four (f : (Fin 4 → Fin r → ℕ) → ℝ) :
    ∑ q ∈ Fintype.piFinset (fun _ : Fin 4 => T), f q =
      ∑ y₀ ∈ T, ∑ y₁ ∈ T, ∑ y₂ ∈ T, ∑ y₃ ∈ T, f ![y₀, y₁, y₂, y₃] := by
  rw [sum_cons]
  refine sum_congr rfl fun y₀ _ => ?_
  rw [sum_cons]
  refine sum_congr rfl fun y₁ _ => ?_
  rw [sum_cons]
  refine sum_congr rfl fun y₂ _ => ?_
  rw [sum_cons]
  refine sum_congr rfl fun y₃ _ => ?_
  rw [show Fintype.piFinset (fun _ : Fin 0 => T) = {![]} by
    ext q; simp only [Fintype.mem_piFinset, mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => i.elim0⟩, sum_singleton]
  rfl

def eight : Finset (Fin 4 × Fin 4) :=
  {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (3, 0)}

def squares : Finset (Fin 4 × Fin 4) :=
  {(0, 0), (0, 1), (1, 0), (1, 1), (2, 2), (2, 3), (3, 2), (3, 3)}

def cc (S : Finset (Fin r → ℕ)) (y y' : Fin r → ℕ) : ℝ := (both S y y' : ℝ) / #S

lemma cc_comm (S : Finset (Fin r → ℕ)) (y y' : Fin r → ℕ) : cc S y y' = cc S y' y := by
  unfold cc both; simp_rw [and_comm]

lemma gg_two (H : Finset (Fin a × Fin b)) {i : Fin a} {u v : Fin b}
    (h : ∀ j, (i, j) ∈ H ↔ j = u ∨ j = v) (q : Fin b → Fin r → ℕ) :
    gg S H i q = cc S (q u) (q v) := by
  unfold gg cc both
  congr 2
  refine congrArg card ?_
  ext x; simp only [mem_filter, h]
  refine and_congr_right fun _ => ⟨fun h => ⟨h u (Or.inl rfl), h v (Or.inr rfl)⟩, ?_⟩
  rintro ⟨h1, h2⟩ j (rfl | rfl) <;> assumption

lemma eight_le (h : Alph S T) : compatible S T eight ≤ mm S T 2 ^ 2 := by
  have t0 : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr ⟨0, h.t0⟩
  have g0 := gg_two (S := S) eight (i := 0) (u := 0) (v := 1) (by decide)
  have g1 := gg_two (S := S) eight (i := 1) (u := 1) (v := 2) (by decide)
  have g2 := gg_two (S := S) eight (i := 2) (u := 2) (v := 3) (by decide)
  have g3 := gg_two (S := S) eight (i := 3) (u := 3) (v := 0) (by decide)
  rw [reveal, sum_four]
  simp_rw [Fin.prod_univ_four, g0, g1, g2, g3]
  simp only [Matrix.cons_val]
  -- the kernel K(y₀, y₂)
  let K (y y' : Fin r → ℕ) : ℝ := ∑ w ∈ T, cc S y w * cc S w y'
  let L (y : Fin r → ℕ) : ℝ := ∑ w ∈ T, cc S y w ^ 2
  have e : ∑ y₀ ∈ T, ∑ y₁ ∈ T, ∑ y₂ ∈ T, ∑ y₃ ∈ T, cc S y₀ y₁ * cc S y₁ y₂ * cc S y₂ y₃ * cc S y₃ y₀ =
      ∑ y₀ ∈ T, ∑ y₂ ∈ T, K y₀ y₂ ^ 2 := by
    refine sum_congr rfl fun y₀ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y₂ _ => ?_
    simp only [K]
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₃ _ => ?_
    rw [cc_comm S y₂ y₃, cc_comm S y₃ y₀]; ring
  have cs (y y' : Fin r → ℕ) : K y y' ^ 2 ≤ L y * L y' := by
    simp only [K, L]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
    simp_rw [cc_comm S _ y']
  have em : mm S T 2 = (∑ y ∈ T, L y) / (#T : ℝ) ^ 2 := rfl
  rw [e, em, div_pow, ← pow_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [sq, sum_mul_sum]
  exact sum_le_sum fun y _ => sum_le_sum fun y' _ => cs y y'

lemma squares_eq (S T : Finset (Fin r → ℕ)) : compatible S T squares = mm S T 2 ^ 2 := by
  have g0 := gg_two (S := S) squares (i := 0) (u := 0) (v := 1) (by decide)
  have g1 := gg_two (S := S) squares (i := 1) (u := 0) (v := 1) (by decide)
  have g2 := gg_two (S := S) squares (i := 2) (u := 2) (v := 3) (by decide)
  have g3 := gg_two (S := S) squares (i := 3) (u := 2) (v := 3) (by decide)
  rw [reveal, sum_four]
  simp_rw [Fin.prod_univ_four, g0, g1, g2, g3]
  simp only [Matrix.cons_val]
  have em : mm S T 2 = (∑ y ∈ T, ∑ y' ∈ T, cc S y y' ^ 2) / (#T : ℝ) ^ 2 := rfl
  rw [em, div_pow, ← pow_mul]
  congr 1
  have e (y₀ y₁ y₂ y₃ : Fin r → ℕ) : cc S y₀ y₁ * cc S y₀ y₁ * cc S y₂ y₃ * cc S y₂ y₃ =
      cc S y₀ y₁ ^ 2 * cc S y₂ y₃ ^ 2 := by ring
  simp_rw [e, ← mul_sum, ← sum_mul]
  rw [sq]

lemma compat_swap (S T : Finset (Fin r → ℕ)) (H : Finset (Fin a × Fin b)) :
    compatible S T H = compatible T S (H.map (Equiv.prodComm _ _).toEmbedding) := by
  unfold compatible
  rw [mul_comm ((#S : ℝ) ^ a)]
  congr 2
  refine card_equiv (Equiv.prodComm _ _) fun p => ?_
  simp only [mem_filter, mem_product, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mem_map,
    Equiv.coe_toEmbedding, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, fun e he => by rw [dotProduct_comm]; exact h2 e he⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, fun e he => by rw [dotProduct_comm]; exact h2 e he⟩

lemma P_swap (r : ℕ) (H : Finset (Fin a × Fin b)) :
    P r (H.map (Equiv.prodComm _ _).toEmbedding) = P r H := by
  unfold P
  rw [compat_swap (A r) (Q r) H, compat_swap (Q r) (A r) H, add_comm]

lemma alph_A {r : ℕ} (hr : 1 ≤ r) : Alph (A r) (Q r) where
  s0 := mem_insert_self _ _
  t0 := Fintype.mem_piFinset.mpr fun _ => by simp
  pair := ⟨Pi.single ⟨0, hr⟩ 1, mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)), fun _ => 1,
    Fintype.mem_piFinset.mpr fun _ => by simp, by simp⟩

lemma alph_Q {r : ℕ} (hr : 1 ≤ r) : Alph (Q r) (A r) where
  s0 := (alph_A hr).t0
  t0 := (alph_A hr).s0
  pair := by
    obtain ⟨x, hx, y, hy, h⟩ := (alph_A hr).pair
    exact ⟨y, hy, x, hx, by rwa [dotProduct_comm]⟩

lemma z_mean (r j : ℕ) : z r j = (mm (A r) (Q r) j + mm (Q r) (A r) j) / 2 := by
  rw [← rect_value r j]
  unfold P; rw [compat_rect, compat_rect]; rfl

lemma z_both {r : ℕ} : mm (A r) (Q r) 2 = z r 2 ∧ mm (Q r) (A r) 2 = z r 2 := by
  have h : mm (A r) (Q r) 2 = mm (Q r) (A r) 2 := by
    have h1 := compat_rect (A r) (Q r) 2
    have h2 := compat_rect (Q r) (A r) 2
    rw [compat_swap, map_univ_equiv] at h1
    exact h1.symm.trans h2
  have := z_mean r 2
  constructor <;> linarith

end BallsConc
