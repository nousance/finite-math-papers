module

public import Review.SymmBlockRankProof.Return

@[expose] public section

/-! # Appendix A.6: the principal block in the original indices -/

noncomputable section
namespace FiniteMath.SymmBlockRank
open Finset Module Matrix FiniteMath.SymmCount FiniteMath.SymmName
open scoped Classical

variable {s : ℕ}

theorem qr_dot (g : Frame s) (M : Matrix (Fin s) (Fin s) ℚ) (x y : Fin s → ℚ) :
    x ⬝ᵥ (qr g * M) *ᵥ y = (qr g *ᵥ x) ⬝ᵥ M *ᵥ y := by
  rw [← mulVec_mulVec, dotProduct_mulVec x, ← mulVec_transpose, qr_transpose]

theorem split_value {g : Frame s} {x w : Fin s → ℚ} (h : (mat g)ᵀ *ᵥ x = w) :
    (1 + off g)ᵀ *ᵥ x = w + qr g *ᵥ x := by
  rw [basis_eq, transpose_add, qr_transpose, add_mulVec, h]

theorem form_eq (g : Frame s) (U : Board s) (x y : Fin s → ℚ) :
    x ⬝ᵥ (rational U)⁻¹ *ᵥ y = ((1 + off g)ᵀ *ᵥ x) ⬝ᵥ vp g U *ᵥ ((1 + off g)ᵀ *ᵥ y) := by
  rw [← vp_back g U, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec x, ← mulVec_transpose, mulVec_mulVec]

set_option maxHeartbeats 1000000 in
theorem small_projection {R : ℕ} {U : Board s} (hU : U ∈ pivots s) {g : Frame s} {z₀ : ℝ} (z00 : 0 ≤ z₀)
    (hg : Tight U z₀ g) (W : Fin R → Fin s → ℚ) (𝒵 : Finset (Fin R → Cube s))
    (hz : ∀ z ∈ 𝒵, ∀ i j, i < j → Compatible U (z i) (z j))
    (hW : ∀ z ∈ 𝒵, ∀ i, (mat g)ᵀ *ᵥ value (z i) = W i) {e₃ : ℝ} (e30 : 0 ≤ e₃)
    (h𝒵 : (2:ℝ)^((R:ℝ)*(s/2) - e₃) ≤ 𝒵.card) :
    ∃ v : ℕ, (Matrix.of W).rank ≤ 2*v+1 ∧ (v:ℝ)^2 ≤ 128*v*(7635*z₀) + 4096*(e₃ + R*z₀) := by
  have R0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
  refine ⟨(Matrix.of W).rank/2, by omega, ?_⟩
  set v := (Matrix.of W).rank/2 with hv
  rcases Nat.eq_zero_or_pos v with h0 | hv1
  · have h1 : 0 ≤ 4096*(e₃ + R*z₀) := by positivity
    rw [h0]; simpa using h1
  obtain ⟨z₁, hz₁⟩ : 𝒵.Nonempty := by
    have : (0:ℝ) < 𝒵.card := lt_of_lt_of_le (by positivity) h𝒵
    exact card_pos.1 (by exact_mod_cast this)
  obtain ⟨ι, ιi, hli⟩ := select_rows (Matrix.of W) (v := v) (by omega)
  let W₁ : Matrix (Fin v) (Fin s) ℚ := Matrix.of fun k => W (ι (Sum.inl k))
  let W₂ : Matrix (Fin v) (Fin s) ℚ := Matrix.of fun k => W (ι (Sum.inr k))
  have r1 : W₁.rank = v := by
    have := (LinearIndependent.rank_matrix (M := W₁) (hli.comp Sum.inl Sum.inl_injective))
    rwa [Fintype.card_fin] at this
  have r2 : W₂.rank = v := by
    have := (LinearIndependent.rank_matrix (M := W₂) (hli.comp Sum.inr Sum.inr_injective))
    rwa [Fintype.card_fin] at this
  have fix : ∀ i, pr g *ᵥ W i = W i := by
    intro i
    rw [← hW z₁ hz₁ i, mulVec_mulVec]
    congr 1
    rw [← pr_transpose, ← transpose_mul, mat_mul_pr]
  have f1 : pr g * W₁ᵀ = W₁ᵀ := by ext c k; exact congrFun (fix (ι (Sum.inl k))) c
  have f2 : pr g * W₂ᵀ = W₂ᵀ := by ext c k; exact congrFun (fix (ι (Sum.inr k))) c
  have d1 := side_rank hU g W₁ᵀ f1
  have d2 := side_rank hU g W₂ᵀ f2
  rw [rank_transpose, r1] at d1
  rw [rank_transpose, r2] at d2
  have d3 := lower_rank hU g
  set r := (prod g g U).rank with hr
  have hrz : (r:ℝ) ≤ 7633*z₀ := hg.2.2
  let D := qr g * vp g U * W₂ᵀ
  let C := W₁ * vp g U * qr g
  let B := qr g * vp g U * qr g
  let A := W₁ * vp g U * W₂ᵀ
  have hC : C.rank = (qr g * vp g U * W₁ᵀ).rank := by
    rw [← rank_transpose]
    congr 1
    rw [transpose_mul, transpose_mul, qr_transpose, vp_symm hU, Matrix.mul_assoc]
  let G := (univ : Finset ((Fin v → Fin s → Bool) × (Fin s → Fin v → Bool))).filter fun p =>
    SymmBlock.Binary (SymmBlock.test D C B A p)
  have c1 := seen_card ι ιi G
  have c2 := overwrite g W 𝒵 hW (univ.filter fun A : Fin R → Cube s => seen ι A ∈ G) (by
    intro z hz' A' hA
    refine mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, fun i j => ?_⟩⟩
    set x := value (A' (ι (Sum.inl i))) with hx
    set y := value (A' (ι (Sum.inr j))) with hy
    set w₁ := W (ι (Sum.inl i)) with hw₁
    set w₂ := W (ι (Sum.inr j)) with hw₂
    have t1 : (SymmBlock.arr (seen ι A').1 * D) i j = (qr g *ᵥ x) ⬝ᵥ vp g U *ᵥ w₂ := by
      rw [← qr_dot]; rfl
    have t2 : (C * SymmBlock.arr (seen ι A').2) i j = w₁ ⬝ᵥ vp g U *ᵥ (qr g *ᵥ y) := by
      have : C * SymmBlock.arr (seen ι A').2 = W₁ * ((vp g U * qr g) * SymmBlock.arr (seen ι A').2) := by
        simp only [C, Matrix.mul_assoc]
      rw [this, mulVec_mulVec]; rfl
    have t3 : (SymmBlock.arr (seen ι A').1 * B * SymmBlock.arr (seen ι A').2) i j =
        (qr g *ᵥ x) ⬝ᵥ vp g U *ᵥ (qr g *ᵥ y) := by
      have : SymmBlock.arr (seen ι A').1 * B * SymmBlock.arr (seen ι A').2 =
          SymmBlock.arr (seen ι A').1 * ((qr g * (vp g U * qr g)) * SymmBlock.arr (seen ι A').2) := by
        simp only [B, Matrix.mul_assoc]
      rw [mulVec_mulVec, ← qr_dot, this]; rfl
    have t4 : A i j = w₁ ⬝ᵥ vp g U *ᵥ w₂ := by
      have : A = W₁ * (vp g U * W₂ᵀ) := by simp only [A, Matrix.mul_assoc]
      rw [this]; rfl
    have key : SymmBlock.test D C B A (seen ι A') i j =
        value (z (ι (Sum.inl i))) ⬝ᵥ (rational U)⁻¹ *ᵥ value (z (ι (Sum.inr j))) := by
      rw [form_eq g U, split_value (hW z hz' _), split_value (hW z hz' _), ← hA, ← hA]
      rw [SymmBlock.test, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, t1, t2, t3, t4]
      rw [add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add]
      ring
    have hne : ι (Sum.inl i) ≠ ι (Sum.inr j) := fun h => by have := ιi h; simp at this
    have hcomp : Compatible U (z (ι (Sum.inl i))) (z (ι (Sum.inr j))) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hz z hz' _ _ h
      · exact (compatible_symm (pivot_facts hU).1 _ _).1 (hz z hz' _ _ h)
    rw [key]; exact hcomp)
  have hG : (2:ℝ)^((2*(v*s):ℝ) - (e₃ + R*z₀)) ≤ G.card := by
    have h1 : (𝒵.card:ℝ) * 2^(R*(inside g).card) * 2^(2*v*s) ≤ G.card * 2^(R*s) := by
      have := (Nat.mul_le_mul_left (2^(2*v*s)) c2).trans c1
      have h : 𝒵.card * 2^(R*(inside g).card) * 2^(2*v*s) ≤ G.card * 2^(R*s) := by
        rw [mul_comm]; exact this
      exact_mod_cast h
    have h2 : (2:ℝ)^((R:ℝ)*(s/2) - e₃) * 2^(R*(inside g).card) * 2^(2*v*s) ≤ G.card * 2^(R*s) :=
      le_trans (by gcongr) h1
    have p : ∀ k : ℕ, (2:ℝ)^k = (2:ℝ)^(k:ℝ) := fun k => (Real.rpow_natCast _ _).symm
    rw [p, p, p, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos] at h2
    have h3 := (div_le_iff₀ (by positivity)).2 h2
    rw [← Real.rpow_sub two_pos] at h3
    refine le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) h3
    push_cast
    have := mul_le_mul_of_nonneg_left hg.1 R0
    linarith
  have main := SymmBlock.two_arrays (z := e₃ + R*z₀) (b := 7635*z₀) hv1 D C B A ?_ ?_ ?_ hG
  · exact main
  · rw [hC]
    have : (v:ℝ) ≤ (qr g * vp g U * W₁ᵀ).rank + r := by exact_mod_cast d1
    linarith
  · have : (v:ℝ) ≤ D.rank + r := by exact_mod_cast d2
    linarith
  · have : (B.rank:ℝ) + 2*(inside g).card ≤ s + r := by exact_mod_cast d3
    linarith [hg.1]

/-- A coordinate mask. -/
def dg {n : ℕ} (T : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℚ := diagonal fun i => if i ∈ T then 1 else 0

theorem dg_rank {n : ℕ} (T : Finset (Fin n)) : (dg T).rank = T.card := by
  rw [dg, rank_diagonal, Fintype.card_subtype]
  congr 1; ext c; simp

theorem dg_apply {n : ℕ} (T : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    (dg T * X * dg T) i j = if i ∈ T ∧ j ∈ T then X i j else 0 := by
  rw [dg, mul_diagonal, diagonal_mul]
  by_cases h1 : i ∈ T <;> by_cases h2 : j ∈ T <;> simp [h1, h2]

theorem dg_sub {n : ℕ} {T T' : Finset (Fin n)} (h : T' ⊆ T) (X : Matrix (Fin n) (Fin n) ℚ) :
    (dg T' * X * dg T').rank ≤ (dg T * X * dg T).rank := by
  have : dg T' * X * dg T' = dg T' * (dg T * X * dg T) * dg T' := by
    ext i j
    rw [dg_apply, dg_apply, dg_apply]
    by_cases h1 : i ∈ T' ∧ j ∈ T'
    · rw [if_pos h1, if_pos h1, if_pos ⟨h h1.1, h h1.2⟩]
    · rw [if_neg h1, if_neg h1]
  rw [this]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem dg_grow {n : ℕ} {T T' : Finset (Fin n)} (h : T ⊆ T') (X : Matrix (Fin n) (Fin n) ℚ) :
    (dg T' * X * dg T').rank ≤ (dg T * X * dg T).rank + 2*(T' \ T).card := by
  have e : dg T' = dg T + dg (T' \ T) := by
    ext i j
    rw [Matrix.add_apply, dg, dg, dg, diagonal_apply, diagonal_apply, diagonal_apply]
    by_cases hij : i = j
    · by_cases h1 : i ∈ T
      · simp [hij ▸ h1, hij, h (hij ▸ h1)]
      · by_cases h2 : i ∈ T' <;> simp_all
    · simp [hij]
  have : dg T' * X * dg T' = dg T * X * dg T + (dg T * X * dg (T' \ T) + dg (T' \ T) * (X * dg T')) := by
    rw [e]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
  rw [this]
  have a1 : (dg T * X * dg (T' \ T)).rank ≤ (T' \ T).card := by
    rw [← dg_rank]; exact Matrix.rank_mul_le_right _ _
  have a2 : (dg (T' \ T) * (X * dg T')).rank ≤ (T' \ T).card := by
    rw [← dg_rank]; exact Matrix.rank_mul_le_left _ _
  have b1 := SymmBlock.rank_add_le (dg T * X * dg T) (dg T * X * dg (T' \ T) + dg (T' \ T) * (X * dg T'))
  have b2 := SymmBlock.rank_add_le (dg T * X * dg (T' \ T)) (dg (T' \ T) * (X * dg T'))
  omega

theorem resize {n m : ℕ} (hm : m ≤ n) (T : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) ℚ) :
    ∃ T' : Finset (Fin n), T'.card = m ∧
      (X.submatrix (fun i : T' => i.1) (fun i : T' => i.1)).rank ≤ (dg T * X * dg T).rank + 2*(m - T.card) := by
  have sub : ∀ T' : Finset (Fin n), (X.submatrix (fun i : T' => i.1) (fun i : T' => i.1)).rank ≤
      (dg T' * X * dg T').rank := by
    intro T'
    have : X.submatrix (fun i : T' => i.1) (fun i : T' => i.1) =
        (dg T' * X * dg T').submatrix (fun i : T' => i.1) (fun i : T' => i.1) := by
      ext i j
      rw [submatrix_apply, submatrix_apply, dg_apply, if_pos ⟨i.2, j.2⟩]
    rw [this]; exact Matrix.rank_submatrix_le _ _ _
  rcases le_total m T.card with h | h
  · obtain ⟨T', t1, t2⟩ := exists_subset_card_eq h
    exact ⟨T', t2, (sub T').trans ((dg_sub t1 X).trans (Nat.le_add_right _ _))⟩
  · obtain ⟨T', t1, -, t2⟩ := exists_subsuperset_card_eq (subset_univ T) h (by rw [card_univ, Fintype.card_fin]; exact hm)
    refine ⟨T', t2, (sub T').trans ((dg_grow t1 X).trans ?_)⟩
    rw [card_sdiff_of_subset t1, t2]

theorem block_rank {n R : ℕ} (X : Board n) (sX : ∀ i j, X i j = X j i) (f : Fin s → Fin n) (c : Fin R → Fin n)
    (fi : Function.Injective f) (ci : Function.Injective c) (hfc : ∀ a b, f a ≠ c b)
    (hU : (fun a b => X (f a) (f b)) ∈ pivots s)
    (hX : rational X = (rational X).submatrix id f * ((rational X).submatrix f f)⁻¹ * (rational X).submatrix f id)
    (g : Frame s) (W : Fin R → Fin s → ℚ)
    (hW : ∀ i, (mat g)ᵀ *ᵥ value (fun k => X (f k) (c i)) = W i) :
    (dg ((inside g).image f ∪ univ.image c) * rational X * dg ((inside g).image f ∪ univ.image c)).rank +
      2*(inside g).card ≤ s + 2*(prod g g fun a b => X (f a) (f b)).rank + 4*(hubs g).card + 4*(Matrix.of W).rank := by
  set U : Board s := fun a b => X (f a) (f b) with hUd
  obtain ⟨symU, i1, i2, i3⟩ := pivot_facts hU
  set V := (rational U)⁻¹ with hV
  set T := (inside g).image f ∪ univ.image c with hT
  let K : Matrix (Fin s) (Fin n) ℚ := (rational X).submatrix f id
  let Z : Matrix (Fin s) (Fin R) ℚ := Matrix.of fun a i => value (fun k => X (f k) (c i)) a
  let Pi₁ : Matrix (Fin s) (Fin n) ℚ := Matrix.of fun a i => if f a = i then 1 else 0
  let Pi₂ : Matrix (Fin R) (Fin n) ℚ := Matrix.of fun a i => if c a = i then 1 else 0
  have hK : rational X = Kᵀ * V * K := by
    conv_lhs => rw [hX]
    congr 2
    ext i a; simp only [K, submatrix_apply, transpose_apply, id, rational, of_apply, sX i (f a)]
  have dgT : (dg T)ᵀ = dg T := by rw [dg, diagonal_transpose]
  have hKT : K * dg T = rational U * pr g * Pi₁ + Z * Pi₂ := by
    ext a i
    have h1 : (rational U * pr g * Pi₁) a i = ∑ b, (if f b = i then (if g.1 b = true then rational U a b else 0) else 0) := by
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun b _ => ?_
      rw [pr, mul_diagonal]; simp only [Pi₁, of_apply]
      split_ifs <;> simp
    have h2 : (Z * Pi₂) a i = ∑ b, (if c b = i then Z a b else 0) := by
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun b _ => ?_
      simp only [Pi₂, of_apply]; split_ifs <;> simp
    rw [Matrix.add_apply, h1, h2, dg, mul_diagonal]
    by_cases hf : ∃ b, f b = i
    · obtain ⟨b, rfl⟩ := hf
      have e2 : ∀ b', c b' ≠ f b := fun b' h => hfc _ _ h.symm
      have m : f b ∈ T ↔ g.1 b = true := by
        rw [hT, mem_union]
        constructor
        · rintro (h | h)
          · obtain ⟨b', hb', h'⟩ := mem_image.1 h
            rw [← fi h']; exact (mem_filter.1 hb').2
          · obtain ⟨b', -, h'⟩ := mem_image.1 h; exact absurd h' (e2 b')
        · intro h; exact Or.inl (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, h⟩))
      simp only [e2, if_false, sum_const_zero, add_zero, fi.eq_iff, sum_ite_eq', mem_univ, if_true, m]
      split_ifs
      · rw [mul_one]; rfl
      · rw [mul_zero]
    · by_cases hc : ∃ b, c b = i
      · obtain ⟨b, rfl⟩ := hc
        have m : c b ∈ T := by rw [hT, mem_union]; exact Or.inr (mem_image_of_mem _ (mem_univ _))
        have e1 : ∀ b', f b' ≠ c b := fun b' => hfc _ _
        simp only [e1, if_false, sum_const_zero, zero_add, ci.eq_iff, sum_ite_eq', mem_univ, if_true, m, mul_one]
        rfl
      · have m : i ∉ T := by
          rw [hT, mem_union]
          rintro (h | h)
          · obtain ⟨b, -, h⟩ := mem_image.1 h; exact hf ⟨b, h⟩
          · obtain ⟨b, -, h⟩ := mem_image.1 h; exact hc ⟨b, h⟩
        push Not at hf hc
        simp only [hf, hc, if_false, sum_const_zero, add_zero, m, mul_zero]
  have rs := rational_symm symU
  have p2 := pr_mul_pr g
  have expand : dg T * rational X * dg T = Pi₁ᵀ * (pr g * rational U * pr g) * Pi₁ + (Pi₁ᵀ * (pr g * Z) * Pi₂ +
      (Pi₂ᵀ * (pr g * Z)ᵀ * Pi₁ + Pi₂ᵀ * (Zᵀ * V * Z) * Pi₂)) := by
    have : dg T * rational X * dg T = (K * dg T)ᵀ * V * (K * dg T) := by
      rw [hK, transpose_mul, dgT]; simp only [Matrix.mul_assoc]
    rw [this, hKT, transpose_add, transpose_mul, transpose_mul, transpose_mul, transpose_mul, rs, pr_transpose]
    have a1 : (Pi₁ᵀ * (pr g * rational U)) * V * (rational U * pr g * Pi₁) = Pi₁ᵀ * (pr g * rational U * pr g) * Pi₁ := by
      calc _ = Pi₁ᵀ * (pr g * (rational U * V) * rational U * pr g) * Pi₁ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [i1, Matrix.mul_one]
    have a2 : (Pi₁ᵀ * (pr g * rational U)) * V * (Z * Pi₂) = Pi₁ᵀ * (pr g * Z) * Pi₂ := by
      calc _ = Pi₁ᵀ * (pr g * (rational U * V) * Z) * Pi₂ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [i1, Matrix.mul_one]
    have a3 : (Pi₂ᵀ * Zᵀ) * V * (rational U * pr g * Pi₁) = Pi₂ᵀ * (Zᵀ * pr g) * Pi₁ := by
      calc _ = Pi₂ᵀ * (Zᵀ * (V * rational U) * pr g) * Pi₁ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [i2, Matrix.mul_one]
    have a4 : (Pi₂ᵀ * Zᵀ) * V * (Z * Pi₂) = Pi₂ᵀ * (Zᵀ * V * Z) * Pi₂ := by simp only [Matrix.mul_assoc]
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, a1, a2, a3, a4, add_assoc]
  have inner : ∀ {a b c d : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (M : Matrix (Fin b) (Fin c) ℚ) (B : Matrix (Fin c) (Fin d) ℚ),
      (A * M * B).rank ≤ M.rank := fun A M B => (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have add3 : ∀ {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℚ), (A + B).rank ≤ A.rank + B.rank := fun A B => SymmBlock.rank_add_le A B
  have k0 := off_rank g
  have kT : (off g)ᵀ.rank ≤ (hubs g).card := by rw [rank_transpose]; exact k0
  have pe : pr g = mat g + -(off g) := by rw [mat]; abel
  have pT : pr g = (mat g)ᵀ + -(off g)ᵀ := by rw [← pr_transpose, pe, transpose_add, transpose_neg]
  have b1 : (pr g * rational U * pr g).rank ≤ (prod g g U).rank + 2*(hubs g).card := by
    have : pr g * rational U * pr g = prod g g U + ((-((mat g)ᵀ * rational U)) * off g + (off g)ᵀ * (-(rational U * pr g))) := by
      calc _ = ((mat g)ᵀ + -(off g)ᵀ) * rational U * pr g := by rw [← pT]
        _ = (mat g)ᵀ * rational U * pr g + (off g)ᵀ * (-(rational U * pr g)) := by
            simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        _ = (mat g)ᵀ * rational U * (mat g + -(off g)) + (off g)ᵀ * (-(rational U * pr g)) := by rw [← pe]
        _ = _ := by rw [Matrix.mul_add, prod]; simp only [Matrix.neg_mul, Matrix.mul_neg, add_assoc]
    rw [this]
    have q1 := add3 (prod g g U) ((-((mat g)ᵀ * rational U)) * off g + (off g)ᵀ * (-(rational U * pr g)))
    have q2 := add3 ((-((mat g)ᵀ * rational U)) * off g) ((off g)ᵀ * (-(rational U * pr g)))
    have q3 : ((-((mat g)ᵀ * rational U)) * off g).rank ≤ (hubs g).card := (Matrix.rank_mul_le_right _ _).trans k0
    have q4 : ((off g)ᵀ * (-(rational U * pr g))).rank ≤ (hubs g).card := (Matrix.rank_mul_le_left _ _).trans kT
    omega
  have hWZ : (mat g)ᵀ * Z = (Matrix.of W)ᵀ := by ext a i; exact congrFun (hW i) a
  have b2 : (pr g * Z).rank ≤ (Matrix.of W).rank + (hubs g).card := by
    have : pr g * Z = (Matrix.of W)ᵀ + (off g)ᵀ * (-Z) := by
      rw [pT, Matrix.add_mul, hWZ, Matrix.neg_mul, Matrix.mul_neg]
    rw [this]
    have q1 := add3 (Matrix.of W)ᵀ ((off g)ᵀ * (-Z))
    have q2 : ((off g)ᵀ * (-Z)).rank ≤ (hubs g).card := (Matrix.rank_mul_le_left _ _).trans kT
    rw [rank_transpose] at q1
    omega
  have b3 : (Zᵀ * V * Z).rank ≤ 2*(Matrix.of W).rank + (qr g * vp g U * qr g).rank := by
    set S := 1 + off g with hS
    have hSZ : Sᵀ * Z = (Matrix.of W)ᵀ + qr g * Z := by
      rw [hS, basis_eq, transpose_add, qr_transpose, Matrix.add_mul, hWZ]
    have : Zᵀ * V * Z = Matrix.of W * (vp g U * (Sᵀ * Z)) + ((qr g * Z)ᵀ * vp g U * (Matrix.of W)ᵀ +
        Zᵀ * (qr g * vp g U * qr g) * Z) := by
      calc Zᵀ * V * Z = (Sᵀ * Z)ᵀ * vp g U * (Sᵀ * Z) := by
            rw [hV, ← vp_back g U, ← hS, transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
        _ = (Matrix.of W + (qr g * Z)ᵀ) * vp g U * (Sᵀ * Z) := by
            conv_lhs => rw [hSZ, transpose_add, transpose_transpose, ← hSZ]
        _ = Matrix.of W * (vp g U * (Sᵀ * Z)) + (qr g * Z)ᵀ * vp g U * (Sᵀ * Z) := by
            rw [Matrix.add_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hSZ, Matrix.mul_add ((qr g * Z)ᵀ * vp g U), transpose_mul (qr g) Z, qr_transpose]
            simp only [Matrix.mul_assoc]
    rw [this]
    have q1 := add3 (Matrix.of W * (vp g U * (Sᵀ * Z))) ((qr g * Z)ᵀ * vp g U * (Matrix.of W)ᵀ +
        Zᵀ * (qr g * vp g U * qr g) * Z)
    have q2 := add3 ((qr g * Z)ᵀ * vp g U * (Matrix.of W)ᵀ) (Zᵀ * (qr g * vp g U * qr g) * Z)
    have q3 : (Matrix.of W * (vp g U * (Sᵀ * Z))).rank ≤ (Matrix.of W).rank := Matrix.rank_mul_le_left _ _
    have q4 : ((qr g * Z)ᵀ * vp g U * (Matrix.of W)ᵀ).rank ≤ (Matrix.of W).rank := by
      refine (Matrix.rank_mul_le_right _ _).trans (le_of_eq (rank_transpose _))
    have q5 := inner Zᵀ (qr g * vp g U * qr g) Z
    omega
  have b4 := lower_rank hU g
  rw [expand]
  have s1 := add3 (Pi₁ᵀ * (pr g * rational U * pr g) * Pi₁) (Pi₁ᵀ * (pr g * Z) * Pi₂ +
      (Pi₂ᵀ * (pr g * Z)ᵀ * Pi₁ + Pi₂ᵀ * (Zᵀ * V * Z) * Pi₂))
  have s2 := add3 (Pi₁ᵀ * (pr g * Z) * Pi₂) (Pi₂ᵀ * (pr g * Z)ᵀ * Pi₁ + Pi₂ᵀ * (Zᵀ * V * Z) * Pi₂)
  have s3 := add3 (Pi₂ᵀ * (pr g * Z)ᵀ * Pi₁) (Pi₂ᵀ * (Zᵀ * V * Z) * Pi₂)
  have t1 := inner Pi₁ᵀ (pr g * rational U * pr g) Pi₁
  have t2 := inner Pi₁ᵀ (pr g * Z) Pi₂
  have t3 := inner Pi₂ᵀ (pr g * Z)ᵀ Pi₁
  have t4 := inner Pi₂ᵀ (Zᵀ * V * Z) Pi₂
  rw [rank_transpose] at t3
  omega

end FiniteMath.SymmBlockRank
