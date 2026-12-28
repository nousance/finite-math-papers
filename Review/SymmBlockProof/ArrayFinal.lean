module

public import Review.SymmBlockProof.ArrayBound

@[expose] public section

/-! # The two-array bound -/

noncomputable section
namespace FiniteMath.SymmBlock
open Finset Module Matrix
open scoped Classical

variable {v h : ℕ}

theorem pick {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (S : Finset (α × β)) (t : ℝ)
    (hS : Fintype.card β * t ≤ S.card) : ∃ y, t ≤ (univ.filter fun x => (x, y) ∈ S).card := by
  by_contra hcon
  push Not at hcon
  have e : S.card = ∑ y : β, (univ.filter fun x => (x, y) ∈ S).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun y _ => ?_
    refine card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1, rfl⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨mem_univ _, h1⟩
    · intro p hp p' hp' h
      exact Prod.ext h ((mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm)
    · intro x hx
      exact ⟨(x, y), mem_filter.2 ⟨(mem_filter.1 hx).2, rfl⟩, rfl⟩
  rw [e, Nat.cast_sum] at hS
  have : ∑ y : β, ((univ.filter fun x => (x, y) ∈ S).card:ℝ) < ∑ _y : β, t :=
    sum_lt_sum_of_nonempty univ_nonempty fun y _ => hcon y
  rw [sum_const, card_univ, nsmul_eq_mul] at this
  linarith

/-- The value of the test on a pair of arrays. -/
def test (D : Matrix (Fin h) (Fin v) ℚ) (C : Matrix (Fin v) (Fin h) ℚ) (B : Matrix (Fin h) (Fin h) ℚ)
    (A : Matrix (Fin v) (Fin v) ℚ) (p : (Fin v → Fin h → Bool) × (Fin h → Fin v → Bool)) :
    Matrix (Fin v) (Fin v) ℚ :=
  arr p.1 * D + C * arr p.2 + arr p.1 * B * arr p.2 + A

theorem signed_entry {a b c : ℕ} (X : Fin a → Fin b → Bool) {P : Matrix (Fin b) (Fin c) ℚ}
    (hP : IsSigned P) (i : Fin a) (j : Fin c) :
    (arr X * P) i j = 0 ∨ (arr X * P) i j = 1 ∨ (arr X * P) i j = -1 := by
  by_cases hk : ∃ k, P k j ≠ 0
  · obtain ⟨k, hk⟩ := hk
    have e : (arr X * P) i j = (if X i k then 1 else 0) * P k j := by
      rw [Matrix.mul_apply, sum_eq_single k]
      · rfl
      · intro k' _ hk'
        by_contra h0
        exact hk' (hP.2 _ _ j (right_ne_zero_of_mul h0) hk)
      · intro h; exact absurd (mem_univ _) h
    rw [e]
    rcases hP.1 k j with h | h | h <;> cases X i k <;> simp [h]
  · push Not at hk
    left
    rw [Matrix.mul_apply]
    exact sum_eq_zero fun k _ => by rw [hk, mul_zero]

private theorem three_pairs (m : ℕ) : (3:ℝ)^m * 2^((2/5:ℝ)*m) ≤ 4^m := by
  have e : (2:ℝ)^((2/5:ℝ)*m) = ((2:ℝ)^(2/5:ℝ))^m := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [e, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  have : (2:ℝ)^(2/5:ℝ) ≤ 4/3 := by
    have : (2:ℝ)^(2/5:ℝ) = ((2:ℝ)^2)^(1/5:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [this]
    refine (Real.rpow_le_rpow (by norm_num) (by norm_num : (2:ℝ)^2 ≤ (4/3)^5) (by norm_num)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  linarith

/-- The union bound over the residuals. -/
theorem union_arith {M N1 w ρ : ℕ} {z : ℝ} (hw : w^2 ≤ v*h) (hM : M ≤ (v^ρ * (6^v)^ρ)^2)
    (hN : N1 ≤ 2^(2*(v*h) - 2*w^2) * 3^(w^2))
    (hz : (2:ℝ)^((2*(v*h):ℝ)-z) ≤ M * N1) : (w:ℝ)^2 ≤ 5/2*z + 20*(v*ρ) := by
  have a1 : (M:ℝ) ≤ 2^(8*(v*ρ)) := by
    have b1 : v^ρ * (6^v)^ρ ≤ 2^(4*(v*ρ)) := by
      calc v^ρ * (6^v)^ρ ≤ (2^v)^ρ * (6^v)^ρ :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
        _ = 12^(v*ρ) := by rw [← mul_pow, ← mul_pow, ← pow_mul]; norm_num
        _ ≤ 16^(v*ρ) := Nat.pow_le_pow_left (by norm_num) _
        _ = _ := by rw [show 16 = 2^4 by norm_num, ← pow_mul]
    have b2 : M ≤ 2^(8*(v*ρ)) := by
      calc M ≤ (2^(4*(v*ρ)))^2 := hM.trans (Nat.pow_le_pow_left b1 2)
        _ = _ := by rw [← pow_mul]; congr 1; ring
    exact_mod_cast b2
  have a2 : (N1:ℝ) * 2^((2/5:ℝ)*(w^2:ℕ)) ≤ 2^(2*(v*h)) := by
    have b1 : (N1:ℝ) ≤ 2^(2*(v*h) - 2*w^2) * 3^(w^2) := by exact_mod_cast hN
    calc _ ≤ (2^(2*(v*h) - 2*w^2) * 3^(w^2)) * 2^((2/5:ℝ)*(w^2:ℕ)) := by gcongr
      _ = (2:ℝ)^(2*(v*h) - 2*w^2) * (3^(w^2) * 2^((2/5:ℝ)*(w^2:ℕ))) := mul_assoc _ _ _
      _ ≤ (2:ℝ)^(2*(v*h) - 2*w^2) * 4^(w^2) := by gcongr; exact three_pairs _
      _ = _ := by rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
  have a3 : (2:ℝ)^((2*(v*h):ℝ)-z) * 2^((2/5:ℝ)*(w^2:ℕ)) ≤ 2^(8*(v*ρ)) * 2^(2*(v*h)) := by
    calc _ ≤ ((M:ℝ) * N1) * 2^((2/5:ℝ)*(w^2:ℕ)) := by gcongr
      _ = (M:ℝ) * ((N1:ℝ) * 2^((2/5:ℝ)*(w^2:ℕ))) := mul_assoc _ _ _
      _ ≤ _ := by gcongr
  rw [← pow_add, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast,
    Real.rpow_le_rpow_left_iff (by norm_num)] at a3
  push_cast at a3
  linarith

/-- The first half: a signed approximation to `D` from one good second array. -/
theorem approx (hv : 1 ≤ v) {z b : ℝ} (z0 : 0 ≤ z) (D : Matrix (Fin h) (Fin v) ℚ)
    (C : Matrix (Fin v) (Fin h) ℚ) (B : Matrix (Fin h) (Fin h) ℚ) (A : Matrix (Fin v) (Fin v) ℚ)
    (hB : (B.rank:ℝ) ≤ b)
    (hS : (2:ℝ)^((2*(v*h):ℝ)-z) ≤ (univ.filter fun p => Binary (test D C B A p)).card) :
    ∃ P : Matrix (Fin h) (Fin v) ℚ, IsSigned P ∧ ((D-P).rank:ℝ) ≤ b + 46*(z/v) := by
  obtain ⟨Y, hY⟩ := pick (univ.filter fun p => Binary (test D C B A p)) ((2:ℝ)^((v*h:ℝ)-z)) (by
    refine le_trans (le_of_eq ?_) hS
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring)
  have e : ∀ X : Fin v → Fin h → Bool, test D C B A (X, Y) =
      arr X * (D + B * arr Y) + (C * arr Y + A) := by
    intro X; simp only [test, Matrix.mul_add, Matrix.mul_assoc]; abel
  simp only [mem_filter, mem_univ, true_and, e] at hY
  obtain ⟨i, hi⟩ := one_row hv _ _ hY
  obtain ⟨P, h1, h2⟩ := affine_map (by positivity) _ _ hi
  refine ⟨P, h1, ?_⟩
  have := rank_add_ge (D-P) (B * (-arr Y))
  have e2 : D - P - B * (-arr Y) = D + B * arr Y - P := by rw [Matrix.mul_neg]; abel
  rw [e2] at this
  have e3 : (B * (-arr Y)).rank ≤ B.rank := rank_mul_le_left _ _
  have e4 : ((B * (-arr Y)).rank:ℝ) ≤ B.rank := Nat.cast_le.2 e3
  linarith

theorem arr_transpose {a b : ℕ} (X : Fin a → Fin b → Bool) : (arr X)ᵀ = arr fun i j => X j i := rfl

/-- Directly counting pairs of bits halves both constants in the two-array bound. -/
theorem two_arrays_sharp (hv : 1 ≤ v) {z b : ℝ} (D : Matrix (Fin h) (Fin v) ℚ)
    (C : Matrix (Fin v) (Fin h) ℚ) (B : Matrix (Fin h) (Fin h) ℚ) (A : Matrix (Fin v) (Fin v) ℚ)
    (hC : (v:ℝ) - b ≤ C.rank) (hD : (v:ℝ) - b ≤ D.rank) (hB : (B.rank:ℝ) ≤ b)
    (hS : (2:ℝ)^((2*(v*h):ℝ)-z) ≤ (univ.filter fun p => Binary (test D C B A p)).card) :
    (v:ℝ)^2 ≤ 64*v*b + 2048*z := by
  have ctot : ((univ : Finset ((Fin v → Fin h → Bool) × (Fin h → Fin v → Bool))).card:ℝ) =
      (2:ℝ)^(2*(v*h):ℝ) := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul,
      ← pow_add]
    push_cast
    rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  have z0 : 0 ≤ z := by
    have := hS.trans (by exact_mod_cast card_le_card (filter_subset _ _) : ((univ.filter fun p =>
      Binary (test D C B A p)).card:ℝ) ≤ (univ : Finset ((Fin v → Fin h → Bool) × (Fin h → Fin v → Bool))).card)
    rw [ctot, Real.rpow_le_rpow_left_iff (by norm_num)] at this
    linarith
  have b0 : 0 ≤ b := (Nat.cast_nonneg _).trans hB
  have v0 : (0:ℝ) < v := by exact_mod_cast hv
  obtain ⟨P, sP, rP⟩ := approx hv z0 D C B A hB hS
  obtain ⟨Q', sQ, rQ⟩ := approx (b := b) hv z0 Cᵀ Dᵀ Bᵀ Aᵀ (by rwa [rank_transpose]) (by
    refine hS.trans (le_of_eq ?_)
    congr 1
    refine card_bij (fun p _ => (fun i j => p.2 j i, fun i j => p.1 j i)) ?_ ?_ ?_
    · intro p hp
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have e : test Cᵀ Dᵀ Bᵀ Aᵀ (fun i j => p.2 j i, fun i j => p.1 j i) = (test D C B A p)ᵀ := by
        simp only [test, ← arr_transpose, transpose_add, transpose_mul, Matrix.mul_assoc]; abel
      rw [e]
      exact fun i j => (mem_filter.1 hp).2 j i
    · intro p _ p' _ e
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (funext fun i => funext fun j => congrFun (congrFun e.2 j) i)
        (funext fun i => funext fun j => congrFun (congrFun e.1 j) i)
    · intro p hp
      refine ⟨(fun i j => p.2 j i, fun i j => p.1 j i), mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
      have e : test D C B A (fun i j => p.2 j i, fun i j => p.1 j i) = (test Cᵀ Dᵀ Bᵀ Aᵀ p)ᵀ := by
        simp only [test, ← arr_transpose, transpose_add, transpose_mul, transpose_transpose,
          Matrix.mul_assoc]; abel
      rw [e]
      exact fun i j => (mem_filter.1 hp).2 j i)
  set Q := Q'ᵀ with hQ
  have rQ' : ((C-Q).rank:ℝ) ≤ b + 46*(z/v) := by
    have : C - Q = (Cᵀ - Q')ᵀ := by rw [transpose_sub, transpose_transpose]
    rw [this, rank_transpose]; exact rQ
  let r : ℝ := 3*b + 92*z/v
  have r0 : 0 ≤ r := by positivity
  have er : r = 3*b + 92*(z/v) := by simp only [r]; ring
  let ρ := ⌊r⌋₊
  let G : (Fin v → Fin h → Bool) × (Fin h → Fin v → Bool) → Matrix (Fin v) (Fin v) ℚ :=
    fun p => arr p.1 * (D-P) + (C-Q) * arr p.2 + arr p.1 * B * arr p.2
  have eG : ∀ p, test D C B A p = arr p.1 * P + Q * arr p.2 + (A + G p) := by
    intro p; simp only [test, G, Matrix.mul_sub, Matrix.sub_mul]; abel
  let 𝒢 := (univ.filter fun p => Binary (test D C B A p)).image G
  have h𝒢 := few_arrays hv A ({-2, -1, 0, 1, 2, 3} : Finset ℚ) ρ 𝒢 (by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hg
    refine ⟨Nat.le_floor ?_, fun i j => ?_⟩
    · have h1 : (G p).rank ≤ (D-P).rank + (C-Q).rank + B.rank :=
        (rank_add_le _ _).trans (Nat.add_le_add ((rank_add_le _ _).trans (Nat.add_le_add
          (rank_mul_le_right _ _) (rank_mul_le_left _ _)))
          ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))
      have h2 : ((G p).rank:ℝ) ≤ (D-P).rank + (C-Q).rank + B.rank := by exact_mod_cast h1
      rw [er]; linarith
    · have hb := (mem_filter.1 hp).2 i j
      have e := congrFun (congrFun (eG p) i) j
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply] at e
      have h1 := signed_entry p.1 sP i j
      have h2 : (Q * arr p.2) i j = 0 ∨ (Q * arr p.2) i j = 1 ∨ (Q * arr p.2) i j = -1 := by
        have : Q * arr p.2 = (arr (fun i j => p.2 j i) * Q')ᵀ := by
          rw [transpose_mul, arr_transpose]
        rw [this]; exact signed_entry _ sQ j i
      have e' : G p i j + A i j = test D C B A p i j - (arr p.1 * P) i j - (Q * arr p.2) i j := by
        linarith
      rw [e']
      simp only [mem_insert, mem_singleton]
      rcases hb with a | a <;> rcases h1 with a' | a' | a' <;> rcases h2 with a'' | a'' | a'' <;>
        rw [a, a', a''] <;> norm_num)
  let w := min P.rank Q'.rank
  obtain ⟨p, j, pi, ji, hP1, hP0⟩ := signed_select sP (min_le_left P.rank Q'.rank)
  obtain ⟨q, i, qi, ii, hQ1, hQ0⟩ := signed_select sQ (min_le_right P.rank Q'.rank)
  let N1 := 2^(2*(v*h) - 2*w^2) * 3^(w^2)
  have hw : w^2 ≤ v*h := by
    rw [sq]
    exact Nat.mul_le_mul ((min_le_left _ _).trans (by simpa using P.rank_le_width))
      ((min_le_left _ _).trans (by simpa using P.rank_le_height))
  have hu : (univ.filter fun p => Binary (test D C B A p)).card ≤ N1 * 𝒢.card := by
    refine card_le_mul_card_image _ N1 fun g _ => ?_
    refine le_trans ?_
      (one_square P Q (A+g) p j q i pi ji qi ii hP1 hP0 hQ1 (fun k a ha => hQ0 k a ha))
    refine card_le_card_of_injOn (fun p => Sum.elim (fun k => p.1 k.1 k.2) (fun k => p.2 k.1 k.2)) ?_ ?_
    · intro p hp
      obtain ⟨h1, rfl⟩ := mem_filter.1 (mem_coe.1 hp)
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun a b => ?_⟩)
      have := (mem_filter.1 h1).2 (i a) (j b)
      rw [eG p] at this
      exact this
    · intro p _ p' _ e
      refine Prod.ext (funext fun a => funext fun b => ?_) (funext fun a => funext fun b => ?_)
      · exact congrFun e (Sum.inl (a, b))
      · exact congrFun e (Sum.inr (a, b))
  have hs := union_arith (z := z) hw (M := 𝒢.card) (N1 := N1) (ρ := ρ) (by
      have : ({-2, -1, 0, 1, 2, 3} : Finset ℚ).card ≤ 6 := by
        refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        rw [card_singleton]
      refine h𝒢.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ?_) 2)
      exact Nat.pow_le_pow_left (Nat.pow_le_pow_left this _) _)
    (le_refl _) (hS.trans (by rw [mul_comm]; exact_mod_cast hu))
  refine array_arith (w := w) (r := r) (by exact_mod_cast hv) z0 rfl ?_ ?_
  · have e : 46*z/v = 46*(z/v) := by ring
    rw [e]
    have g1 := rank_add_ge D P
    have g2 := rank_add_ge C Q
    have g3 : (Q.rank:ℝ) = Q'.rank := by rw [hQ, rank_transpose]
    rw [Nat.cast_min]
    refine le_min ?_ ?_ <;> linarith
  · have : (v:ℝ)*ρ ≤ v*r := mul_le_mul_of_nonneg_left (Nat.floor_le r0) v0.le
    linarith

/-- The original bound used by the principal block argument. -/
theorem two_arrays (hv : 1 ≤ v) {z b : ℝ} (D : Matrix (Fin h) (Fin v) ℚ)
    (C : Matrix (Fin v) (Fin h) ℚ) (B : Matrix (Fin h) (Fin h) ℚ) (A : Matrix (Fin v) (Fin v) ℚ)
    (hC : (v:ℝ) - b ≤ C.rank) (hD : (v:ℝ) - b ≤ D.rank) (hB : (B.rank:ℝ) ≤ b)
    (hS : (2:ℝ)^((2*(v*h):ℝ)-z) ≤ (univ.filter fun p => Binary (test D C B A p)).card) :
    (v:ℝ)^2 ≤ 128*v*b + 4096*z := by
  have half := two_arrays_sharp hv D C B A hC hD hB hS
  linarith [sq_nonneg (v:ℝ)]

end FiniteMath.SymmBlock
