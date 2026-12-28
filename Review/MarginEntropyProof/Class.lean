module

public import Review.MarginEntropyProof.Path

@[expose] public section

/-! # The bound for one class, and tables that are much wider than high

Paper 8, Section 11.3. -/

noncomputable section
namespace MarginEntropy
open Finset Matrix
open scoped Classical

/-- One of the first D diagonals of the grid carries little of the total gain. -/
lemma choose_diagonal {J D : ℕ} (D0 : 0 < D) (γ : ℕ → ℕ → ℝ) (g0 : ∀ i < J, ∀ j < J, 0 ≤ γ i j) :
    ∃ d < D, D * ∑ i ∈ range (J - d), γ i (i + d) ≤ ∑ i ∈ range J, ∑ j ∈ range J, γ i j := by
  by_contra! h
  have h1 : ∑ d ∈ range D, ∑ i ∈ range (J - d), γ i (i + d) ≤ ∑ i ∈ range J, ∑ j ∈ range J, γ i j := by
    rw [← sum_product', sum_sigma']
    rw [← sum_image (s := (range D).sigma fun d => range (J - d)) (g := fun x : (_ : ℕ) × ℕ => (x.2, x.2 + x.1))
      (f := fun z : ℕ × ℕ => γ z.1 z.2)]
    · apply sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        obtain ⟨a, c⟩ := mem_sigma.1 hx
        have := mem_range.1 c
        exact mem_product.2 ⟨mem_range.2 (by simp only; omega), mem_range.2 (by simp only; omega)⟩
      · intro z hz _
        obtain ⟨a, c⟩ := mem_product.1 hz
        exact g0 _ (mem_range.1 a) _ (mem_range.1 c)
    · rintro ⟨d, i⟩ _ ⟨d', i'⟩ _ e
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, e2⟩ := e
      have : d = d' := by omega
      subst this; rfl
  have h2 := sum_lt_sum_of_nonempty (nonempty_range_iff.2 D0.ne') fun d hd => h d (mem_range.1 hd)
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h2
  have : (0 : ℝ) < D := by exact_mod_cast D0
  exact absurd h1 (not_le.2 (lt_of_mul_lt_mul_left h2 this.le))

lemma double_telescope (f : ℕ → ℕ → ℝ) (J K : ℕ) :
    ∑ i ∈ range J, ∑ j ∈ range K, (f (i + 1) (j + 1) - f (i + 1) j - f i (j + 1) + f i j) =
      f J K - f J 0 - f 0 K + f 0 0 := by
  have h1 : ∀ i, ∑ j ∈ range K, (f (i + 1) (j + 1) - f (i + 1) j - f i (j + 1) + f i j) =
      (f (i + 1) K - f (i + 1) 0) - (f i K - f i 0) := by
    intro i
    rw [← sum_range_sub, ← sum_range_sub, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [sum_range_sub (fun i => f i K - f i 0)]; ring

/-- A table is determined by a rectangle and the lines outside it. -/
lemma outside {m n : ℕ} (𝒞 : Finset (Fin m → Fin n → Bool)) (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    (#𝒞 : ℝ) ≤ #(𝒞.image (mask X Y)) * (2 ^ ((m - #X) * n) * 2 ^ (m * (n - #Y))) := by
  have h : #𝒞 ≤ #(𝒞.image (mask X Y) ×ˢ (Xᶜ ×ˢ (univ : Finset (Fin n))).powerset ×ˢ
      ((univ : Finset (Fin m)) ×ˢ Yᶜ).powerset) := by
    apply card_le_card_of_injOn (fun B => (mask X Y B, cells B Xᶜ univ, cells B univ Yᶜ))
    · intro B hB
      exact mem_product.2 ⟨mem_image_of_mem _ hB, mem_product.2 ⟨cells_powerset _ _ _, cells_powerset _ _ _⟩⟩
    · intro A _ B _ e
      simp only [Prod.mk.injEq] at e
      funext i j
      by_cases hi : i ∈ X
      · by_cases hj : j ∈ Y
        · have := congrFun (congrFun e.1 i) j; simpa [mask, hi, hj] using this
        · exact cells_eq e.2.2 (mem_univ _) (mem_compl.2 hj)
      · exact cells_eq e.2.1 (mem_compl.2 hi) (mem_univ _)
  simp only [card_product, card_powerset, card_compl, card_univ, Fintype.card_fin] at h
  exact_mod_cast h

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {m n b J u v : ℕ} {p ζ δ : ℝ} {ρ : ℕ → ℕ → ℕ}
  {badr : Finset (Fin m)} {badc : Finset (Fin n)}

theorem class_bound {η w : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p) (h2 : p ≤ 1 - η) (b0 : 0 < b) (ζ0 : 0 ≤ ζ)
    (δ0 : 0 ≤ δ) (w0 : 0 ≤ w)
    (uv : u ≤ v) (hm : J * (u * b) ≤ m) (hn : J * (v * b) ≤ n) (mn : m ≤ n)
    (HL : ∀ R ≤ n, ∀ V : Matrix (Fin R) (Fin R) (ZMod ℓ), IsUnit V → ∀ u' v' : ℕ, u' * b ≤ n → v' * b ≤ n →
      (#{L : (Fin u' → Fin b → Fin R → Bool) × (Fin v' → Fin R → Fin b → Bool) |
          (∀ i, Balanced p ζ n (L.1 i)) ∧ (∀ j, Balanced p ζ n fun i k => L.2 j k i) ∧
            ∀ i j, Compatible V (L.2 j) (L.1 i)} : ℝ) ≤
        Real.exp (b * max u' v' * (R * Real.binEntropy p + (2 * Real.log (1 / η) + 1) * ζ * n) + w))
    (𝒞 : Finset (Fin m → Fin n → Bool)) (h𝒞 : ∀ B ∈ 𝒞, Ordered ℓ b J u v p ζ δ ρ badr badc B)
    {r₀ : ℕ} (hr : ∀ B ∈ 𝒞, (toMat ℓ B).rank ≤ r₀) {D : ℕ} (D0 : 0 < D) (DJ : D ≤ J) :
    (#𝒞 : ℝ) ≤ Real.exp (n * r₀ * Real.binEntropy p + n * (m / D) + J * stepError η ζ δ w m n b u v #badr #badc +
      (m - (J - D) * (u * b)) * n + m * (n - J * (v * b))) := by
  rcases 𝒞.eq_empty_or_nonempty with h0 | ⟨B₀, hB₀⟩
  · rw [h0]; simpa using (Real.exp_pos _).le
  have cle : (0 : ℝ) ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have H0 : 0 ≤ Real.binEntropy p := le_trans (by positivity) (entropy_lower hη h1 h2)
  set e := stepError η ζ δ w m n b u v #badr #badc with he
  have e0 : 0 ≤ e := by rw [he]; unfold stepError; positivity
  have O := h𝒞 B₀ hB₀
  set γ : ℕ → ℕ → ℝ := fun i j => (ρ (i + 1) (j + 1) : ℝ) - ρ (i + 1) j - ρ i (j + 1) + ρ i j with hγ
  have g0 : ∀ i < J, ∀ j < J, 0 ≤ γ i j := by
    intro i hi j hj
    have sup := rank_super (pre_mono (m := m) (Nat.mul_le_mul_right (u * b) (Nat.le_succ i)))
      (pre_mono (m := n) (Nat.mul_le_mul_right (v * b) (Nat.le_succ j))) (toMat ℓ B₀)
    rw [O.rk _ hi _ hj, O.rk _ hi _ hj.le, O.rk _ hi.le _ hj, O.rk _ hi.le _ hj.le] at sup
    have : (ρ i (j + 1) : ℝ) + ρ (i + 1) j ≤ ρ (i + 1) (j + 1) + ρ i j := by exact_mod_cast sup
    rw [hγ]; dsimp only; linarith
  have rsub : ∀ k ≤ J, ∀ l ≤ J, ρ k l ≤ r₀ ∧ ρ k l ≤ m := by
    intro k hk l hl
    constructor
    · rw [← O.rk k hk l hl]
      refine le_trans ?_ (hr B₀ hB₀)
      have a1 : (toMat ℓ B₀) = rect univ univ (toMat ℓ B₀) := by ext i j; simp [rect]
      rw [a1, ← rowPart_rect (subset_univ (pre (k * (u * b))))]
      refine (?_ : _ ≤ (rect univ (pre (l * (v * b))) (toMat ℓ B₀)).rank).trans (rect_mono_cols _ (subset_univ _) _)
      · rw [rank_rowPart, ← finrank_span_range_row, ← a1]
        apply Submodule.finrank_mono
        apply Submodule.span_mono
        rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
    · rw [← O.rk k hk l hl]; exact (rank_le_card_height _).trans (by simp)
  have r00 : ρ 0 0 = 0 := by
    rw [← O.rk 0 (by omega) 0 (by omega)]
    have : rect (pre (0 * (u * b))) (pre (0 * (v * b))) (toMat ℓ B₀) = 0 := by
      ext i j; simp [rect, pre]
    rw [this, rank_zero]
  obtain ⟨d, dD, hd⟩ := choose_diagonal D0 γ g0
  rw [double_telescope (fun i j => (ρ i j : ℝ)), r00] at hd
  have hd2 : ∑ i ∈ range (J - d), γ i (i + d) ≤ m / D := by
    have Dr : (0 : ℝ) < D := by exact_mod_cast D0
    rw [le_div_iff₀ Dr, mul_comm]
    have : (ρ J J : ℝ) ≤ m := by exact_mod_cast (rsub J le_rfl J le_rfl).2
    have a1 : (0 : ℝ) ≤ ρ J 0 := Nat.cast_nonneg _
    have a2 : (0 : ℝ) ≤ ρ 0 J := Nat.cast_nonneg _
    push_cast at hd
    linarith
  have ind : ∀ k ≤ J - d, (#(𝒞.image (mask (pre (k * (u * b))) (pre ((k + d) * (v * b))))) : ℝ) ≤
      Real.exp ((((k + d) * (v * b)) * ρ k (k + d)) * Real.binEntropy p + n * ∑ i ∈ range k, γ i (i + d) + k * e) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : #(𝒞.image (mask (pre (0 * (u * b))) (pre ((0 + d) * (v * b))))) ≤ 1 := by
        rw [← card_singleton (fun (_ : Fin m) (_ : Fin n) => false)]
        apply card_le_card
        intro A hA
        obtain ⟨B, -, rfl⟩ := mem_image.1 hA
        rw [mem_singleton]; funext i j; simp [mask, pre]
      refine le_trans (by exact_mod_cast this) (Real.one_le_exp ?_)
      simp only [range_zero, sum_empty, mul_zero, add_zero]
      positivity
    | succ k ih =>
      intro hk
      have I := ih (by omega)
      have S := path_step hη hη1 h1 h2 b0 ζ0 uv hm hn mn HL 𝒞 h𝒞 (k := k) (d := d) (by omega)
      refine S.trans ((mul_le_mul_of_nonneg_right I (Real.exp_pos _).le).trans (le_of_eq ?_))
      rw [← Real.exp_add, sum_range_succ]
      congr 1
      rw [hγ, ← he]; dsimp only
      rw [show k + d + 1 = k + 1 + d by omega]
      push_cast; ring
  have F := ind (J - d) le_rfl
  have dJ : d ≤ J := by omega
  rw [Nat.sub_add_cancel dJ] at F
  have G := outside 𝒞 (pre ((J - d) * (u * b))) (pre (J * (v * b)))
  have xm : (J - d) * (u * b) ≤ m := (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans hm
  rw [card_pre xm, card_pre hn] at G
  refine G.trans ?_
  calc _ ≤ Real.exp _ * (Real.exp (((m - (J - d) * (u * b)) * n : ℕ)) * Real.exp ((m * (n - J * (v * b)) : ℕ))) :=
        mul_le_mul F (mul_le_mul (two_pow_le _) (two_pow_le _) (by positivity) (by positivity)) (by positivity)
          (by positivity)
    _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.2
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub xm, Nat.cast_sub hn]
        push_cast [Nat.cast_sub dJ]
        have t1 : (((J : ℝ) - d + d) * (v * b) * ρ (J - d) J) * Real.binEntropy p ≤ n * r₀ * Real.binEntropy p := by
          have a1 : ((J : ℝ) * (v * b)) ≤ n := by exact_mod_cast hn
          have a2 : (ρ (J - d) J : ℝ) ≤ r₀ := by exact_mod_cast (rsub (J - d) (Nat.sub_le _ _) J le_rfl).1
          rw [sub_add_cancel]; gcongr
        have t2 : (n : ℝ) * ∑ i ∈ range (J - d), γ i (i + d) ≤ n * (m / D) := by gcongr
        have t3 : ((J : ℝ) - d) * e ≤ J * e := by gcongr; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
        have t4 : ((m : ℝ) - (J - d) * (u * b)) * n ≤ (m - (J - D) * (u * b)) * n := by
          have : (d : ℝ) ≤ D := by exact_mod_cast dD.le
          gcongr
        linarith

end

/-- The rank can only drop on reduction. -/
lemma rank_reduce {ℓ : ℕ} [Fact ℓ.Prime] {m n : ℕ} (A : Fin m → Fin n → Bool) :
    (toMat ℓ A).rank ≤ (Matrix.of fun i j => if A i j then (1 : ℝ) else 0).rank := by
  obtain ⟨I, -, i2, -, i4⟩ := extend_rows (toMat ℓ A) (subset_univ (∅ : Finset (Fin m))) (fun i hi => absurd (mem_univ i) hi)
  obtain ⟨J, -, j2, -, j4⟩ := extend_rows (toMat ℓ A)ᵀ (subset_univ (∅ : Finset (Fin n))) (fun i hi => absurd (mem_univ i) hi)
  rw [rank_transpose] at j2
  set R := (toMat ℓ A).rank with hR
  let e : Fin R ≃ I := (I.equivFinOfCardEq i2).symm
  let f : Fin R ≃ J := (J.equivFinOfCardEq j2).symm
  have U := (pivot_identity (toMat ℓ A) (fun k => (e k).1) (fun k => (f k).1) hR.symm
    (fun i => by
      have := i4 i
      rwa [show toMat ℓ A '' I = Set.range fun k => toMat ℓ A (e k).1 by
        ext x; constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨e.symm ⟨i, hi⟩, by simp⟩
        · rintro ⟨k, rfl⟩; exact ⟨_, (e k).2, rfl⟩] at this)
    (fun i => by
      have := j4 i
      rwa [show (toMat ℓ A)ᵀ '' J = Set.range fun k => (toMat ℓ A)ᵀ (f k).1 by
        ext x; constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨f.symm ⟨i, hi⟩, by simp⟩
        · rintro ⟨k, rfl⟩; exact ⟨_, (f k).2, rfl⟩] at this)).1
  set Z : Matrix (Fin R) (Fin R) ℤ := Matrix.of fun k l => if A (e k).1 (f l).1 then 1 else 0 with hZ
  have d1 : (toMat ℓ A).submatrix (fun k => (e k).1) (fun k => (f k).1) = (Int.castRingHom (ZMod ℓ)).mapMatrix Z := by
    ext k l; simp only [toMat, submatrix_apply, of_apply, RingHom.mapMatrix_apply, map_apply, hZ]; split <;> simp
  have d2 : (Matrix.of fun i j => if A i j then (1 : ℝ) else 0).submatrix (fun k => (e k).1) (fun k => (f k).1) =
      (Int.castRingHom ℝ).mapMatrix Z := by
    ext k l; simp only [submatrix_apply, of_apply, RingHom.mapMatrix_apply, map_apply, hZ]; split <;> simp
  have z0 : Z.det ≠ 0 := by
    intro h
    have := (isUnit_iff_isUnit_det _).1 U
    rw [d1, ← RingHom.map_det, h, map_zero] at this
    exact not_isUnit_zero this
  have r0 : ((Matrix.of fun i j => if A i j then (1 : ℝ) else 0).submatrix (fun k => (e k).1) (fun k => (f k).1)).det ≠ 0 := by
    rw [d2, ← RingHom.map_det]; simpa using z0
  have := rank_of_det_ne_zero r0
  rw [Fintype.card_fin] at this
  rw [← this]
  exact rank_submatrix_le _ _ _

end MarginEntropy
