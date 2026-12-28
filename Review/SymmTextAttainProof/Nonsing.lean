module

public import Review.SymmTextAttainProof.Grids

@[expose] public section

/-! # Many nonsingular ε-symmetric matrices with zero diagonal -/

noncomputable section
namespace FiniteMath.SymmText
open Finset Matrix
open scoped Classical

variable {K : Type} [Field K]

theorem form_swap {m : ℕ} {ε : K} (hε : ε*ε = 1) {P : Matrix (Fin m) (Fin m) K} (hP : ∀ i j, P j i = ε * P i j)
    (hd : IsUnit P) (u v : Fin m → K) : v ⬝ᵥ (P⁻¹ *ᵥ u) = ε * (u ⬝ᵥ (P⁻¹ *ᵥ v)) := by
  have hdet := (isUnit_iff_isUnit_det _).1 hd
  have hT : Pᵀ = ε • P := by ext i j; simp [hP i j]
  set u' := P⁻¹ *ᵥ u with hu
  set v' := P⁻¹ *ᵥ v with hv
  have e1 : u = P *ᵥ u' := by rw [hu, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have e2 : v = P *ᵥ v' := by rw [hv, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  rw [e1, e2, dotProduct_comm (P *ᵥ u'), dotProduct_mulVec v' P u', ← mulVec_transpose, hT, smul_mulVec,
    smul_dotProduct, smul_eq_mul, ← mul_assoc, hε, one_mul]

/-- One of two entries makes the bordered matrix nonsingular, unless `x P⁻¹ y` has one special value. -/
theorem border {m : ℕ} [CharZero K] {ε : K} (hε : ε*ε = 1) {P : Fin m → Fin m → K} (hP : ∀ i j, P j i = ε * P i j)
    (hd : IsUnit (Matrix.of P)) (x y : Fin m → K) (c : K) (c0 : c ≠ 0)
    (h : x ⬝ᵥ ((Matrix.of P)⁻¹ *ᵥ y) ≠ ε*c/2) :
    ∃ z, (z = 0 ∨ z = c) ∧ IsUnit (Matrix.of (glue finSumFinEquiv ε P (fun i => ![x i, y i]) ![![0, z], ![ε*z, 0]])) := by
  set b : (Fin m → K) → (Fin m → K) → K := fun u v => u ⬝ᵥ ((Matrix.of P)⁻¹ *ᵥ v) with hb
  have swap : b y x = ε * b x y := form_swap hε (P := Matrix.of P) hP hd x y
  have hdet := (isUnit_iff_isUnit_det _).1 hd
  have key : ∀ z, b x x * b y y - ε * (z - ε * b x y)^2 ≠ 0 →
      IsUnit (Matrix.of (glue finSumFinEquiv ε P (fun i => ![x i, y i]) ![![0, z], ![ε*z, 0]])) := by
    intro z hz
    set Q : Matrix (Fin m) (Fin 2) K := Matrix.of fun i => ![x i, y i] with hQ
    set R : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, z], ![ε*z, 0]] with hR
    have e : Matrix.of (glue finSumFinEquiv ε P (fun i => ![x i, y i]) ![![0, z], ![ε*z, 0]]) =
        (fromBlocks (Matrix.of P) Q (ε • Qᵀ) R).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext i j; rfl
    rw [e, isUnit_iff_isUnit_det, det_submatrix_equiv_self]
    have := (Matrix.of P).invertibleOfIsUnitDet hdet
    rw [det_fromBlocks₁₁]
    refine hdet.mul (isUnit_iff_ne_zero.2 ?_)
    have ent : ∀ i j, (ε • Qᵀ * ⅟(Matrix.of P) * Q) i j = ε * b (fun k => Q k i) (fun k => Q k j) := by
      intro i j
      rw [invOf_eq_nonsing_inv, Matrix.mul_assoc, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      rfl
    rw [det_fin_two]
    simp only [Matrix.sub_apply, ent]
    have q0 : (fun k => Q k 0) = x := by ext k; simp [hQ]
    have q1 : (fun k => Q k 1) = y := by ext k; simp [hQ]
    have r00 : R 0 0 = 0 := by simp [hR]
    have r01 : R 0 1 = z := by simp [hR]
    have r10 : R 1 0 = ε*z := by simp [hR]
    have r11 : R 1 1 = 0 := by simp [hR]
    rw [q0, q1, r00, r01, r10, r11, swap]
    intro h0
    apply hz
    linear_combination h0 + (-b x x * b y y + (z - ε*b x y) * b x y + (ε*(b x y)^2 - z*b x y)) * hε
  by_cases h0 : b x x * b y y - ε * (0 - ε * b x y)^2 = 0
  · by_cases h1 : b x x * b y y - ε * (c - ε * b x y)^2 = 0
    · exfalso
      apply h
      have e1 : ε * (c * (c - 2*(ε*b x y))) = 0 := by linear_combination h0 - h1
      have ε0 : ε ≠ 0 := by rintro rfl; simp at hε
      have e2 := ((mul_eq_zero.1 e1).resolve_left ε0)
      have e3 := (mul_eq_zero.1 e2).resolve_left c0
      have e4 : b x y * 2 = ε * c := by linear_combination (-ε) * e3 - 2 * b x y * hε
      change b x y = _
      rw [eq_div_iff two_ne_zero, e4]
    · exact ⟨c, .inr rfl, key c h1⟩
  · exact ⟨0, .inl rfl, key 0 h0⟩

def unis {m : ℕ} (ε : K) (A : Fin m → Fin m → Finset K) : Finset (Fin m → Fin m → K) :=
  (fam ε A).filter fun M => IsUnit (Matrix.of M)

theorem mem_unis {m : ℕ} {ε : K} {A : Fin m → Fin m → Finset K} {M : Fin m → Fin m → K} :
    M ∈ unis ε A ↔ M ∈ fam ε A ∧ IsUnit (Matrix.of M) := mem_filter

theorem step [CharZero K] {m : ℕ} {ε : K} (hε : ε*ε = 1) {a : ℕ} (ha : 2 ≤ a)
    {A : Fin (m+2) → Fin (m+2) → Finset K} (hA : Fair ε a A) :
    (unis ε fun i j => A (Fin.castAdd 2 i) (Fin.castAdd 2 j)).card * a^(2*m) ≤ 2 * (unis ε A).card := by
  set e : Fin m ⊕ Fin 2 ≃ Fin (m+2) := finSumFinEquiv with he
  have ne : ∀ i k, e (.inl i) ≠ e (.inr k) := fun i k h => by simpa using e.injective h
  have n01 : e (.inr 0) ≠ e (.inr 1) := fun h => by simpa using e.injective h
  obtain ⟨-, c, hc, c0⟩ := hA.ne ha n01
  let X : Fin 2 → Finset (Fin m → K) := fun k => Fintype.piFinset fun i => A (e (.inl i)) (e (.inr k))
  have Xc : ∀ k, (X k).card = a^m := fun k => by
    simp only [X, Fintype.card_piFinset]
    rw [prod_congr rfl fun i _ => hA.card _ _ (ne i k)]; simp
  let T : (Fin m → Fin m → K) → Finset ((Fin m → K) × (Fin m → K)) := fun P =>
    (X 0 ×ˢ X 1).filter fun q => q.1 ⬝ᵥ ((Matrix.of P)⁻¹ *ᵥ q.2) ≠ ε*c/2
  let ch : (Fin m → Fin m → K) → (Fin m → K) × (Fin m → K) → K := fun P q =>
    if h : ∃ z, (z = 0 ∨ z = c) ∧ IsUnit (Matrix.of (glue e ε P (fun i => ![q.1 i, q.2 i]) ![![0, z], ![ε*z, 0]]))
    then h.choose else 0
  refine fib _ T _ (fun P q => glue e ε P (fun i => ![q.1 i, q.2 i]) ![![0, ch P q], ![ε*ch P q, 0]]) _ _ ?_ ?_ ?_
  · intro P hP
    obtain ⟨hP, hu⟩ := mem_filter.1 hP
    have each : ∀ x ∈ X 0, a^m ≤ 2 * ((X 1).filter fun y => x ⬝ᵥ ((Matrix.of P)⁻¹ *ᵥ y) ≠ ε*c/2).card := by
      intro x _
      have ε0 : ε ≠ 0 := by rintro rfl; simp at hε
      by_cases x0 : x = 0
      · rw [filter_true_of_mem, Xc]
        · omega
        · intro y _
          rw [x0, zero_dotProduct]
          exact (div_ne_zero (mul_ne_zero ε0 c0) two_ne_zero).symm
      · rw [← Xc 1]
        have := hyper (fun i => A (e (.inl i)) (e (.inr 1))) (fun i => hA.ne ha (ne i 1))
          (x ᵥ* (Matrix.of P)⁻¹) (fun h => x0 ?_) (ε*c/2)
        · simp only [← dotProduct_mulVec] at this; convert this
        · have hd := (isUnit_iff_isUnit_det _).1 hu
          rw [← vecMul_one x, ← nonsing_inv_mul _ hd, ← vecMul_vecMul, h, zero_vecMul]
    have ct : (T P).card = ∑ x ∈ X 0, ((X 1).filter fun y => x ⬝ᵥ ((Matrix.of P)⁻¹ *ᵥ y) ≠ ε*c/2).card := by
      simp only [T, card_filter, sum_product]
    rw [ct, mul_sum]
    calc a^(2*m) = ∑ _x ∈ X 0, a^m := by rw [sum_const, Xc, smul_eq_mul, ← pow_add, two_mul]
      _ ≤ _ := sum_le_sum each
  · intro P hP q hq
    obtain ⟨hP, hu⟩ := mem_filter.1 hP
    obtain ⟨hq, hb⟩ := mem_filter.1 hq
    obtain ⟨q0, q1⟩ := mem_product.1 hq
    have ex := border hε (mem_fam.1 hP).2 hu q.1 q.2 c c0 hb
    have hch : ch P q = ex.choose := dif_pos ex
    obtain ⟨h1, h2⟩ := ex.choose_spec
    rw [← hch] at h1 h2
    have zin : ch P q ∈ A (e (.inr 0)) (e (.inr 1)) := by
      rcases h1 with h | h <;> rw [h]
      · exact hA.zero _ _
      · exact hc
    refine mem_filter.2 ⟨glue_mem e hε hA hP ?_ ?_, h2⟩
    · refine mem_grid.2 fun i k => ?_
      fin_cases k
      · exact Fintype.mem_piFinset.1 q0 i
      · exact Fintype.mem_piFinset.1 q1 i
    · refine mem_fam.2 ⟨fun i j => ?_, fun i j => ?_⟩
      · fin_cases i <;> fin_cases j
        · exact hA.zero _ _
        · exact zin
        · exact hA.sym _ _ _ zin
        · exact hA.zero _ _
      · fin_cases i <;> fin_cases j <;> simp [← mul_assoc, hε]
  · intro P q P' q' h
    obtain ⟨h1, h2, -⟩ := glue_inj e h
    refine ⟨h1, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · simpa using congrFun (congrFun h2 i) 0
    · simpa using congrFun (congrFun h2 i) 1

theorem three {a : ℕ} (ha : 2 ≤ a) [CharZero K] {A : Fin 3 → Fin 3 → Finset K} (hA : Fair 1 a A) :
    ∃ M ∈ fam 1 A, IsUnit (Matrix.of M) := by
  obtain ⟨-, x, hx, x0⟩ := hA.ne ha (show (0 : Fin 3) ≠ 1 by decide)
  obtain ⟨-, y, hy, y0⟩ := hA.ne ha (show (0 : Fin 3) ≠ 2 by decide)
  obtain ⟨-, z, hz, z0⟩ := hA.ne ha (show (1 : Fin 3) ≠ 2 by decide)
  refine ⟨![![0,x,y],![x,0,z],![y,z,0]], mem_fam.2 ⟨fun i j => ?_, fun i j => ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j
    · exact hA.zero _ _
    · exact hx
    · exact hy
    · simpa using hA.sym _ _ _ hx
    · exact hA.zero _ _
    · exact hz
    · simpa using hA.sym _ _ _ hy
    · simpa using hA.sym _ _ _ hz
    · exact hA.zero _ _
  · fin_cases i <;> fin_cases j <;> simp
  · rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_three]
    simp
    have : x*z*y + y*x*z ≠ 0 := by
      have : x*z*y + y*x*z = 2*(x*y*z) := by ring
      rw [this]; exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero x0 y0) z0)
    exact this

theorem choose_step (m : ℕ) : (m+2).choose 2 = m.choose 2 + (2*m+1) := by
  rw [Nat.choose_succ_succ' (m+1) 1, Nat.choose_succ_succ' m 1]
  simp; ring

/-- At least `a^(m choose 2) / (2a)^m` nonsingular matrices. -/
theorem many_units [CharZero K] {ε : K} (hε : ε*ε = 1) {a : ℕ} (ha : 2 ≤ a) : ∀ m : ℕ, 2 ≤ m → ε = 1 ∨ Even m →
    ∀ A : Fin m → Fin m → Finset K, Fair ε a A → a^(m.choose 2) ≤ (2*a)^m * (unis ε A).card := by
  have up : ∀ m, (∀ A : Fin m → Fin m → Finset K, Fair ε a A → a^(m.choose 2) ≤ (2*a)^m * (unis ε A).card) →
      ∀ A : Fin (m+2) → Fin (m+2) → Finset K, Fair ε a A → a^((m+2).choose 2) ≤ (2*a)^(m+2) * (unis ε A).card := by
    intro m h A hA
    have h1 := h _ (hA.pull (Fin.castAdd 2) (Fin.castAdd_injective m 2))
    have h2 := step hε ha hA
    rw [choose_step]
    calc a^(m.choose 2 + (2*m+1)) = a^(m.choose 2) * (a^(2*m) * a) := by ring
      _ ≤ ((2*a)^m * (unis ε fun i j => A (Fin.castAdd 2 i) (Fin.castAdd 2 j)).card) * (a^(2*m) * a) :=
        Nat.mul_le_mul_right _ h1
      _ = (2*a)^m * a * ((unis ε fun i j => A (Fin.castAdd 2 i) (Fin.castAdd 2 j)).card * a^(2*m)) := by ring
      _ ≤ (2*a)^m * a * (2 * (unis ε A).card) := Nat.mul_le_mul_left _ h2
      _ = (2*a)^m * (2*a) * (unis ε A).card * 1 := by ring
      _ ≤ (2*a)^m * (2*a) * (unis ε A).card * (2*a) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have zero : ∀ A : Fin 0 → Fin 0 → Finset K, Fair ε a A → a^(Nat.choose 0 2) ≤ (2*a)^0 * (unis ε A).card := by
    intro A _
    simp only [Nat.choose_zero_succ, pow_zero, one_mul]
    refine card_pos.2 ⟨fun i => i.elim0, mem_unis.2 ⟨mem_fam.2 ⟨fun i => i.elim0, fun i => i.elim0⟩, ?_⟩⟩
    rw [isUnit_iff_isUnit_det]; simp
  have ev : ∀ k, ∀ A : Fin (2*k) → Fin (2*k) → Finset K, Fair ε a A →
      a^((2*k).choose 2) ≤ (2*a)^(2*k) * (unis ε A).card := by
    intro k
    induction k with
    | zero => exact zero
    | succ k ih => exact up (2*k) ih
  have od : ε = 1 → ∀ k, ∀ A : Fin (2*k+3) → Fin (2*k+3) → Finset K, Fair ε a A →
      a^((2*k+3).choose 2) ≤ (2*a)^(2*k+3) * (unis ε A).card := by
    intro h1 k
    induction k with
    | zero =>
      intro A hA
      subst h1
      obtain ⟨M, h1, h2⟩ := three ha hA
      have : 1 ≤ (unis 1 A).card := card_pos.2 ⟨M, mem_filter.2 ⟨h1, h2⟩⟩
      calc a^3 = a^3 * 1 := by ring
        _ ≤ (2*a)^3 * (unis 1 A).card := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) this
    | succ k ih => exact up (2*k+3) ih
  intro m hm h
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact ev k
  · rcases h with h | h
    · obtain ⟨k, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
      exact od h k
    · exact absurd h (by simp)

end FiniteMath.SymmText
