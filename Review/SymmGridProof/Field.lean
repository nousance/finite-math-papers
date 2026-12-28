module

public import Review.SymmCountControlProof.Tuples
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-! # Controlled matrices and exact rectangles over a finite extension of the rationals -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset Matrix FiniteMath.SymmCount
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] {l : ℕ} (b : Module.Basis (Fin l) ℚ K) {X Y W : Type}

/-- Multiplication by `x`, as a rational matrix. -/
def reg : K →ₐ[ℚ] Matrix (Fin l) (Fin l) ℚ := Algebra.leftMulMatrix b

/-- Every entry replaced by its multiplication block. -/
def big (C : Matrix X Y K) : Matrix (X × Fin l) (Y × Fin l) ℚ :=
  Matrix.of fun p q => reg b (C p.1 q.1) p.2 q.2

theorem big_mul [Fintype Y] (A : Matrix X Y K) (B : Matrix Y W K) : big b (A * B) = big b A * big b B := by
  ext ⟨x, i⟩ ⟨w, j⟩
  simp only [big, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem big_one [DecidableEq X] [DecidableEq (X × Fin l)] : big b (1 : Matrix X X K) = 1 := by
  ext ⟨x, i⟩ ⟨w, j⟩
  by_cases h : x = w
  · subst h; simp [big, Matrix.one_apply]
  · simp [big, Matrix.one_apply, h]

theorem big_add (A B : Matrix X Y K) : big b (A + B) = big b A + big b B := by
  ext ⟨x, i⟩ ⟨w, j⟩; simp [big]

/-- The matrix and its transpose are both controlled over the rationals. -/
def TameK (B m : ℕ) (C : Matrix X Y K) : Prop := Tame B m (big b C) ∧ Tame B m (big b Cᵀ)

/-- All multiplication blocks consist of integers of size at most `B`. -/
def IntK (B : ℕ) (C : Matrix X Y K) : Prop := ∀ i j, IntB B (reg b (C i j))

variable {b}

theorem IntK.big {B : ℕ} {C : Matrix X Y K} (h : IntK b B C) : IntB B (big b C) := fun p q => h _ _ _ _

theorem IntK.tame {B : ℕ} {C : Matrix X Y K} (h : IntK b B C) : TameK b B 0 C :=
  ⟨h.big.tame, IntB.tame fun p q => h _ _ _ _⟩

theorem intB_reg_zero (B : ℕ) : IntB B (reg b 0) := by rw [map_zero]; exact IntB.zero _

theorem intB_reg_one {B : ℕ} (hB : 1 ≤ B) : IntB B (reg b 1) := by rw [map_one]; exact IntB.one hB

theorem IntK.zero (B : ℕ) : IntK b B (0 : Matrix X Y K) := fun _ _ => intB_reg_zero B

theorem IntK.bool {B : ℕ} (hB : 1 ≤ B) (f : X → Y → Prop) [∀ i j, Decidable (f i j)] :
    IntK b B (Matrix.of fun i j => if f i j then (1:K) else 0) := fun i j => by
  by_cases h : f i j
  · simp only [Matrix.of_apply, h, if_true]; exact intB_reg_one hB
  · simp only [Matrix.of_apply, h, if_false]; exact intB_reg_zero B

theorem IntK.one [DecidableEq X] {B : ℕ} (hB : 1 ≤ B) : IntK b B (1 : Matrix X X K) := fun i j => by
  by_cases h : i = j
  · subst h; rw [Matrix.one_apply_eq]; exact intB_reg_one hB
  · rw [Matrix.one_apply_ne h]; exact intB_reg_zero B

theorem IntK.blocks {X' Y' : Type} {B : ℕ} {a : Matrix X Y K} {c : Matrix X Y' K} {d : Matrix X' Y K}
    {e : Matrix X' Y' K} (ha : IntK b B a) (hc : IntK b B c) (hd : IntK b B d) (he : IntK b B e) :
    IntK b B (fromBlocks a c d e) := by
  rintro (i | i) (j | j)
  · exact ha i j
  · exact hc i j
  · exact hd i j
  · exact he i j

theorem IntK.mono {B B' : ℕ} {C : Matrix X Y K} (h : IntK b B C) (hB : B ≤ B') : IntK b B' C :=
  fun i j => (h i j).mono hB

theorem TameK.mono {B B' m m' : ℕ} {C : Matrix X Y K} (h : TameK b B m C) (hB : B ≤ B') (hm : m ≤ m') :
    TameK b B' m' C := ⟨h.1.mono hB hm, h.2.mono hB hm⟩

theorem TameK.transpose {B m : ℕ} {C : Matrix X Y K} (h : TameK b B m C) : TameK b B m Cᵀ := ⟨h.2, h.1⟩

theorem TameK.submatrix {X' Y' : Type} {B m : ℕ} {C : Matrix X Y K} (h : TameK b B m C) (f : X' → X)
    (g : Y' → Y) : TameK b B m (C.submatrix f g) :=
  ⟨h.1.submatrix (Prod.map f id) (Prod.map g id), h.2.submatrix (Prod.map g id) (Prod.map f id)⟩

theorem TameK.add {B B' m m' : ℕ} {C D : Matrix X Y K} (h : TameK b B m C) (h' : TameK b B' m' D) :
    TameK b (B+B') (m+m') (C + D) := by
  refine ⟨?_, ?_⟩
  · rw [big_add]; exact h.1.add h'.1
  · rw [Matrix.transpose_add, big_add]; exact h.2.add h'.2

theorem TameK.mul [Fintype Y] {B m m' : ℕ} (hB : 1 ≤ B) {C : Matrix X Y K} {D : Matrix Y W K}
    (h : TameK b B m C) (h' : TameK b B m' D) : TameK b B (m + m' + Fintype.card Y * l) (C * D) := by
  have c : Fintype.card (Y × Fin l) = Fintype.card Y * l := by simp
  refine ⟨?_, ?_⟩
  · rw [big_mul]; exact (h.1.mul hB h'.1).mono le_rfl (by omega)
  · rw [Matrix.transpose_mul, big_mul]; exact (h'.2.mul hB h.2).mono le_rfl (by omega)

theorem TameK.inv_of_equiv {Y' : Type} [Fintype Y] [Fintype Y'] [DecidableEq Y] [DecidableEq Y']
    {B m : ℕ} (hB : 1 ≤ B) {F : Matrix Y' Y K} {G : Matrix Y Y' K} (h : TameK b B m F)
    (h1 : F * G = 1) (h2 : G * F = 1) : TameK b B (m + Fintype.card Y * l) G := by
  have c : Fintype.card (Y × Fin l) = Fintype.card Y * l := by simp
  have c' : Fintype.card (Y' × Fin l) = Fintype.card Y * l := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [Matrix.square_of_invertible F G h1 h2]
  refine ⟨?_, ?_⟩
  · refine (Tame.inv_of_equiv hB h.1 (G := big b G) ?_ ?_).mono le_rfl (by omega)
    · rw [← big_mul, h1, big_one]
    · rw [← big_mul, h2, big_one]
  · refine (Tame.inv_of_equiv hB h.2 (G := big b Gᵀ) ?_ ?_).mono le_rfl (by omega)
    · rw [← big_mul, ← Matrix.transpose_mul, h2, Matrix.transpose_one, big_one]
    · rw [← big_mul, ← Matrix.transpose_mul, h1, Matrix.transpose_one, big_one]

/-- Small rank and small minors, coordinate by coordinate. -/
def Fine (b : Module.Basis (Fin l) ℚ K) (A : ℝ) (s : ℕ) (C : Matrix X Y K) : Prop :=
  ((big b C).rank : ℝ) ≤ A*s ∧ ∀ (n : ℕ) (I : Fin n → X × Fin l) (J : Fin n → Y × Fin l),
    height ((big b C).submatrix I J).det ≤ ((s:ℝ)+2)^(A*s)

theorem Fine.submatrix [Fintype X] [Fintype Y] {X' Y' : Type} [Fintype X'] [Fintype Y'] {A : ℝ} {s : ℕ}
    {C : Matrix X Y K} (h : Fine b A s C) (f : X' → X) (g : Y' → Y) : Fine b A s (C.submatrix f g) :=
  ⟨le_trans (Nat.cast_le.2 (Matrix.rank_submatrix_le (big b C) (Prod.map f id) (Prod.map g id))) h.1,
    fun n I J => h.2 n (fun i => Prod.map f id (I i)) (fun j => Prod.map g id (J j))⟩

/-- Several tables on one rectangle. -/
theorem multi_rect {β A B : ℝ} {s : ℕ} (hR : RectangleAt β A B s) (k : ℕ) :
    ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (C : Fin k → Matrix X Y ℚ)
      (_ : ∀ i, ((C i).rank : ℝ) ≤ A*s) (_ : ∀ i (n : ℕ) (I : Fin n → X) (J : Fin n → Y),
        height ((C i).submatrix I J).det ≤ ((s:ℝ)+2)^(A*s))
      (E : Finset (X × Y)) (_ : ∀ q ∈ E, ∀ i, C i q.1 q.2 = 0) (δ : ℝ) (_ : 0 ≤ δ) (_ : (s:ℝ)^(-β) ≤ δ/2^k)
      (_ : δ * (Fintype.card X * Fintype.card Y) ≤ E.card),
      ∃ (X' : Finset X) (Y' : Finset Y), X'.Nonempty ∧ Y'.Nonempty ∧
        (∀ x ∈ X', ∀ y ∈ Y', ∀ i, C i x y = 0) ∧
        δ/2^k * (X'.card * Y'.card) ≤ ((E.filter fun q => q.1 ∈ X' ∧ q.2 ∈ Y').card : ℝ) ∧
        (Fintype.card X : ℝ) ≤ (2:ℝ)^(k * (B * (s:ℝ)^(1-β))) * X'.card ∧
        (Fintype.card Y : ℝ) ≤ (2:ℝ)^(k * (B * (s:ℝ)^(1-β))) * Y'.card := by
  induction k with
  | zero =>
    intro X Y _ _ _ _ C _ _ E _ δ _ _ hd
    refine ⟨univ, univ, univ_nonempty, univ_nonempty, fun _ _ _ _ i => i.elim0, ?_, by simp, by simp⟩
    simpa using hd
  | succ k ih =>
    intro X Y _ _ _ _ C h1 h2 E h3 δ δ0 h4 hd
    have hk : δ/2^k = 2*(δ/2^(k+1)) := by rw [pow_succ]; field_simp
    have n0 : 0 ≤ δ/2^(k+1) := by positivity
    obtain ⟨X₁, Y₁, a1, a2, a3, a4, a5, a6⟩ := ih X Y (fun i => C i.castSucc) (fun i => h1 _)
      (fun i => h2 _) E (fun q hq i => h3 q hq _) δ δ0 (by rw [hk]; linarith) hd
    have := a1.to_subtype
    have := a2.to_subtype
    let D : Matrix X₁ Y₁ ℚ := (C (Fin.last k)).submatrix Subtype.val Subtype.val
    let E₁ : Finset (X₁ × Y₁) := univ.filter fun q => (q.1.1, q.2.1) ∈ E
    have cE : (E.filter fun q => q.1 ∈ X₁ ∧ q.2 ∈ Y₁).card ≤ E₁.card := by
      refine card_le_card_of_surjOn (fun q : X₁ × Y₁ => (q.1.1, q.2.1)) ?_
      rintro ⟨x, y⟩ hq
      obtain ⟨hq, hx, hy⟩ := mem_filter.1 (mem_coe.1 hq)
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), mem_coe.2 (mem_filter.2 ⟨mem_univ _, hq⟩), rfl⟩
    obtain ⟨X₂, Y₂, b1, b2, b3, b4, b5, b6⟩ := hR X₁ Y₁ D
      (le_trans (Nat.cast_le.2 (Matrix.rank_submatrix_le _ _ _)) (h1 _))
      (fun n I J _ _ => h2 _ n (fun i => (I i).1) (fun j => (J j).1)) E₁
      (fun q hq => h3 _ (mem_filter.1 hq).2 _) (δ/2^k) (by rw [hk]; linarith)
      (by rw [Fintype.card_coe, Fintype.card_coe]; exact a4.trans (Nat.cast_le.2 cE))
    rw [Fintype.card_coe] at b5 b6
    have un : ∀ {n m : ℕ} {t : ℝ}, 0 < n → 0 < m → Real.logb 2 ((n:ℝ)/m) ≤ t → (n:ℝ) ≤ (2:ℝ)^t * m := by
      intro n m t hn hm h
      have hm' : (0:ℝ) < m := by exact_mod_cast hm
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      rwa [Real.logb_le_iff_le_rpow one_lt_two (by positivity), div_le_iff₀ hm'] at h
    have uX := un a1.card_pos b1.card_pos b5
    have uY := un a2.card_pos b2.card_pos b6
    set t := B * (s:ℝ)^(1-β)
    have et : (2:ℝ)^(((k+1:ℕ):ℝ)*t) = (2:ℝ)^(k*t) * (2:ℝ)^t := by
      rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
    refine ⟨X₂.map (Function.Embedding.subtype _), Y₂.map (Function.Embedding.subtype _), b1.map, b2.map,
      ?_, ?_, ?_, ?_⟩
    · intro x hx y hy i
      obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
      obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact b3 x' hx' y' hy'
      · exact a3 _ x'.2 _ y'.2 i
    · rw [card_map, card_map]
      have e : δ/2^k/2 = δ/2^(k+1) := by rw [hk]; ring
      rw [e] at b4
      have cc : (E₁.filter fun q => q.1 ∈ X₂ ∧ q.2 ∈ Y₂).card ≤ (E.filter fun q =>
          q.1 ∈ X₂.map (Function.Embedding.subtype _) ∧ q.2 ∈ Y₂.map (Function.Embedding.subtype _)).card := by
        refine card_le_card_of_injOn (fun q : X₁ × Y₁ => ((q.1.1, q.2.1) : X × Y)) ?_ ?_
        · intro q hq
          obtain ⟨hq, h5, h6⟩ := mem_filter.1 (mem_coe.1 hq)
          exact mem_coe.2 (mem_filter.2 ⟨(mem_filter.1 hq).2, mem_map.2 ⟨_, h5, rfl⟩, mem_map.2 ⟨_, h6, rfl⟩⟩)
        · intro p _ q _ h
          exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
      refine b4.trans (le_trans (le_of_eq ?_) (Nat.cast_le.2 cc))
      congr!
    · rw [card_map, et]
      calc (Fintype.card X : ℝ) ≤ (2:ℝ)^(k*t) * X₁.card := a5
        _ ≤ (2:ℝ)^(k*t) * ((2:ℝ)^t * X₂.card) := by gcongr
        _ = _ := by ring
    · rw [card_map, et]
      calc (Fintype.card Y : ℝ) ≤ (2:ℝ)^(k*t) * Y₁.card := a6
        _ ≤ (2:ℝ)^(k*t) * ((2:ℝ)^t * Y₂.card) := by gcongr
        _ = _ := by ring

/-- The rectangle theorem for zeros over `K`, down to density `s^(-β)/Q`. -/
def RectK (b : Module.Basis (Fin l) ℚ K) (β A B Q : ℝ) (s : ℕ) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (C : Matrix X Y K), Fine b A s C →
    ∀ (E : Finset (X × Y)), (∀ q ∈ E, C q.1 q.2 = 0) →
    ∀ δ : ℝ, (s:ℝ)^(-β)/Q ≤ δ → δ * (Fintype.card X * Fintype.card Y) ≤ E.card →
    ∃ (X' : Finset X) (Y' : Finset Y), X'.Nonempty ∧ Y'.Nonempty ∧
      (∀ x ∈ X', ∀ y ∈ Y', C x y = 0) ∧
      (Fintype.card X : ℝ) ≤ (2:ℝ)^(B * (s:ℝ)^(1-β)) * X'.card ∧
      (Fintype.card Y : ℝ) ≤ (2:ℝ)^(B * (s:ℝ)^(1-β)) * Y'.card

theorem rectK {β β' A B Q : ℝ} {s : ℕ} (hs : 1 ≤ s) (hB : 0 ≤ B) (hQ : 0 < Q) (hβ : β' ≤ β)
    (hR : RectangleAt β A B s) (hsm : Q * 2^l * (s:ℝ)^(-β) ≤ (s:ℝ)^(-β')) : RectK b β' A (l*B) Q s := by
  intro X Y _ _ _ _ C hC E hE δ hδ hd
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have nz : Nonempty (Fin l) := b.index_nonempty
  obtain ⟨j₀⟩ := nz
  have hz : ∀ x : K, (∀ i, reg b x i j₀ = 0) → x = 0 := by
    intro x h
    have h1 : x * b j₀ = 0 := by
      rw [← b.repr.map_eq_zero_iff]
      ext i
      have := h i
      rwa [reg, Algebra.leftMulMatrix_eq_repr_mul] at this
    exact (mul_eq_zero.1 h1).resolve_right (b.ne_zero j₀)
  have δ0 : 0 ≤ δ := le_trans (by positivity) hδ
  obtain ⟨X', Y', a1, a2, a3, -, a5, a6⟩ := multi_rect hR l X Y
    (fun i => (big b C).submatrix (fun x => (x, i)) fun y => (y, j₀))
    (fun i => le_trans (Nat.cast_le.2 (Matrix.rank_submatrix_le _ _ _)) hC.1)
    (fun i n I J => hC.2 n (fun k => (I k, i)) fun k => (J k, j₀)) E
    (fun q hq i => by
      change reg b (C q.1 q.2) i j₀ = 0
      rw [hE q hq, map_zero]; rfl) δ δ0
    (by
      rw [le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ hQ] at hδ
      have : Q * ((s:ℝ)^(-β) * 2^l) ≤ Q * δ := by linarith
      exact le_of_mul_le_mul_left this hQ) hd
  have mono : (2:ℝ)^(l * (B * (s:ℝ)^(1-β))) ≤ (2:ℝ)^(l*B * (s:ℝ)^(1-β')) := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [mul_assoc]
    gcongr
  refine ⟨X', Y', a1, a2, fun x hx y hy => hz _ fun i => a3 x hx y hy i, a5.trans ?_, a6.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right mono (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right mono (Nat.cast_nonneg _)

/-- A crude bound for factorials and powers. -/
theorem pow_bound {m c s : ℕ} (hs : 1 ≤ s) :
    (((m*s).factorial * (c*(s+2))^(m*s) : ℕ) : ℝ) ≤ ((s:ℝ)+2)^(((m*(m+c+2) : ℕ):ℝ)*s) := by
  have h1 : (m*s).factorial * (c*(s+2))^(m*s) ≤ (s+2)^((m*(m+c+2))*s) := by
    have g : ∀ k, k ≤ (s+2)^k := fun k => (Nat.lt_pow_self (by omega)).le
    calc _ ≤ (m*s)^(m*s) * (c*(s+2))^(m*s) := Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
      _ = ((m*s)*(c*(s+2)))^(m*s) := (mul_pow _ _ _).symm
      _ ≤ ((s+2)^(m+c+2))^(m*s) := by
          refine Nat.pow_le_pow_left ?_ _
          calc (m*s)*(c*(s+2)) ≤ ((s+2)^m*(s+2))*((s+2)^c*(s+2)) :=
                Nat.mul_le_mul (Nat.mul_le_mul (g m) (by omega)) (Nat.mul_le_mul (g c) le_rfl)
            _ = _ := by ring
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have h2 : (((m*s).factorial * (c*(s+2))^(m*s) : ℕ) : ℝ) ≤ (((s+2)^((m*(m+c+2))*s) : ℕ) : ℝ) := Nat.cast_le.2 h1
  refine h2.trans (le_of_eq ?_)
  push_cast
  rw [← Real.rpow_natCast]; push_cast; rfl

/-- Controlled matrices of small rank are fine. -/
theorem TameK.fine [Fintype X] [Fintype Y] {s m c r : ℕ} (hs : 1 ≤ s) (hc : 1 ≤ c) {C : Matrix X Y K}
    (h : TameK b (c*(s+2)) (m*s) C) (hr : (big b C).rank ≤ r*s) :
    Fine b (((m+r)*(m+r+c+2) + r : ℕ):ℝ) s C := by
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  refine ⟨?_, fun n I J => ?_⟩
  · have : (r*s:ℕ) ≤ ((m+r)*(m+r+c+2) + r)*s := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    exact_mod_cast hr.trans this
  · by_cases hz : ((big b C).submatrix I J).det = 0
    · rw [hz, height_zero]
      exact Real.one_le_rpow (by linarith) (by positivity)
    · have hn := (minor_le_rank _ I J hz).trans hr
      have := h.1.height (by nlinarith) (r*s) n I J hn
      rw [← Nat.add_mul] at this
      refine this.trans ((pow_bound hs).trans ?_)
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      push_cast; nlinarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]

/-- The rank over the rationals of a product through a small set. -/
theorem big_rank_mul [Fintype X] [Fintype Y] [Fintype W] (A : Matrix X Y K) (B : Matrix Y W K) :
    (big b (A * B)).rank ≤ Fintype.card Y * l := by
  rw [big_mul]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (le_of_eq ?_))
  simp

end FiniteMath.SymmGrid
