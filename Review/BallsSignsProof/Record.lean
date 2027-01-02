module

public import Review.BallsSignsProof.Product
public import Review.BallsSignsProof.Agree
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! One record of the count in the proof of Theorem 2.1. -/

noncomputable section
namespace BallsSigns
open Finset Matrix Module
open scoped Classical

variable {n t : ℕ}

abbrev Vec (t : ℕ) := Fin t → ℝ

theorem smul_pair (R : Matrix (Fin t) (Fin t) ℝ) (c d : ℝ) (x y : Vec t) :
    (c • x) ⬝ᵥ R *ᵥ (d • y) = c * d * (x ⬝ᵥ R *ᵥ y) := by
  rw [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

theorem left_zero {R : Matrix (Fin t) (Fin t) ℝ} (inv : IsUnit R.det) {B : Finset (Vec t)}
    (hB : Submodule.span ℝ (B : Set (Vec t)) = ⊤) {x : Vec t} (h : ∀ y ∈ B, x ⬝ᵥ R *ᵥ y = 0) : x = 0 := by
  have all : ∀ y : Vec t, x ⬝ᵥ R *ᵥ y = 0 := by
    have le : Submodule.span ℝ (B : Set (Vec t)) ≤ LinearMap.ker (dotProductBilin ℝ ℝ x ∘ₗ R.mulVecLin) :=
      Submodule.span_le.mpr fun y hy => h y hy
    intro y; exact le (hB ▸ Submodule.mem_top)
  have h1 := all (R⁻¹ *ᵥ x)
  rw [mulVec_mulVec, mul_nonsing_inv _ inv, one_mulVec] at h1
  exact dotProduct_self_eq_zero.mp h1

theorem right_zero {R : Matrix (Fin t) (Fin t) ℝ} (inv : IsUnit R.det) {A : Finset (Vec t)}
    (hA : Submodule.span ℝ (A : Set (Vec t)) = ⊤) {y : Vec t} (h : ∀ x ∈ A, x ⬝ᵥ R *ᵥ y = 0) : y = 0 := by
  apply left_zero (R := Rᵀ) (by rwa [det_transpose]) hA
  intro x hx
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]; exact h x hx

/-- Kupavskii and Weltge, Theorem 1, for spanning lists. -/
theorem product_span (A B : Finset (Vec t)) (R : Matrix (Fin t) (Fin t) ℝ) (inv : IsUnit R.det)
    (hA : Submodule.span ℝ (A : Set (Vec t)) = ⊤) (hB : Submodule.span ℝ (B : Set (Vec t)) = ⊤)
    (pair : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ R *ᵥ y = 0 ∨ x ⬝ᵥ R *ᵥ y = 1) : #A * #B ≤ (t + 1) * 2 ^ t := by
  have h := table (Matrix.of fun (x : A) (y : B) => x.1 ⬝ᵥ R *ᵥ y.1) (fun x y => pair _ x.2 _ y.2)
    ?_ ?_ (u := t) ?_
  · simpa using h
  · intro x x' h
    apply Subtype.ext; rw [← sub_eq_zero]
    refine left_zero inv hB fun y hy => ?_
    rw [sub_dotProduct, sub_eq_zero]; exact congrFun h ⟨y, hy⟩
  · intro x x' h
    apply Subtype.ext; rw [← sub_eq_zero]
    refine right_zero inv hA fun y hy => ?_
    rw [mulVec_sub, dotProduct_sub, sub_eq_zero]; exact congrFun h ⟨y, hy⟩
  · have e : (Matrix.of fun (x : A) (y : B) => x.1 ⬝ᵥ R *ᵥ y.1) = list A * (R * (list B)ᵀ) := by
      ext x y; simp [Matrix.mul_apply, dotProduct, mulVec, list]
    rw [e]; exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width (list A))

/-- All labels in the signed cube of a column that are allowed against the rows. -/
def cols (R : Matrix (Fin t) (Fin t) ℝ) (S : Fin n → Fin n → ℝ) (s' : Fin n → Vec t) (x : Fin n → Vec t)
    (j : Fin n) : Finset (Vec t) :=
  (Fintype.piFinset fun a => {0, s' j a}).filter fun y => ∀ i, x i ⬝ᵥ R *ᵥ y = 0 ∨ x i ⬝ᵥ R *ᵥ y = S i j

/-- All labels in the signed cube of a row that are allowed against the list B of column j₀. -/
def rows (R : Matrix (Fin t) (Fin t) ℝ) (S : Fin n → Fin n → ℝ) (s : Fin n → Vec t) (j₀ : Fin n)
    (B : Finset (Vec t)) (i : Fin n) : Finset (Vec t) :=
  (Fintype.piFinset fun a => {0, s i a}).filter fun x => ∀ y ∈ B, x ⬝ᵥ R *ᵥ y = 0 ∨ x ⬝ᵥ R *ᵥ y = S i j₀

theorem inj_smul {c : ℝ} (h : Sgn c) : Function.Injective (fun x : Vec t => c • x) :=
  smul_right_injective _ h.ne_zero

/-- Display (3) for the row i. -/
theorem rows_card (R : Matrix (Fin t) (Fin t) ℝ) (inv : IsUnit R.det) {S : Fin n → Fin n → ℝ}
    (hS : ∀ i j, Sgn (S i j)) (s : Fin n → Vec t) (u : Vec t) (j₀ : Fin n) (B : Finset (Vec t))
    (hB : ∀ y ∈ B, ∀ a, y a = 0 ∨ y a = u a) (i : Fin n) :
    #(rows R S s j₀ B i) * #B ≤ (t + 1) * 2 ^ t ∧ (#(rows R S s j₀ B i) * #B = (t + 1) * 2 ^ t →
      Submodule.span ℝ (((rows R S s j₀ B i).image (S i j₀ • ·) : Finset (Vec t)) : Set (Vec t)) = ⊤ ∧
      Submodule.span ℝ (B : Set (Vec t)) = ⊤) := by
  have h := product ((rows R S s j₀ B i).image (S i j₀ • ·)) B (S i j₀ • s i) u R inv ?_ hB ?_
  · rwa [card_image_of_injective _ (inj_smul (hS i j₀))] at h
  · intro x hx a
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
    have := Fintype.mem_piFinset.mp (mem_filter.mp hx').1 a
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h <;> simp [h]
  · intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
    have := (mem_filter.mp hx').2 y hy
    have e := smul_pair R (S i j₀) 1 x' y
    rw [one_smul, mul_one] at e
    rw [e]
    rcases this with h | h
    · left; rw [h, mul_zero]
    · right; rw [h, (hS i j₀).sq]

/-- The majority sign in a list. -/
theorem majority (e : Fin n → ℝ) (he : ∀ i, Sgn (e i)) : ∃ c, Sgn c ∧ n ≤ 2 * #{i | e i = c} := by
  have h : #{i | e i = 1} + #{i | e i = -1} = n := by
    rw [← card_union_of_disjoint]
    · have : (({i | e i = 1} : Finset (Fin n)) ∪ ({i | e i = -1} : Finset (Fin n))) = univ := by
        ext i; simpa [Sgn] using he i
      rw [this]; simp
    · rw [disjoint_left]; intro i h h'
      simp only [mem_filter, mem_univ, true_and] at h h'; rw [h] at h'; norm_num at h'
  by_cases c : n ≤ 2 * #{i | e i = 1}
  · exact ⟨1, .inl rfl, c⟩
  · exact ⟨-1, .inr rfl, by omega⟩

theorem record (hn : 1 ≤ n) (ht : 1 ≤ t) {S : Fin n → Fin n → ℝ} (hS : ∀ i j, Sgn (S i j))
    (R : Matrix (Fin t) (Fin t) ℝ) (inv : IsUnit R.det) (s s' : Fin n → Vec t) (j₀ : Fin n)
    (B : Finset (Vec t)) {σ₀ τ₀ : Fin n → ℝ} (hσ₀ : ∀ i, Sgn (σ₀ i)) (hτ₀ : ∀ i, Sgn (τ₀ i))
    (rowmin : ∀ i, 2 * #(disRow S σ₀ τ₀ i) ≤ n) (colmin : ∀ j, 2 * #(disCol S σ₀ τ₀ j) ≤ n)
    (least : ∀ σ τ : Fin n → ℝ, (∀ i, Sgn (σ i)) → (∀ i, Sgn (τ i)) → #(dis S σ₀ τ₀) ≤ #(dis S σ τ))
    (T : Finset ((Fin n → Vec t) × (Fin n → Vec t)))
    (cx : ∀ p ∈ T, ∀ i a, p.1 i a = 0 ∨ p.1 i a = s i a) (cy : ∀ p ∈ T, ∀ j a, p.2 j a = 0 ∨ p.2 j a = s' j a)
    (fit : ∀ p ∈ T, ∀ i j, p.1 i ⬝ᵥ R *ᵥ p.2 j = 0 ∨ p.1 i ⬝ᵥ R *ᵥ p.2 j = S i j)
    (eqB : ∀ p ∈ T, cols R S s' p.1 j₀ = B) (best : ∀ p ∈ T, ∀ j, #(cols R S s' p.1 j) ≤ #B)
    (bad : ∀ p ∈ T, ∃ i j, p.1 i ⬝ᵥ R *ᵥ p.2 j ≠ 0 ∧ σ₀ i * τ₀ j ≠ S i j) {K : ℕ}
    (hK : K = (t + 1) * 2 ^ t) :
    (#T : ℝ) ≤ 4 * n * K * ((K : ℝ) ^ n * (1 - 1 / (K : ℝ)) ^ (n / 32)) := by
  have K1 : 1 ≤ K := by rw [hK]; exact Nat.mul_pos (by omega) (by positivity)
  have K1' : (1 : ℝ) ≤ K := by exact_mod_cast K1
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have q0 : 0 ≤ 1 - 1 / (K : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; exact K1'
  have q1 : 1 - 1 / (K : ℝ) ≤ 1 := by linarith [show 0 ≤ 1 / (K : ℝ) by positivity]
  set q := 1 - 1 / (K : ℝ) with hq
  set m := n / 32
  set E := (K : ℝ) ^ n * q ^ m with hE
  have E0 : 0 ≤ E := by positivity
  rcases T.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp; positivity
  have cB : ∀ y ∈ B, ∀ a, y a = 0 ∨ y a = s' j₀ a := by
    intro y hy a
    rw [← eqB p₀ hp₀] at hy
    simpa using Fintype.mem_piFinset.mp (mem_filter.mp hy).1 a
  have memRow : ∀ p ∈ T, ∀ i, p.1 i ∈ rows R S s j₀ B i := by
    intro p hp i
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a => by simpa using cx p hp i a, fun y hy => ?_⟩
    rw [← eqB p hp] at hy
    exact (mem_filter.mp hy).2 i
  have memCol : ∀ p ∈ T, ∀ j, p.2 j ∈ cols R S s' p.1 j := by
    intro p hp j
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a => by simpa using cy p hp j a, fun i => fit p hp i j⟩
  have b1 : 1 ≤ #B := by
    rw [← eqB p₀ hp₀]; exact card_pos.mpr ⟨_, memCol p₀ hp₀ j₀⟩
  have prodCol : ∀ p ∈ T, ∏ j, (#(cols R S s' p.1 j) : ℝ) ≤ (#B : ℝ) ^ n := by
    intro p hp
    calc _ ≤ ∏ _j : Fin n, (#B : ℝ) :=
          prod_le_prod₀ (fun _ _ => by positivity) fun j _ => by exact_mod_cast best p hp j
      _ = _ := by simp
  have RC := rows_card R inv hS s (s' j₀) j₀ B cB
  rw [← hK] at RC
  by_cases strict : ∀ i, #(rows R S s j₀ B i) * #B < K
  · -- no row gives equality
    have h := count_pair T (Fintype.piFinset (rows R S s j₀ B)) (fun p hp => Fintype.mem_piFinset.mpr (memRow p hp))
      (fun x => cols R S s' x) memCol (by positivity) prodCol
    refine h.trans ?_
    rw [Fintype.card_piFinset]; push_cast
    have e : (∏ i, (#(rows R S s j₀ B i) : ℝ)) * (#B : ℝ) ^ n = ∏ i, ((#(rows R S s j₀ B i) : ℝ) * #B) := by
      rw [prod_mul_distrib]; simp
    rw [e]
    calc _ ≤ ∏ _i : Fin n, ((K : ℝ) * q) := by
          apply prod_le_prod₀ (fun _ _ => by positivity)
          intro i _
          have h1 : (#(rows R S s j₀ B i) : ℝ) * #B + 1 ≤ K := by exact_mod_cast strict i
          rw [hq, mul_sub, mul_one_div_cancel (by linarith), mul_one]; linarith
      _ = (K : ℝ) ^ n * q ^ n := by simp [mul_pow]
      _ ≤ E := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one q0 q1 (Nat.div_le_self _ _)) (by positivity)
      _ ≤ 4 * n * K * E := le_mul_of_one_le_left E0 (by nlinarith)
  push Not at strict
  obtain ⟨i₀, hi₀⟩ := strict
  obtain ⟨spanA₀, spanB⟩ := (RC i₀).2 (le_antisymm (RC i₀).1 hi₀)
  have eq₀ := le_antisymm (RC i₀).1 hi₀
  set A : Finset (Vec t) := univ.biUnion fun i => (rows R S s j₀ B i).image (S i j₀ • ·) with hA
  have subA : ∀ i, (rows R S s j₀ B i).image (S i j₀ • ·) ⊆ A := fun i x hx =>
    mem_biUnion.mpr ⟨i, mem_univ i, hx⟩
  have spanA : Submodule.span ℝ (A : Set (Vec t)) = ⊤ :=
    top_le_iff.mp (spanA₀.symm.le.trans (Submodule.span_mono (by exact_mod_cast subA i₀)))
  have pairAB : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ R *ᵥ y = 0 ∨ x ⬝ᵥ R *ᵥ y = 1 := by
    intro x hx y hy
    obtain ⟨i, -, hx⟩ := mem_biUnion.mp hx
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
    have := (mem_filter.mp hx').2 y hy
    have e := smul_pair R (S i j₀) 1 x' y
    rw [one_smul, mul_one] at e
    rw [e]
    rcases this with h | h
    · left; rw [h, mul_zero]
    · right; rw [h, (hS i j₀).sq]
  have AB : #A * #B = K := by
    apply le_antisymm (hK ▸ product_span A B R inv spanA spanB pairAB)
    rw [← eq₀]
    refine Nat.mul_le_mul_right _ ?_
    rw [← card_image_of_injective _ (inj_smul (t := t) (hS i₀ j₀))]; exact card_le_card (subA i₀)
  have closed : ∀ y : Vec t, (∀ x ∈ A, x ⬝ᵥ R *ᵥ y = 0 ∨ x ⬝ᵥ R *ᵥ y = 1) → y ∈ B := by
    intro y hy
    by_contra c
    have h := product_span A (insert y B) R inv spanA
      (top_le_iff.mp (spanB.symm.le.trans (Submodule.span_mono (by simp)))) (by
        intro x hx z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hy x hx
        · exact pairAB x hx z hz)
    rw [card_insert_of_notMem c, ← hK, mul_add, AB] at h
    have : 1 ≤ #A := by
      by_contra c'
      have h0 : #A = 0 := by omega
      rw [h0] at AB; omega
    omega
  have a1 : 1 ≤ #A := by
    by_contra c'; have h0 : #A = 0 := by omega
    rw [h0] at AB; omega
  have aK : #A ≤ K := by rw [← AB]; exact Nat.le_mul_of_pos_right _ b1
  have bK : #B ≤ K := by rw [← AB]; exact Nat.le_mul_of_pos_left _ a1
  have powAB : (#A : ℝ) ^ n * (#B : ℝ) ^ n = (K : ℝ) ^ n := by
    rw [← mul_pow]; congr 1; exact_mod_cast AB
  -- the signs of this record
  set σ : Fin n → ℝ := fun i => S i j₀ with hσd
  have hσ : ∀ i, Sgn (σ i) := fun i => hS i j₀
  choose τ hτ maj using fun j => majority (fun i => σ i * S i j) (fun i => (hσ i).mul (hS i j))
  have memA : ∀ p ∈ T, ∀ i, σ i • p.1 i ∈ A := fun p hp i => subA i (mem_image_of_mem _ (memRow p hp i))
  -- first exceptional set: a letter is missing in the majority rows of a column
  set T₁ : Fin n → Vec t → Finset _ := fun j a => T.filter fun p => ∀ i, σ i * S i j = τ j → σ i • p.1 i ≠ a
  have c₁ : ∀ j, ∀ a ∈ A, (#(T₁ j a) : ℝ) ≤ E := by
    intro j a ha
    set L : Fin n → Finset (Vec t) := fun i =>
      (rows R S s j₀ B i).filter fun x => σ i * S i j = τ j → σ i • x ≠ a
    have h := count_pair (T₁ j a) (Fintype.piFinset L)
      (fun p hp => Fintype.mem_piFinset.mpr fun i => mem_filter.mpr
        ⟨memRow p (mem_filter.mp hp).1 i, (mem_filter.mp hp).2 i⟩)
      (fun x => cols R S s' x) (fun p hp => memCol p (mem_filter.mp hp).1) (c := (#B : ℝ) ^ n) (by positivity)
      (fun p hp => prodCol p (mem_filter.mp hp).1)
    refine h.trans ?_
    rw [Fintype.card_piFinset]; push_cast
    have key := pi_card L a1 aK (m := m) (fun i => by
        rw [← card_image_of_injective _ (inj_smul (t := t) (hσ i))]
        exact card_le_card ((image_subset_image (filter_subset _ _)).trans (subA i)))
      {i | σ i * S i j = τ j} (fun i hi => by
        rw [← card_image_of_injective _ (inj_smul (t := t) (hσ i))]
        have : (L i).image (σ i • ·) ⊆ A.erase a := by
          intro x hx
          obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
          obtain ⟨h1, h2⟩ := mem_filter.mp hx'
          exact mem_erase.mpr ⟨h2 (mem_filter.mp hi).2, subA i (mem_image_of_mem _ h1)⟩
        have := card_le_card this
        rw [card_erase_of_mem ha] at this; omega) (by have := maj j; omega)
    calc _ ≤ (#A : ℝ) ^ n * q ^ m * (#B : ℝ) ^ n := mul_le_mul_of_nonneg_right key (by positivity)
      _ = E := by rw [hE, ← powAB]; ring
  -- off this set both labels are in A and B
  have memB : ∀ p ∈ T, (∀ j, ∀ a ∈ A, p ∉ T₁ j a) → ∀ j, τ j • p.2 j ∈ B := by
    intro p hp h j
    apply closed
    intro x hx
    have := h j x hx
    simp only [T₁, mem_filter, hp, true_and, not_forall, not_not] at this
    obtain ⟨i, e1, rfl⟩ := this
    rw [smul_pair]
    rcases fit p hp i j with e | e
    · left; rw [e, mul_zero]
    · right; rw [e, ← e1]; linear_combination (S i j * S i j) * (hσ i).sq + (hS i j).sq
  set T' := T.filter fun p => ∀ j, ∀ a ∈ A, p ∉ T₁ j a with hT'
  have zeroAt : ∀ p ∈ T', ∀ i j, σ i * τ j ≠ S i j → p.1 i ⬝ᵥ R *ᵥ p.2 j = 0 := by
    intro p hp i j ne
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    rcases fit p hp i j with e | e
    · exact e
    · exfalso
      have h := pairAB _ (memA p hp i) _ (memB p hp hp' j)
      rw [smul_pair, e] at h
      have h' := (hσ i).mul (hτ j)
      rcases h with h | h
      · exact (mul_ne_zero h'.ne_zero (hS i j).ne_zero) h
      · apply ne
        have := hS i j
        linear_combination (S i j) * h - (σ i * τ j) * this.sq
  -- a bad row with a nonzero label
  set T₂ : Fin n → Finset _ := fun i => T'.filter fun p => p.1 i ≠ 0 ∧ n ≤ 32 * #(disRow S σ τ i)
  have c₂ : ∀ i, (#(T₂ i) : ℝ) ≤ E := by
    intro i
    set F : (Fin n → Vec t) → Fin n → Finset (Vec t) := fun x j =>
      (B.image (τ j • ·)).filter fun y => σ i * τ j ≠ S i j → x i ⬝ᵥ R *ᵥ y = 0
    have h := count_pair (T₂ i) (Fintype.piFinset fun i => A.image (σ i • ·))
      (fun p hp => Fintype.mem_piFinset.mpr fun i' => mem_image.mpr
        ⟨_, memA p (mem_filter.mp (mem_filter.mp hp).1).1 i', by
          rw [smul_smul, (hσ i').sq, one_smul]⟩) F
      (fun p hp j => by
        have hp' := (mem_filter.mp hp).1
        refine mem_filter.mpr ⟨mem_image.mpr ⟨_, memB p (mem_filter.mp hp').1 (mem_filter.mp hp').2 j, by
          rw [smul_smul, (hτ j).sq, one_smul]⟩, fun ne => zeroAt p hp' i j ne⟩)
      (c := (#B : ℝ) ^ n * q ^ m) (by positivity) (by
        intro p hp
        obtain ⟨-, nz, big⟩ := mem_filter.mp hp
        obtain ⟨y, hy, hy'⟩ : ∃ y ∈ B, p.1 i ⬝ᵥ R *ᵥ y ≠ 0 := by
          by_contra c; push Not at c; exact nz (left_zero inv spanB c)
        have im : ∀ j, #(B.image (τ j • ·)) = #B := fun j => card_image_of_injective _ (inj_smul (hτ j))
        refine pi_card (F p.1) b1 bK (fun j => (im j) ▸ card_le_card (filter_subset _ _))
          (disRow S σ τ i) (fun j hj => ?_) (by omega)
        rw [← im j]
        refine card_lt_card (filter_ssubset.mpr ⟨_, mem_image_of_mem _ hy, fun c => hy' ?_⟩)
        have c' := c (mem_filter.mp hj).2
        have e := smul_pair R 1 (τ j) (p.1 i) y
        rw [one_smul] at e; rw [e] at c'
        rcases mul_eq_zero.mp c' with c' | c'
        · exact (mul_ne_zero one_ne_zero (hτ j).ne_zero c').elim
        · exact c')
    refine h.trans (le_of_eq ?_)
    rw [Fintype.card_piFinset]
    simp only [card_image_of_injective _ (inj_smul (hσ _))]
    rw [prod_const, card_univ, Fintype.card_fin, hE, ← powAB]; push_cast; ring
  -- a bad column with a nonzero label
  set T₃ : Fin n → Finset _ := fun j => T'.filter fun p => p.2 j ≠ 0 ∧ n ≤ 32 * #(disCol S σ τ j)
  have c₃ : ∀ j, (#(T₃ j) : ℝ) ≤ E := by
    intro j
    set F : (Fin n → Vec t) → Fin n → Finset (Vec t) := fun y i =>
      (A.image (σ i • ·)).filter fun x => σ i * τ j ≠ S i j → x ⬝ᵥ R *ᵥ y j = 0
    have h := count_pair ((T₃ j).map (Equiv.prodComm _ _).toEmbedding) (Fintype.piFinset fun j => B.image (τ j • ·))
      (fun p hp => by
        obtain ⟨p, hq, rfl⟩ := mem_map.mp hp
        have hp' := mem_filter.mp (mem_filter.mp hq).1
        exact Fintype.mem_piFinset.mpr fun j' => mem_image.mpr
          ⟨_, memB p hp'.1 hp'.2 j', by simp [smul_smul, (hτ j').sq]⟩) F
      (fun p hp i => by
        obtain ⟨p, hq, rfl⟩ := mem_map.mp hp
        have hp' := (mem_filter.mp hq).1
        exact mem_filter.mpr ⟨mem_image.mpr ⟨_, memA p (mem_filter.mp hp').1 i, by
          simp [smul_smul, (hσ i).sq]⟩, fun ne => zeroAt p hp' i j ne⟩)
      (c := (#A : ℝ) ^ n * q ^ m) (by positivity) (by
        intro p hp
        obtain ⟨p, hq, rfl⟩ := mem_map.mp hp
        obtain ⟨-, nz, big⟩ := mem_filter.mp hq
        obtain ⟨y, hy, hy'⟩ : ∃ x ∈ A, x ⬝ᵥ R *ᵥ p.2 j ≠ 0 := by
          by_contra c; push Not at c; exact nz (right_zero inv spanA c)
        have im : ∀ j, #(A.image (σ j • ·)) = #A := fun j => card_image_of_injective _ (inj_smul (hσ j))
        refine pi_card (F p.2) a1 aK (fun j => (im j) ▸ card_le_card (filter_subset _ _))
          (disCol S σ τ j) (fun i hi => ?_) (by omega)
        rw [← im i]
        refine card_lt_card (filter_ssubset.mpr ⟨_, mem_image_of_mem _ hy, fun c => hy' ?_⟩)
        have c' := c (mem_filter.mp hi).2
        have e := smul_pair R (σ i) 1 y (p.2 j)
        rw [one_smul] at e; rw [e] at c'
        rcases mul_eq_zero.mp c' with c' | c'
        · exact (mul_ne_zero (hσ i).ne_zero one_ne_zero c').elim
        · exact c')
    rw [card_map] at h
    refine h.trans (le_of_eq ?_)
    rw [Fintype.card_piFinset]
    simp only [card_image_of_injective _ (inj_smul (hτ _))]
    rw [prod_const, card_univ, Fintype.card_fin, hE, ← powAB]; push_cast; ring
  -- many bad rows with zero labels
  set Z : Finset (Fin n) := {i | n ≤ 32 * #(disRow S σ τ i)} with hZ
  set T₄ : Finset _ := T'.filter fun p => n ≤ 32 * #Z ∧ ∀ i ∈ Z, p.1 i = 0
  have a2 : 2 ≤ #A := by
    have z : (0 : Vec t) ∈ A := subA i₀ (mem_image.mpr ⟨0, mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun a => by simp, fun y _ => .inl (by simp)⟩, by simp⟩)
    by_contra c
    have one : A = {0} := by
      obtain ⟨w, hw⟩ := card_eq_one.mp (show #A = 1 by omega)
      rw [hw] at z ⊢; rw [mem_singleton.mp z]
    rw [one, coe_singleton, Submodule.span_zero_singleton] at spanA
    have dim := congrArg (fun U : Submodule ℝ (Vec t) => finrank ℝ U) spanA
    rw [finrank_bot, finrank_top, finrank_fin_fun] at dim; omega
  have c₄ : (#T₄ : ℝ) ≤ E := by
    by_cases many : n ≤ 32 * #Z
    · set L : Fin n → Finset (Vec t) := fun i => if i ∈ Z then {0} else A.image (σ i • ·)
      have h := count_pair T₄ (Fintype.piFinset L)
        (fun p hp => Fintype.mem_piFinset.mpr fun i => by
          obtain ⟨hp, -, z⟩ := mem_filter.mp hp
          simp only [L]; split_ifs with hi
          · rw [z i hi]; simp
          · exact mem_image.mpr ⟨_, memA p (mem_filter.mp hp).1 i, by
              rw [smul_smul, (hσ i).sq, one_smul]⟩)
        (fun x => cols R S s' x) (fun p hp => memCol p (mem_filter.mp (mem_filter.mp hp).1).1)
        (c := (#B : ℝ) ^ n) (by positivity)
        (fun p hp => prodCol p (mem_filter.mp (mem_filter.mp hp).1).1)
      refine h.trans ?_
      rw [Fintype.card_piFinset]; push_cast
      have key := pi_card L a1 aK (m := m) (fun i => by
          simp only [L]; split_ifs
          · simpa using a1
          · rw [card_image_of_injective _ (inj_smul (hσ i))]) Z
        (fun i hi => by simp only [L, if_pos hi, card_singleton]; omega) (by omega)
      calc _ ≤ (#A : ℝ) ^ n * q ^ m * (#B : ℝ) ^ n := mul_le_mul_of_nonneg_right key (by positivity)
        _ = E := by rw [hE, ← powAB]; ring
    · have : T₄ = ∅ := filter_eq_empty_iff.mpr fun p _ h => many h.1
      rw [this]; simpa using E0
  -- everything is covered
  have cover : T ⊆ ((univ ×ˢ A).biUnion fun x => T₁ x.1 x.2) ∪ (univ.biUnion T₂ ∪ (univ.biUnion T₃ ∪ T₄)) := by
    intro p hp
    by_contra c
    simp only [mem_union, mem_biUnion, mem_product, mem_univ, true_and, not_or, not_exists, not_and] at c
    obtain ⟨n1, n2, n3, n4⟩ := c
    have hp' : p ∈ T' := mem_filter.mpr ⟨hp, fun j a ha => n1 (j, a) ha⟩
    obtain ⟨i, j, nz, err⟩ := bad p hp
    have rowz : ∀ i, n ≤ 32 * #(disRow S σ τ i) → p.1 i = 0 := by
      intro i h; by_contra c; exact n2 i (mem_filter.mpr ⟨hp', c, h⟩)
    have colz : ∀ j, n ≤ 32 * #(disCol S σ τ j) → p.2 j = 0 := by
      intro j h; by_contra c; exact n3 j (mem_filter.mpr ⟨hp', c, h⟩)
    have few : 32 * #Z < n := by
      by_contra c
      exact n4 (mem_filter.mpr ⟨hp', by omega, fun i hi => rowz i (mem_filter.mp hi).2⟩)
    have hi : 32 * #(disRow S σ τ i) < n := by
      by_contra c; apply nz; rw [rowz i (by omega), zero_dotProduct]
    have hj : 32 * #(disCol S σ τ j) < n := by
      by_contra c; apply nz; rw [colz j (by omega), mulVec_zero, dotProduct_zero]
    have := agree hS hσ hτ hσ₀ hτ₀ rowmin colmin (least σ τ hσ hτ) (few_dis few) i j hi hj
    exact nz (zeroAt p hp' i j (this ▸ err))
  have h := card_le_card cover
  have h1 : (#T : ℝ) ≤ ∑ x ∈ univ ×ˢ A, (#(T₁ x.1 x.2) : ℝ) + (∑ i, (#(T₂ i) : ℝ) + (∑ j, (#(T₃ j) : ℝ) + #T₄)) := by
    have := (h.trans (card_union_le _ _)).trans (Nat.add_le_add card_biUnion_le
      ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le
        ((card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)))))
    exact_mod_cast this
  have s1 : ∑ x ∈ univ ×ˢ A, (#(T₁ x.1 x.2) : ℝ) ≤ n * K * E := by
    refine (sum_le_card_nsmul _ _ E fun x hx => c₁ x.1 x.2 (mem_product.mp hx).2).trans ?_
    rw [card_product, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast
    have : (#A : ℝ) ≤ K := by exact_mod_cast aK
    gcongr
  have s2 : ∑ i, (#(T₂ i) : ℝ) ≤ n * E := by
    refine (sum_le_card_nsmul _ _ E fun x _ => c₂ x).trans ?_; simp
  have s3 : ∑ i, (#(T₃ i) : ℝ) ≤ n * E := by
    refine (sum_le_card_nsmul _ _ E fun x _ => c₃ x).trans ?_; simp
  have g1 : E ≤ n * E := le_mul_of_one_le_left E0 n1
  have g2 : n * E ≤ n * K * E := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left E0 K1') (by positivity)
  linarith

end BallsSigns
