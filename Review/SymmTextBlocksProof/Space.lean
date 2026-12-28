module

public import Review.SymmTextBlocksProof.Conditional
public import Mathlib.Data.Sym.Card

@[expose] public section

/-! # The linear space of a principal block: rank and dimension -/

noncomputable section
namespace FiniteMath.SymmText
open Finset Matrix Module FiniteMath.SymmCount FiniteMath.SymmBlockRank
open scoped Classical

variable {n : ℕ}

/-- Symmetric matrices (zero diagonal when hollow) whose block at `S` is a multiple of that of `C`. -/
def container (hollow : Bool) (S : Finset (Fin n)) (C : Board n) : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) where
  carrier := {Z | (∀ i j, Z i j = Z j i) ∧ (hollow = true → ∀ i, Z i i = 0) ∧
    ∃ c : ℚ, ∀ i ∈ S, ∀ j ∈ S, Z i j = c * rational C i j}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, 0, fun _ _ _ _ => by simp⟩
  add_mem' := by
    rintro Z Z' ⟨h1, h2, c, h3⟩ ⟨h1', h2', c', h3'⟩
    refine ⟨fun i j => by rw [Matrix.add_apply, Matrix.add_apply, h1, h1'], fun h i => by
      rw [Matrix.add_apply, h2 h, h2' h, add_zero], c + c', fun i hi j hj => by
      rw [Matrix.add_apply, h3 i hi j hj, h3' i hi j hj]; ring⟩
  smul_mem' := by
    rintro q Z ⟨h1, h2, c, h3⟩
    refine ⟨fun i j => by rw [Matrix.smul_apply, Matrix.smul_apply, h1], fun h i => by
      rw [Matrix.smul_apply, h2 h, smul_zero], q * c, fun i hi j hj => by
      rw [Matrix.smul_apply, h3 i hi j hj, smul_eq_mul]; ring⟩

/-- The positions outside the block. -/
def outer (hollow : Bool) (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  univ.filter fun e => e ∉ S.sym2 ∧ (hollow = true → ¬ e.IsDiag)

theorem outer_card (hollow : Bool) {S : Finset (Fin n)} {h : ℕ} (hS : S.card + h = n) :
    (outer hollow S).card = h*S.card + h.choose 2 + if hollow then 0 else h := by
  have tri : ∀ a b : ℕ, (a+b).choose 2 = b.choose 2 + (a*b + a.choose 2) := by
    intro a b
    induction a with
    | zero => simp
    | succ a ih =>
      rw [show a+1+b = (a+b)+1 by ring, Nat.choose_succ_succ' (a+b) 1, Nat.choose_succ_succ' a 1, ih]
      simp; ring
  have step : ∀ a : ℕ, (a+1).choose 2 = a.choose 2 + a := fun a => by
    rw [Nat.choose_succ_succ' a 1, Nat.choose_one_right, add_comm]
  have T : n.choose 2 = S.card.choose 2 + (h*S.card + h.choose 2) := by rw [← tri, add_comm h, hS]
  cases hollow with
  | false =>
    have e : outer false S = univ \ S.sym2 := by ext e; simp [outer]
    have u : (univ : Finset (Sym2 (Fin n))).card = (n+1).choose 2 := by
      rw [← sym2_univ, card_sym2, card_univ, Fintype.card_fin]
    rw [e, card_sdiff_of_subset (subset_univ _), u, card_sym2, step, step, T]
    simp only [Bool.false_eq_true, if_false]
    generalize h*S.card = z
    omega
  | true =>
    have im : ∀ T : Finset (Fin n), T.offDiag.image Sym2.mk.uncurry = T.sym2.filter fun e => ¬ e.IsDiag := by
      intro T
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [mem_image, mem_offDiag, mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff, Prod.exists,
          Function.uncurry_apply_pair, Sym2.eq_iff]
        constructor
        · rintro ⟨a, b, ⟨h1, h2, h3⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨⟨h1, h2⟩, h3⟩
          · exact ⟨⟨h2, h1⟩, fun h => h3 h.symm⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨x, y, ⟨h1, h2, h3⟩, .inl ⟨rfl, rfl⟩⟩
    have e : outer true S = ((univ : Finset (Fin n)).offDiag.image Sym2.mk.uncurry) \
        (S.offDiag.image Sym2.mk.uncurry) := by
      rw [im, im]; ext e; simp only [outer, mem_filter, mem_sdiff, sym2_univ, mem_univ, true_and]; tauto
    rw [e, card_sdiff_of_subset (image_subset_image (offDiag_mono (subset_univ S))), Sym2.card_image_offDiag,
      Sym2.card_image_offDiag, card_univ, Fintype.card_fin]
    rw [T]; simp

/-- Free entries outside the block. -/
def spread (hollow : Bool) (S : Finset (Fin n)) : (outer hollow S → ℚ) →ₗ[ℚ] Matrix (Fin n) (Fin n) ℚ where
  toFun g := Matrix.of fun i j => if h : s(i,j) ∈ outer hollow S then g ⟨_, h⟩ else 0
  map_add' g g' := by ext i j; simp only [of_apply, Matrix.add_apply]; split <;> simp
  map_smul' q g := by ext i j; simp only [of_apply, Matrix.smul_apply]; split <;> simp

theorem spread_inj (hollow : Bool) (S : Finset (Fin n)) : Function.Injective (spread hollow S) := by
  intro g g' h
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    have := congrFun (congrFun h x) y
    simpa [spread, he] using this

theorem spread_range (hollow : Bool) (S : Finset (Fin n)) (Z : Matrix (Fin n) (Fin n) ℚ) :
    Z ∈ LinearMap.range (spread hollow S) ↔ (∀ i j, Z i j = Z j i) ∧ (hollow = true → ∀ i, Z i i = 0) ∧
      ∀ i ∈ S, ∀ j ∈ S, Z i j = 0 := by
  have mem : ∀ i j, s(i,j) ∈ outer hollow S ↔ ¬ (i ∈ S ∧ j ∈ S) ∧ (hollow = true → i ≠ j) := by
    intro i j; simp [outer]; tauto
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨fun i j => ?_, fun h i => ?_, fun i hi j hj => ?_⟩
    · simp only [spread, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Sym2.eq_swap (a := i)]
    · simp only [spread, LinearMap.coe_mk, AddHom.coe_mk, of_apply]
      rw [dif_neg]; rw [mem]; simp [h]
    · simp only [spread, LinearMap.coe_mk, AddHom.coe_mk, of_apply]
      rw [dif_neg]; rw [mem]; simp [hi, hj]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun e => Sym2.lift ⟨fun i j => Z i j, h1⟩ e.1, ?_⟩
    ext i j
    simp only [spread, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Sym2.lift_mk]
    split
    · rfl
    · rename_i h
      rw [mem] at h
      by_cases h' : i ∈ S ∧ j ∈ S
      · exact (h3 i h'.1 j h'.2).symm
      · have : hollow = true ∧ i = j := by tauto
        obtain ⟨a, rfl⟩ := this
        exact (h2 a i).symm

/-- `C` cut down to the block. -/
def cut (S : Finset (Fin n)) (C : Board n) : Matrix (Fin n) (Fin n) ℚ := dg S * rational C * dg S

theorem cut_apply (S : Finset (Fin n)) (C : Board n) (i j : Fin n) :
    cut S C i j = if i ∈ S ∧ j ∈ S then rational C i j else 0 := dg_apply S _ i j

theorem container_eq (hollow : Bool) (S : Finset (Fin n)) (C : Board n) (sC : ∀ i j, C i j = C j i)
    (hC : hollow = true → ∀ i, C i i = false) :
    container hollow S C = LinearMap.range (spread hollow S) ⊔ Submodule.span ℚ {cut S C} := by
  have sym : ∀ i j, cut S C i j = cut S C j i := fun i j => by
    rw [cut_apply, cut_apply]; simp only [and_comm (a := i ∈ S), rational, of_apply, sC i j]
  have dia : hollow = true → ∀ i, cut S C i i = 0 := fun h i => by
    rw [cut_apply]; simp [rational, hC h i]
  apply le_antisymm
  · rintro Z ⟨h1, h2, c, h3⟩
    refine Submodule.mem_sup.2 ⟨Z - c • cut S C, ?_, c • cut S C, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), sub_add_cancel _ _⟩
    refine (spread_range hollow S _).2 ⟨fun i j => ?_, fun h i => ?_, fun i hi j hj => ?_⟩
    · rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, h1, sym]
    · rw [Matrix.sub_apply, Matrix.smul_apply, h2 h, dia h, smul_zero, sub_zero]
    · rw [Matrix.sub_apply, Matrix.smul_apply, h3 i hi j hj, cut_apply, if_pos ⟨hi, hj⟩, smul_eq_mul, sub_self]
  · refine sup_le (fun Z hZ => ?_) ?_
    · obtain ⟨h1, h2, h3⟩ := (spread_range hollow S Z).1 hZ
      exact ⟨h1, h2, 0, fun i hi j hj => by rw [h3 i hi j hj, zero_mul]⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨sym, dia, 1, fun i hi j hj => by rw [cut_apply, if_pos ⟨hi, hj⟩, one_mul]⟩

theorem container_dim (hollow : Bool) {S : Finset (Fin n)} {h : ℕ} (hS : S.card + h = n) (C : Board n)
    (sC : ∀ i j, C i j = C j i) (hC : hollow = true → ∀ i, C i i = false) :
    finrank ℚ (container hollow S C) = h*S.card + h.choose 2 + (if hollow then 0 else h) +
      if ∃ i ∈ S, ∃ j ∈ S, C i j = true then 1 else 0 := by
  have inf : LinearMap.range (spread hollow S) ⊓ Submodule.span ℚ {cut S C} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro Z ⟨h1, h2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h2
    obtain ⟨-, -, h3⟩ := (spread_range hollow S _).1 h1
    ext i j
    rw [Matrix.smul_apply, cut_apply]
    by_cases h : i ∈ S ∧ j ∈ S
    · have := h3 i h.1 j h.2
      rwa [Matrix.smul_apply, cut_apply] at this
    · simp [h]
  have key := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (spread hollow S)) (Submodule.span ℚ {cut S C})
  rw [inf, finrank_bot, add_zero, ← container_eq hollow S C sC hC, LinearMap.finrank_range_of_inj (spread_inj hollow S),
    finrank_fintype_fun_eq_card, Fintype.card_coe, outer_card hollow hS] at key
  rw [key]
  congr 1
  split
  · rename_i h'
    obtain ⟨i, hi, j, hj, e⟩ := h'
    refine finrank_span_singleton fun h0 => ?_
    have := congrFun (congrFun h0 i) j
    rw [cut_apply, if_pos ⟨hi, hj⟩] at this
    simp [rational, e] at this
  · rename_i h'
    have : cut S C = 0 := by
      ext i j
      rw [cut_apply]
      split
      · rename_i h2
        have : C i j ≠ true := fun e => h' ⟨i, h2.1, j, h2.2, e⟩
        simp [rational, this]
      · rfl
    rw [this, Submodule.span_zero_singleton, finrank_bot]

theorem container_rank (hollow : Bool) {S : Finset (Fin n)} {h : ℕ} (hS : S.card + h = n) (C : Board n)
    {Z : Matrix (Fin n) (Fin n) ℚ} (hZ : Z ∈ container hollow S C) :
    Z.rank ≤ 2*h + ((rational C).submatrix (fun i : S => i.1) (fun i : S => i.1)).rank := by
  obtain ⟨-, -, c, h3⟩ := hZ
  have e1 : dg S * Z * dg S = c • cut S C := by
    ext i j
    rw [dg_apply, Matrix.smul_apply, cut_apply]
    split
    · rename_i h; exact h3 i h.1 j h.2
    · simp
  have e2 : dg (univ : Finset (Fin n)) = 1 := by ext i j; simp [dg, Matrix.one_apply, diagonal_apply]
  have g := dg_grow (subset_univ S) Z
  rw [e2, one_mul, mul_one, e1, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin] at g
  have r1 : (c • cut S C).rank ≤ (cut S C).rank := by
    have : c • cut S C = (c • (1 : Matrix (Fin n) (Fin n) ℚ)) * cut S C := by rw [smul_mul, one_mul]
    rw [this]; exact rank_mul_le_right _ _
  have r2 : (cut S C).rank ≤ ((rational C).submatrix (fun i : S => i.1) (fun i : S => i.1)).rank := by
    let A : Matrix (Fin n) S ℚ := Matrix.of fun i s => if i = s.1 then 1 else 0
    have : cut S C = A * (rational C).submatrix (fun i : S => i.1) (fun i : S => i.1) * Aᵀ := by
      ext i j
      rw [cut_apply]
      simp only [Matrix.mul_apply, A, of_apply, transpose_apply, submatrix_apply, ite_mul, one_mul, zero_mul,
        mul_ite, mul_one, mul_zero]
      split
      · rename_i h
        rw [sum_eq_single (⟨j, h.2⟩ : S), if_pos rfl, sum_eq_single (⟨i, h.1⟩ : S), if_pos rfl]
        · intro b _ hb; rw [if_neg]; intro e; exact hb (Subtype.ext e.symm)
        · simp
        · intro b _ hb; rw [if_neg]; intro e; exact hb (Subtype.ext e.symm)
        · simp
      · rename_i h
        symm
        refine sum_eq_zero fun x _ => ?_
        split
        · rename_i hx
          refine sum_eq_zero fun y _ => ?_
          rw [if_neg]; intro e; exact h ⟨e ▸ y.2, hx ▸ x.2⟩
        · rfl
    rw [this]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  omega

end FiniteMath.SymmText
