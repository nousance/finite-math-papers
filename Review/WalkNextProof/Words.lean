module

public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Review.WalkExtraProof.BlockMax
public import Review.WalkNextProof.Induct

@[expose] public section

/-!
# Pins and signed blocks

A solution space given by pins and signed copies has one free value per block. Its
dimension, the number of its sign vectors and the odds of a lazy return are therefore
products over the blocks.
-/

noncomputable section
namespace FiniteMath.WalkNext

open Finset Module
open scoped Classical
open LazyWalk
open WalkExtra (unit unit_sq unit_ne unit_beq unit_injective)

variable {I N B : Type} [Fintype I]

/-- The real vector x solves A x = b. -/
def Solves (A : Matrix N I ℚ) (b : N → ℝ) (x : I → ℝ) : Prop :=
  ∀ j, ∑ i, (A j i : ℝ) * x i = b j

def signs (x : I → Bit) : I → ℝ := fun i => (sign (x i) : ℝ)

/-- Copies inside each block that is not a pin. -/
def Copies (f : I → Option B) (e : I → Bool) (x : I → ℝ) : Prop :=
  ∀ i j, f i = f j → f i ≠ none → unit (e i) * x i = unit (e j) * x j

def Obeys (f : I → Option B) (e : I → Bool) (x : I → ℝ) : Prop :=
  (∀ i, f i = none → x i = unit (e i)) ∧ Copies f e x

def Fills (f : I → Option B) : Prop := ∀ c, ∃ i, f i = some c

section Sums

variable {D : Type} [Fintype D] [Fintype B] {f : I → Option B}

omit [Fintype I] [Fintype D] [Fintype B] in
/-- One letter per block, copied with the signs e. The pins get their own letter. -/
def word (f : I → Option B) (e : I → Bool) (flip : Bool → D → D) (pin : I → D) (c : B → D) :
    I → D := fun i => (f i).elim (pin i) fun b => flip (e i) (c b)

theorem sum_words (hf : Fills f) (e : I → Bool) (val : D → ℝ) (hv : Function.Injective val)
    (flip : Bool → D → D) (hflip : ∀ s d, val (flip s d) = unit s * val d) (pin : I → D)
    (w : (I → D) → ℝ) :
    ∑ y : I → D, (if (∀ i, f i = none → val (y i) = val (pin i)) ∧
        Copies f e (fun i => val (y i)) then w y else 0) =
      ∑ c : B → D, w (word f e flip pin c) := by
  choose r hr using hf
  have hword (c : B → D) (i : I) (b : B) (h : f i = some b) :
      word f e flip pin c i = flip (e i) (c b) := by simp [word, h]
  rw [← sum_filter]
  symm
  refine sum_bij (fun c _ => word f e flip pin c) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c _
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [word, hi], ?_⟩
    intro i j hij hi
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hi
    change unit (e i) * val (word f e flip pin c i) = unit (e j) * val (word f e flip pin c j)
    rw [hword c i b hb, hword c j b (hij ▸ hb), hflip, hflip, ← mul_assoc, ← mul_assoc,
      unit_sq, unit_sq]
  · intro c _ c' _ h
    funext b
    have h1 := congrArg val (congrFun h (r b))
    rw [hword c _ b (hr b), hword c' _ b (hr b), hflip, hflip] at h1
    exact hv (mul_left_cancel₀ (unit_ne _) h1)
  · intro y hy
    obtain ⟨h1, h2⟩ := (mem_filter.mp hy).2
    refine ⟨fun b => flip (e (r b)) (y (r b)), mem_univ _, ?_⟩
    funext i
    apply hv
    cases hi : f i with
    | none => rw [h1 i hi]; simp [word, hi]
    | some b =>
      rw [hword _ i b hi, hflip, hflip]
      have h3 := h2 (r b) i (by rw [hr, hi]) (by rw [hr]; exact Option.some_ne_none b)
      dsimp only at h3
      rw [h3, ← mul_assoc, unit_sq, one_mul]

end Sums

/-! ### The homogeneous system -/

variable {A : Matrix N I ℚ} {b : N → ℝ} {f : I → Option B} {e : I → Bool}

theorem solves_sub {x y : I → ℝ} (hx : Solves A b x) :
    Solves A 0 y ↔ Solves A b (fun i => x i + y i) := by
  refine forall_congr' fun j => ?_
  simp only [mul_add, sum_add_distrib, hx j, Pi.zero_apply]
  exact ⟨fun h => by rw [h, add_zero], fun h => by linarith⟩

omit [Fintype I] in
theorem obeys_units (f : I → Option B) (e : I → Bool) : Obeys f e (fun i => unit (e i)) :=
  ⟨fun _ _ => rfl, fun i j _ _ => by rw [unit_sq, unit_sq]⟩

theorem kernel_iff (h : ∀ x, Solves A b x ↔ Obeys f e x) (y : I → ℝ) :
    Solves A 0 y ↔ (∀ i, f i = none → y i = 0) ∧ Copies f e y := by
  rw [solves_sub ((h _).mpr (obeys_units f e)), h]
  refine and_congr (forall₂_congr fun i _ => ?_) (forall₄_congr fun i j _ _ => ?_)
  · change unit (e i) + y i = unit (e i) ↔ _
    exact ⟨fun h => by linarith, fun h => by rw [h, add_zero]⟩
  · rw [mul_add, mul_add, unit_sq, unit_sq, add_right_inj]

/-- Copy one value per block, with zero on the pins. -/
def spread (f : I → Option B) (e : I → Bool) : (B → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun c i := (f i).elim 0 fun b => unit (e i) * c b
  map_add' c c' := by ext i; cases h : f i <;> simp [h, mul_add]
  map_smul' a c := by ext i; cases h : f i <;> simp [h, mul_left_comm]

omit [Fintype I] in
theorem spread_apply {i : I} {b : B} (h : f i = some b) (c : B → ℝ) :
    spread f e c i = unit (e i) * c b := by
  change (f i).elim 0 _ = _
  rw [h]; rfl

omit [Fintype I] in
theorem spread_injective (hf : Fills f) : Function.Injective (spread f e) := by
  intro c c' h
  funext b
  obtain ⟨i, hi⟩ := hf b
  have h1 := congrFun h i
  rw [spread_apply hi, spread_apply hi] at h1
  exact mul_left_cancel₀ (unit_ne _) h1

omit [Fintype I] in
theorem spread_range (hf : Fills f) (y : I → ℝ) :
    y ∈ LinearMap.range (spread f e) ↔ (∀ i, f i = none → y i = 0) ∧ Copies f e y := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun i hi => ?_, fun i j hij hi => ?_⟩
    · change (f i).elim 0 _ = _
      rw [hi]; rfl
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hi
      rw [spread_apply hb, spread_apply (hij ▸ hb), ← mul_assoc, ← mul_assoc, unit_sq, unit_sq]
  · rintro ⟨h1, h2⟩
    choose r hr using hf
    refine ⟨fun b => unit (e (r b)) * y (r b), ?_⟩
    funext i
    cases hi : f i with
    | none =>
      change (f i).elim 0 _ = _
      rw [h1 i hi, hi]; rfl
    | some b =>
      rw [spread_apply hi, h2 (r b) i (by rw [hr, hi]) (by rw [hr]; exact Option.some_ne_none b),
        ← mul_assoc, unit_sq, one_mul]

/-! ### Rank over the reals -/

theorem rank_le_of_rows [Fintype N] {K L : Type} [Field K] [Field L]
    (A : Matrix N I K) (C : Matrix N I L)
    (h : ∀ r : ℕ, ∀ g : Fin r → N, LinearIndependent K (fun i => A (g i)) →
      LinearIndependent L (fun i => C (g i))) : A.rank ≤ C.rank := by
  obtain ⟨v, hv, _, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
  choose g hg using hv
  have hA : LinearIndependent K (fun i => A (g i)) := by
    convert hli using 1
    funext i
    exact hg i
  have hC : LinearIndependent L (C.submatrix g id).row := by
    convert h _ g hA using 1
    funext i j
    rfl
  have hsub : (C.submatrix g id).rank = finrank K (Submodule.span K (Set.range A.row)) := by
    simpa only [Fintype.card_fin] using LinearIndependent.rank_matrix (M := C.submatrix g id) hC
  rw [← A.finrank_span_range_row, ← hsub]
  exact C.rank_submatrix_le g id

theorem rank_real [Fintype N] (A : Matrix N I ℚ) : (A.map (algebraMap ℚ ℝ)).rank = A.rank := by
  refine le_antisymm (rank_le_of_rows _ _ fun r g hg => ?_) (rank_le_of_rows _ _ fun r g hg => ?_)
  · exact (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := ℝ) (v := fun i => A (g i))).mp hg
  · exact (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := ℝ) (v := fun i => A (g i))).mpr hg

omit [Fintype I] in
theorem solves_mulVec [Fintype I] (A : Matrix N I ℚ) (b : N → ℝ) (x : I → ℝ) :
    Solves A b x ↔ (A.map (algebraMap ℚ ℝ)).mulVec x = b := by
  rw [funext_iff]
  rfl

theorem kernel_dim [Fintype N] (A : Matrix N I ℚ) :
    finrank ℝ (LinearMap.ker (A.map (algebraMap ℚ ℝ)).mulVecLin) + A.rank = Fintype.card I := by
  have h := (A.map (algebraMap ℚ ℝ)).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, rank_real, finrank_fintype_fun_eq_card] at h
  omega

/-- The rank is the number of coordinates minus the number of blocks. -/
theorem rank_blocks [Fintype N] [Fintype B] (hf : Fills f)
    (h : ∀ x, Solves A b x ↔ Obeys f e x) : Fintype.card B + A.rank = Fintype.card I := by
  rw [← kernel_dim A]
  congr 1
  have hk : LinearMap.ker (A.map (algebraMap ℚ ℝ)).mulVecLin = LinearMap.range (spread f e) := by
    ext y
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← solves_mulVec, kernel_iff h,
      spread_range hf]
  rw [hk, LinearMap.finrank_range_of_inj (spread_injective hf), finrank_fintype_fun_eq_card]

/-! ### Masses of a system of blocks -/

/-- The fair mass with a real target. -/
def fairMass (A : Matrix N I ℚ) (b : N → ℝ) : ℝ :=
  (∑ x : I → Bit, if Solves A b (signs x) then (1 : ℝ) else 0) / 2 ^ Fintype.card I

theorem solves_cast (A : Matrix N I ℚ) (b : N → ℚ) (x : I → ℤ) :
    Solves A (fun j => (b j : ℝ)) (fun i => (x i : ℝ)) ↔ A.mulVec (fun i => (x i : ℚ)) = b := by
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact_mod_cast Iff.rfl

theorem fairMass_cast (A : Matrix N I ℚ) (b : N → ℚ) :
    fairMass A (fun j => (b j : ℝ)) = signMass A b := by
  rw [fairMass, signMass]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have h : Solves A (fun j => (b j : ℝ)) (signs x) ↔ _ := solves_cast A b fun i => sign (x i)
  simp only [h]

theorem sign_flip (s : Bool) (x : Bit) :
    (sign (Merge.mate s x) : ℝ) = unit s * (sign x : ℝ) := by
  have h := Merge.mate_sign s x
  have h2 : ((Merge.direction s : ℚ) : ℝ) = unit s := by
    cases s <;> simp [Merge.direction, unit]
  rw [← h2]
  exact_mod_cast h

theorem sign_injective : Function.Injective (fun x : Bit => (sign x : ℝ)) := by
  intro x y h
  have h : (sign x : ℝ) = sign y := h
  have : sign x = sign y := by exact_mod_cast h
  exact WalkMore.sign_injective this

/-- One solution in 2^rank among the sign vectors. -/
theorem fair_blocks [Fintype N] [Fintype B] (hf : Fills f)
    (h : ∀ x, Solves A b x ↔ Obeys f e x) : 2^A.rank * fairMass A b = 1 := by
  let pin : I → Bit := fun i => if e i then 1 else 0
  have hpin (i : I) : (sign (pin i) : ℝ) = unit (e i) := by
    have h0 : sign 0 = -1 := by decide
    have h1 : sign 1 = 1 := by decide
    cases h : e i <;> simp [pin, h, h0, h1, unit]
  have hs := sum_words hf e (fun x : Bit => (sign x : ℝ)) sign_injective Merge.mate sign_flip
    pin (fun _ => 1)
  simp only [hpin, sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun] at hs
  have hc : (Fintype.card Bit : ℝ) = 2 := by exact_mod_cast ZMod.card 2
  push_cast at hs
  rw [hc] at hs
  have hm : fairMass A b = 2^Fintype.card B / 2^Fintype.card I := by
    rw [fairMass, ← hs]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    simp only [h, Obeys]
    rfl
  rw [hm, ← rank_blocks hf h, pow_add]
  field_simp

theorem jump_flip (s : Bool) (t : Step) :
    (jump (t.map (Merge.mate s)) : ℝ) = unit s * (jump t : ℝ) := by
  cases t with
  | none => simp [jump]
  | some x => exact sign_flip s x

theorem step_injective : Function.Injective jump := by decide

theorem jump_injective : Function.Injective (fun t : Step => (jump t : ℝ)) := by
  intro x y h
  have h : (jump x : ℝ) = jump y := h
  have h : jump x = jump y := by exact_mod_cast h
  exact step_injective h

/-- The odds of a return are a product over the blocks. -/
theorem odds_blocks [Fintype B] (hf : Fills f) (h : ∀ x, Solves A b x ↔ Obeys f e x)
    (u : I → ℝ) : oddsW u A.col = ∏ c, (1 + 2 * fib u f (some c)) := by
  have hs := sum_words hf e (fun t : Step => (jump t : ℝ)) jump_injective
    (fun s t => t.map (Merge.mate s)) jump_flip (fun _ => none) (fun y => ∏ i, odd (u i) (y i))
  have hstep (y : I → Step) : stepSum A.col y = 0 ↔
      (∀ i, f i = none → (jump (y i) : ℝ) = 0) ∧ Copies f e (fun i => (jump (y i) : ℝ)) := by
    rw [stepSum_col, ← kernel_iff h, ← solves_cast A 0 fun i => jump (y i)]
    simp only [Pi.zero_apply, Rat.cast_zero]
    rfl
  calc
    _ = ∑ c : B → Step, ∏ b, ∏ i, if f i = some b then odd (u i) (c b) else 1 := by
      rw [oddsW]
      simp only [hstep, mul_ite, mul_one, mul_zero]
      have hj : (jump none : ℝ) = 0 := by simp [jump]
      simp only [hj] at hs
      refine hs.trans ?_
      refine sum_congr rfl fun c _ => ?_
      rw [prod_comm]
      refine prod_congr rfl fun i _ => ?_
      cases hi : f i with
      | none => simp [word, hi, odd]
      | some b =>
        have : odd (u i) ((c b).map (Merge.mate (e i))) = odd (u i) (c b) := by
          cases c b <;> rfl
        simp [word, hi, this]
    _ = _ := by
      rw [← Fintype.prod_sum fun b t => ∏ i, if f i = some b then odd (u i) t else 1]
      refine prod_congr rfl fun b _ => ?_
      rw [Fintype.sum_option, sum_bits]
      simp only [odd, fib, ite_self, prod_const_one]
      ring_nf

end FiniteMath.WalkNext
