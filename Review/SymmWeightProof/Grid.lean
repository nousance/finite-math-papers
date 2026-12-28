module

public import Review.SymmWeightProof.Uniform
public import Review.SymmCountEncodingProof.Encode

@[expose] public section

/-! # Product weights on binary words -/

noncomputable section
namespace FiniteMath.SymmWeight
open Finset Module FiniteMath.SymmCount
open scoped Classical

/-- Weights in `[0,1]` for the two values at each position, with sum at most `a`. -/
structure IsGrid {ι : Type} (a : ℝ) (u : ι → Bool → ℝ) : Prop where
  nonneg : ∀ i b, 0 ≤ u i b
  le_one : ∀ i b, u i b ≤ 1
  total : ∀ i, u i true + u i false ≤ a

/-- The product weight of a word. -/
def wgt {ι : Type} [Fintype ι] (u : ι → Bool → ℝ) (x : ι → Bool) : ℝ := ∏ i, u i (x i)

variable {ι : Type} [Fintype ι] {a : ℝ}

theorem IsGrid.wgt_nonneg {u : ι → Bool → ℝ} (h : IsGrid a u) (x : ι → Bool) : 0 ≤ wgt u x :=
  Finset.prod_nonneg fun i _ => h.nonneg i _

theorem IsGrid.wgt_le_one {u : ι → Bool → ℝ} (h : IsGrid a u) (x : ι → Bool) : wgt u x ≤ 1 :=
  prod_le_one₀ (fun i _ => h.nonneg i _) fun i _ => h.le_one i _

theorem sum_prod_bool {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → Bool → ℝ) :
    ∑ c : ι → Bool, ∏ i, v i (c i) = ∏ i, (v i true + v i false) := by
  have := prod_univ_sum (fun _ : ι => (univ : Finset Bool)) (fun i b => v i b)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  exact prod_congr rfl fun i _ => Fintype.sum_bool _

theorem IsGrid.sum_le [DecidableEq ι] {u : ι → Bool → ℝ} (h : IsGrid a u) :
    ∑ x, wgt u x ≤ a^Fintype.card ι := by
  unfold wgt
  rw [sum_prod_bool, ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun i _ => add_nonneg (h.nonneg _ _) (h.nonneg _ _)) fun i _ => h.total i

theorem IsGrid.mass_le [DecidableEq ι] {u : ι → Bool → ℝ} (h : IsGrid a u) (S : Finset (ι → Bool)) :
    mass (wgt u) S ≤ a^Fintype.card ι :=
  (mass_mono h.wgt_nonneg (subset_univ S)).trans h.sum_le

variable {K : Type} [Field K] {s : ℕ}

/-- The bit of a binary entry. -/
def bitOf (x : K) : Bool := decide (x = 1)

/-- Binary points with all differences in `W` weigh at most `a ^ dim W`. -/
theorem affine_mass (a1 : 1 ≤ a) {β : Type} (W : Submodule K (Fin s → K)) (S : Finset β)
    (f : β → Fin s → K) (hf : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y)
    (h01 : ∀ x ∈ S, ∀ i, f x i = 0 ∨ f x i = 1)
    (hW : ∀ x ∈ S, ∀ y ∈ S, f x - f y ∈ W) {v : Fin s → Bool → ℝ} (hv : IsGrid a v) (ω : β → ℝ)
    (hω : ∀ x ∈ S, ω x ≤ wgt v fun i => bitOf (f x i)) : mass ω S ≤ a^finrank K W := by
  have r := rankFn W
  obtain ⟨X, -, h1, h2, -, -⟩ := extend (lrank W) r ∅ ∅ (by simp [r.empty]) (by simp [r.empty])
  rw [empty_union] at h2
  have hX : X.card = finrank K W := by rw [← lrank_univ, ← h1]; simp
  let g : β → ↥X → Bool := fun x i => decide (f x i = 1)
  have gi : ∀ x ∈ S, ∀ y ∈ S, g x = g y → x = y := by
    intro x hx y hy hab
    refine hf x hx y hy (sub_eq_zero.1 (eq_zero_of_full W X h2 _ (hW x hx y hy) ?_))
    intro i hi
    have := congrFun hab ⟨i, hi⟩
    simp only [g, decide_eq_decide] at this
    rw [Pi.sub_apply, sub_eq_zero]
    rcases h01 x hx i with h | h <;> rcases h01 y hy i with h' | h' <;> simp_all
  have step : ∀ x ∈ S, ω x ≤ ∏ i : ↥X, v i (g x i) := by
    intro x hx
    refine (hω x hx).trans ?_
    unfold wgt bitOf
    rw [Finset.prod_coe_sort X (fun i => v i (decide (f x i = 1)))]
    exact prod_le_prod_of_subset_of_le_one₀ (subset_univ X) (fun i _ => hv.nonneg _ _)
      fun i _ _ => hv.le_one _ _
  calc mass ω S ≤ ∑ x ∈ S, ∏ i : ↥X, v i (g x i) := sum_le_sum step
    _ = ∑ c ∈ S.image g, ∏ i : ↥X, v i (c i) := by
        rw [sum_image fun x hx y hy h => gi x hx y hy h]
    _ ≤ ∑ c : ↥X → Bool, ∏ i : ↥X, v i (c i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ =>
          Finset.prod_nonneg fun i _ => hv.nonneg _ _
    _ ≤ a^finrank K W := by
        have := IsGrid.sum_le (u := fun i : ↥X => v i) (a := a)
          ⟨fun i => hv.nonneg _, fun i => hv.le_one _, fun i => hv.total _⟩
        rwa [Fintype.card_coe, hX] at this

/-- Weights on the coordinates in `G`, continued by the constant word. -/
def pad {G : Finset (Fin s)} (u : ↥G → Bool → ℝ) : Fin s → Bool → ℝ :=
  fun i b => if h : i ∈ G then u ⟨i, h⟩ b else if b then 0 else 1

theorem pad_grid (a1 : 1 ≤ a) {G : Finset (Fin s)} {u : ↥G → Bool → ℝ} (hu : IsGrid a u) :
    IsGrid a (pad u) := by
  refine ⟨fun i b => ?_, fun i b => ?_, fun i => ?_⟩ <;> unfold pad <;> by_cases h : i ∈ G
  · rw [dif_pos h]; exact hu.nonneg _ _
  · rw [dif_neg h]; split <;> norm_num
  · rw [dif_pos h]; exact hu.le_one _ _
  · rw [dif_neg h]; split <;> norm_num
  · rw [dif_pos h, dif_pos h]; exact hu.total _
  · rw [dif_neg h, dif_neg h]; simpa using a1

theorem pad_wgt {G : Finset (Fin s)} (u : ↥G → Bool → ℝ) (x : ↥G → Bool) :
    wgt u x = wgt (pad u) fun i => bitOf (spread K x i) := by
  unfold wgt bitOf
  rw [← prod_subset (subset_univ G) (fun i _ hi => by simp [pad, hi, spread]),
    ← prod_coe_sort G]
  refine prod_congr rfl fun i _ => ?_
  simp only [pad, i.2, dite_true, spread]
  cases x i <;> simp

theorem spread_mass (a1 : 1 ≤ a) {G : Finset (Fin s)} {u : ↥G → Bool → ℝ} (hu : IsGrid a u)
    (W : Submodule K (Fin s → K)) (S : Finset (↥G → Bool))
    (hW : ∀ x ∈ S, ∀ y ∈ S, spread K x - spread K y ∈ W) : mass (wgt u) S ≤ a^finrank K W := by
  refine affine_mass a1 W S (spread K) ?_ ?_ hW (pad_grid a1 hu) (wgt u) fun x _ => (pad_wgt u x).le
  · intro x _ y _ h
    funext i
    have := congrFun h i.1
    simp only [spread, i.2, dite_eq_left] at this
    cases ha : x i <;> cases hb : y i <;> simp_all
  · intro x _ i
    unfold spread; split_ifs <;> simp

end FiniteMath.SymmWeight
