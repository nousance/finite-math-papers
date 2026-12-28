module

public import Review.LawProperProof.Explicit

/-! The experiment gives each table its probability times the number of its
patterns, divided by the expected number. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Finset Matrix JSS.Moving JSS.Sparse
open scoped Classical

variable {α : Type} [LinearOrder α] [Fintype α]
variable {ι : Type} [Fintype ι] {F : Type*} [Field F] {a : ι → F} {w : ι → ℝ} {k m n : ℕ}

/-- The product of the masses of the prescribed multiples of `y`. -/
def partners (a : ι → F) (w : ι → ℝ) (h : α → Option (ratios a)) (y : F) : ℝ :=
  ∏ l, (h l).elim 1 (fun g => atom a w ((g:F) * y))

/-- The density of one entry, given the others in its column. -/
def entry (a : ι → F) (w : ι → ℝ) (f : Row α a) (x : α → ι) (i : α) : ℝ :=
  match f i with
  | none => w (x i) * partners a w (copies f i) (a (x i)) / blockMass a w (copies f i)
  | some none => if a (x i) = 0 then 1 else 0
  | some (some (r,g)) => if a (x i) = (g:F) * a (x r) then 1 else 0

theorem partners_nonneg (hw : ∀ i, 0 ≤ w i) (h : α → Option (ratios a)) (y : F) :
    0 ≤ partners a w h y := by
  refine prod_nonneg fun l _ => ?_
  rcases h l with _ | g
  · exact zero_le_one
  · exact atom_nonneg hw _

theorem entry_factor (hw : ∀ i, 0 ≤ w i) (f : Row α a) (x : α → ι) (i : α) :
    entry a w f x i * factor (atom a w 0) (blockMass a w) f i =
      match f i with
      | none => w (x i) * partners a w (copies f i) (a (x i))
      | some none => if a (x i) = 0 then atom a w 0 else 0
      | some (some (r,g)) => if a (x i) = (g:F) * a (x r) then 1 else 0 := by
  unfold entry factor
  rcases f i with _ | _ | ⟨r,g⟩
  · dsimp only
    by_cases h0 : blockMass a w (copies f i) = 0
    · have hall : ∀ y ∈ (univ : Finset ι), w y * partners a w (copies f i) (a y) = 0 :=
        (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hw y) (partners_nonneg hw _ _)).mp h0
      rw [hall _ (mem_univ _),h0]
      simp
    · exact div_mul_cancel₀ _ h0
  · dsimp only
    split <;> simp
  · dsimp only
    rw [mul_one]

/-- One column. -/
theorem column_density (hw : ∀ i, 0 ≤ w i) (ha : Function.Injective a) {f : Row α a}
    (hf : Admissible univ f) (x : α → ι) :
    (∏ i, entry a w f x i) * colMass a w f = if Sat f (fun i => a (x i)) then ∏ i, w (x i) else 0 := by
  rw [colMass_eq hf,← prod_mul_distrib]
  simp_rw [entry_factor hw f x]
  split
  · rename_i hsat
    have step (i : α) : (match f i with
        | none => w (x i) * partners a w (copies f i) (a (x i))
        | some none => if a (x i) = 0 then atom a w 0 else 0
        | some (some (r,g)) => if a (x i) = (g:F) * a (x r) then 1 else 0) =
        (match f i with | some (some _) => 1 | _ => w (x i)) *
          ∏ l, (copies f i l).elim 1 (fun _ => w (x l)) := by
      have nocopy (hne : f i ≠ none) (l : α) : copies f i l = none := by
        rw [Option.eq_none_iff_forall_ne_some]
        intro g hg
        exact hne (hf.2 l i g (copies_eq_some.mp hg)).2.2
      rcases e : f i with _ | _ | ⟨r,g⟩
      · dsimp only
        congr 1
        apply prod_congr rfl
        intro l _
        rcases hc : copies f i l with _ | g
        · rfl
        · have := (hsat l).2 i g (copies_eq_some.mp hc)
          simp only [Option.elim]
          rw [← this,atom_letter ha]
      · have h0 := (hsat i).1 e
        have hc := nocopy (by simp [e])
        dsimp only
        rw [ite_eq_left h0,← h0,atom_letter ha]
        simp [hc]
      · have h0 := (hsat i).2 r g e
        have hc := nocopy (by simp [e])
        dsimp only
        rw [ite_eq_left h0]
        simp [hc]
    simp_rw [step]
    rw [prod_mul_distrib,prod_comm,← prod_mul_distrib]
    apply prod_congr rfl
    intro l _
    rcases e : f l with _ | _ | ⟨r,g⟩
    · have : ∀ i, copies f i l = none := fun i => by simp [copies,e]
      simp [this]
    · have : ∀ i, copies f i l = none := fun i => by simp [copies,e]
      simp [this]
    · rw [prod_eq_single r]
      · simp [copies,e]
      · intro i _ hi
        simp [copies,e,hi.symm]
      · simp
  · rename_i hsat
    unfold Sat at hsat
    push Not at hsat
    obtain ⟨i,hi⟩ := hsat
    apply prod_eq_zero (mem_univ i)
    rcases e : f i with _ | _ | ⟨r,g⟩
    · exact absurd (hi (fun h => by simp [e] at h)) (by simp [e])
    · by_cases h0 : a (x i) = 0
      · obtain ⟨r,g,h1,_⟩ := hi (fun _ => h0)
        simp [e] at h1
      · simp [h0]
    · obtain ⟨r',g',h1,h2⟩ := hi (fun h => by simp [e] at h)
      rw [e] at h1
      simp only [Option.some.injEq,Prod.mk.injEq] at h1
      obtain ⟨rfl,rfl⟩ := h1
      simp [h2]

def fill (a : ι → F) (w : ι → ℝ) (f : Row (Fin m) a) (X : Matrix (Fin m) (Fin n) ι) : ℝ :=
  ∏ i, ∏ j, entry a w f (fun l => X l j) i

theorem fill_density (hw : ∀ i, 0 ≤ w i) (ha : Function.Injective a) {f : Row (Fin m) a}
    (hf : Admissible univ f) (X : Matrix (Fin m) (Fin n) ι) :
    mass w (fun Y : Matrix (Fin m) (Fin n) ι => Hit f Y) * fill a w f X =
      if Hit f X then weight w X else 0 := by
  rw [hit_mass,mul_comm]
  unfold fill
  rw [prod_comm]
  have : colMass a w f ^ n = ∏ _j : Fin n, colMass a w f := by simp
  rw [this,← prod_mul_distrib]
  simp_rw [fun j : Fin n => column_density hw ha hf (fun l => X l j)]
  rw [Fintype.prod_ite_zero]
  unfold Hit weight
  split
  · exact prod_comm
  · rfl

def sampleRows (a : ι → F) (w : ι → ℝ) (k : ℕ) (X : Matrix (Fin m) (Fin n) ι) : ℝ :=
  ∑ f : PatternSet a m k, mass w (fun Y : Matrix (Fin m) (Fin n) ι => Hit f.val Y) /
    (∑ f' : PatternSet a m k, mass w (fun Y : Matrix (Fin m) (Fin n) ι => Hit f'.val Y)) * fill a w f.val X

theorem sampleRows_eq (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (ha : Function.Injective a)
    (X : Matrix (Fin m) (Fin n) ι) :
    sampleRows a w k X = weight w X * rowTally a k X / expected a w k m n := by
  unfold sampleRows
  rw [expected_eq hs a k m n]
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div]
  congr 1
  unfold rowTally tally
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  rw [fill_density hw ha (mem_patterns.mp f.property).1]
  simp

theorem sampleSquare_eq (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (ha : Function.Injective a)
    (X : Matrix (Fin n) (Fin n) ι) :
    1/2 * sampleRows a w k X + 1/2 * sampleRows a w k Xᵀ =
      weight w X * bothTally a k X / (2 * expected a w k n n) := by
  rw [sampleRows_eq hw hs ha,sampleRows_eq hw hs ha]
  have h1 : weight w Xᵀ = weight w X := prod_comm
  have h2 : bothTally a k X = rowTally a k X + rowTally a k Xᵀ := by
    unfold bothTally rowTally tally
    rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
    rfl
  rw [h1,h2]
  ring

/-- Replace the conditional law by the tally. -/
theorem distance_le {Ω : Type} [Fintype Ω] {v N : Ω → ℝ} (hv : ∀ x, 0 ≤ v x) {E : Ω → Prop} {B : ℝ}
    (hB : 0 < B) (hN : ∑ x, v x * N x = B) :
    (∑ x, |(if E x then v x else 0) / (∑ y, if E y then v y else 0) - v x * N x / B|) / 2 ≤
      spread v N E / B := by
  let P := ∑ y, if E y then v y else 0
  have hP : 0 ≤ P := sum_nonneg fun x _ => ite_nonneg (hv x) le_rfl
  have hdiff : |P - B| ≤ spread v N E := by
    have : P - B = -∑ x, v x * (N x - if E x then 1 else 0) := by
      rw [← hN]
      simp only [P,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero]
      ring
    rw [this,abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact sum_congr rfl fun x _ => by rw [abs_mul,abs_of_nonneg (hv x)]
  have point (x : Ω) : |(if E x then v x else 0) / P - v x * N x / B| ≤
      (if E x then v x else 0) * |P⁻¹ - B⁻¹| + v x * |N x - if E x then 1 else 0| / B := by
    have e : (if E x then v x else 0) / P - v x * N x / B =
        (if E x then v x else 0) * (P⁻¹ - B⁻¹) + -(v x * (N x - if E x then 1 else 0) / B) := by
      split <;> ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (ite_nonneg (hv x) le_rfl)]
    · rw [abs_neg,abs_div,abs_mul,abs_of_nonneg (hv x),abs_of_pos hB]
  have hsum := sum_le_sum fun x (_ : x ∈ univ) => point x
  rw [sum_add_distrib,← sum_mul,← sum_div] at hsum
  change _ ≤ P * |P⁻¹ - B⁻¹| + spread v N E / B at hsum
  have hsmall : P * |P⁻¹ - B⁻¹| ≤ spread v N E / B := by
    rcases hP.eq_or_lt with h0 | h0
    · rw [← h0,zero_mul]
      exact div_nonneg (spread_nonneg hv N E) hB.le
    · have : P⁻¹ - B⁻¹ = (B - P) / (P * B) := by field_simp
      rw [this,abs_div,abs_of_pos (mul_pos h0 hB),abs_sub_comm]
      rw [show P * (|P - B| / (P * B)) = |P - B| / B by field_simp]
      exact div_le_div_of_nonneg_right hdiff hB.le
  change (∑ x, |(if E x then v x else 0) / P - v x * N x / B|) / 2 ≤ _
  linarith

theorem tally_mean {Ω : Type} {L : Type*} [Fintype Ω] [Fintype L] (v : Ω → ℝ) (E : L → Ω → Prop) :
    ∑ x, v x * tally E x = ∑ l, ∑ x, if E l x then v x else 0 := by
  unfold tally
  simp_rw [mul_sum]
  rw [sum_comm]
  simp only [mul_ite,mul_one,mul_zero]

theorem rowTally_mean (hs : ∑ i, w i = 1) (a : ι → F) (k m n : ℕ) :
    ∑ X : Matrix (Fin m) (Fin n) ι, weight w X * rowTally a k X = expected a w k m n := by
  rw [← expected_eq hs a k m n]
  exact tally_mean (weight w) (fun f : PatternSet a m k => fun X : Matrix (Fin m) (Fin n) ι => Hit f.val X)

theorem bothTally_mean (hs : ∑ i, w i = 1) (a : ι → F) (k n : ℕ) :
    ∑ X : Matrix (Fin n) (Fin n) ι, weight w X * bothTally a k X = 2 * expected a w k n n := by
  have h := tally_mean (weight w) (fun l : Bool × PatternSet a n k => sideHit l)
  refine h.trans ?_
  change (∑ l : Bool × PatternSet a n k, mass w (sideHit l)) = 2 * expected a w k n n
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← expected_eq hs a k n n,two_mul]
  congr 1
  exact sum_congr rfl fun f _ => mass_transpose (w := w)
    (fun X : Matrix (Fin n) (Fin n) ι => Hit f.val X)

end JSS.Proper
