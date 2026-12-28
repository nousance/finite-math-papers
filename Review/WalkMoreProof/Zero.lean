module

public import FiniteMath.LazyWalk.LazyBase
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting sign solutions with a column basis

The signs off a column basis determine a sign solution. At p = 0 the comparison is
therefore an equality exactly when every choice of these signs extends.
-/

noncomputable section
namespace FiniteMath.WalkMore

open Finset
open scoped Classical
open LazyWalk (Bit Step sign jump weight lazyMass)

variable {I N : Type} [Fintype I]

def Solves (A : Matrix N I ℚ) (b : N → ℝ) (x : I → Bit) : Prop :=
  ∀ j, ((∑ i, A j i * sign (x i) : ℚ) : ℝ) = b j

def signMass (A : Matrix N I ℚ) (b : N → ℝ) : ℝ :=
  (Fintype.card {x : I → Bit // Solves A b x} : ℝ) / 2 ^ Fintype.card I

def ColumnBasis (A : Matrix N I ℚ) (B : Finset I) : Prop :=
  LinearIndependent ℚ (fun i : B => A.col i) ∧ ∀ j, A.col j ∈ Submodule.span ℚ (A.col '' B)

def Extends (A : Matrix N I ℚ) (b : N → ℝ) (B : Finset I) : Prop :=
  ∀ x : I → Bit, ∃ y : I → Bit, (∀ i, i ∉ B → y i = x i) ∧ Solves A b y

theorem sign_injective : Function.Injective sign := by decide

theorem basis_exists (A : Matrix N I ℚ) : ∃ B, ColumnBasis A B := by
  obtain ⟨b, -, -, hs, hb⟩ := exists_linearIndepOn_extension (K := ℚ) (v := A.col)
    (linearIndepOn_empty ℚ A.col) (Set.empty_subset (Set.univ : Set I))
  refine ⟨b.toFinset, ?_, fun j => ?_⟩
  · have h : LinearIndepOn ℚ A.col (b.toFinset : Set I) := by rwa [Set.coe_toFinset]
    exact h
  · rw [Set.coe_toFinset]
    exact hs ⟨j, Set.mem_univ j, rfl⟩

omit [Fintype I] in
theorem basis_card {A : Matrix N I ℚ} {B : Finset I} (h : ColumnBasis A B) :
    B.card = A.rank := by
  have hspan : Submodule.span ℚ (Set.range A.col) =
      Submodule.span ℚ (Set.range fun i : B => A.col i) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨j, rfl⟩
      have hr : (Set.range fun i : B => A.col i) = A.col '' B := by
        ext v; simp
      rw [hr]
      exact h.2 j
    · rintro _ ⟨i, rfl⟩
      exact ⟨i, rfl⟩
  rw [← Matrix.finrank_span_range_col, hspan, finrank_span_eq_card h.1, Fintype.card_coe]

theorem determined {A : Matrix N I ℚ} {b : N → ℝ} {B : Finset I} (h : ColumnBasis A B)
    {x y : I → Bit} (hx : Solves A b x) (hy : Solves A b y) (off : ∀ i, i ∉ B → x i = y i) :
    x = y := by
  have hz : ∑ i : B, ((sign (x i) : ℚ) - sign (y i)) • A.col i = 0 := by
    funext j
    have h1 : (∑ i, A j i * sign (x i) : ℚ) = ∑ i, A j i * sign (y i) := by
      exact_mod_cast (hx j).trans (hy j).symm
    have h2 : ∑ i, A j i * ((sign (x i) : ℚ) - sign (y i)) = 0 := by
      simp only [mul_sub, sum_sub_distrib]
      exact sub_eq_zero.mpr h1
    rw [← sum_subset (subset_univ B) (fun i _ hi => by rw [off i hi]; ring)] at h2
    rw [Finset.sum_apply, Pi.zero_apply, ← h2, ← sum_coe_sort B]
    exact sum_congr rfl fun i _ => mul_comm _ _
  funext i
  by_cases hi : i ∈ B
  · have := Fintype.linearIndependent_iff.mp h.1 _ hz ⟨i, hi⟩
    exact sign_injective (by exact_mod_cast sub_eq_zero.mp this)
  · exact off i hi

/-- The signs of a solution off B. -/
def outside (A : Matrix N I ℚ) (b : N → ℝ) (B : Finset I) :
    {x : I → Bit // Solves A b x} → ({i // i ∉ B} → Bit) := fun x i => x.1 i

theorem outside_injective {A : Matrix N I ℚ} (b : N → ℝ) {B : Finset I} (h : ColumnBasis A B) :
    Function.Injective (outside A b B) := fun x y hxy =>
  Subtype.ext (determined h x.2 y.2 fun i hi => congrFun hxy ⟨i, hi⟩)

theorem outside_card {A : Matrix N I ℚ} {B : Finset I} (h : ColumnBasis A B) :
    Fintype.card ({i // i ∉ B} → Bit) = 2 ^ (Fintype.card I - A.rank) := by
  rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe, basis_card h]
  rfl

theorem solutions_le (A : Matrix N I ℚ) (b : N → ℝ) :
    Fintype.card {x : I → Bit // Solves A b x} ≤ 2 ^ (Fintype.card I - A.rank) := by
  obtain ⟨B, h⟩ := basis_exists A
  exact (Fintype.card_le_of_injective _ (outside_injective b h)).trans_eq (outside_card h)

theorem extends_iff {A : Matrix N I ℚ} (b : N → ℝ) {B : Finset I} (h : ColumnBasis A B) :
    Extends A b B ↔
      Fintype.card {x : I → Bit // Solves A b x} = 2 ^ (Fintype.card I - A.rank) := by
  rw [← outside_card h]
  constructor
  · intro ext
    refine Fintype.card_of_bijective ⟨outside_injective b h, fun z => ?_⟩
    obtain ⟨y, hy, hs⟩ := ext fun i => if hi : i ∈ B then 0 else z ⟨i, hi⟩
    exact ⟨⟨y, hs⟩, funext fun i => (hy i i.2).trans (dite_eq_right i.2)⟩
  · intro hc x
    obtain ⟨y, hy⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨outside_injective b h, hc⟩).2 fun i => x i
    exact ⟨y.1, fun i hi => congrFun hy ⟨i, hi⟩, y.2⟩

theorem lazy_zero (A : Matrix N I ℚ) : lazyMass 0 A = 1 := by
  rw [lazyMass, sum_eq_single (fun _ => none)]
  · have : A.mulVec (fun _ : I => ((jump none : ℤ) : ℚ)) = 0 := by
      have : (fun _ : I => ((jump none : ℤ) : ℚ)) = 0 := by funext i; simp [jump]
      rw [this, Matrix.mulVec_zero]
    simp [weight, this]
  · intro y _ hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have : weight 0 (y i) = 0 := by
      cases h : y i with
      | none => exact absurd h hi
      | some x => rfl
    rw [prod_eq_zero (mem_univ i) this, zero_mul]
  · exact fun h => absurd (mem_univ _) h

theorem half_pow (A : Matrix N I ℚ) :
    ((1:ℝ)/2) ^ A.rank * 2 ^ Fintype.card I = 2 ^ (Fintype.card I - A.rank) := by
  have h : A.rank ≤ Fintype.card I := A.rank_le_card_width
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  rw [hd, Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow]
  norm_num

theorem signMass_le_half (A : Matrix N I ℚ) (b : N → ℝ) : signMass A b ≤ (1/2) ^ A.rank := by
  rw [signMass, div_le_iff₀ (by positivity), half_pow]
  exact_mod_cast solutions_le A b

theorem equality_count (A : Matrix N I ℚ) (b : N → ℝ) :
    (2:ℝ) ^ A.rank * signMass A b = 1 ↔
      Fintype.card {x : I → Bit // Solves A b x} = 2 ^ (Fintype.card I - A.rank) := by
  have h2 : (2:ℝ) ^ A.rank * (1/2) ^ A.rank = 1 := by rw [← mul_pow]; norm_num
  have hp : (0:ℝ) < 2 ^ A.rank := by positivity
  have hn : (0:ℝ) < 2 ^ Fintype.card I := by positivity
  rw [← h2, mul_right_inj' hp.ne', signMass, div_eq_iff hn.ne', half_pow]
  exact_mod_cast Iff.rfl

end FiniteMath.WalkMore
