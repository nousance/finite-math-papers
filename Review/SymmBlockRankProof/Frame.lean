module

public import Review.SymmBlockRankProof.Adapted
public import Review.SymmBlockProof.Statements

@[expose] public section

/-! # Frames: spaces with an identity block over a signed coordinate matrix -/

noncomputable section
namespace FiniteMath.SymmBlockRank
open Finset Module Matrix FiniteMath.SymmCount
open scoped Classical

variable {s : ℕ}

/-- Identity positions, target rows and signs. -/
abbrev Frame (s : ℕ) := (Fin s → Bool) × (Fin s → Fin s) × (Fin s → Fin 3)

def sg (k : Fin 3) : ℚ := if k = 0 then 0 else if k = 1 then 1 else -1

theorem sg_cases (k : Fin 3) : sg k = 0 ∨ sg k = 1 ∨ sg k = -1 := by
  unfold sg; split_ifs <;> simp

/-- The signed part `B₀`, as an `s × s` matrix. -/
def off (f : Frame s) : Matrix (Fin s) (Fin s) ℚ :=
  Matrix.of fun r c => if f.1 c = true ∧ f.1 r = false ∧ r = f.2.1 c then sg (f.2.2 c) else 0

/-- The projection to the identity positions. -/
def pr (f : Frame s) : Matrix (Fin s) (Fin s) ℚ := diagonal fun c => if f.1 c then 1 else 0

/-- `E = (I; B₀)`, padded by zero columns. -/
def mat (f : Frame s) : Matrix (Fin s) (Fin s) ℚ := pr f + off f

def inside (f : Frame s) : Finset (Fin s) := univ.filter fun c => f.1 c = true

/-- The nonzero rows of `B₀`. -/
def hubs (f : Frame s) : Finset (Fin s) := univ.filter fun r => ∃ c, off f r c ≠ 0

def space (f : Frame s) : Submodule ℚ (Fin s → ℚ) := LinearMap.range (mat f).mulVecLin

theorem frame_card (s : ℕ) : Fintype.card (Frame s) = (6*s)^s := by
  simp only [Frame, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← mul_pow, ← mul_pow]; congr 1; ring

theorem pr_mul_off (f : Frame s) : pr f * off f = 0 := by
  ext r c
  rw [pr, diagonal_mul]
  simp only [off, of_apply, zero_apply]
  by_cases h2 : f.1 c = true ∧ f.1 r = false ∧ r = f.2.1 c
  · rw [h2.2.1]; simp
  · rw [if_neg h2, mul_zero]; rfl

theorem off_mul_pr (f : Frame s) : off f * pr f = off f := by
  ext r c
  rw [pr, mul_diagonal]
  simp only [off, of_apply]
  split_ifs with h1 h2 <;> simp_all

theorem pr_mul_pr (f : Frame s) : pr f * pr f = pr f := by
  rw [pr, diagonal_mul_diagonal]; congr 1; ext c; split_ifs <;> simp

theorem off_mul_off (f : Frame s) : off f * off f = 0 := by
  rw [← off_mul_pr f, Matrix.mul_assoc, ← Matrix.mul_assoc (pr f), pr_mul_off, Matrix.zero_mul, Matrix.mul_zero]

theorem pr_transpose (f : Frame s) : (pr f)ᵀ = pr f := by rw [pr, diagonal_transpose]

theorem mat_eq (f : Frame s) : mat f = (1 + off f) * pr f := by
  rw [Matrix.add_mul, Matrix.one_mul, off_mul_pr, mat]

theorem pr_mul_mat (f : Frame s) : pr f * mat f = pr f := by
  rw [mat, Matrix.mul_add, pr_mul_pr, pr_mul_off, add_zero]

theorem mat_mul_pr (f : Frame s) : mat f * pr f = mat f := by
  rw [mat, Matrix.add_mul, pr_mul_pr, off_mul_pr]

theorem pr_rank (f : Frame s) : (pr f).rank = (inside f).card := by
  rw [pr, rank_diagonal, Fintype.card_subtype, inside]
  congr 1; ext c; simp

theorem mat_rank (f : Frame s) : (mat f).rank = (inside f).card := by
  refine le_antisymm ?_ ?_
  · rw [← pr_rank, ← mat_mul_pr]; exact rank_mul_le_right _ _
  · rw [← pr_rank, ← pr_mul_mat]; exact rank_mul_le_right _ _

theorem space_finrank (f : Frame s) : finrank ℚ (space f) = (inside f).card := by
  rw [space, finrank_range_mulVecLin, mat_rank]

theorem off_rank (f : Frame s) : (off f).rank ≤ (hubs f).card := by
  refine rank_le_card_of_support_subset _ _ fun r hr => ?_
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hr
  exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, c, hc⟩)

/-- The entries of a product `E₁ᵀ U E₂` are integers between `-4` and `4`. -/
def alphabet : Finset ℚ := (Finset.Icc (-4:ℤ) 4).image (Int.cast : ℤ → ℚ)

theorem alphabet_card : alphabet.card ≤ 9 := card_image_le.trans (by simp)

theorem mat_col (f : Frame s) (c : Fin s) (v : Fin s → ℚ) :
    ∃ e : Fin 3, ∃ d : ℤ, (d = 0 ∨ d = 1) ∧
      ∑ r, mat f r c * v r = d * v c + sg e * v (f.2.1 c) := by
  by_cases h : f.1 c = true
  · by_cases h2 : f.1 (f.2.1 c) = false
    · refine ⟨f.2.2 c, 1, Or.inr rfl, ?_⟩
      have : ∀ r, mat f r c * v r = (if r = c then v c else 0) + if r = f.2.1 c then sg (f.2.2 c) * v (f.2.1 c) else 0 := by
        intro r
        simp only [mat, add_apply, pr, off, of_apply, diagonal_apply, h, true_and]
        by_cases a : r = c <;> by_cases b : r = f.2.1 c <;> simp_all
      rw [sum_congr rfl fun r _ => this r, sum_add_distrib]; simp
    · refine ⟨0, 1, Or.inr rfl, ?_⟩
      have : ∀ r, mat f r c * v r = (if r = c then v c else 0) := by
        intro r
        simp only [mat, add_apply, pr, off, of_apply, diagonal_apply, h, true_and]
        by_cases a : r = c <;> by_cases b : r = f.2.1 c <;> simp_all
      rw [sum_congr rfl fun r _ => this r]; simp [sg]
  · refine ⟨0, 0, Or.inl rfl, ?_⟩
    have : ∀ r, mat f r c * v r = 0 := by
      intro r
      simp only [mat, add_apply, pr, off, of_apply, diagonal_apply]
      by_cases a : r = c <;> simp_all
    rw [sum_congr rfl fun r _ => this r]; simp [sg]

theorem mat_col' (f : Frame s) (c : Fin s) (v : Fin s → ℚ) (m : ℤ)
    (hv : ∀ r, ∃ z : ℤ, v r = z ∧ |z| ≤ m) : ∃ z : ℤ, ∑ r, mat f r c * v r = z ∧ |z| ≤ 2*m := by
  obtain ⟨e, d, hd, h⟩ := mat_col f c v
  obtain ⟨a, ha, ha'⟩ := hv c
  obtain ⟨b, hb, hb'⟩ := hv (f.2.1 c)
  rw [h, ha, hb]
  have := abs_nonneg a
  have := abs_nonneg b
  rw [abs_le] at ha' hb'
  rcases hd with rfl | rfl <;> rcases sg_cases e with h | h | h <;> rw [h]
  · exact ⟨0, by simp, by simp; omega⟩
  · exact ⟨b, by simp, by rw [abs_le]; constructor <;> linarith⟩
  · exact ⟨-b, by simp, by rw [abs_le]; constructor <;> linarith⟩
  · exact ⟨a, by simp, by rw [abs_le]; constructor <;> linarith⟩
  · exact ⟨a+b, by push_cast; ring, by rw [abs_le]; constructor <;> linarith⟩
  · exact ⟨a-b, by push_cast; ring, by rw [abs_le]; constructor <;> linarith⟩

theorem product_mem (f g : Frame s) (U : Board s) (i j : Fin s) :
    ((mat f)ᵀ * rational U * mat g) i j ∈ alphabet := by
  have h1 : ∀ k, ∃ z : ℤ, ((mat f)ᵀ * rational U) i k = z ∧ |z| ≤ 2 := by
    intro k
    rw [Matrix.mul_apply]
    exact mat_col' f i (fun r => rational U r k) 1 fun r => by
      by_cases h : U r k = true
      · exact ⟨1, by simp [rational, h], by simp⟩
      · exact ⟨0, by simp [rational, h], by simp⟩
  rw [Matrix.mul_apply]
  obtain ⟨z, hz, hz'⟩ := mat_col' g j (fun k => ((mat f)ᵀ * rational U) i k) 2 h1
  rw [abs_le] at hz'
  refine mem_image.2 ⟨z, mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  rw [← hz]; exact sum_congr rfl fun k _ => mul_comm _ _

/-- The projections of a word have at most three possible entries. -/
theorem projection_mem (f : Frame s) (c : Fin s) : ∃ V : Finset ℚ, V.card ≤ 4 ∧
    ∀ x : Cube s, ((mat f)ᵀ *ᵥ value x) c ∈ V := by
  obtain ⟨e, d, -, -⟩ := mat_col f c 0
  refine ⟨({0, -1, 1, 2} : Finset ℚ), by
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))))), fun x => ?_⟩
  obtain ⟨e, d, hd, h⟩ := mat_col f c (value x)
  have h' : ((mat f)ᵀ *ᵥ value x) c = d * value x c + sg e * value x (f.2.1 c) := by rw [← h]; rfl
  rw [h']
  rcases hd with rfl | rfl <;> rcases sg_cases e with h | h | h <;> rw [h] <;>
    rcases value_mem x c with a | a <;> rcases value_mem x (f.2.1 c) with b | b <;> rw [a, b] <;> norm_num

/-- Few products of small rank. -/
theorem few_products (hs : 1 ≤ s) (r : ℕ) (𝒢 : Finset (Matrix (Fin s) (Fin s) ℚ))
    (h : ∀ G ∈ 𝒢, G.rank ≤ r ∧ ∀ i j, G i j ∈ alphabet) : 𝒢.card ≤ (s^r * (9^s)^r)^2 := by
  refine (SymmBlock.few_arrays hs 0 alphabet r 𝒢 fun G hG => ⟨(h G hG).1, fun i j => by
    rw [Matrix.zero_apply, add_zero]; exact (h G hG).2 i j⟩).trans ?_
  gcongr; exact alphabet_card

end FiniteMath.SymmBlockRank
