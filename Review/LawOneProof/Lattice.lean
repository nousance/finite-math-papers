module

public import Review.LawOneProof.Moments
public import Mathlib.NumberTheory.NumberField.House

/-! A lattice count and the deterministic deletion. It suffices to
count algebraic integers in a box using square cells of diameter less
than one in each embedding. This loses a factor of two in the exponent
of the radius and avoids an integral basis. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper.SquareProof

open Matrix Finset NumberField
open scoped Classical

def mesh (z : ℂ) : ℤ × ℤ := (⌊2 * z.re⌋,⌊2 * z.im⌋)

theorem mesh_close {z z' : ℂ} (h : mesh z = mesh z') : ‖z - z'‖ < 1 := by
  have part (x y : ℝ) (he : ⌊2*x⌋ = ⌊2*y⌋) : |x-y| < 1/2 := by
    have e : (⌊2*x⌋ : ℝ) = ⌊2*y⌋ := by rw [he]
    rw [abs_lt]
    constructor <;> linarith [Int.floor_le (2*x),Int.floor_le (2*y),Int.lt_floor_add_one (2*x),
      Int.lt_floor_add_one (2*y)]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [Complex.sub_re,Complex.sub_im]
  exact (add_lt_add (part _ _ (congrArg Prod.fst h)) (part _ _ (congrArg Prod.snd h))).trans_eq
    (by norm_num)

def cells (B : ℝ) : Finset (ℤ × ℤ) :=
  let t := Icc (-(⌈2*B⌉₊ : ℤ)) (⌈2*B⌉₊ : ℤ)
  t ×ˢ t

theorem mesh_mem {B : ℝ} {z : ℂ} (hz : ‖z‖ ≤ B) : mesh z ∈ cells B := by
  have part (x : ℝ) (hx : |x| ≤ B) : ⌊2*x⌋ ∈ Icc (-(⌈2*B⌉₊ : ℤ)) (⌈2*B⌉₊ : ℤ) := by
    have ht := Nat.le_ceil (2*B)
    obtain ⟨h1,h2⟩ := abs_le.mp hx
    rw [mem_Icc,Int.le_floor,Int.floor_le_iff]
    push_cast
    constructor <;> linarith
  exact mem_product.mpr ⟨part _ ((Complex.abs_re_le_norm z).trans hz),
    part _ ((Complex.abs_im_le_norm z).trans hz)⟩

theorem cells_card {B : ℝ} (h : 0 ≤ B) : (#(cells B) : ℝ) ≤ (4*B+3)^2 := by
  simp only [cells,card_product,Int.card_Icc]
  rw [show ((⌈2*B⌉₊ : ℤ) + 1 - -(⌈2*B⌉₊ : ℤ)).toNat = 2 * ⌈2*B⌉₊ + 1 by omega]
  push_cast
  rw [← sq]
  have := Nat.ceil_lt_add_one (show 0 ≤ 2*B by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

variable {K : Type*} [Field K] [NumberField K]

theorem lattice_count (S : Finset K) {B : ℝ} (hB : 0 ≤ B)
    (hI : ∀ x ∈ S, IsIntegral ℤ x)
    (h : ∀ x ∈ S, ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B) :
    (#S : ℝ) ≤ (4*B+3)^(2 * Fintype.card (K →+* ℂ)) := by
  let f : S → (K →+* ℂ) → cells B :=
    fun x σ => ⟨mesh (σ x.val),mesh_mem (h _ x.property σ)⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    have hα : IsIntegral ℤ (x.val - y.val) := (hI _ x.property).sub (hI _ y.property)
    obtain ⟨σ,hσ⟩ : ∃ σ : K →+* ℂ, 1 ≤ ‖σ (x.val - y.val)‖ := by
      apply exists_conjugate_one_le_norm (K := K) (α := ⟨x.val-y.val,hα⟩)
      exact fun e => sub_ne_zero.mpr hne (congrArg Subtype.val e)
    rw [map_sub] at hσ
    exact hσ.not_gt (mesh_close (congrArg Subtype.val (congrFun hxy σ)))
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe] at hc
  rw [pow_mul]
  exact (Nat.cast_le.mpr hc).trans (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) (cells_card hB) _)

variable {ι : Type} [Fintype ι] {n : ℕ} {a : ι → K}

/-- A normal admits the same pivot for all embeddings. -/
def Balanced (a : ι → K) (L : ℝ) (Y : Matrix (Fin n) (Fin (n+1)) ι) : Prop :=
  ∀ x : Fin (n+1) → K, x ≠ 0 → Y.map a *ᵥ x = 0 →
    ∃ i, x i ≠ 0 ∧ ∀ j, ∀ σ : K →+* ℂ, ‖σ (x j / x i)‖ ≤ L

/-- A positive scalar at most L clears every standard basis vector
in the column module of the retained rectangle. -/
def Clears (a : ι → K) (L : ℝ) (Y : Matrix (Fin n) (Fin (n+1)) ι) : Prop :=
  ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ L ∧ ∀ j : Fin n, ∃ u : Fin (n+1) → K,
    (∀ t, IsIntegral ℤ (u t)) ∧ Y.map a *ᵥ u = Pi.single j (d : K)

def del (X : Matrix (Fin (n+1)) (Fin (n+1)) ι) (i : Fin (n+1)) :=
  X.submatrix i.succAbove id

theorem integral_ratios (ha : ∀ i, IsIntegral ℤ (a i))
    {X : Matrix (Fin (n+1)) (Fin (n+1)) ι} {x : Fin (n+1) → K} {i : Fin (n+1)}
    (hi : x i ≠ 0) (hx : (X.map a)ᵀ *ᵥ x = 0) {L : ℝ} (hc : Clears a L (del X i)) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ L ∧ ∀ j, IsIntegral ℤ ((d : K) * (x j / x i)) := by
  obtain ⟨d,hd,hL,h⟩ := hc
  refine ⟨d,hd,hL,?_⟩
  intro j
  cases j using Fin.succAboveCases i with
  | x => rw [div_self hi,mul_one]; exact isIntegral_natCast _
  | p j =>
    obtain ⟨u,hu,he⟩ := h j
    have hdot : x ⬝ᵥ (X.map a *ᵥ u) = 0 := by
      rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,hx,zero_dotProduct]
    have hmain : x i * ((X.map a) *ᵥ u) i + (x (i.succAbove j)) * (d : K) = 0 := by
      unfold dotProduct at hdot
      rw [Fin.sum_univ_succAbove _ i] at hdot
      have e (t : Fin n) : (X.map a *ᵥ u) (i.succAbove t) = (Pi.single j (d : K) : Fin n → K) t := congrFun he t
      simp_rw [e] at hdot
      have e' : (∑ t : Fin n, x (i.succAbove t) * (Pi.single j (d : K) : Fin n → K) t) =
          x (i.succAbove j) * (d : K) := dotProduct_single (fun t => x (i.succAbove t)) _ _
      rwa [e'] at hdot
    have e : (d : K) * (x (i.succAbove j) / x i) = -((X.map a) *ᵥ u) i := by
      field_simp
      linear_combination hmain
    rw [e]
    exact (IsIntegral.sum (s := univ) _ fun t _ => (ha (X i t)).mul (hu t)).neg

/-- Bound on the number of possible inner products at a balanced deletion. -/
def boxSize (K : Type*) [Field K] [NumberField K] (C L : ℝ) (n : ℕ) : ℝ :=
  (4 * (n * (C * (L * L))) + 3)^(2 * Fintype.card (K →+* ℂ))

theorem few_of_clears {q W : ℕ} [Fact q.Prime] {b : ι → ZMod q}
    (ha : ∀ i, IsIntegral ℤ (a i)) {C L : ℝ} (hC : 0 ≤ C)
    (hA : ∀ i, ∀ σ : K →+* ℂ, ‖σ (a i)‖ ≤ C)
    {X : Matrix (Fin (n+1)) (Fin (n+1)) ι} {x : Fin (n+1) → K} {i : Fin (n+1)}
    (hshort : NoShortRight W (X.map b)ᵀ) (hi : x i ≠ 0)
    (hx : (X.map a)ᵀ *ᵥ x = 0) (hc : Clears a L (del X i))
    (hσ : ∀ j, ∀ σ : K →+* ℂ, ‖σ (x j / x i)‖ ≤ L) :
    few a W b (boxSize K C L (n+1)) Xᵀ := by
  obtain ⟨d,hd,hL,hI⟩ := integral_ratios ha hi hx hc
  let u : Fin (n+1) → K := fun j => d * (x j / x i)
  have hu : u ≠ 0 := by
    intro he
    have h := congrFun he i
    simp [u,div_self hi,hd.ne'] at h
  have hk : (Xᵀ.map a) *ᵥ u = 0 := by
    have he : u = ((d : K) / x i) • x := by
      funext j
      simp only [u,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he,transpose_map,Matrix.mulVec_smul,hx,smul_zero]
  refine ⟨hshort,u,hu,hk,?_⟩
  have hL0 : 0 ≤ L := (Nat.cast_nonneg d).trans hL
  apply lattice_count _ (by positivity)
  · intro z hz
    obtain ⟨y,_,rfl⟩ := mem_image.mp hz
    exact IsIntegral.sum (s := univ) _ fun j _ => (ha (y j)).mul (hI j)
  · intro z hz σ
    obtain ⟨y,_,rfl⟩ := mem_image.mp hz
    rw [dotProduct,map_sum]
    refine (norm_sum_le_of_le univ (n := fun _ => C * (L * L)) ?_).trans_eq ?_
    · intro j _
      rw [map_mul,norm_mul]
      apply mul_le_mul (hA _ _) _ (norm_nonneg _) hC
      simp only [u,map_mul,map_natCast,norm_mul,Complex.norm_natCast]
      exact mul_le_mul hL (hσ j σ) (norm_nonneg _) hL0
    · simp

end JSS.Proper.SquareProof
