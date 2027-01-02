module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # A short completion -/

noncomputable section
namespace FiniteMath.SymmLaws
open Module Finset
open scoped Classical

variable {K : Type} [Field K] {N u : ℕ}

/-- `P` joined to a new block `A` with all crossing entries `c`. -/
def join (P : Matrix (Fin N) (Fin N) K) (A : Matrix (Fin u) (Fin u) K) (c : K) :
    Matrix (Fin N ⊕ Fin u) (Fin N ⊕ Fin u) K :=
  Matrix.fromBlocks P (Matrix.of fun _ _ => c) (Matrix.of fun _ _ => c) A

/-- `h(P) = rk [P - cJ, c 1]`. -/
def visible (P : Matrix (Fin N) (Fin N) K) (c : K) : ℕ :=
  (Matrix.fromCols (P - Matrix.of fun _ _ => c) (Matrix.of fun (_ : Fin N) (_ : Unit) => c)).rank

theorem rank_add {ι κ : Type} [Fintype ι] [Fintype κ] (X Y : Matrix ι κ K) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin X,
    ← Matrix.finrank_range_mulVecLin Y, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le X.mulVecLin Y.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem split {P : Matrix (Fin N) (Fin N) K} {A : Matrix (Fin u) (Fin u) K} {c : K}
    (v : LinearMap.ker (join P A c).mulVecLin) :
    (join P A c).mulVec (Sum.elim (fun i => v.1 (Sum.inl i)) fun i => v.1 (Sum.inr i)) = 0 := by
  have : (Sum.elim (fun i => v.1 (Sum.inl i)) fun i => v.1 (Sum.inr i)) = v.1 := by
    funext i; rcases i with i | i <;> rfl
  rw [this]; exact v.2

theorem join_upper (P : Matrix (Fin N) (Fin N) K) (hP : P.IsSymm) (A : Matrix (Fin u) (Fin u) K)
    (c : K) : (join P A c).rank ≤ visible P c + u := by
  let Q := Matrix.fromCols (P - Matrix.of fun _ _ => c) (Matrix.of fun (_ : Fin N) (_ : Unit) => c)
  -- rows of the old vertices factor through `Q`, the new rows are free
  have h1 : join P A c = Matrix.fromRows (Matrix.fromCols P (Matrix.of fun _ _ => c)) 0 +
      Matrix.fromRows 0 (Matrix.fromCols (Matrix.of fun _ _ => c) A) := by
    ext (i | i) (j | j) <;> simp [join]
  have h2 : (Matrix.fromCols P (Matrix.of fun (_ : Fin N) (_ : Fin u) => c)) =
      Q * Matrix.fromRows (Matrix.fromCols (1 : Matrix (Fin N) (Fin N) K) 0)
        (Matrix.of fun _ _ => 1) := by
    ext i (j | j) <;> simp [Q, Matrix.mul_apply, Matrix.one_apply]
  have h3 : (Matrix.fromRows (Matrix.fromCols P (Matrix.of fun (_ : Fin N) (_ : Fin u) => c))
      (0 : Matrix (Fin u) (Fin N ⊕ Fin u) K)).rank ≤ Q.rank := by
    have : Matrix.fromRows (Matrix.fromCols P (Matrix.of fun (_ : Fin N) (_ : Fin u) => c))
        (0 : Matrix (Fin u) (Fin N ⊕ Fin u) K) =
        Matrix.fromRows (1 : Matrix (Fin N) (Fin N) K) 0 *
          (Matrix.fromCols P (Matrix.of fun (_ : Fin N) (_ : Fin u) => c)) := by
      rw [Matrix.fromRows_mul]; simp
    rw [this, h2]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
  have h4 : (Matrix.fromRows (0 : Matrix (Fin N) (Fin N ⊕ Fin u) K)
      (Matrix.fromCols (Matrix.of fun (_ : Fin u) (_ : Fin N) => c) A)).rank ≤ u := by
    have : Matrix.fromRows (0 : Matrix (Fin N) (Fin N ⊕ Fin u) K)
        (Matrix.fromCols (Matrix.of fun (_ : Fin u) (_ : Fin N) => c) A) =
        Matrix.fromRows (0 : Matrix (Fin N) (Fin u) K) 1 *
          (Matrix.fromCols (Matrix.of fun (_ : Fin u) (_ : Fin N) => c) A) := by
      rw [Matrix.fromRows_mul]; simp
    rw [this]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))
  rw [h1]
  exact (rank_add _ _).trans (Nat.add_le_add h3 h4)

theorem nullity {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix κ ι K) :
    M.rank + finrank K (LinearMap.ker M.mulVecLin) = Fintype.card ι := by
  have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rwa [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at this

/-- If kernel vectors of the joined matrix come from the old vertices, the rank is large. -/
theorem join_lower (P : Matrix (Fin N) (Fin N) K) (hP : P.IsSymm) (A : Matrix (Fin u) (Fin u) K)
    (c : K) (h : ∀ v1 v2, (join P A c).mulVec (Sum.elim v1 v2) = 0 →
      v2 = 0 ∧ (P - Matrix.of fun _ _ => c).mulVec v1 = 0 ∧ c * ∑ i, v1 i = 0) :
    visible P c + u ≤ (join P A c).rank := by
  let Q := Matrix.fromCols (P - Matrix.of fun _ _ => c) (Matrix.of fun (_ : Fin N) (_ : Unit) => c)
  have h1 := nullity (join P A c)
  have h2 := nullity Q.transpose
  rw [Matrix.rank_transpose] at h2
  let f : LinearMap.ker (join P A c).mulVecLin →ₗ[K] LinearMap.ker Q.transpose.mulVecLin :=
    { toFun := fun v => ⟨fun i => v.1 (Sum.inl i), by
        have hv := h (fun i => v.1 (Sum.inl i)) (fun i => v.1 (Sum.inr i))
          (split v)
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hs : (P - Matrix.of fun _ _ => c).transpose = P - Matrix.of fun _ _ => c := by
          rw [Matrix.transpose_sub, hP.eq]; rfl
        funext i
        rcases i with i | i
        · have := congrFun hv.2.1 i
          rw [← hs] at this
          exact this
        · have := hv.2.2
          rw [Finset.mul_sum] at this
          exact this⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro v w hvw
    have e1 : ∀ i, v.1 (Sum.inl i) = w.1 (Sum.inl i) := fun i => congrFun (congrArg Subtype.val hvw) i
    have hz : ∀ v : LinearMap.ker (join P A c).mulVecLin, ∀ i, v.1 (Sum.inr i) = 0 := fun v i =>
      congrFun (h (fun i => v.1 (Sum.inl i)) (fun i => v.1 (Sum.inr i))
          (split v)).1 i
    refine Subtype.ext (funext fun i => ?_)
    rcases i with i | i
    · exact e1 i
    · rw [hz v i, hz w i]
  have h3 := LinearMap.finrank_le_finrank_of_injective hf
  simp only [Fintype.card_sum, Fintype.card_fin] at h1 h2
  change Q.rank + u ≤ _
  omega

theorem visible_zero (P : Matrix (Fin N) (Fin N) K) : visible P 0 = P.rank := by
  unfold visible
  apply le_antisymm
  · have : Matrix.fromCols (P - Matrix.of fun _ _ => (0:K)) (Matrix.of fun (_ : Fin N) (_ : Unit) => (0:K)) =
        P * Matrix.fromCols 1 0 := by
      ext i (j | j) <;> simp [Matrix.mul_fromCols]
    rw [this]; exact Matrix.rank_mul_le_left _ _
  · have : P = Matrix.fromCols (P - Matrix.of fun _ _ => (0:K)) (Matrix.of fun (_ : Fin N) (_ : Unit) => (0:K)) *
        Matrix.fromRows 1 0 := by
      rw [Matrix.fromCols_mul_fromRows]; ext i j; simp
    conv_lhs => rw [this]
    exact Matrix.rank_mul_le_left _ _

/-- The new block attains the bound if it avoids one resonance. -/
theorem attains (P : Matrix (Fin N) (Fin N) K) (hP : P.IsSymm) (A : Matrix (Fin u) (Fin u) K)
    (c : K) (hinj : ∀ v, (A - Matrix.of fun _ _ => c).mulVec v = 0 → v = 0)
    (y : Fin u → K) (hy : (A - Matrix.of fun _ _ => c).mulVec y = fun _ => 1)
    (hres : ∀ x, (P - Matrix.of fun _ _ => c).mulVec x = (fun _ => 1) → 1 + c*(∑ i, x i + ∑ i, y i) ≠ 0) :
    visible P c + u ≤ (join P A c).rank := by
  refine join_lower P hP A c fun v1 v2 hv => ?_
  set s := ∑ i, v1 i + ∑ i, v2 i with hs
  have e1 : (P - Matrix.of fun _ _ => c).mulVec v1 = fun _ => -(c*s) := by
    funext i
    have h := congrFun hv (Sum.inl i)
    simp only [join, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      ← Finset.mul_sum] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hs]; linear_combination h
  have e2 : (A - Matrix.of fun _ _ => c).mulVec v2 = fun _ => -(c*s) := by
    funext i
    have h := congrFun hv (Sum.inr i)
    simp only [join, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      ← Finset.mul_sum] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hs]; linear_combination h
  have e3 : v2 = -(c*s) • y := by
    rw [← sub_eq_zero]
    refine hinj _ ?_
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hy, e2]
    funext i; simp
  have hcs : c*s = 0 := by
    by_contra hne
    refine hres (-(c*s)⁻¹ • v1) ?_ ?_
    · rw [Matrix.mulVec_smul, e1]; funext i
      change -(c*s)⁻¹ * (-(c*s)) = 1
      rw [neg_mul_neg, inv_mul_cancel₀ hne]
    · have h4 : ∑ i, v2 i = -(c*s) * ∑ i, y i := by
        conv_lhs => rw [e3]
        simp [Finset.mul_sum]
      have h5 : ∑ i, (-(c*s)⁻¹ • v1) i = -(c*s)⁻¹ * ∑ i, v1 i := by simp [Finset.mul_sum]
      rw [h5]
      have h6 : ∑ i, v1 i = s + c*s*∑ i, y i := by linear_combination -hs - h4
      have hc : c ≠ 0 := left_ne_zero_of_mul hne
      have hs0 : s ≠ 0 := right_ne_zero_of_mul hne
      rw [h6]; field_simp; ring
  rw [hcs, neg_zero] at e1 e2 e3
  rw [zero_smul] at e3
  refine ⟨e3, e1, ?_⟩
  have : ∑ i, v1 i = s := by rw [hs, e3]; simp
  rw [this, hcs]

/-- Of two blocks with different sums one attains the bound. -/
theorem attains_two (P : Matrix (Fin N) (Fin N) K) (hP : P.IsSymm) (A A' : Matrix (Fin u) (Fin u) K)
    (c : K) (hc : c ≠ 0) (hinj : ∀ v, (A - Matrix.of fun _ _ => c).mulVec v = 0 → v = 0)
    (hinj' : ∀ v, (A' - Matrix.of fun _ _ => c).mulVec v = 0 → v = 0)
    (y y' : Fin u → K) (hy : (A - Matrix.of fun _ _ => c).mulVec y = fun _ => 1)
    (hy' : (A' - Matrix.of fun _ _ => c).mulVec y' = fun _ => 1) (hne : ∑ i, y i ≠ ∑ i, y' i) :
    visible P c + u ≤ (join P A c).rank ∨ visible P c + u ≤ (join P A' c).rank := by
  by_cases h : ∀ x, (P - Matrix.of fun _ _ => c).mulVec x = (fun _ => 1) →
      1 + c*(∑ i, x i + ∑ i, y i) ≠ 0
  · exact Or.inl (attains P hP A c hinj y hy h)
  · right
    push Not at h
    obtain ⟨x, hx, h1⟩ := h
    refine attains P hP A' c hinj' y' hy' fun x' hx' h2 => hne ?_
    have hs : (P - Matrix.of fun _ _ => c).transpose = P - Matrix.of fun _ _ => c := by
      rw [Matrix.transpose_sub, hP.eq]; rfl
    have hsum : ∑ i, x i = ∑ i, x' i := by
      have a := Matrix.dotProduct_mulVec x (P - Matrix.of fun _ _ => c) x'
      rw [← Matrix.mulVec_transpose, hs, hx, hx'] at a
      simpa [dotProduct] using a
    rw [hsum] at h1
    have : c * (∑ i, y i - ∑ i, y' i) = 0 := by linear_combination h1 - h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hc)

/-- Letters `d` on a clique `S`, `c` elsewhere off the diagonal. -/
def clique (S : Finset (Fin u)) (c d : K) : Matrix (Fin u) (Fin u) K := Matrix.of fun i k =>
  if i = k then 0 else if i ∈ S ∧ k ∈ S then d else c

theorem clique_mul (S : Finset (Fin u)) (c d : K) (v : Fin u → K) (i : Fin u) :
    (clique S c d - Matrix.of fun _ _ => c).mulVec v i =
      if i ∈ S then (d-c) * ∑ k ∈ S, v k - d * v i else -c * v i := by
  have h : ∀ k, (clique S c d i k - c) * v k =
      if i ∈ S then ((if k ∈ S then (d-c) * v k else 0) - if i = k then d * v k else 0)
        else if i = k then -c * v k else 0 := by
    intro k
    simp only [clique, Matrix.of_apply]
    by_cases h1 : i = k
    · subst h1; by_cases h2 : i ∈ S <;> simp [h2] <;> ring
    · by_cases h2 : i ∈ S <;> by_cases h3 : k ∈ S <;> simp [h1, h2, h3]
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.of_apply, h]
  by_cases h2 : i ∈ S
  · simp [h2, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_ite_mem]
  · simp [h2]

theorem clique_inj (S : Finset (Fin u)) (c d : K) (hc : (∃ i, i ∉ S) → c ≠ 0) (hd : d ≠ 0)
    (hj : ((S.card : K) - 1) * d - S.card * c ≠ 0) (v : Fin u → K)
    (hv : (clique S c d - Matrix.of fun _ _ => c).mulVec v = 0) : v = 0 := by
  have h1 : ∀ i ∈ S, (d-c) * ∑ k ∈ S, v k = d * v i := by
    intro i hi
    have := congrFun hv i
    rw [clique_mul, if_pos hi, Pi.zero_apply] at this
    linear_combination this
  have h2 : ∑ k ∈ S, v k = 0 := by
    have h3 : ∑ i ∈ S, (d-c) * ∑ k ∈ S, v k = ∑ i ∈ S, d * v i := Finset.sum_congr rfl h1
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h3
    have : (((S.card : K) - 1) * d - S.card * c) * ∑ k ∈ S, v k = 0 := by linear_combination h3
    exact (mul_eq_zero.1 this).resolve_left hj
  funext i
  by_cases hi : i ∈ S
  · have := h1 i hi
    rw [h2, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hd
  · have := congrFun hv i
    rw [clique_mul, if_neg hi, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 (hc ⟨i, hi⟩))

theorem clique_one (S : Finset (Fin u)) (c d : K) (hc : (∃ i, i ∉ S) → c ≠ 0)
    (hj : ((S.card : K) - 1) * d - S.card * c ≠ 0) :
    (clique S c d - Matrix.of fun _ _ => c).mulVec
      (fun i => if i ∈ S then 1/(((S.card : K) - 1) * d - S.card * c) else -1/c) = fun _ => 1 := by
  funext i
  rw [clique_mul]
  by_cases hi : i ∈ S
  · rw [if_pos hi, if_pos hi, Finset.sum_congr rfl fun k hk => if_pos hk, Finset.sum_const, nsmul_eq_mul]
    have e : (d-c) * ((S.card : K) * (1/(((S.card : K) - 1) * d - S.card * c))) -
      d * (1/(((S.card : K) - 1) * d - S.card * c)) =
      (((S.card : K) - 1) * d - S.card * c) * (1/(((S.card : K) - 1) * d - S.card * c)) := by ring
    rw [e, mul_one_div_cancel hj]
  · rw [if_neg hi, if_neg hi]
    have := hc ⟨i, hi⟩
    field_simp

/-- A symmetric matrix of the model: zero diagonal, or a diagonal in `L`. -/
def Model (L : Finset K) (hollow : Bool) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  A.IsSymm ∧ (∀ i j, i ≠ j → A i j ∈ L) ∧ ∀ i, if hollow then A i i = 0 else A i i ∈ L

theorem clique_model (L : Finset K) (S : Finset (Fin u)) {c d : K} (hc : c ∈ L) (hd : d ∈ L)
    (hollow : Bool) (h : hollow = false → (0:K) ∈ L) : Model L hollow (clique S c d) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i k; simp only [clique, Matrix.transpose_apply, Matrix.of_apply, eq_comm, and_comm]
  · intro i j hij
    simp only [clique, Matrix.of_apply, if_neg hij]
    split_ifs <;> assumption
  · intro i
    cases hollow
    · simpa [clique] using h rfl
    · simp [clique]

/-- Constant diagonal `d`, with the corner `[[c, d], [d, d]]` if `r`. -/
def corner (r : Bool) (i₀ i₁ : Fin u) (c d : K) : Matrix (Fin u) (Fin u) K := Matrix.of fun i k =>
  if r ∧ i = i₀ ∧ k = i₀ then c else if i = k then d
  else if r ∧ ((i = i₀ ∧ k = i₁) ∨ (i = i₁ ∧ k = i₀)) then d else c

theorem corner_mul (r : Bool) {i₀ i₁ : Fin u} (h01 : i₀ ≠ i₁) (c d : K) (v : Fin u → K) (i : Fin u) :
    (corner r i₀ i₁ c d - Matrix.of fun _ _ => c).mulVec v i = (d-c) *
      (if r ∧ i = i₀ then v i₁ else if r ∧ i = i₁ then v i₀ + v i₁ else v i) := by
  have h : ∀ k, (corner r i₀ i₁ c d i k - c) * v k = (d-c) *
      (if r ∧ i = i₀ then (if k = i₁ then v k else 0) else if r ∧ i = i₁ then
        ((if k = i₀ then v k else 0) + if k = i₁ then v k else 0) else if k = i then v k else 0) := by
    intro k
    simp only [corner, Matrix.of_apply]
    cases r
    · by_cases h1 : i = k
      · simp [h1]
      · simp [h1, Ne.symm h1]
    · by_cases h1 : i = i₀
      · subst h1
        by_cases h3 : k = i
        · subst h3; simp [h01]
        · by_cases h4 : k = i₁
          · subst h4; simp [h01, h3]
          · simp [h3, h4, Ne.symm h3]
      · by_cases h2 : i = i₁
        · subst h2
          by_cases h3 : k = i₀
          · subst h3; simp [h01, h1]
          · by_cases h4 : k = i
            · subst h4; simp [h3]
            · simp [h1, h3, h4, Ne.symm h4]
        · by_cases h5 : k = i
          · subst h5; simp [h1, h2]
          · simp [h1, h2, h5, Ne.symm h5]
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.of_apply, h, ← Finset.mul_sum]
  congr 1
  split_ifs <;> simp [Finset.sum_add_distrib]

theorem short_completion [CharZero K] (L : Finset K) (hL : 2 ≤ L.card) (hollow : Bool) (c : K)
    (hc : c ∈ L) (h0 : (0:K) ∈ L → c = 0) (P : Matrix (Fin N) (Fin N) K) (hP : P.IsSymm)
    (hu : 3 ≤ u) : ∃ A : Matrix (Fin u) (Fin u) K, Model L hollow A ∧
      visible P c + u ≤ (join P A c).rank := by
  obtain ⟨d, hd, hdc⟩ := Finset.exists_mem_ne (by omega : 1 < L.card) c
  have hu' : ((u:K) - 1) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : u ≠ 1)
  by_cases hc0 : c = 0
  · -- a multiple of `J - I`
    subst hc0
    refine ⟨clique univ 0 d, clique_model L univ hc hd hollow fun _ => hc, ?_⟩
    have hj : (((univ : Finset (Fin u)).card : K) - 1) * d - (univ : Finset (Fin u)).card * 0 ≠ 0 := by
      rw [Finset.card_univ, Fintype.card_fin, mul_zero, sub_zero]
      exact mul_ne_zero hu' hdc
    exact attains P hP _ 0 (clique_inj univ 0 d (fun ⟨i, hi⟩ => absurd (mem_univ i) hi) hdc hj) _
      (clique_one univ 0 d (fun ⟨i, hi⟩ => absurd (mem_univ i) hi) hj) (by simp)
  have hz : (0:K) ∉ L := fun h => hc0 (h0 h)
  have hd0 : d ≠ 0 := fun h => hz (h ▸ hd)
  cases hollow
  · -- free diagonal
    let i₀ : Fin u := ⟨0, by omega⟩
    let i₁ : Fin u := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hdc' : d - c ≠ 0 := sub_ne_zero.2 hdc
    have hmod : ∀ r, Model L false (corner r i₀ i₁ c d) := by
      intro r
      refine ⟨?_, ?_, ?_⟩
      · ext i k
        simp only [corner, Matrix.transpose_apply, Matrix.of_apply]
        by_cases h1 : i = k
        · subst h1; rfl
        · have h2 : ¬ k = i := Ne.symm h1
          have e1 : ¬ (r = true ∧ k = i₀ ∧ i = i₀) := fun h => h2 (h.2.1.trans h.2.2.symm)
          have e2 : ¬ (r = true ∧ i = i₀ ∧ k = i₀) := fun h => h1 (h.2.1.trans h.2.2.symm)
          rw [if_neg e1, if_neg e2, if_neg h1, if_neg h2]
          congr 1
          apply propext; tauto
      · intro i j hij; simp only [corner, Matrix.of_apply]; split_ifs <;> assumption
      · intro i; simp only [corner, Matrix.of_apply, Bool.false_eq_true, if_false]; split_ifs <;> assumption
    have hinj : ∀ r v, (corner r i₀ i₁ c d - Matrix.of fun _ _ => c).mulVec v = 0 → v = 0 := by
      intro r v hv
      have h1 : ∀ i, (if r ∧ i = i₀ then v i₁ else if r ∧ i = i₁ then v i₀ + v i₁ else v i) = 0 := by
        intro i
        have := congrFun hv i
        rw [corner_mul r h01] at this
        exact (mul_eq_zero.1 this).resolve_left hdc'
      funext i
      cases r
      · simpa using h1 i
      · have a := h1 i₀
        have b := h1 i₁
        simp only [true_and, if_true] at a
        simp only [true_and, if_neg h01.symm, if_true, a, add_zero] at b
        by_cases h2 : i = i₀
        · rw [h2]; exact b
        · by_cases h3 : i = i₁
          · rw [h3]; exact a
          · simpa [h2, h3] using h1 i
    rcases attains_two P hP (corner false i₀ i₁ c d) (corner true i₀ i₁ c d) c hc0 (hinj _) (hinj _)
      (fun _ => 1/(d-c)) (fun i => if i = i₀ then 0 else 1/(d-c))
      (by funext i; rw [corner_mul false h01]; simp [hdc'])
      (by
        funext i; rw [corner_mul true h01]
        by_cases h2 : i = i₀
        · simp [h2, h01.symm, hdc']
        · by_cases h3 : i = i₁
          · simp [h3, h01.symm, hdc']
          · simp [h2, h3, hdc'])
      (by
        intro h
        have h2 : ∑ i : Fin u, ((1/(d-c)) - if i = i₀ then 0 else 1/(d-c)) = 0 := by
          rw [Finset.sum_sub_distrib, h, sub_self]
        have h3 : ∀ i : Fin u, ((1/(d-c)) - if i = i₀ then 0 else 1/(d-c)) = if i = i₀ then 1/(d-c) else 0 := by
          intro i; split_ifs <;> simp
        simp only [h3, Finset.sum_ite_eq', mem_univ, if_true] at h2
        exact one_div_ne_zero hdc' h2) with h | h
    · exact ⟨_, hmod false, h⟩
    · exact ⟨_, hmod true, h⟩
  · -- zero diagonal
    obtain ⟨j, hj2, hj3, hj⟩ : ∃ j : ℕ, 2 ≤ j ∧ j ≤ 3 ∧ ((j:K) - 1) * d - j * c ≠ 0 := by
      by_cases h : d - 2*c = 0
      · refine ⟨3, by norm_num, le_rfl, fun h2 => hc0 ?_⟩
        push_cast at h2; linear_combination h2 - 2*h
      · refine ⟨2, le_rfl, by norm_num, fun h2 => h ?_⟩
        push_cast at h2; linear_combination h2
    let S : Finset (Fin u) := univ.filter fun i => i.val < j
    have hS : S.card = j := by
      have : S = (univ : Finset (Fin j)).map (Fin.castLEEmb (by omega : j ≤ u)) := by
        ext i
        simp only [S, mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
        exact ⟨fun h => ⟨⟨i, h⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
      rw [this]; simp
    have hj1 : ((S.card : K) - 1) * d - S.card * c ≠ 0 := by rw [hS]; exact hj
    have hE : (((∅ : Finset (Fin u)).card : K) - 1) * d - (∅ : Finset (Fin u)).card * c ≠ 0 := by
      simpa using hd0
    rcases attains_two P hP (clique ∅ c d) (clique S c d) c hc0
      (clique_inj ∅ c d (fun _ => hc0) hd0 hE) (clique_inj S c d (fun _ => hc0) hd0 hj1) _ _
      (clique_one ∅ c d (fun _ => hc0) hE) (clique_one S c d (fun _ => hc0) hj1) (by
        intro h
        have h2 : ∑ i : Fin u, ((if i ∈ S then 1/(((S.card : K) - 1) * d - S.card * c) else -1/c) - (-1/c)) = 0 := by
          rw [Finset.sum_sub_distrib, ← h]; simp
        have h3 : ∀ i : Fin u, ((if i ∈ S then 1/(((S.card : K) - 1) * d - S.card * c) else -1/c) - (-1/c)) =
            if i ∈ S then 1/(((S.card : K) - 1) * d - S.card * c) + 1/c else 0 := by
          intro i; split_ifs <;> ring
        simp only [h3, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at h2
        have hS0 : (S.card : K) ≠ 0 := by rw [hS]; exact_mod_cast (by omega : j ≠ 0)
        have h4 := (mul_eq_zero.1 h2).resolve_left hS0
        have h5 : ((S.card : K) - 1) * (d - c) = 0 := by
          have := congrArg (fun x => x * ((((S.card : K) - 1) * d - S.card * c) * c)) h4
          simp only [zero_mul, add_mul] at this
          have e1 : 1/(((S.card : K) - 1) * d - S.card * c) * ((((S.card : K) - 1) * d - S.card * c) * c) = c := by
            rw [← mul_assoc, one_div_mul_cancel hj1, one_mul]
          have e2 : 1/c * ((((S.card : K) - 1) * d - S.card * c) * c) = ((S.card : K) - 1) * d - S.card * c := by
            field_simp
          rw [e1, e2] at this
          linear_combination this
        rcases mul_eq_zero.1 h5 with h6 | h6
        · rw [hS, sub_eq_zero] at h6
          have : j = 1 := by exact_mod_cast h6
          omega
        · exact hdc (sub_eq_zero.1 h6)) with h | h
    · exact ⟨_, clique_model L ∅ hc hd true (by simp), h⟩
    · exact ⟨_, clique_model L S hc hd true (by simp), h⟩

end FiniteMath.SymmLaws
