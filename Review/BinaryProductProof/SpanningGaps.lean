module

public import Review.BinaryProductProof.SpanningObserve
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

/-! # Finitely many gaps determine a symmetric table

At one product `p` the unordered factor pairs have different sums. The powers of the sums follow
from the observations, because `u^i v^j` is a power of `p` times one power. -/

noncomputable section
namespace SignProjection.Spanning.Tables

open Finset
open scoped Nat

/-- The coefficients of `(x-1)^i`. -/
def flip (i u : ℕ) : ℤ := (-1)^(i+u) * i.choose u

theorem stirling_flip (n : ℕ) {i N : ℕ} (hi : i < N) :
    (Nat.stirlingSecond (n+1) (i+1) : ℚ) = ∑ u ∈ range N, (flip i u : ℚ) / i ! * ((u+1 : ℕ) : ℚ)^n := by
  have ne : (i ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have h := shifted n i
  rw [fwdDiff_iter_eq_sum_shift] at h
  have h : ((i ! * Nat.stirlingSecond (n+1) (i+1) : ℕ) : ℤ) =
      ∑ u ∈ range (i+1), flip i u * ((u+1 : ℕ) : ℤ)^n := by
    rw [h]
    refine sum_congr rfl fun u hu => ?_
    have le := Nat.lt_succ_iff.mp (mem_range.mp hu)
    have sign : (-1 : ℤ)^(i-u) = (-1)^(i+u) := by
      rw [show i+u = (i-u)+2*u by omega, pow_add, pow_mul]; norm_num
    rw [flip, smul_eq_mul, sign]
    simp only [smul_eq_mul, mul_one]
    push_cast; ring
  have h : ((i ! : ℚ) * Nat.stirlingSecond (n+1) (i+1)) = ∑ u ∈ range (i+1), (flip i u : ℚ) * ((u+1 : ℕ) : ℚ)^n := by
    exact_mod_cast h
  have grow : ∑ u ∈ range (i+1), (flip i u : ℚ) * ((u+1 : ℕ) : ℚ)^n =
      ∑ u ∈ range N, (flip i u : ℚ) * ((u+1 : ℕ) : ℚ)^n := by
    refine sum_subset (range_subset_range.mpr hi) fun u _ hu => ?_
    rw [flip, Nat.choose_eq_zero_of_lt (by have := mem_range.not.mp hu; omega)]
    simp
  rw [grow] at h
  apply mul_left_cancel₀ ne
  rw [h, mul_sum]
  exact sum_congr rfl fun u _ => by field_simp

/-- The coefficients of `∑ f(i,j)/(i! j!) (x-1)^i (y-1)^j`. -/
def coord (N : ℕ) (f : ℕ → ℕ → ℚ) (u v : ℕ) : ℚ :=
  ∑ i ∈ range N, ∑ j ∈ range N, f i j * ((flip i u : ℚ) / i !) * ((flip j v : ℚ) / j !)

variable {f : ℕ → ℕ → ℚ} {N : ℕ}

theorem gap_coord (small : ∀ i j, N ≤ i ∨ N ≤ j → f i j = 0) (g n : ℕ) :
    gapMap g f n = ∑ u ∈ range N, ∑ v ∈ range N,
      coord N f u v * (((u+1)*(v+1) : ℕ) : ℚ)^n * ((v+1 : ℕ) : ℚ)^g := by
  let term : ℕ → ℕ → ℚ := fun i j =>
    f i j * Nat.stirlingSecond (n+1) (i+1) * Nat.stirlingSecond (n+g+1) (j+1)
  have e1 : gapMap g f n = ∑ i ∈ range (n+1), ∑ j ∈ range (n+g+1), term i j := rfl
  have zero : ∀ i j, (n < i ∨ N ≤ i) ∨ (n+g < j ∨ N ≤ j) → term i j = 0 := by
    intro i j h
    simp only [term]
    rcases h with (h | h) | (h | h)
    · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]; simp
    · rw [small i j (Or.inl h)]; simp
    · rw [Nat.stirlingSecond_eq_zero_of_lt (n := n+g+1) (by omega)]; simp
    · rw [small i j (Or.inr h)]; simp
  have e2 : ∑ i ∈ range (n+1), ∑ j ∈ range (n+g+1), term i j = ∑ i ∈ range N, ∑ j ∈ range N, term i j := by
    rw [← sum_product', ← sum_product']
    refine (sum_subset (s₂ := range (n+1+N) ×ˢ range (n+g+1+N)) ?_ ?_).trans
      (sum_subset (s₁ := range N ×ˢ range N) ?_ ?_).symm
    · exact product_subset_product (range_subset_range.mpr (by omega)) (range_subset_range.mpr (by omega))
    · intro c _ hc
      refine zero _ _ ?_
      simp only [mem_product, mem_range] at hc
      omega
    · exact product_subset_product (range_subset_range.mpr (by omega)) (range_subset_range.mpr (by omega))
    · intro c _ hc
      refine zero _ _ ?_
      simp only [mem_product, mem_range] at hc
      omega
  rw [e1, e2]
  have e3 : ∀ i ∈ range N, ∀ j ∈ range N, term i j = ∑ u ∈ range N, ∑ v ∈ range N,
      f i j * ((flip i u : ℚ) / i !) * ((flip j v : ℚ) / j !) *
        ((((u+1)*(v+1) : ℕ) : ℚ)^n * ((v+1 : ℕ) : ℚ)^g) := by
    intro i hi j hj
    simp only [term]
    rw [stirling_flip n (mem_range.mp hi), stirling_flip (n+g) (mem_range.mp hj), mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    push_cast
    rw [mul_pow, pow_add]; ring
  rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => e3 i hi j hj]
  simp only [coord, sum_mul]
  rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem coord_symm (h : ∀ i j, f i j = f j i) (u v : ℕ) : coord N f u v = coord N f v u := by
  rw [coord, coord, sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h]; ring

theorem coord_ne {u v : ℕ} (h : coord N f u v ≠ 0) : ∃ i j, f i j ≠ 0 ∧ u ≤ i ∧ v ≤ j := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hi
  have low : ∀ {i u : ℕ}, (flip i u : ℚ) / i ! ≠ 0 → u ≤ i := by
    intro i u h
    by_contra no
    rw [flip, Nat.choose_eq_zero_of_lt (by omega)] at h
    simp at h
  exact ⟨i, j, left_ne_zero_of_mul (left_ne_zero_of_mul hj), low (right_ne_zero_of_mul (left_ne_zero_of_mul hj)),
    low (right_ne_zero_of_mul hj)⟩

/-- A nonzero table has a nonzero coefficient. -/
theorem coord_zero (small : ∀ i j, N ≤ i ∨ N ≤ j → f i j = 0)
    (h : ∀ u < N, ∀ v < N, coord N f u v = 0) : f = 0 := by
  by_contra no
  let S := (range N ×ˢ range N).filter fun c => f c.1 c.2 ≠ 0
  have ne : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp no
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    refine ⟨(i, j), mem_filter.mpr ⟨?_, hj⟩⟩
    rw [mem_product, mem_range, mem_range]
    by_contra far
    exact hj (small i j (by simp only at far; omega))
  obtain ⟨c, hc, top⟩ := exists_max_image S (fun c => c.1+c.2) ne
  obtain ⟨hr, hf⟩ := mem_filter.mp hc
  rw [mem_product, mem_range, mem_range] at hr
  have z := h c.1 hr.1 c.2 hr.2
  have low : ∀ i j, f i j * ((flip i c.1 : ℚ) / i !) * ((flip j c.2 : ℚ) / j !) ≠ 0 → i = c.1 ∧ j = c.2 := by
    intro i j n0
    have fn : f i j ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul n0)
    have le : ∀ {i u : ℕ}, (flip i u : ℚ) / i ! ≠ 0 → u ≤ i := by
      intro i u h
      by_contra no
      rw [flip, Nat.choose_eq_zero_of_lt (by omega)] at h
      simp at h
    have h1 := le (right_ne_zero_of_mul (left_ne_zero_of_mul n0))
    have h2 := le (right_ne_zero_of_mul n0)
    have inS : (i, j) ∈ S := by
      refine mem_filter.mpr ⟨?_, fn⟩
      rw [mem_product, mem_range, mem_range]
      by_contra far
      exact fn (small i j (by simp only at far; omega))
    have := top (i, j) inS
    simp only at this
    omega
  rw [coord, sum_eq_single c.1 (fun i _ hi => sum_eq_zero fun j _ => by_contra fun e => hi (low i j e).1)
    (fun e => absurd (mem_range.mpr hr.1) e),
    sum_eq_single c.2 (fun j _ hj => by_contra fun e => hj (low c.1 j e).2)
    (fun e => absurd (mem_range.mpr hr.2) e)] at z
  have one : ∀ i : ℕ, (flip i i : ℚ) / i ! ≠ 0 := by
    intro i
    have : (i ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have s : flip i i = 1 := by rw [flip, Nat.choose_self, ← two_mul, pow_mul]; norm_num
    rw [s]
    exact div_ne_zero (by norm_num) this
  exact mul_ne_zero (mul_ne_zero hf (one _)) (one _) z

/-- The possible unordered factor pairs `u ≤ v` of `p` for occupied cells `E`. -/
def pairs (E : Set (ℕ × ℕ)) (p : ℕ) : Set (ℕ × ℕ) :=
  {c | 1 ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.1*c.2 = p ∧
    ∃ e ∈ E, (c.1 ≤ e.1+1 ∧ c.2 ≤ e.2+1) ∨ (c.2 ≤ e.1+1 ∧ c.1 ≤ e.2+1)}

theorem pairs_finite (E : Set (ℕ × ℕ)) (p : ℕ) : (pairs E p).Finite := by
  refine (finite_toSet (range (p+1) ×ˢ range (p+1))).subset ?_
  rintro ⟨u, v⟩ ⟨h1, h2, h3, -⟩
  simp only at h1 h2 h3
  rw [mem_coe, mem_product, mem_range, mem_range]
  constructor <;> simp only <;> nlinarith

theorem gaps_enough {E : Set (ℕ × ℕ)} (hE : E.Finite) {M : ℕ} (hM : ∀ p, (pairs E p).ncard ≤ M)
    (symm : ∀ i j, f i j = f j i) (supp : ∀ i j, (i, j) ∉ E → f i j = 0)
    (h : ∀ g < M, gapMap g f = 0) : f = 0 := by
  classical
  obtain ⟨N, small⟩ : ∃ N, ∀ i j, N ≤ i ∨ N ≤ j → f i j = 0 := by
    refine ⟨∑ e ∈ hE.toFinset, (e.1+e.2) + 1, fun i j far => supp i j fun mem => ?_⟩
    have := single_le_sum (f := fun e : ℕ × ℕ => e.1+e.2) (fun _ _ => Nat.zero_le _) (hE.mem_toFinset.mpr mem)
    simp only at this
    omega
  refine coord_zero small fun u₀ hu₀ v₀ hv₀ => ?_
  let A := coord N f
  let p := (u₀+1)*(v₀+1)
  let S := (range N ×ˢ range N).filter fun c => (c.1+1)*(c.2+1) = p
  -- moments in the second factor
  have second : ∀ g < M, ∑ c ∈ S, A c.1 c.2 * ((c.2+1 : ℕ) : ℚ)^g = 0 := by
    intro g hg
    let x : ℕ → ℚ := fun q => ∑ c ∈ range N ×ˢ range N with (c.1+1)*(c.2+1) = q, A c.1 c.2 * ((c.2+1 : ℕ) : ℚ)^g
    have key : ∀ n : ℕ, ∑ q ∈ range (N*N+1), x q * (q : ℚ)^n = 0 := by
      intro n
      have z : gapMap g f n = 0 := congrFun (h g hg) n
      rw [gap_coord small, ← sum_product'] at z
      rw [← z, ← sum_fiberwise_of_maps_to (s := range N ×ˢ range N) (t := range (N*N+1))
        (g := fun c => (c.1+1)*(c.2+1)) fun c hc => ?_]
      · refine sum_congr rfl fun q _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun c hc => ?_
        rw [(mem_filter.mp hc).2]; ring
      · rw [mem_product, mem_range, mem_range] at hc
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul hc.1 hc.2))
    exact powers_independent key p (Nat.lt_succ_of_le (Nat.mul_le_mul hu₀ hv₀))
  -- moments in the first factor, by symmetry
  have first : ∀ g < M, ∑ c ∈ S, A c.1 c.2 * ((c.1+1 : ℕ) : ℚ)^g = 0 := by
    intro g hg
    rw [← second g hg]
    refine sum_nbij' (fun c => (c.2, c.1)) (fun c => (c.2, c.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · intro c hc
      simp only [S, mem_filter, mem_product] at hc ⊢
      exact ⟨hc.1.symm, by rw [mul_comm]; exact hc.2⟩
    · intro c hc
      simp only [S, mem_filter, mem_product] at hc ⊢
      exact ⟨hc.1.symm, by rw [mul_comm]; exact hc.2⟩
    · intro c _
      simp only [A]
      rw [coord_symm symm]
  -- moments in the sum
  have sums : ∀ k < M, ∑ c ∈ S, A c.1 c.2 * ((c.1+1+(c.2+1) : ℕ) : ℚ)^k = 0 := by
    intro k hk
    have e : ∀ c ∈ S, A c.1 c.2 * ((c.1+1+(c.2+1) : ℕ) : ℚ)^k = ∑ i ∈ range (k+1),
        if 2*i ≤ k then (k.choose i * (p : ℚ)^i) * (A c.1 c.2 * ((c.2+1 : ℕ) : ℚ)^(k-2*i))
        else (k.choose i * (p : ℚ)^(k-i)) * (A c.1 c.2 * ((c.1+1 : ℕ) : ℚ)^(2*i-k)) := by
      intro c hc
      have hp : (p : ℚ) = ((c.1+1 : ℕ) : ℚ) * ((c.2+1 : ℕ) : ℚ) := by
        rw [← (mem_filter.mp hc).2]; push_cast; ring
      rw [Nat.cast_add, add_pow, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi := Nat.lt_succ_iff.mp (mem_range.mp hi)
      split
      · next l =>
        rw [hp, mul_pow, show k-i = i+(k-2*i) by omega, pow_add]; ring
      · next l =>
        rw [hp, mul_pow]
        nth_rw 1 [show i = (k-i)+(2*i-k) by omega]
        rw [pow_add]; ring
    rw [sum_congr rfl e, sum_comm]
    refine sum_eq_zero fun i hi => ?_
    have hi := Nat.lt_succ_iff.mp (mem_range.mp hi)
    split
    · rw [← mul_sum, second _ (by omega), mul_zero]
    · rw [← mul_sum, first _ (by omega), mul_zero]
  by_contra no
  let s : ℕ × ℕ → ℕ := fun c => c.1+1+(c.2+1)
  let W := (S.filter fun c => A c.1 c.2 ≠ 0).image s
  have mem₀ : (u₀, v₀) ∈ S := mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hu₀, mem_range.mpr hv₀⟩, rfl⟩
  have memW : s (u₀, v₀) ∈ W := mem_image_of_mem s (mem_filter.mpr ⟨mem₀, no⟩)
  have cardW : W.card ≤ M := by
    refine le_trans ?_ (hM p)
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard (t := (fun c : ℕ × ℕ => c.1+c.2) '' pairs E p) ?_
      ((pairs_finite E p).image _)).trans (Set.ncard_image_le (pairs_finite E p))
    intro w hw
    obtain ⟨c, hc, rfl⟩ := mem_image.mp (mem_coe.mp hw)
    obtain ⟨hS, hA⟩ := mem_filter.mp hc
    have prod := (mem_filter.mp hS).2
    obtain ⟨i, j, hf, hi, hj⟩ := coord_ne hA
    have inE : (i, j) ∈ E := by by_contra e; exact hf (supp i j e)
    rcases le_total c.1 c.2 with l | l
    · exact ⟨(c.1+1, c.2+1), ⟨by simp only; omega, by simp only; omega, prod, (i, j), inE,
        Or.inl ⟨by simp only; omega, by simp only; omega⟩⟩, rfl⟩
    · exact ⟨(c.2+1, c.1+1), ⟨by simp only; omega, by simp only; omega, by rw [mul_comm]; exact prod, (i, j), inE,
        Or.inr ⟨by simp only; omega, by simp only; omega⟩⟩, by simp only [s]; omega⟩
  let r : Polynomial ℚ := ∏ w ∈ W.erase (s (u₀, v₀)), (Polynomial.X - Polynomial.C (w : ℚ))
  have deg : r.natDegree < M := by
    have : r.natDegree = (W.erase (s (u₀, v₀))).card := Polynomial.natDegree_prod_of_monic _ _
      (fun w _ => Polynomial.monic_X_sub_C _) |>.trans
        (by simp only [Polynomial.natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one])
    rw [this, card_erase_of_mem memW]
    have := card_pos.mpr ⟨_, memW⟩
    omega
  have all : ∑ c ∈ S, A c.1 c.2 * r.eval ((s c : ℕ) : ℚ) = 0 := by
    simp only [Polynomial.eval_eq_sum_range' deg, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun k hk => ?_
    rw [← mul_zero (r.coeff k), ← sums k (mem_range.mp hk), mul_sum]
    exact sum_congr rfl fun c _ => by simp only [s]; ring
  have one : ∀ c ∈ S, A c.1 c.2 * r.eval ((s c : ℕ) : ℚ) =
      if s c = s (u₀, v₀) then A u₀ v₀ * r.eval ((s (u₀, v₀) : ℕ) : ℚ) else 0 := by
    intro c hc
    split
    · next e =>
      rw [e]
      congr 1
      have p1 := (mem_filter.mp hc).2
      have zeroed : ((c.1 : ℤ)-u₀)*((c.1 : ℤ)-v₀) = 0 := by
        have p1 : ((c.1 : ℤ)+1)*((c.2 : ℤ)+1) = (u₀+1)*(v₀+1) := by exact_mod_cast p1
        have e : (c.1 : ℤ)+1+(c.2+1) = u₀+1+(v₀+1) := by exact_mod_cast e
        have c2 : (c.2 : ℤ) = u₀+v₀-c.1 := by linarith
        rw [c2] at p1
        linear_combination -p1
      simp only [s] at e
      rcases mul_eq_zero.mp zeroed with z | z
      · have a : c.1 = u₀ := by omega
        have b : c.2 = v₀ := by omega
        rw [a, b]
      · have a : c.1 = v₀ := by omega
        have b : c.2 = u₀ := by omega
        rw [a, b]
        exact coord_symm symm _ _
    · next e =>
      by_cases z : A c.1 c.2 = 0
      · rw [z, zero_mul]
      · rw [Polynomial.eval_prod, prod_eq_zero (mem_erase.mpr ⟨e, mem_image_of_mem s (mem_filter.mpr ⟨hc, z⟩)⟩)
          (by simp), mul_zero]
  rw [sum_congr rfl one, ← sum_filter, sum_const, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, card_eq_zero] at all
  rcases all with e | e
  · have mem : (u₀, v₀) ∈ S.filter fun c => s c = s (u₀, v₀) := mem_filter.mpr ⟨mem₀, rfl⟩
    rw [e] at mem
    exact absurd mem (notMem_empty _)
  · refine (mul_ne_zero no ?_) e
    rw [Polynomial.eval_prod, prod_ne_zero_iff]
    intro w hw
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact fun e => (mem_erase.mp hw).1 (Nat.cast_injective e).symm

end SignProjection.Spanning.Tables
