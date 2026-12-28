module

public import FiniteMath.Corank.Sparse
public import FiniteMath.Corank.Smooth
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Many light binary words share a small support

A weighted count of words, a passage from dyadic vectors to elements of order two, and a common
support for many light words in a space of small dimension.
-/

noncomputable section
namespace CorankFast
open Finset Sparse
open scoped BigOperators Classical

variable {N k t : ℕ}

/-- The word vanishes outside `I`. -/
def On (I : Finset (Fin N)) (v : Vec N) : Prop := ∀ i, v i ≠ 0 → i ∈ I

/-- Words of weight at most `s` on at most `M` positions, with `x M ≤ s`. -/
theorem ball (I : Finset (Fin N)) {x s M : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hM : (#I : ℝ) ≤ M)
    (hs : x * M ≤ s) (A : Finset (Vec N)) (hA : ∀ v ∈ A, On I v ∧ (weight v : ℝ) ≤ s) :
    (#A : ℝ) ≤ (Real.exp 1 / x) ^ s := by
  let g : Fin N → ZMod 2 → ℝ := fun i a => if a ≠ 0 then (if i ∈ I then x else 0) else 1
  have hg0 (i a) : 0 ≤ g i a := by unfold g; split_ifs <;> first | exact hx.le | norm_num
  have hsum : ∑ v : Vec N, ∏ i, g i (v i) = (1 + x) ^ #I := by
    rw [← Fintype.prod_sum g]
    have h (i : Fin N) : ∑ a, g i a = if i ∈ I then 1 + x else 1 := by
      rw [← Equiv.sum_comp bit]
      by_cases hi : i ∈ I <;> simp [bit, g, hi, add_comm]
    simp_rw [h]
    rw [Fintype.prod_ite_mem, prod_const]
  have hterm : ∀ v ∈ A, x ^ s ≤ ∏ i, g i (v i) := by
    intro v hv
    have he : ∏ i, g i (v i) = x ^ weight v := by
      unfold weight
      rw [← prod_const, prod_filter]
      apply prod_congr rfl
      intro i _
      by_cases hi : v i ≠ 0
      · simp [g, hi, (hA v hv).1 i hi]
      · simp [g, hi]
    rw [he, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hx hx1 (hA v hv).2
  have hmain : (#A : ℝ) * x ^ s ≤ Real.exp s := by
    calc (#A : ℝ) * x ^ s = ∑ _v ∈ A, x ^ s := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ A, ∏ i, g i (v i) := sum_le_sum hterm
      _ ≤ ∑ v : Vec N, ∏ i, g i (v i) :=
        sum_le_univ_sum_of_nonneg fun v => prod_nonneg fun i _ => hg0 i (v i)
      _ = (1 + x) ^ #I := hsum
      _ ≤ Real.exp x ^ #I := pow_le_pow_left₀ (by positivity)
        (by rw [add_comm]; exact Real.add_one_le_exp x) _
      _ = Real.exp ((#I : ℝ) * x) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp s := by
        apply Real.exp_le_exp.mpr
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_left hM hx.le).trans hs
  rw [Real.div_rpow (Real.exp_pos 1).le hx.le, ← Real.exp_mul, one_mul,
    le_div_iff₀ (Real.rpow_pos_of_pos hx s)]
  exact hmain

/-- Among many elements killed by `2^L`, multiples of differences give many of order two. -/
theorem digits {G : Type*} [AddCommGroup G] {B : ℕ} (L : ℕ) (Z : Finset G)
    (hZ : ∀ z ∈ Z, (2 ^ L : ℕ) • z = 0) (h : B ^ L < #Z) :
    ∃ Y : Finset G, B < #Y ∧ ∀ y ∈ Y, 2 • y = 0 ∧
      ∃ z ∈ Z, ∃ z' ∈ Z, ∃ i : ℕ, y = (2 ^ i : ℕ) • (z - z') := by
  induction L generalizing Z with
  | zero =>
    exfalso
    have : Z ⊆ {0} := fun z hz => by simpa using hZ z hz
    have := card_le_card this
    simp at this h
    omega
  | succ L ih =>
    let f : G → G := fun z => (2 ^ L : ℕ) • z
    have ne : Z.Nonempty := card_pos.mp (by omega)
    by_cases hB : B < #(Z.image f)
    · obtain ⟨z0, h0⟩ := ne
      refine ⟨(Z.image f).image (· - f z0), ?_, ?_⟩
      · rwa [card_image_of_injective _ (sub_left_injective)]
      · intro y hy
        obtain ⟨_, hx, rfl⟩ := mem_image.mp hy
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
        have e : f z - f z0 = (2 ^ L : ℕ) • (z - z0) := (smul_sub _ _ _).symm
        refine ⟨?_, z, hz, z0, h0, L, e⟩
        rw [e, ← mul_smul, ← pow_succ', smul_sub, hZ z hz, hZ z0 h0, sub_zero]
    · have hlt : #(Z.image f) * B ^ L < #Z := by
        refine lt_of_le_of_lt ?_ h
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (not_lt.mp hB)
      obtain ⟨c, _, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (fun a ha => mem_image_of_mem f ha) hlt
      obtain ⟨z0, h0⟩ : ({x ∈ Z | f x = c}).Nonempty := card_pos.mp (by omega)
      have h0' := mem_filter.mp h0
      obtain ⟨Y, hY, hy⟩ := ih (({x ∈ Z | f x = c}).image (· - z0)) (by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        rw [smul_sub]
        change f x - f z0 = 0
        rw [(mem_filter.mp hx).2, h0'.2, sub_self]) (by
        rwa [card_image_of_injective _ (sub_left_injective)])
      refine ⟨Y, hY, fun y hyY => ⟨(hy y hyY).1, ?_⟩⟩
      obtain ⟨z, hz, z', hz', i, e⟩ := (hy y hyY).2
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨x', hx', rfl⟩ := mem_image.mp hz'
      exact ⟨x, (mem_filter.mp hx).1, x', (mem_filter.mp hx').1, i, by rw [e, sub_sub_sub_cancel_right]⟩

/-- At most `k` coordinates outside `I` determine a word of the space there. -/
theorem coordinates_off (A : Submodule (ZMod 2) (Vec N)) (hA : Module.finrank (ZMod 2) A ≤ k)
    (I : Finset (Fin N)) :
    ∃ K : Finset (Fin N), #K ≤ k ∧ (∀ i ∈ K, i ∉ I) ∧
      ∀ y ∈ A, (∀ i ∈ K, y i = 0) → ∀ i ∉ I, y i = 0 := by
  let f (i : Fin N) : Module.Dual (ZMod 2) A := (LinearMap.proj i).comp A.subtype
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent (ZMod 2) (f '' {i | i ∉ I})
  have hbf : b.Finite := (Set.toFinite _).subset hb
  let _ : Fintype b := hbf.fintype
  have hcard : Fintype.card b ≤ k := by
    refine hli.fintype_card_le_finrank.trans ?_
    rwa [Subspace.dual_finrank_eq]
  choose g hg using fun x : b => hb x.property
  refine ⟨univ.image g, card_image_le.trans (by rwa [card_univ]), ?_, ?_⟩
  · intro i hi
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    exact (hg x).1
  · intro y hy h0 i hi
    have hmem : f i ∈ Submodule.span (ZMod 2) b := by
      rw [hspan]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    have hle : Submodule.span (ZMod 2) b ≤
        LinearMap.ker (Module.Dual.eval (ZMod 2) A ⟨y, hy⟩) := by
      rw [Submodule.span_le]
      intro φ hφ
      change φ ⟨y, hy⟩ = 0
      have e : φ = f (g ⟨φ, hφ⟩) := (hg ⟨φ, hφ⟩).2.symm
      rw [e]
      exact h0 _ (mem_image_of_mem g (mem_univ _))
    exact hle hmem

lemma weight_sub (x y : Vec N) : weight (x - y) ≤ weight x + weight y := by
  unfold weight
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro i hi
  by_contra h
  simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at h
  exact (mem_filter.mp hi).2 (by rw [Pi.sub_apply, h.1, h.2, sub_zero])

end CorankFast
