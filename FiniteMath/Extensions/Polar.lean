module

public import FiniteMath.Extensions.Ternary

@[expose] public section

/-!
Upper bound for a pair of spanning point sets with three scalar products,
and for an origin-symmetric set and its ordinary polar in dual lattices.
The finiteness conclusion needs no prior boundedness or discreteness lemma.
-/

namespace TernaryProduct

open Matrix Module
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {X Y : Set (I → ℝ)}

def Three (X Y : Set (I → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, x ⬝ᵥ y = -1 ∨ x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1

theorem Three.swap (h : Three X Y) : Three Y X := by
  intro y hy x hx
  rw [dotProduct_comm]
  exact h x hx y hy

private theorem separate (hs : Submodule.span ℝ Y = ⊤) {x x' : I → ℝ}
    (h : ∀ y ∈ Y, x ⬝ᵥ y = x' ⬝ᵥ y) : x = x' := by
  apply sub_eq_zero.mp
  apply dotProduct_eq_zero
  intro z
  have hz : z ∈ Submodule.span ℝ Y := by rw [hs]; exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem v hv => rw [sub_dotProduct, h v hv, sub_self]
  | zero => exact dotProduct_zero _
  | add _ _ _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
  | smul _ _ _ ha => rw [dotProduct_smul, ha, smul_zero]

/-- A finite spanning family of tests distinguishes every point. -/
theorem Three.finite (h : Three X Y) (hs : Submodule.span ℝ Y = ⊤) : X.Finite := by
  obtain ⟨B, sub, span, lin⟩ := exists_linearIndependent ℝ Y
  let _ : Finite B := lin.finite
  let f : X → B → Fin 3 := fun x y =>
    if x.val ⬝ᵥ y.val = -1 then 0 else if x.val ⬝ᵥ y.val = 0 then 1 else 2
  refine Set.finite_coe_iff.mp (Finite.of_injective f ?_)
  intro x z eq
  apply Subtype.ext
  apply separate (span.trans hs)
  intro y hy
  have he := congrFun eq (⟨y, hy⟩ : B)
  rcases h x.val x.property y (sub hy) with hx | hx | hx <;>
    rcases h z.val z.property y (sub hy) with hz | hz | hz <;>
    norm_num [f, hx, hz] at he <;> norm_num [hx, hz]

/-- The explicit real function in the upper bound. -/
def limit (d : ℕ) : ℝ :=
  (2 * (d : ℝ) + (1 + Real.sqrt (1 + 8 * (d : ℝ))) / 2) * (3 : ℝ)^d

private theorem limit_mono {r d : ℕ} (hr : r ≤ d) : limit r ≤ limit d := by
  have he : (r : ℝ) ≤ d := by exact_mod_cast hr
  unfold limit
  refine mul_le_mul ?_ (pow_le_pow_right₀ (by norm_num) hr) (by positivity) (by positivity)
  have hs : Real.sqrt (1 + 8 * (r : ℝ)) ≤ Real.sqrt (1 + 8 * (d : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

theorem Three.upper (h : Three X Y) (hx : Submodule.span ℝ X = ⊤)
    (hy : Submodule.span ℝ Y = ⊤) :
    (X.ncard : ℝ) * Y.ncard ≤ limit (Fintype.card I) := by
  let _ : Fintype X := (h.finite hy).fintype
  let _ : Fintype Y := (h.swap.finite hx).fintype
  let A : Matrix X I ℝ := Matrix.of fun x i => x.val i
  let B : Matrix I Y ℝ := Matrix.of fun i y => y.val i
  let T : Matrix X Y ℤ := Matrix.of fun x y =>
    if x.val ⬝ᵥ y.val = -1 then -1 else if x.val ⬝ᵥ y.val = 0 then 0 else 1
  have val (x : X) (y : Y) : (T x y : ℝ) = x.val ⬝ᵥ y.val := by
    rcases h x x.property y y.property with e | e | e <;> norm_num [T, e]
  have factor : T.map (Int.castRingHom ℝ) = A * B := by
    ext x y
    exact val x y
  have rows : Function.Injective T.row := by
    intro x z e
    apply Subtype.ext
    apply separate hy
    intro y hmem
    let v : Y := ⟨y, hmem⟩
    exact (val x v).symm.trans ((congrArg ((fun n : ℤ => (n : ℝ))) (congrFun e v)).trans (val z v))
  have cols : Function.Injective T.col := by
    intro y z e
    apply Subtype.ext
    apply separate hx
    intro x hmem
    let v : X := ⟨x, hmem⟩
    rw [dotProduct_comm, dotProduct_comm z.val]
    exact (val v y).symm.trans ((congrArg ((fun n : ℤ => (n : ℝ))) (congrFun e v)).trans (val v z))
  have allowed (x : X) (y : Y) : T x y = -1 ∨ T x y = 0 ∨ T x y = 1 := by
    simp only [T, Matrix.of_apply]
    split_ifs <;> simp
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
  apply (product T rows cols allowed).trans
  apply limit_mono
  rw [factor]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

/-- Integral dual of a set of vectors. -/
def dual (L : Set (I → ℝ)) : Set (I → ℝ) :=
  {y | ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ y = (z : ℝ)}

/-- Ordinary polar, using pairing at most one. -/
def polar (K : Set (I → ℝ)) : Set (I → ℝ) := {y | ∀ x ∈ K, x ⬝ᵥ y ≤ 1}

theorem polar_three (K L : Set (I → ℝ)) (hs : ∀ x ∈ K, -x ∈ K) :
    Three (K ∩ L) (polar K ∩ dual L) := by
  intro x hx y hy
  obtain ⟨z, hz⟩ := hy.2 x hx.2
  have hi := hy.1 x hx.1
  have lo := hy.1 (-x) (hs x hx.1)
  rw [neg_dotProduct, hz] at lo
  rw [hz] at hi ⊢
  have hlow : -1 ≤ z := by exact_mod_cast (show -1 ≤ (z : ℝ) by linarith)
  have hhigh : z ≤ 1 := by exact_mod_cast hi
  have alt : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases alt with e | e | e <;> simp [e]

/-- Product bound in dual lattices. It suffices that the two point sets span. -/
theorem polar_bound (K L : Set (I → ℝ)) (hs : ∀ x ∈ K, -x ∈ K)
    (hx : Submodule.span ℝ (K ∩ L) = ⊤) (hy : Submodule.span ℝ (polar K ∩ dual L) = ⊤) :
    (K ∩ L).Finite ∧ (polar K ∩ dual L).Finite ∧
      ((K ∩ L).ncard : ℝ) * (polar K ∩ dual L).ncard ≤ limit (Fintype.card I) := by
  have h := polar_three K L hs
  exact ⟨h.finite hy, h.swap.finite hx, h.upper hx hy⟩

end
end TernaryProduct
