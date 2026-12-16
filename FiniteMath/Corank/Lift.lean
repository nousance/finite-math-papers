module

public import FiniteMath.Corank.Sparse
public import FiniteMath.Corank.Corner

@[expose] public section

/-!
# Independent dyadic kernel directions

An integral null vector with an odd entry gives one pivot over every
dyadic modulus. Delete that column and repeat. At each step the deleted
column lowers the number of required directions by one. The newly found
directions can correct the old one at every later pivot. This constructs
a graph without assuming that a basis over the rationals stays independent
after reduction.
-/

noncomputable section
namespace Lift
open Matrix
open scoped Classical

variable {m n k : ℕ}

section Integral

/-- Clearing denominators of a single rational null vector. -/
lemma integer_null (M : Matrix (Fin m) (Fin n) ℤ)
    (hr : (M.map (Int.castRingHom ℚ)).rank < n) :
    ∃ v : Fin n → ℤ, M *ᵥ v = 0 ∧ v ≠ 0 := by
  let Q := M.map (Int.castRingHom ℚ)
  have hker : LinearMap.ker Q.mulVecLin ≠ ⊥ := by
    intro h
    have he := Q.mulVecLin.finrank_range_add_finrank_ker
    rw [h, finrank_bot, add_zero, Matrix.finrank_range_mulVecLin, Module.finrank_pi,
      Fintype.card_fin] at he
    exact hr.ne he
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker, mulVecLin_apply] at hx
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  have hbx (i : Fin n) : ∃ a : ℤ, (a : ℚ) = (b.val : ℚ) * x i := by
    obtain ⟨a, ha⟩ := hb i
    rw [zsmul_eq_mul] at ha
    exact ⟨a, ha⟩
  choose v hv using hbx
  have he : (Int.castRingHom ℚ) ∘ v = (b.val : ℚ) • x := funext hv
  refine ⟨v, ?_, ?_⟩
  · funext i
    apply Int.cast_injective (α := ℚ)
    change Int.castRingHom ℚ ((M *ᵥ v) i) = ((0 : ℤ) : ℚ)
    rw [RingHom.map_mulVec, he, mulVec_smul, hx, smul_zero, Int.cast_zero]
    rfl
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
    have hb0 : (b.val : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero b.property)
    intro h
    apply mul_ne_zero hb0 (show x i ≠ 0 from hi)
    rw [← hv i, h, Pi.zero_apply, Int.cast_zero]

/-- Among all nonzero entries of integral null vectors choose one of
smallest absolute value. If every entry is even, halving contradicts
minimality. The pivot itself need only be odd somewhere in that vector. -/
lemma odd_null (M : Matrix (Fin m) (Fin n) ℤ)
    (hr : (M.map (Int.castRingHom ℚ)).rank < n) :
    ∃ (p : Fin n) (v : Fin n → ℤ), M *ᵥ v = 0 ∧ ¬(2:ℤ) ∣ v p := by
  let P (d : ℕ) := ∃ (v : Fin n → ℤ) (i : Fin n),
    M *ᵥ v = 0 ∧ v i ≠ 0 ∧ (v i).natAbs = d
  have hex : ∃ d, P d := by
    obtain ⟨v, hv, hne⟩ := integer_null M hr
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨_, v, i, hv, hi, rfl⟩
  obtain ⟨v, i, hv, hne, hi⟩ := Nat.find_spec hex
  by_contra! hn
  have hd (j : Fin n) : ∃ a : ℤ, v j = 2 * a := hn j v hv
  choose w hw using hd
  have he : v = (2:ℤ) • w := funext hw
  have hmw : M *ᵥ w = 0 := by
    rw [he, mulVec_smul] at hv
    funext j
    exact (mul_eq_zero.mp (congrFun hv j : (2:ℤ) * (M *ᵥ w) j = 0)).resolve_left (by decide)
  have hw0 : w i ≠ 0 := right_ne_zero_of_mul (by rw [← hw]; exact hne : (2:ℤ) * w i ≠ 0)
  have hmin := Nat.find_min' hex (show P (w i).natAbs from ⟨w, i, hmw, hw0, rfl⟩)
  rw [← hi, hw i, Int.natAbs_mul, show Int.natAbs 2 = 2 by rfl] at hmin
  have hpos : (w i).natAbs ≠ 0 := mt Int.natAbs_eq_zero.mp hw0
  omega

private lemma unit_of_odd {a : ℤ} (ha : ¬(2:ℤ) ∣ a) (J : ℕ) :
    IsUnit (a : ZMod (2^J)) := by
  have hd : ¬2 ∣ a.natAbs := fun h => ha (Int.natAbs_dvd_natAbs.mp h)
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right J
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
  rw [← Int.cast_natCast, Int.natCast_natAbs] at hu
  rcases le_or_gt 0 a with h | h
  · rwa [abs_of_nonneg h] at hu
  · rwa [abs_of_neg h, Int.cast_neg, IsUnit.neg_iff] at hu

/-- A normalized kernel direction, also valid for J=0. -/
theorem one_direction (M : Matrix (Fin m) (Fin n) ℤ)
    (hr : (M.map (Int.castRingHom ℚ)).rank < n) (J : ℕ) :
    ∃ (p : Fin n) (v : Fin n → ZMod (2^J)), v p = 1 ∧
      M.map (Int.castRingHom (ZMod (2^J))) *ᵥ v = 0 := by
  obtain ⟨p, w, hw, hp⟩ := odd_null M hr
  let f := Int.castRingHom (ZMod (2^J))
  have he : M.map f *ᵥ (f ∘ w) = 0 := by
    funext i
    rw [← RingHom.map_mulVec, hw, Pi.zero_apply, map_zero]
    rfl
  refine ⟨p, (f (w p))⁻¹ • (f ∘ w), ZMod.inv_mul_of_unit _ (unit_of_odd hp J), ?_⟩
  rw [mulVec_smul, he, smul_zero]

end Integral

section Graph
variable {R : Type*} [CommRing R]

/-- The pivot projection is a left inverse to the parameterization. -/
def HasGraph (M : Matrix (Fin m) (Fin n) R) (k : ℕ) : Prop :=
  ∃ (I : Fin k ↪ Fin n) (V : (Fin k → R) →+ (Fin n → R)),
    (∀ z i, V z (I i) = z i) ∧ ∀ z, M *ᵥ V z = 0

private def insertZero (p : Fin (n+1)) : (Fin n → R) →+ (Fin (n+1) → R) where
  toFun w := p.insertNth (α := fun _ => R) 0 w
  map_zero' := by
    funext i
    cases i using Fin.succAboveCases p <;> simp
  map_add' := by
    intro a b
    funext i
    cases i using Fin.succAboveCases p <;> simp

private lemma insertZero_mul (M : Matrix (Fin m) (Fin (n+1)) R)
    (p : Fin (n+1)) (w : Fin n → R) :
    M *ᵥ insertZero p w = M.submatrix id p.succAbove *ᵥ w := by
  funext i
  change (∑ j, M i j * p.insertNth (α := fun _ => R) 0 w j) = _
  rw [Fin.sum_univ_succAbove _ p]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero, zero_add]
  rfl

/-- Leave the first parameter free. Subtract its contribution to the
remaining pivot coordinates before calling the smaller graph. -/
private def adjust (v : Fin (n+1) → R) (s : Fin k → Fin (n+1)) :
    (Fin (k+1) → R) →+ (Fin k → R) where
  toFun z i := z i.succ - z 0 * v (s i)
  map_zero' := by ext; simp
  map_add' := by
    intro a b
    funext i
    simp only [Pi.add_apply]
    ring

theorem graph_step (M : Matrix (Fin m) (Fin (n+1)) R)
    (p : Fin (n+1)) (v : Fin (n+1) → R) (hp : v p = 1) (hv : M *ᵥ v = 0)
    (h : HasGraph (M.submatrix id p.succAbove) k) : HasGraph M (k+1) := by
  obtain ⟨I, V, hI, hV⟩ := h
  let s := p.succAbove ∘ I
  have hinj : Function.Injective (Fin.cons p s : Fin (k+1) → Fin (n+1)) := by
    rw [Fin.cons_injective_iff]
    exact ⟨fun ⟨i, hi⟩ => Fin.succAbove_ne p (I i) hi,
      Fin.succAbove_right_injective.comp I.injective⟩
  let W : (Fin (k+1) → R) →+ (Fin (n+1) → R) := {
    toFun z := z 0 • v + insertZero p (V (adjust v s z))
    map_zero' := by simp
    map_add' := by
      intro a b
      simp only [Pi.add_apply, add_smul, map_add]
      exact add_add_add_comm _ _ _ _
  }
  refine ⟨⟨Fin.cons p s, hinj⟩, W, ?_, ?_⟩
  · intro z i
    change (z 0 • v + insertZero p (V (adjust v s z))) ((Fin.cons p s : Fin (k+1) → Fin (n+1)) i) = z i
    cases i using Fin.cases with
    | zero => simp [insertZero, hp]
    | succ i =>
      simp [insertZero, s, hI, adjust]
  · intro z
    change M *ᵥ (z 0 • v + insertZero p (V (adjust v s z))) = 0
    rw [mulVec_add, mulVec_smul, hv, smul_zero, zero_add, insertZero_mul, hV]

/-- Induction on the requested number of directions, with the number
of rows fixed. No independence assumption on the nonpivot columns. -/
theorem integral_graph (M : Matrix (Fin m) (Fin n) ℤ) (hk : k ≤ n)
    (hr : (M.map (Int.castRingHom ℚ)).rank ≤ n-k) (J : ℕ) :
    HasGraph (M.map (Int.castRingHom (ZMod (2^J)))) k := by
  induction k generalizing n with
  | zero =>
    refine ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, 0, fun _ i => Fin.elim0 i, ?_⟩
    intro z
    exact Matrix.mulVec_zero _
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨p, v, hp, hv⟩ := one_direction M (by omega) J
      apply graph_step _ p v hp hv
      apply ih (M.submatrix id p.succAbove) (by omega)
      exact ((M.map (Int.castRingHom ℚ)).rank_submatrix_le id p.succAbove).trans
        (hr.trans (by omega))

end Graph

/-- Read binary arrays over an arbitrary target, including a nonfield.
On a field this agrees definitionally with SignRank.bits. -/
def bits (R : Type*) [Zero R] [One R] (W : SignRank.Square n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if W i j then 1 else 0

lemma bits_map (R : Type*) [Ring R] (W : SignRank.Square n) :
    (bits ℤ W).map (Int.castRingHom R) = bits R W := by
  ext i j
  cases h : W i j <;> simp [bits, h]

/-- A characteristic-zero corank of at least k supplies a graph of k
independent directions in the kernel modulo any power of two. -/
theorem kernel_graph (K : Type*) [Field K] [CharZero K]
    (W : SignRank.Square n) (hk : k ≤ n) (hr : (SignRank.bits K W).rank ≤ n-k) (J : ℕ) :
    ∃ (I : Fin k ↪ Fin n) (V : (Fin k → ZMod (2^J)) →+ (Fin n → ZMod (2^J))),
      (∀ z i, V z (I i) = z i) ∧ ∀ z, bits (ZMod (2^J)) W *ᵥ V z = 0 := by
  have hq : (bits ℚ W).rank ≤ n-k := (Corner.reduction_le ℚ K W).trans hr
  have h := integral_graph (bits ℤ W) hk (by rw [bits_map]; exact hq) J
  rw [bits_map] at h
  exact h

/-- Sorting the pivots ensures that their locations alone identify the
coordinate order. There are at most n choose k possibilities. -/
theorem kernel_graph_sorted (K : Type*) [Field K] [CharZero K]
    (W : SignRank.Square n) (hk : k ≤ n) (hr : (SignRank.bits K W).rank ≤ n-k) (J : ℕ) :
    ∃ (S : Corner.Positions n k) (V : (Fin k → ZMod (2^J)) →+ (Fin n → ZMod (2^J))),
      (∀ z i, V z (Corner.pick S i) = z i) ∧ ∀ z, bits (ZMod (2^J)) W *ᵥ V z = 0 := by
  obtain ⟨I, V, hI, hV⟩ := kernel_graph K W hk hr J
  let S : Corner.Positions n k := ⟨Finset.univ.image I, by
    rw [Finset.card_image_of_injective _ I.injective, Finset.card_univ, Fintype.card_fin]⟩
  have hrange : Set.range (Corner.pick S) = Set.range I := by
    rw [Corner.pick, Finset.range_orderEmbOfFin]
    simp [S]
  have h (i : Fin k) : ∃ j, Corner.pick S j = I i := by
    change I i ∈ Set.range (Corner.pick S)
    rw [hrange]
    exact ⟨i, rfl⟩
  choose g hg using h
  let T : (Fin k → ZMod (2^J)) →+ (Fin k → ZMod (2^J)) := {
    toFun z := z ∘ g
    map_zero' := rfl
    map_add' _ _ := rfl
  }
  refine ⟨S, V.comp T, ?_, fun z => hV (T z)⟩
  intro z i
  have hi : Corner.pick S i ∈ Set.range I := hrange ▸ Set.mem_range_self i
  obtain ⟨j, hj⟩ := hi
  have hji : g j = i := (S.val.orderEmbOfFin S.property).injective ((hg j).trans hj)
  rw [AddMonoidHom.comp_apply, ← hj, hI]
  exact congrArg z hji

end Lift
