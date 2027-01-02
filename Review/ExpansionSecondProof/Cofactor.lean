module

public import Review.ExpansionSecondProof.Letter
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! # The vector of cofactors of a set of rows

A minimal dependence modulo p on s columns is determined by s-1 rows. The cofactors of these
rows give an integral vector, chosen without knowing p, that is proportional to it modulo p. -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Matrix Module
open scoped Classical Nat

/-! ## Minors over a commutative ring -/

section Minors
variable {R : Type*} [CommRing R] {k : ℕ}

def minors (A : Matrix (Fin k) (Fin (k+1)) R) : Fin (k+1) → R :=
  fun j => (-1) ^ (j : ℕ) * (A.submatrix id j.succAbove).det

/-- One further row on top of A. -/
def border (r : Fin (k+1) → R) (A : Matrix (Fin k) (Fin (k+1)) R) :
    Matrix (Fin (k+1)) (Fin (k+1)) R :=
  Matrix.of (Fin.cons r fun i => A i : Fin (k+1) → Fin (k+1) → R)

theorem minors_dot (A : Matrix (Fin k) (Fin (k+1)) R) (r : Fin (k+1) → R) :
    ∑ j, r j * minors A j = (border r A).det := by
  rw [det_succ_row_zero]
  refine sum_congr rfl fun j _ => ?_
  have : (border r A).submatrix Fin.succ j.succAbove =
      A.submatrix id j.succAbove := by
    ext a b
    rfl
  have h0 : border r A 0 j = r j := rfl
  rw [this, h0, minors]
  ring

theorem minors_row (A : Matrix (Fin k) (Fin (k+1)) R) (i : Fin k) :
    ∑ j, A i j * minors A j = 0 := by
  rw [minors_dot]
  exact det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm rfl

theorem minors_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix (Fin k) (Fin (k+1)) R)
    (j : Fin (k+1)) : f (minors A j) = minors (A.map f) j := by
  simp only [minors, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  rfl

end Minors

/-- If the kernel is a line, some k rows have cofactors spanning it. -/
theorem exists_rows_minors {F : Type*} [Field F] {m k : ℕ} (M : Matrix (Fin m) (Fin (k+1)) F)
    (w : Fin (k+1) → F) (hw : w ≠ 0) (hM : M *ᵥ w = 0)
    (huniq : ∀ z, M *ᵥ z = 0 → ∃ c : F, z = c • w) :
    ∃ I : Finset (Fin m), ∃ h : I.card = k, ∃ c : F, c ≠ 0 ∧
      minors (M.submatrix (I.orderEmbOfFin h) id) = c • w := by
  have hker : LinearMap.ker M.mulVecLin = Submodule.span F {w} := by
    ext z
    rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro h
      obtain ⟨c, rfl⟩ := huniq z h
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      rw [mulVec_smul, hM, smul_zero]
  have hrank : finrank F (Submodule.span F (Set.range M.row)) = k := by
    rw [finrank_span_range_row, ← finrank_range_mulVecLin]
    have h := M.mulVecLin.finrank_range_add_finrank_ker
    rw [hker, finrank_span_singleton hw, finrank_fin_fun] at h
    omega
  obtain ⟨f, hf, hspan, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range M.row)
  choose g hg using hf
  have hgi : Function.Injective g := by
    intro a b hab
    apply hli.injective
    rw [← hg a, ← hg b, hab]
  let I := univ.image g
  have hI : I.card = k := by
    rw [card_image_of_injective _ hgi, card_univ, Fintype.card_fin, hrank]
  let e := I.orderEmbOfFin hI
  have hσ (i : Fin k) : ∃ a, g a = e i := by
    obtain ⟨a, _, ha⟩ := mem_image.mp (I.orderEmbOfFin_mem hI i)
    exact ⟨a, ha⟩
  choose σ hσ using hσ
  have hσi : Function.Injective σ := by
    intro a b hab
    apply e.injective
    rw [← hσ a, ← hσ b, hab]
  let v := M.submatrix e id
  have hv : (fun i => v i) = f ∘ σ := by
    funext i
    change M (e i) = f (σ i)
    rw [← hσ i]
    exact hg (σ i)
  have hvli : LinearIndependent F (fun i => v i) := by
    rw [hv]
    exact hli.comp σ hσi
  refine ⟨I, hI, ?_⟩
  -- the cofactors do not vanish
  have hne : minors v ≠ 0 := by
    have hlt : Submodule.span F (Set.range fun i => v i) ≠ ⊤ := by
      intro h
      have h₁ := finrank_span_eq_card hvli
      rw [h, finrank_top, finrank_fin_fun, Fintype.card_fin] at h₁
      omega
    obtain ⟨x, hx⟩ : ∃ x, x ∉ Submodule.span F (Set.range fun i => v i) := by
      by_contra! h
      exact hlt (Submodule.eq_top_iff'.mpr h)
    have hc : LinearIndependent F (Fin.cons x (fun i => v i) : Fin (k+1) → Fin (k+1) → F) :=
      linearIndependent_finCons.mpr ⟨hvli, hx⟩
    have hd := (isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp
      (show LinearIndependent F (border x v).row from hc))
    intro h0
    apply hd.ne_zero
    rw [← minors_dot, h0]
    simp
  -- they annihilate every row
  have hall : M *ᵥ minors v = 0 := by
    funext i
    have hmem : M.row i ∈ Submodule.span F (Set.range fun i => v i) := by
      have hr : Set.range (fun i => v i) = Set.range f := by
        have hs : Function.Surjective σ := ((Fintype.bijective_iff_injective_and_card σ).mpr
          ⟨hσi, by rw [Fintype.card_fin, Fintype.card_fin, hrank]⟩).2
        rw [hv, hs.range_comp]
      rw [hr, hspan]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hz : ∀ r ∈ Submodule.span F (Set.range fun i => v i), ∑ j, r j * minors v j = 0 := by
      intro r hr
      induction hr using Submodule.span_induction with
      | mem r hr => obtain ⟨a, rfl⟩ := hr; exact minors_row v a
      | zero => simp
      | add a b _ _ ha hb => simp only [Pi.add_apply, add_mul, sum_add_distrib, ha, hb, add_zero]
      | smul c a _ ha => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, ha, mul_zero]
    exact hz _ hmem
  obtain ⟨c, hc⟩ := huniq _ hall
  refine ⟨c, ?_, hc⟩
  rintro rfl
  exact hne (by rw [hc, zero_smul])

/-! ## Cofactors of a sample of rows -/

variable {m N : ℕ}

/-- The integral value of the combination u on a row. -/
def dot (u : Fin N → ℤ) (y : Fin N → Fin 5) : ℤ := ∑ j, u j * val (y j)

/-- The cofactors on the columns S of the rows I, extended by zero. -/
def cof (S : Finset (Fin N)) (I : Finset (Fin m)) (B : Fin m → Fin N → Fin 5) : Fin N → ℤ :=
  if h : S.card = I.card + 1 then
    Function.extend (S.orderEmbOfFin h)
      (minors (Matrix.of fun a b => val (B (I.orderEmbOfFin rfl a) (S.orderEmbOfFin h b)))) 0
  else 0

theorem cof_congr (S : Finset (Fin N)) (I : Finset (Fin m)) (B B' : Fin m → Fin N → Fin 5)
    (h : ∀ i ∈ I, B i = B' i) : cof S I B = cof S I B' := by
  unfold cof
  split
  · congr 3
    funext a b
    rw [h _ (I.orderEmbOfFin_mem rfl a)]
  · rfl

theorem dot_extend {k : ℕ} (c : Fin k ↪o Fin N) (u : Fin k → ℤ) (y : Fin N → Fin 5) :
    dot (Function.extend c u 0) y = ∑ j, val (y (c j)) * u j := by
  unfold dot
  rw [← sum_subset (subset_univ (univ.image c))]
  · rw [sum_image (fun a _ b _ h => c.injective h)]
    refine sum_congr rfl fun j _ => ?_
    rw [c.injective.extend_apply, mul_comm]
  · intro x _ hx
    rw [Function.extend_apply', Pi.zero_apply, zero_mul]
    rintro ⟨j, rfl⟩
    exact hx (mem_image_of_mem c (mem_univ j))

theorem dot_cof_mem (S : Finset (Fin N)) (I : Finset (Fin m)) (B : Fin m → Fin N → Fin 5)
    {i : Fin m} (hi : i ∈ I) : dot (cof S I B) (B i) = 0 := by
  unfold cof
  split
  next h =>
    rw [dot_extend]
    obtain ⟨a, ha⟩ : ∃ a, I.orderEmbOfFin rfl a = i := by
      have : i ∈ Set.range (I.orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]; exact hi
      exact this
    have := minors_row (Matrix.of fun a b =>
      val (B (I.orderEmbOfFin rfl a) (S.orderEmbOfFin h b))) a
    simpa only [of_apply, ha] using this
  next => simp [dot]

theorem abs_val_le (a : Fin 5) : |val a| ≤ 2 := by
  fin_cases a <;> simp [val]

theorem abs_dot_cof_le (S : Finset (Fin N)) (I : Finset (Fin m)) (B : Fin m → Fin N → Fin 5)
    (y : Fin N → Fin 5) : |dot (cof S I B) y| ≤ (S.card)! * 2 ^ S.card := by
  unfold cof
  split
  next h =>
    rw [dot_extend, minors_dot]
    have hb : ∀ a b, AbsoluteValue.abs (border (fun j => val (y (S.orderEmbOfFin h j)))
        (Matrix.of fun a b => val (B (I.orderEmbOfFin rfl a) (S.orderEmbOfFin h b))) a b) ≤
          (2 : ℤ) := by
      intro a b
      refine Fin.cases ?_ (fun a => ?_) a
      · exact abs_val_le (y (S.orderEmbOfFin h b))
      · exact abs_val_le (B (I.orderEmbOfFin rfl a) (S.orderEmbOfFin h b))
    have := det_le hb
    rw [Fintype.card_fin, nsmul_eq_mul] at this
    refine le_trans this (le_of_eq ?_)
    rw [h]
  next => simp [dot]

/-- A minimal dependence modulo p is recovered by the cofactors. -/
theorem exists_cof {p : ℕ} [Fact p.Prime] (B : Fin m → Fin N → Fin 5) (w : Fin N → ZMod p)
    (hw : w ≠ 0) (hB : ∀ i, test w (B i) = 0) :
    ∃ (S : Finset (Fin N)) (I : Finset (Fin m)), S.card = I.card + 1 ∧
      S.card ≤ (univ.filter fun j => w j ≠ 0).card ∧
      (univ.filter fun j => ((cof S I B j : ℤ) : ZMod p) ≠ 0) = S ∧
      ∀ i, ((dot (cof S I B) (B i) : ℤ) : ZMod p) = 0 := by
  -- choose a nonzero relation of smallest support
  let P (n : ℕ) : Prop := ∃ z : Fin N → ZMod p, z ≠ 0 ∧ (∀ i, test z (B i) = 0) ∧
    (univ.filter fun j => z j ≠ 0).card = n
  have hP : ∃ n, P n := ⟨_, w, hw, hB, rfl⟩
  obtain ⟨z, hz, hzB, hzc⟩ := Nat.find_spec hP
  have hmin : ∀ z' : Fin N → ZMod p, z' ≠ 0 → (∀ i, test z' (B i) = 0) →
      (univ.filter fun j => z j ≠ 0).card ≤ (univ.filter fun j => z' j ≠ 0).card := by
    intro z' h₁ h₂
    rw [hzc]
    exact Nat.find_min' hP ⟨z', h₁, h₂, rfl⟩
  set S := univ.filter fun j => z j ≠ 0 with hS
  have hSpos : 0 < S.card := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by omega⟩
  let c := S.orderEmbOfFin hk
  have hcS (j : Fin (k+1)) : c j ∈ S := S.orderEmbOfFin_mem hk j
  let M : Matrix (Fin m) (Fin (k+1)) (ZMod p) := Matrix.of fun i j => (val (B i (c j)) : ZMod p)
  let z₁ : Fin (k+1) → ZMod p := z ∘ c
  -- extending a vector on S
  have hext (u : Fin (k+1) → ZMod p) (i : Fin m) :
      test (Function.extend c u 0) (B i) = (M *ᵥ u) i := by
    unfold test
    rw [← sum_subset (subset_univ (univ.image c))]
    · rw [sum_image (fun a _ b _ h => c.injective h)]
      refine sum_congr rfl fun j _ => ?_
      rw [c.injective.extend_apply, mul_comm]
      rfl
    · intro x _ hx
      rw [Function.extend_apply', Pi.zero_apply, zero_mul]
      rintro ⟨j, rfl⟩
      exact hx (mem_image_of_mem c (mem_univ j))
  have hrange (x : Fin N) (hx : x ∈ S) : ∃ j, c j = x := by
    have : x ∈ Set.range c := by rw [range_orderEmbOfFin]; exact hx
    exact this
  have hzext : Function.extend c z₁ 0 = z := by
    funext x
    by_cases hx : x ∈ S
    · obtain ⟨j, rfl⟩ := hrange x hx
      rw [c.injective.extend_apply]; rfl
    · rw [Function.extend_apply', Pi.zero_apply]
      · by_contra h
        exact hx (mem_filter.mpr ⟨mem_univ _, Ne.symm h⟩)
      · rintro ⟨j, rfl⟩
        exact hx (hcS j)
  have hz₁ : ∀ j, z₁ j ≠ 0 := fun j => (mem_filter.mp (hcS j)).2
  have hMz : M *ᵥ z₁ = 0 := by
    funext i
    rw [← hext, hzext, hzB]; rfl
  have huniq : ∀ u, M *ᵥ u = 0 → ∃ d : ZMod p, u = d • z₁ := by
    intro u hu
    refine ⟨u 0 / z₁ 0, ?_⟩
    by_contra hne
    let u' := u - (u 0 / z₁ 0) • z₁
    have hu' : u' ≠ 0 := sub_ne_zero.mpr hne
    have hu₀ : u' 0 = 0 := by
      simp [u', div_mul_cancel₀ _ (hz₁ 0)]
    have hMu : M *ᵥ u' = 0 := by
      simp only [u', mulVec_sub, mulVec_smul, hu, hMz, smul_zero, sub_zero]
    have h₁ := hmin (Function.extend c u' 0) (by
      intro h
      apply hu'
      funext j
      have := congrFun h (c j)
      rwa [c.injective.extend_apply] at this) (fun i => by rw [hext, hMu]; rfl)
    have h₂ : (univ.filter fun j => Function.extend c u' 0 j ≠ 0) ⊆ S.erase (c 0) := by
      intro x hx
      have hx := (mem_filter.mp hx).2
      by_cases hr : ∃ j, c j = x
      · obtain ⟨j, rfl⟩ := hr
        rw [c.injective.extend_apply] at hx
        refine mem_erase.mpr ⟨?_, hcS j⟩
        intro h
        rw [c.injective h] at hx
        exact hx hu₀
      · rw [Function.extend_apply' _ _ _ hr] at hx
        exact absurd rfl hx
    have := card_le_card h₂
    rw [card_erase_of_mem (hcS 0)] at this
    omega
  obtain ⟨I, hI, d, hd, hmd⟩ := exists_rows_minors M z₁ (by
    intro h; exact hz₁ 0 (congrFun h 0)) hMz huniq
  subst hI
  refine ⟨S, I, hk, hzc ▸ Nat.find_min' hP ⟨w, hw, hB, rfl⟩, ?_, ?_⟩
  all_goals
    have hcof (j : Fin (I.card+1)) : ((cof S I B (c j) : ℤ) : ZMod p) = d * z₁ j := by
      unfold cof
      rw [dite_eq_left hk, c.injective.extend_apply]
      have h₁ := minors_map (Int.castRingHom (ZMod p))
        (Matrix.of fun a b => val (B (I.orderEmbOfFin rfl a) (S.orderEmbOfFin hk b))) j
      rw [eq_intCast] at h₁
      rw [h₁]
      exact congrFun hmd j
    have hcof' (x : Fin N) (hx : x ∉ S) : cof S I B x = 0 := by
      unfold cof
      rw [dite_eq_left hk, Function.extend_apply', Pi.zero_apply]
      rintro ⟨j, rfl⟩
      exact hx (hcS j)
  · ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      by_contra hx
      rw [hcof' x hx] at h
      exact h (by simp)
    · intro hx
      obtain ⟨j, rfl⟩ := hrange x hx
      rw [hcof]
      exact mul_ne_zero hd (hz₁ j)
  · intro i
    have : ((dot (cof S I B) (B i) : ℤ) : ZMod p) = d * test z (B i) := by
      unfold dot test
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ S
      · obtain ⟨j, rfl⟩ := hrange x hx
        rw [hcof]; simp only [z₁, Function.comp_apply]; ring
      · have hzx : z x = 0 := by
          by_contra h
          exact hx (mem_filter.mpr ⟨mem_univ _, h⟩)
        rw [hcof' x hx, hzx]; simp
    rw [this, hzB, mul_zero]

end FiniteMath.SecondTerm
end
