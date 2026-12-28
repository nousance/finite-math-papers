module

public import Review.BinaryProductProof.FrontParitySlice

@[expose] public section

/-! # Only the two specified columns agree on the zero half -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical


variable {m : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {M : Matrix X Y ℝ}

namespace Frame

variable (f : Frame M m) (i : Fin m)

theorem agree (iso : ∀ j, ¬ f.H.Adj i j) {y y' : Y}
    (eq : ∀ x : f.Half i, M x.val y = M x.val y') :
    ∀ j, j ≠ i → f.q j y = f.q j y' := by
  let a := fun j : {j // j ≠ i} => fun x : f.Half i => f.p j.val x.val
  have fac (y : Y) : ∑ j, f.q j.val y • a j = fun x : f.Half i => reduce M x.val y := by
    funext x
    rw [f.fac, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), x.property, zero_mul,
      zero_add, Finset.sum_subtype _ (p := fun j => j ≠ i)
        (F := inferInstanceAs (Fintype {j // j ≠ i})) (by simp)]
    simp only [a, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have c : ∑ j, f.q j.val y • a j = ∑ j, f.q j.val y' • a j := by
    rw [fac,fac]
    funext x
    simp [reduce, eq x]
  exact fun j hj => Fintype.linearIndependent_iffₛ.1 (f.half_indep i iso)
    (fun j => f.q j.val y) (fun j => f.q j.val y') c ⟨j,hj⟩

/-- A function taking equal values at zero and the unit vector is constant
on every fibre of the coordinate deletion. For a clique monomial this
is immediate except at the deleted singleton. -/
theorem fibre (iso : ∀ j, ¬ f.H.Adj i j) {v z : Y}
    (unit : ∀ j, f.q j v = if j = i then 1 else 0) (hz : ∀ j, f.q j z = 0)
    {y y' : Y} (same : ∀ j, j ≠ i → f.q j y = f.q j y')
    (g : Y → K) (flat : g v = g z) : g y = g y' := by
  suffices eq : g y - g y' = (f.q i y - f.q i y') * (g v - g z) by
    apply sub_eq_zero.1
    rw [eq, flat, sub_self, mul_zero]
  clear flat
  have mem := clique_top f.sep_q (-colex m) (show g ∈ ⊤ from trivial)
  induction mem using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b =>
    simp only [Pi.add_apply]
    rw [add_sub_add_comm, add_sub_add_comm, mul_add, a, b]
  | smul k _ _ a =>
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
    rw [a]; ring
  | mem g hg =>
    obtain ⟨t,rfl⟩ := hg
    dsimp only
    by_cases hi : i ∈ t.val
    · have he : t.val = {i} := Finset.eq_singleton_iff_unique_mem.2
        ⟨hi,fun j hj => by
          by_contra ne
          exact iso j (t.property hi hj (Ne.symm ne))⟩
      rw [he, monomial_single, unit i, hz i]
      simp
    · have eq (s u : Y) (h : ∀ j, j ≠ i → f.q j s = f.q j u) :
          monomial f.q t.val s = monomial f.q t.val u := by
        simp only [monomial, Finset.prod_apply]
        exact Finset.prod_congr rfl fun j hj => h j (by rintro rfl; exact hi hj)
      rw [eq y y' same, eq v z (fun j hj => by simp [unit j, hj, hz j]), sub_self,
        sub_self, mul_zero]

theorem delete_col (iso : ∀ j, ¬ f.H.Adj i j) {v : Y}
    (unit : ∀ j, f.q j v = if j = i then 1 else 0) {y y' : Y}
    (hy : y ≠ v) (hy' : y' ≠ v)
    (eq : ∀ x : f.Half i, M x.val y = M x.val y') : y = y' := by
  obtain ⟨z,hz⟩ := f.zero
  have flat := f.fibre i iso unit hz (f.agree i iso eq)
  by_contra ne
  by_cases h : z = y
  · have c := flat (fun t => if t = y' then 1 else 0) (by simp [h,ne,hy'.symm])
    simp [ne] at c
  · have c := flat (fun t => if t = y then 1 else 0) (by simp [h,hy.symm])
    simp [(Ne.symm ne)] at c

end Frame

end SignProjection.Front.Parity
