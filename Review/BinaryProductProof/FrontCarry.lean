module

public import Review.BinaryProductProof.FrontLift

@[expose] public section

/-! # Dividing out the first parity relation

The difference between a binary column and the corresponding sum of
basis columns is even. After division by two its parity is a sum over
unordered pairs. These new integral columns are still in the real span. -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical


variable {m : ℕ} {X Y : Type}

private theorem carry_sum (w : Fin m → K) (s : Finset (Fin m)) :
    ∃ z : ℤ, rep (∑ i ∈ s, w i) + 2 * z = ∑ i ∈ s, rep (w i) ∧
      (z : K) = ∑ i ∈ s, ∑ j ∈ s, if i < j then w i * w j else 0 := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨0, by simp⟩
  | insert a s lt ih =>
    obtain ⟨z, hz, eq⟩ := ih
    have ha : a ∉ s := fun h => lt_irrefl a (lt _ h)
    refine ⟨z + rep ((∑ i ∈ s, w i) * w a), ?_, ?_⟩
    · rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (w a)]
      linarith [rep_add (∑ i ∈ s, w i) (w a)]
    · rw [Int.cast_add, rep_cast, eq, Finset.sum_insert ha]
      have first : (∑ j ∈ insert a s, if a < j then w a * w j else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | h
        · simp
        · rw [ite_eq_right (lt i h).not_gt]
      rw [first, zero_add, Finset.sum_mul, Finset.sum_add_distrib.symm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_insert ha, ite_eq_left (lt _ hi), add_comm]

def quad (p : Fin m → X → K) (q : Fin m → Y → K) (x : X) (y : Y) : K :=
  ∑ ij : Fin m × Fin m, if ij.1 < ij.2 then
    (p ij.1 * p ij.2) x * (q ij.1 * q ij.2) y else 0

theorem carry_columns (p : Fin m → X → K) (q : Fin m → Y → K) (N : Matrix X Y K)
    (fac : ∀ x y, N x y = ∑ i, p i x * q i y) (S : Submodule ℝ (X → ℝ))
    (hp : ∀ i, (fun x => (rep (p i x) : ℝ)) ∈ S)
    (hn : ∀ y, (fun x => (rep (N x y) : ℝ)) ∈ S) :
    ∃ D : Y → X → ℤ, (∀ y, (fun x => (D y x : ℝ)) ∈ S) ∧
      ∀ x y, (D y x : K) = quad p q x y := by
  choose D hD h' using fun y x => carry_sum (fun i => p i x * q i y) Finset.univ
  refine ⟨D, ?_, ?_⟩
  · intro y
    have eq : (2 : ℝ) • (fun x => (D y x : ℝ)) =
        (∑ i, (rep (q i y) : ℝ) • (fun x => (rep (p i x) : ℝ))) -
        (fun x => (rep (N x y) : ℝ)) := by
      funext x
      have h := hD y x
      rw [← fac] at h
      simp only [rep_mul] at h
      have e := congrArg (fun z : ℤ => (z : ℝ)) h
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum] at e
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Finset.sum_apply]
      rw [eq_sub_iff_add_eq, add_comm]
      simpa only [mul_comm (rep (q _ _) : ℝ)] using e
    rw [← S.smul_mem_iff (by norm_num : (2 : ℝ) ≠ 0), eq]
    exact S.sub_mem (S.sum_mem fun i _ => S.smul_mem _ (hp i)) (hn y)
  · intro x y
    rw [h' y x, quad, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.mul_apply]
    split <;> ring

/-- Apply any column functional after the division. -/
def project (p : Fin m → X → K) (q : Fin m → Y → K) (g : (Y → K) →ₗ[K] K) (x : X) :=
  g (quad p q x)

theorem project_lift [Fintype Y] (p : Fin m → X → K) (q : Fin m → Y → K)
    (S : Submodule ℝ (X → ℝ)) (D : Y → X → ℤ)
    (mem : ∀ y, (fun x => (D y x : ℝ)) ∈ S) (red : ∀ x y, (D y x : K) = quad p q x y)
    (g : (Y → K) →ₗ[K] K) :
    ∃ v : X → ℤ, (fun x => (v x : ℝ)) ∈ S ∧ (fun x => (v x : K)) = project p q g := by
  let c (y : Y) := rep (g (Pi.single y 1))
  refine ⟨fun x => ∑ y, c y * D y x, ?_, ?_⟩
  · convert S.sum_mem (t := Finset.univ) (fun y _ =>
      S.smul_mem (c y : ℝ) (mem y)) using 1
    funext x
    simp [Finset.sum_apply]
  · funext x
    change (↑(∑ y, c y * D y x) : K) = g (quad p q x)
    conv_rhs => rw [← to_singles (quad p q x)]
    simp [c, red, mul_comm]

end SignProjection.Front.Parity
