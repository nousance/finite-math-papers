module

public import Review.SymmFixedSpace.Solution
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Cube fibres and low-rank restrictions for fixed fields -/

@[expose] public section

namespace FiniteMath.Verification.SymmFixedFibres

open Module

variable (F : Type*) [Field F] {t k e : ℕ}

def cube (x : Fin t → Bool) : Fin t → F := fun j => if x j then 1 else 0

/-- The direction of the affine span of the embedded cube points. -/
def dir (P : Finset (Fin t → Bool)) : Submodule F (Fin t → F) :=
  Submodule.span F {z | ∃ x ∈ P, ∃ y ∈ P, cube F x - cube F y = z}

variable {F}

/-- Every map has a full cube fibre of at least average size. -/
theorem exists_large_fibre [Fintype F] (A : (Fin t → F) →ₗ[F] (Fin k → F)) :
    ∃ (b : Fin k → F) (P : Finset (Fin t → Bool)),
      (∀ x, x ∈ P ↔ A (cube F x) = b) ∧
      2 ^ t ≤ P.card * Fintype.card F ^ k ∧ dir F P ≤ A.ker := by
  classical
  let f := fun x : Fin t → Bool => A (cube F x)
  let fibre := fun b => Finset.univ.filter (fun x => f x = b)
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ
    (fun b => (fibre b).card) Finset.univ_nonempty
  have mem (x) : x ∈ fibre b ↔ A (cube F x) = b := by simp [fibre, f]
  refine ⟨b, fibre b, mem, ?_, ?_⟩
  · calc
      2 ^ t = (Finset.univ : Finset (Fin t → Bool)).card := by
        simp
      _ = ∑ c, (fibre c).card :=
        Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ _c : Fin k → F, (fibre b).card := Finset.sum_le_sum hb
      _ = _ := by simp [Nat.mul_comm]
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, (mem x).mp hx, (mem y).mp hy, sub_self]

/-- An excess bound relative to any subspace of the kernel bounds the image rank. -/
theorem rank_le_of_excess (A : (Fin t → F) →ₗ[F] (Fin k → F))
    (S D : Submodule F (Fin t → F)) (hd : D ≤ A.ker)
    (he : finrank F S ≤ finrank F ↥(S ⊓ D) + e) :
    finrank F (S.map A) ≤ e := by
  have hr := (A.comp S.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, S.range_subtype, LinearMap.ker_comp] at hr
  have hm := Submodule.finrank_map_le S.subtype (A.ker.comap S.subtype)
  rw [Submodule.map_comap_eq, S.range_subtype] at hm
  have hi := Submodule.finrank_mono (inf_le_inf_left S hd)
  omega

/-- Naming large cube sets supplies a low-rank witness for every linear map. -/
theorem cover_of_naming [Fintype F] {ι : Type*}
    (S : ι → Submodule F (Fin t → F))
    (hq : Fintype.card F ^ k * Fintype.card F ^ k ≤ 2 ^ t)
    (name : ∀ P : Finset (Fin t → Bool), 2 ^ t ≤ P.card ^ 2 →
      ∃ i, t ≤ 3 * finrank F (S i) ∧
        finrank F (S i) ≤ finrank F ↥(S i ⊓ dir F P) + e)
    (A : (Fin t → F) →ₗ[F] (Fin k → F)) :
    ∃ i, t ≤ 3 * finrank F (S i) ∧ finrank F ((S i).map A) ≤ e := by
  obtain ⟨_, P, _, hP, hd⟩ := exists_large_fibre A
  have h := Nat.le_of_mul_le_mul_right (hq.trans hP)
    (Nat.pow_pos (Fintype.card_pos (α := F)))
  obtain ⟨i, hi, he⟩ := name P (by rw [sq]; exact hP.trans (Nat.mul_le_mul_left _ h))
  exact ⟨i, hi, rank_le_of_excess A _ _ hd he⟩

end FiniteMath.Verification.SymmFixedFibres
