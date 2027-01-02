module
public import Review.NearFair.General.CoreCompletion
public import Review.NearFair.General.StrippingDeterministic
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
open scoped Classical
noncomputable section

theorem card_outside_copyCore {m n : ℕ} (r : CopyPartition m) (c : CopyPartition n) :
    Fintype.card {z : Fin m × Fin n // ¬(z.1 ∉ copyDependent r ∧ z.2 ∉ copyDependent c)} =
      m * n - (m - copyDefect r) * (n - copyDefect c) := by
  let e : {z : Fin m × Fin n // z.1 ∉ copyDependent r ∧ z.2 ∉ copyDependent c} ≃
      CopyRoot r × CopyRoot c :=
    { toFun := fun z => (⟨z.val.1, z.property.1⟩, ⟨z.val.2, z.property.2⟩)
      invFun := fun z => ⟨(z.1, z.2), z.1.property, z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_subtype_compl, Fintype.card_congr e]
  simp only [Fintype.card_prod, Fintype.card_fin, card_copyRoot]

theorem prob_copyCore_completion_le {m n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (r : CopyPartition m) (c : CopyPartition n)
    (H : (CopyRoot r → CopyRoot c → Bool) → Prop) :
    prob (bernMat p (Fin m) (Fin n)) (fun W => CopyStructure r c W ∧ H (copyCore r c W)) ≤
      h ^ (m * n - (m - copyDefect r) * (n - copyDefect c)) *
        prob (bernMat p (CopyRoot r) (CopyRoot c)) H := by
  let P : Fin m × Fin n → Prop := fun z => z.1 ∉ copyDependent r ∧ z.2 ∉ copyDependent c
  have hb := prob_piW_unique_completion_le (fun _ : Fin m × Fin n => bern p)
    (fun _ => isLaw_bern hp0 hp1) P
    (fun x => CopyStructure r c (Function.curry x))
    (fun x => H (copyCore r c (Function.curry x))) hh
    (fun _ _ b => by cases b; exact hpc; exact hp)
    (fun x y hxy => by
      have he : copyCore r c (Function.curry x) = copyCore r c (Function.curry y) := by
        funext i j
        exact hxy (i.val, j.val) ⟨i.property, j.property⟩
      rw [he])
    (fun x y hx hy hxy => by
      have he : copyCore r c (Function.curry x) = copyCore r c (Function.curry y) := by
        funext i j
        exact hxy (i.val, j.val) ⟨i.property, j.property⟩
      exact congrArg Function.uncurry (copyStructure_unique_completion r c _ _ hx hy he))
  have hm := (prob_bernVec_curry p (fun W : Fin m → Fin n → Bool => H (copyCore r c W))).trans
    (prob_bernMat_block_embedding p ⟨Subtype.val, Subtype.val_injective⟩
      ⟨Subtype.val, Subtype.val_injective⟩ H)
  change prob (bernVec p (Fin m × Fin n))
    (fun x => CopyStructure r c (Function.curry x) ∧ H (copyCore r c (Function.curry x))) ≤
      h ^ Fintype.card {z : Fin m × Fin n // ¬(z.1 ∉ copyDependent r ∧ z.2 ∉ copyDependent c)} *
        prob (bernVec p (Fin m × Fin n)) (fun x => H (copyCore r c (Function.curry x))) at hb
  rw [card_outside_copyCore r c, hm] at hb
  have he := prob_bernVec_curry p
    (fun W : Fin m → Fin n → Bool => CopyStructure r c W ∧ H (copyCore r c W))
  exact he.symm.le.trans hb

def copyRootEquivFin {n : ℕ} (l : CopyPartition n) : CopyRoot l ≃ Fin (n - copyDefect l) :=
  (Fintype.equivFin (CopyRoot l)).trans (finCongr (card_copyRoot l))

def retainedCore {m n : ℕ} (r : CopyPartition m) (c : CopyPartition n)
    (W : Fin m → Fin n → Bool) : Fin (m - copyDefect r) → Fin (n - copyDefect c) → Bool :=
  fun i j => copyCore r c W ((copyRootEquivFin r).symm i) ((copyRootEquivFin c).symm j)

theorem prob_retainedCore_completion_le {m n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (r : CopyPartition m) (c : CopyPartition n)
    (H : (Fin (m - copyDefect r) → Fin (n - copyDefect c) → Bool) → Prop) :
    prob (bernMat p (Fin m) (Fin n)) (fun W => CopyStructure r c W ∧ H (retainedCore r c W)) ≤
      h ^ (m * n - (m - copyDefect r) * (n - copyDefect c)) *
        prob (bernMat p (Fin (m - copyDefect r)) (Fin (n - copyDefect c))) H := by
  have hbound := prob_copyCore_completion_le hp0 hp1 hh hp hpc r c
    (fun V => H (fun i j => V ((copyRootEquivFin r).symm i) ((copyRootEquivFin c).symm j)))
  have he := prob_bernMat_block_embedding p (copyRootEquivFin r).symm.toEmbedding
    (copyRootEquivFin c).symm.toEmbedding H
  exact hbound.trans_eq (congrArg
    (fun x => h ^ (m * n - (m - copyDefect r) * (n - copyDefect c)) * x) he)

end
end NearFair.General
