module

public import Review.ExpansionProof.Lift

@[expose] public section

/-! # One equivalence for the full signed lift enumeration

The forward map recovers all the data. Its inverse is the concrete
construction `realize`. This also gives a weighted formula that keeps
every orientation, even for laws in which the two signs have different
probabilities.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Finset Core Correction
open scoped Classical

variable {m d : ℕ}

/-- Group a finite set by an integer in a bounded interval. -/
def groupBySize {α : Type*} (X : Finset α) (f : α → ℕ) (n : ℕ)
    (hf : ∀ x ∈ X, f x ≤ n) :
    ↥X ≃ (Σ i : Fin (n + 1), ↥(X.filter (fun x => f x = i.val))) :=
  let g : ↥X → Fin (n + 1) := fun x => ⟨f x.val, Nat.lt_succ_of_le (hf _ x.property)⟩
  (Equiv.sigmaFiberEquiv g).symm.trans (Equiv.sigmaCongrRight fun _ =>
    { toFun := fun x => ⟨x.val.val, mem_filter.mpr ⟨x.val.property, congrArg Fin.val x.property⟩⟩
      invFun := fun x => ⟨⟨x.val, (mem_filter.mp x.property).1⟩,
        Fin.ext (mem_filter.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

abbrev MarkedCore (k r : ℕ) :=
  Σ s : Fin (k + 1), Labels k s.val × ↥(cores s.val r)

def markedEquiv (k r : ℕ) : ↥(distinct k r) ≃ MarkedCore k r :=
  (groupBySize (distinct k r) (fun U => (active U).card) k
    (fun U _ => by simpa using card_le_univ (active U))).trans
      (Equiv.sigmaCongrRight fun s => coreEquiv k r s.val)

/-- The defect of a core fixes the number of representative labels. -/
abbrev LiftData (m d : ℕ) :=
  Σ r : Fin (d + 1), Signing m (m - d + r.val) × MarkedCore (m - d + r.val) r.val

def reconstruct (p : LiftData m d) : Space m :=
  realize p.2.1 p.2.2.2.1 p.2.2.2.2.val

def liftEquiv (h : d ≤ m) : ↥(spanned m d) ≃ LiftData m d :=
  (groupBySize (spanned m d) coreDefect d (fun _ hv => coreDefect_le hv)).trans
    (Equiv.sigmaCongrRight fun r =>
      ((Finset.equivOfEq (coreDefect_fiber m d r.val)).trans
        (layerEquiv (show m - d + r.val + d = m + r.val by omega))).trans
      (Equiv.prodCongr (Equiv.refl _) (markedEquiv _ _)))

theorem liftEquiv_symm_apply (h : d ≤ m) (p : LiftData m d) :
    ((liftEquiv h).symm p).val = reconstruct p := rfl

theorem reconstruct_mem (h : d ≤ m) (p : LiftData m d) :
    reconstruct p ∈ spanned m d :=
  ((liftEquiv h).symm p).property

theorem reconstruct_injective (h : d ≤ m) :
    Function.Injective (reconstruct (m := m) (d := d)) :=
  fun _ _ he => (liftEquiv h).symm.injective (Subtype.ext he)

theorem reconstruct_reduction (h : d ≤ m) (V : spanned m d) :
    reconstruct (liftEquiv h V) = V.val :=
  congrArg Subtype.val ((liftEquiv h).symm_apply_apply V)

theorem reduction_reconstruct (h : d ≤ m) (p : LiftData m d) :
    liftEquiv h ⟨reconstruct p, reconstruct_mem h p⟩ = p :=
  (liftEquiv h).apply_symm_apply p

/-- Sum an arbitrary function of the original labelled space using the
canonical records. No averaging over orientations takes place. -/
theorem sum_spanned {B : Type*} [AddCommMonoid B] (h : d ≤ m) (f : Space m → B) :
    (∑ V ∈ spanned m d, f V) =
      ∑ r : Fin (d + 1), ∑ q : Signing m (m - d + r.val),
        ∑ s : Fin (m - d + r.val + 1), ∑ A : Labels (m - d + r.val) s.val,
          ∑ T : cores s.val r.val, f (realize q A T.val) := by
  have he := (liftEquiv h).symm.sum_comp (fun V => f V.val)
  rw [← sum_attach]
  simp only [liftEquiv_symm_apply, LiftData, MarkedCore, Fintype.sum_sigma,
    Fintype.sum_prod_type] at he
  exact he.symm

end FiniteMath.Boundary.Expansion.Lift
end
