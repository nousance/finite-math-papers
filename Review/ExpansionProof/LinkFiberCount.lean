module

public import Review.ExpansionProof.LinkFiberDefs

@[expose] public section

/-! # Finite inclusion and exclusion, before evaluating the one-side counts -/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Expansion Finset
open scoped Classical Matrix

variable {m n k : ℕ} {F : Finset (Core.Space m)} {G : Finset (Core.Space n)}

/-- Count the two alternatives and remove the intersection once. -/
theorem count_or (d : ℕ) (P Q : Board m n → Prop) :
    count m n d (fun A => P A ∨ Q A) + count m n d (fun A => P A ∧ Q A) =
    count m n d P + count m n d Q := by
  simp only [count, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> first | rfl | tauto

theorem count_without (d : ℕ) (P Q : Board m n → Prop) :
    count m n d (fun A => P A ∧ ¬ Q A) + count m n d (fun A => P A ∧ Q A) =
    count m n d P := by
  simp only [count, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> first | rfl | tauto

theorem hits_mono {F U : Finset (Core.Space m)} {A : Board m n}
    (hf : F ⊆ U) (h : hits F A) : hits U A := by
  obtain ⟨V,hV,h⟩ := h
  exact ⟨V,hf hV,h⟩

/-- At exact rank the separate row and column fits are unique. Retain a
fit from the selection on one side and exclude every fit on the other. -/
theorem count_one_split (d : ℕ) (hf : F ⊆ Partition.family m k) :
    count m n d (uniqueHit k F G) =
      (count m n d (hits F) -
        count m n d (fun A => hits F A ∧ hits (columns m n k) Aᵀ)) +
      (count m n d (fun A => hits G Aᵀ) -
        count m n d (fun A => hits (Partition.family m k) A ∧ hits G Aᵀ)) := by
  let P := fun A : Board m n => hits F A ∧ ¬ hits (columns m n k) Aᵀ
  let Q := fun A : Board m n => hits G Aᵀ ∧ ¬ hits (Partition.family m k) A
  have hnil : count m n d (fun A => P A ∧ Q A) = 0 := by
    simp only [count,card_filter]
    apply sum_eq_zero
    intro x _
    apply ite_eq_right
    rintro ⟨-,hR,hC⟩
    exact hC.2 (hits_mono hf hR.1)
  have hU := count_or d P Q
  rw [hnil, add_zero] at hU
  have hL := count_without d (hits F) (fun A : Board m n => hits (columns m n k) Aᵀ)
  have hR := count_without d (fun A : Board m n => hits G Aᵀ) (hits (Partition.family m k))
  rw [show (fun A : Board m n => hits G Aᵀ ∧ hits (Partition.family m k) A) =
        (fun A => hits (Partition.family m k) A ∧ hits G Aᵀ) by funext A; exact propext and_comm] at hR
  rw [← hL,← hR,Nat.add_sub_cancel,Nat.add_sub_cancel]
  exact hU

/-- On any permitted shape, the list of row spaces is nonempty when
the target rank is positive. -/
theorem family_nonempty {d : ℕ} (h : d+k=m) (hd : 0 < d) :
    0 < (Partition.family m k).card := by
  have hdm : d ≤ m := by omega
  let C : Core.SignedCopy m d :=
    { block := fun i => if hi : i.val < d then ⟨i.val,hi⟩ else ⟨0,hd⟩
      rep := Fin.castLE hdm
      orient := fun _ => true
      block_rep := by intro j; simp [j.isLt]
      orient_rep := by intro j; rfl }
  exact card_pos.mpr ⟨C.space, Partition.mem_family.mpr ⟨_,C,h,rfl⟩⟩

end FiniteMath.Boundary.Links.Fiber
end
