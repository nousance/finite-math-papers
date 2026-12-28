module
public import Review.ExpansionProof.PentCountSparse

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Pent

open Module Finset Function Core
open scoped Classical


/-!
# All 64 frames occur

The six independent choices are transpose, two reflections of the square
of singletons, a swap in each doubled pair, and global reversal.
-/

def involution (f : Label → Label) (s : Label → Bool) (h : Involutive f) : Code :=
  (⟨f,f,h,h⟩,s)

private theorem of_read {c : Code} (h : ∀ x, OK x → OK ((put c).symm x)) : Stable c := by
  apply stable_iff.mpr
  symm
  refine Submodule.eq_of_le_of_finrank_le ?_ (rank_decode c).le
  exact fun x hx => mem_decode.mpr (h x hx)

def flipRow : Code :=
  involution ![2,3,0,1,4,5,6,7] ![true,true,true,true,false,false,true,true] (by intro i; fin_cases i <;> rfl)

private theorem flipRow_stable : Stable flipRow := by
  apply of_read
  rintro x ⟨h,g,k⟩
  norm_num [OK,flipRow,involution,sign,FiniteMath.Review.ExpansionGeometry.sign]
  exact ⟨by linarith!,by linarith!,by linarith!⟩

def flipCol : Code :=
  involution ![1,0,3,2,4,5,6,7] ![true,true,true,true,true,true,false,false] (by intro i; fin_cases i <;> rfl)

private theorem flipCol_stable : Stable flipCol := by
  apply of_read
  rintro x ⟨h,g,k⟩
  norm_num [OK,flipCol,involution,sign,FiniteMath.Review.ExpansionGeometry.sign]
  exact ⟨by linarith!,by linarith!,by linarith!⟩

def switchAxes : Code :=
  involution ![0,2,1,3,6,7,4,5] ![true,true,true,true,true,true,true,true] (by intro i; fin_cases i <;> rfl)

private theorem switchAxes_stable : Stable switchAxes := by
  apply of_read
  rintro x ⟨h,g,k⟩
  norm_num [OK,switchAxes,involution,sign,FiniteMath.Review.ExpansionGeometry.sign]
  exact ⟨by linarith!,by linarith!,by linarith!⟩

def swapFirst : Code :=
  involution ![0,1,2,3,5,4,6,7] ![true,true,true,true,true,true,true,true] (by intro i; fin_cases i <;> rfl)

private theorem swapFirst_stable : Stable swapFirst := by
  apply of_read
  rintro x ⟨h,g,k⟩
  norm_num [OK,swapFirst,involution,sign,FiniteMath.Review.ExpansionGeometry.sign]
  exact ⟨by linarith!,by linarith!,by linarith!⟩

def swapSecond : Code :=
  involution ![0,1,2,3,4,5,7,6] ![true,true,true,true,true,true,true,true] (by intro i; fin_cases i <;> rfl)

private theorem swapSecond_stable : Stable swapSecond := by
  apply of_read
  rintro x ⟨h,g,k⟩
  norm_num [OK,swapSecond,involution,sign,FiniteMath.Review.ExpansionGeometry.sign]
  exact ⟨by linarith!,by linarith!,by linarith!⟩

def globalSign (b : Bool) : Code := (Equiv.refl _,fun _ => b)

private theorem global_stable (b : Bool) : Stable (globalSign b) := by
  apply of_read
  intro x hx
  exact model.smul_mem (sign b) (show x ∈ model from hx)

def whenBit (b : Bool) (c : Code) := if b then c else globalSign true

private theorem stable_when (b : Bool) {c : Code} (h : Stable c) :
    Stable (whenBit b c) := by
  cases b
  · exact global_stable true
  · exact h

abbrev Bits := Bool × Bool × Bool × Bool × Bool × Bool

def symmetry (u : Bits) : Code :=
  let (t,r,c,a,b,s) := u
  thenCode (whenBit t switchAxes)
    (thenCode (whenBit r flipRow)
      (thenCode (whenBit c flipCol)
        (thenCode (whenBit a swapFirst) (thenCode (whenBit b swapSecond) (globalSign s)))))

theorem symmetry_stable (u : Bits) : Stable (symmetry u) := by
  obtain ⟨t,r,c,a,b,s⟩ := u
  exact (stable_when t switchAxes_stable).trans ((stable_when r flipRow_stable).trans
    ((stable_when c flipCol_stable).trans ((stable_when a swapFirst_stable).trans
      ((stable_when b swapSecond_stable).trans (global_stable s)))))

def position (u : Bits) : Label × Label × Label × Bool :=
  let (t,r,c,a,b,s) := u
  let i : Label := if r then (if c then 3 else 2) else (if c then 1 else 0)
  let j : Label := if a then 5 else 4
  let k : Label := if b then 7 else 6
  (i, if t then k else j, if t then j else k, s)

set_option maxHeartbeats 1000000 in
private theorem anchor_symmetry (u : Bits) : anchor (symmetry u) = position u := by
  obtain ⟨t,r,c,a,b,s⟩ := u
  cases t <;> cases r <;> cases c <;> cases a <;> cases b <;> cases s <;> rfl

def recover (v : Label × Label × Label × Bool) : Bits :=
  let (i,j,k,s) := v
  (decide (6 ≤ j),decide (2 ≤ i),decide (i = 1 ∨ i = 3),
    decide (j = 5 ∨ k = 5),decide (j = 7 ∨ k = 7),s)

private theorem recover_position : ∀ u, recover (position u) = u := by decide +kernel

private theorem position_recover : ∀ (i j k : Label) (s : Bool),
    i.val < 4 →
    ((j = 4 ∨ j = 5) ∧ (k = 6 ∨ k = 7) ∨ (j = 6 ∨ j = 7) ∧ (k = 4 ∨ k = 5)) →
    position (recover (i,j,k,s)) = (i,j,k,s) := by decide +kernel

theorem symmetry_inj : Injective symmetry := by
  intro u v h
  simpa only [anchor_symmetry,recover_position] using congrArg (fun c => recover (anchor c)) h

theorem symmetry_surj {c : Code} (h : Stable c) : ∃ u, symmetry u = c := by
  obtain ⟨hi,hjk⟩ := stable_anchor_shape h
  refine ⟨recover (anchor c), stable_anchor_injective (symmetry_stable _) h ?_⟩
  rw [anchor_symmetry]
  exact position_recover _ _ _ _ hi hjk

end FiniteMath.Boundary.Pent
end
