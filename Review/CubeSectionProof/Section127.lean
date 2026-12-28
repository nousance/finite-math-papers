module

public import Review.CubeSectionProof.Clique127
public import Review.CubeSectionProof.CliqueSections

@[expose] public section
/-!
# The least ambient dimension for 127 binary points in dimension nine

Use x₁ + ⋯ + x₈ = 2(y + z). The free coordinates are x₁, …, x₇, y, z.
-/

noncomputable section
namespace CliqueCounts.Deletion
open Finset Module CubeSections
open scoped Classical

def b (t : Bool) : ℤ := if t then 1 else 0
def binary (z : ℤ) := z = 0 ∨ z = 1
instance (z : ℤ) : Decidable (binary z) := inferInstanceAs (Decidable (z = 0 ∨ z = 1))
def lift (x : Fin 9 → Bool) : Fin 9 → ℝ := fun i => b (x i)

/-- The same expression acts on integer bits, real coordinates, and linear forms. -/
def eighth {R : Type} [AddCommGroup R] (p : Fin 9 → R) : R :=
  (p 7 + p 8) + (p 7 + p 8) - (p 0 + p 1 + p 2 + p 3 + p 4 + p 5 + p 6)

private theorem count_eighth :
    #{x : Fin 9 → Bool | binary (eighth (b ∘ x))} = 127 := by decide +kernel

/-- Insert the solved coordinate at index 7, then append m zero coordinates. -/
def planeMap (m : ℕ) : (Fin 9 → ℝ) →ₗ[ℝ] (Fin (10 + m) → ℝ) :=
  let p : Fin 9 → (Fin 9 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj
  let q : Fin 10 → (Fin 9 → ℝ) →ₗ[ℝ] ℝ := Fin.insertNth 7 (eighth p) p
  LinearMap.pi (Fin.addCases q (fun _ => 0))

private lemma plane_input (m : ℕ) (x : Fin 9 → ℝ) (i : Fin 9) :
    planeMap m x (Fin.castAdd m ((7 : Fin 10).succAbove i)) = x i := by
  simp [planeMap]

private lemma plane_output (m : ℕ) (x : Fin 9 → ℝ) :
    planeMap m x (Fin.castAdd m 7) = eighth x := by
  simp [planeMap, eighth]

private lemma plane_inj (m : ℕ) : Function.Injective (planeMap m) := by
  intro x y h
  exact funext fun i => by rw [← plane_input m x i, ← plane_input m y i, h]

theorem mem_plane_iff (x : Fin 10 → ℝ) :
    x ∈ (planeMap 0).range ↔
      x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 = 2 * (x 8 + x 9) := by
  let y : Fin 9 → ℝ := Fin.removeNth 7 x
  rw [two_mul, eq_comm, ← sub_eq_iff_eq_add']
  change _ ↔ eighth y = x 7
  constructor
  · rintro ⟨z, hz⟩
    have hy : z = y := by
      ext i
      rw [← plane_input 0 z i, hz]
      rfl
    rw [← hy, ← plane_output 0 z, hz]
    rfl
  · intro h
    refine ⟨y, ?_⟩
    apply funext
    rw [Fin.forall_iff_succAbove 7]
    exact ⟨(plane_output 0 y).trans h, fun j => plane_input 0 y j⟩

private lemma lift_inj : Function.Injective lift := by
  intro x y h
  ext i
  have a := congrFun h i
  cases hx : x i <;> cases hy : y i <;> simp [lift, b, hx, hy] at a ⊢

private lemma lift_binary (x : Fin 9 → Bool) (i : Fin 9) :
    lift x i = 0 ∨ lift x i = 1 := by
  cases h : x i <;> simp [lift, h, b]

private lemma of_binary (x : Fin 9 → ℝ) (hx : ∀ i, x i = 0 ∨ x i = 1) :
    ∃ t, lift t = x := by
  refine ⟨fun i => decide (x i = 1), ?_⟩
  ext i
  rcases hx i with h | h <;> simp [lift, b, h]

private lemma plane_binary (m : ℕ) (x : Fin 9 → Bool) :
    (∀ i, planeMap m (lift x) i = 0 ∨ planeMap m (lift x) i = 1) ↔
      binary (eighth (b ∘ x)) := by
  rw [Fin.forall_fin_add, Fin.forall_iff_succAbove 7]
  simp only [plane_output, plane_input, lift_binary, forall_const, and_true]
  simp [planeMap, eighth, binary, lift]
  norm_cast

theorem plane_section (m : ℕ) : finrank ℝ (planeMap m).range = 9 ∧
    127 = {x : Fin (10 + m) → ℝ | x ∈ (planeMap m).range ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard := by
  constructor
  · rw [LinearMap.finrank_range_of_inj (plane_inj m), finrank_pi, Fintype.card_fin]
  rw [← count_eighth, ← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun x _ => planeMap m (lift x))
  · exact fun x hx => ⟨⟨_, rfl⟩, (plane_binary m x).mpr (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ h => lift_inj (plane_inj m h)
  · rintro z ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨t, rfl⟩ := of_binary x (fun i => by rw [← plane_input m x i]; exact hx _)
    exact ⟨t, mem_filter.mpr ⟨mem_univ _, (plane_binary m t).mp hx⟩, rfl⟩

/-- A witness in the least possible ambient dimension. -/
theorem lin10 : ∃ W : Submodule ℝ (Fin 10 → ℝ), finrank ℝ W = 9 ∧
    127 = {x : Fin 10 → ℝ | x ∈ W ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard :=
  ⟨_, plane_section 0⟩

/-- A nine-dimensional section has size 127 in exactly the ambient dimensions d ≥ 10. -/
theorem ambient_127_iff (d : ℕ) :
    (∃ W : Submodule ℝ (Fin d → ℝ), finrank ℝ W = 9 ∧
      127 = {x : Fin d → ℝ | x ∈ W ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard) ↔ 10 ≤ d := by
  constructor
  · rintro ⟨W, hW, hc⟩
    have hd := W.finrank_le
    rw [hW, finrank_pi, Fintype.card_fin] at hd
    by_contra! h
    obtain rfl : d = 9 := by omega
    have htop : W = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hW, finrank_pi, Fintype.card_fin])
    simp only [htop, Submodule.mem_top, true_and] at hc
    have hcube : (Set.univ : Set (Fin 9 → Bool)).ncard =
        {x : Fin 9 → ℝ | ∀ i, x i = 0 ∨ x i = 1}.ncard := by
      apply Set.ncard_congr (fun x _ => lift x)
      · exact fun x _ => lift_binary x
      · exact fun _ _ _ _ h => lift_inj h
      · intro x hx
        obtain ⟨t, rfl⟩ := of_binary x hx
        exact ⟨t, Set.mem_univ _, rfl⟩
    rw [← hcube, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin] at hc
    contradiction
  · intro hd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
    exact ⟨_, plane_section m⟩

/-- The original sixteen-coordinate bound follows by appending zeros. -/
lemma lin : ∃ W : Submodule ℝ (Fin 16 → ℝ), finrank ℝ W = 9 ∧
    127 = {x : Fin 16 → ℝ | x ∈ W ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard :=
  ⟨_, plane_section 6⟩

theorem separation : 127 ∈ linearSizes 9 ∧ 127 ∉ spectrum 9 := by
  obtain ⟨W, hW, h⟩ := lin10
  exact ⟨⟨10, W, hW, h⟩, not_in_spectrum⟩

end CliqueCounts.Deletion
