module

public import Review.ExpansionProof.CubeRows
public import Review.ExpansionProof.PairFormulaDefs

@[expose] public section

/-! # A signed column pair determines the full row space in codimension one -/

noncomputable section
namespace FiniteMath.Boundary.Cube

open Finset
open scoped Classical

variable {m l : ℕ}

/-- The constraint a column pair imposes on the row space. -/
def pairSpace (i j : Fin l) (a : ℝ) : Submodule ℝ (Fin l → ℝ) where
  carrier := {v | v i = a * v j}
  zero_mem' := by simp
  add_mem' := by intro u v hu hv; simp_all [mul_add]
  smul_mem' := by
    intro c v hv
    change v i = a * v j at hv
    change c * v i = a * (c * v j)
    rw [hv, mul_left_comm]

theorem span_eq_pairSpace {x : Sample m (m+1)} (hx : full (mat x))
    {i j : Fin (m+1)} (hij : i ≠ j) {a : ℝ} (h : ∀ k, cubeRow x k i = a * cubeRow x k j) :
    cubeSpan x = pairSpace i j a := by
  have hsub : cubeSpan x ≤ pairSpace i j a := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact h k
  apply Submodule.eq_of_le_of_finrank_le hsub
  have hlt : pairSpace i j a < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro ht
    have hs : (Pi.single i 1 : Fin (m+1) → ℝ) ∈ pairSpace i j a := ht.symm ▸ Submodule.mem_top
    change (Pi.single i 1 : Fin (m+1) → ℝ) i = a * (Pi.single i 1 : Fin (m+1) → ℝ) j at hs
    simp [hij.symm] at hs
  have hd := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at hd
  rw [span_finrank, (full_iff_real_rank_eq _).mp hx]
  exact Nat.le_of_lt_succ hd

/-- Flipping coordinate i swaps the satisfying and violating halves of the cube. -/
theorem card_pairSpace {i j : Fin (m+1)} (hij : i ≠ j) {a : ℝ} (ha : a = 1 ∨ a = -1) :
    (univ.filter fun b => cubeVertex b ∈ pairSpace i j a).card = 2^m := by
  let flip (b : Fin (m+1) → Bool) := Function.update b i (!b i)
  let good (b : Fin (m+1) → Bool) := cubeVertex b ∈ pairSpace i j a
  have hf : Function.Involutive flip := by
    intro b
    simp [flip]
  have hc (b : Fin (m+1) → Bool) : good (flip b) ↔ ¬good b := by
    change cubeVertex (flip b) i = a * cubeVertex (flip b) j ↔
      ¬ cubeVertex b i = a * cubeVertex b j
    simp only [cubeVertex, flip, Function.update_self, Function.update_of_ne hij.symm]
    rcases ha with rfl | rfl <;> cases b i <;> cases b j <;> norm_num
  have he : (univ.filter good).card = (univ.filter fun b => ¬good b).card := by
    refine card_bij (fun b _ => flip b) ?_ (fun _ _ _ _ h => hf.injective h) ?_
    · intro b hb
      exact mem_filter.mpr ⟨mem_univ _, fun h => (hc b).mp h (mem_filter.mp hb).2⟩
    · intro b hb
      exact ⟨flip b, mem_filter.mpr ⟨mem_univ _, (hc b).mpr (mem_filter.mp hb).2⟩, hf b⟩
  have hsum := card_filter_add_card_filter_not (s := univ) good
  rw [← he, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ] at hsum
  change (univ.filter good).card = 2^m
  omega

theorem card_of_pair {x : Sample m (m+1)} (hx : full (mat x)) (hp : hasColPair x) :
    cubeS x = 2^m := by
  obtain ⟨i, j, hij, he⟩ := hp
  unfold cubeS
  rcases he with he | he
  · have hr (k) : cubeRow x k i = 1 * cubeRow x k j := by simp [cubeRow, he]
    rw [span_eq_pairSpace hx hij hr]
    exact card_pairSpace hij (Or.inl rfl)
  · have hr (k) : cubeRow x k i = -1 * cubeRow x k j := by simp [cubeRow, he]
    rw [span_eq_pairSpace hx hij hr]
    exact card_pairSpace hij (Or.inr rfl)

end FiniteMath.Boundary.Cube
end
