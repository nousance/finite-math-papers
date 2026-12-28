module

public import Review.SymmRateProof.Condition
public import Review.SymmBiasProof.Schur

@[expose] public section

/-! # Ranks of the prescribed graphs -/

noncomputable section
namespace FiniteMath.SymmRate
open Finset Matrix FiniteMath.SymmBias
open scoped Classical

def allOnes (a b : ℕ) : Matrix (Fin a) (Fin b) ℝ := Matrix.of fun _ _ => 1

/-- Blocks: `H` on the classes, ones between classes and free vertices, `V` on these. -/
theorem merged_rank {ι : Type} [Fintype ι] {a h : ℕ} (A : Matrix ι ι ℝ) (f : ι → Fin h ⊕ Fin a)
    (hf : Function.Surjective f) (H : Matrix (Fin h) (Fin h) ℝ) (hH : IsUnit H)
    (V : Matrix (Fin a) (Fin a) ℝ) (l : ℝ)
    (hl : (allOnes a h) * H⁻¹ * (allOnes h a) = Matrix.of fun _ _ => l)
    (hA : A = (fromBlocks H (allOnes h a) (allOnes a h) V).submatrix f f)
    (hV : (V - Matrix.of fun _ _ => l).det ≠ 0) : A.rank = h + a := by
  rw [hA, rank_merge _ f hf, rank_schur _ _ _ _ hH, hl, rank_of_isUnit, Fintype.card_fin,
    Fintype.card_fin]
  exact (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hV)

/-- The adjacency matrix of a complete graph. -/
def comp (h : ℕ) : Matrix (Fin h) (Fin h) ℝ := Matrix.of fun i j => if i = j then 0 else 1

def compInv (h : ℕ) : Matrix (Fin h) (Fin h) ℝ :=
  Matrix.of fun i j => 1/((h:ℝ)-1) - if i = j then 1 else 0

theorem comp_mul {h : ℕ} (hh : 2 ≤ h) : comp h * compInv h = 1 := by
  have h1 : (h:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ h := by exact_mod_cast hh
    linarith
  ext i j
  rw [Matrix.mul_apply]
  have e : ∀ k, comp h i k * compInv h k j =
      (1/((h:ℝ)-1) - (if i = k then 1/((h:ℝ)-1) else 0)) - ((if k = j then 1 else 0) -
        (if i = k then (if i = j then 1 else 0) else 0)) := by
    intro k
    simp only [comp, compInv, of_apply]
    by_cases h1 : i = k
    · subst h1; simp
    · simp [h1]
  simp only [e, sum_sub_distrib, sum_ite_eq, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [Matrix.one_apply]
  field_simp
  ring

theorem comp_unit {h : ℕ} (hh : 2 ≤ h) : IsUnit (comp h) :=
  (isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (comp_mul hh))

theorem comp_inv {h : ℕ} (hh : 2 ≤ h) :
    (comp h)⁻¹ = compInv h :=
  inv_eq_right_inv (comp_mul hh)

theorem comp_shift {h : ℕ} (hh : 2 ≤ h) (a : ℕ) :
    (allOnes a h) * (comp h)⁻¹ * (allOnes h a) = Matrix.of fun _ _ => (h:ℝ)/(h-1) := by
  have h1 : (h:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ h := by exact_mod_cast hh
    linarith
  rw [comp_inv hh]
  ext i j
  simp only [Matrix.mul_apply, allOnes, compInv, of_apply, one_mul, mul_one, sum_sub_distrib, sum_ite_eq, sum_ite_eq',
    mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Rank of a leading block surrounded by zeros. -/
theorem corner_rank {a m : ℕ} (A : Matrix (Fin (a+m)) (Fin (a+m)) ℝ)
    (h0 : ∀ i j : Fin (a+m), a ≤ (i:ℕ) → A i j = 0)
    (hd : (A.submatrix (Fin.castAdd m) (Fin.castAdd m)).det ≠ 0) : A.rank = a := by
  refine le_antisymm ?_ ?_
  · let R : Finset (Fin (a+m)) := univ.filter fun i => (i:ℕ) < a
    have hR : R.card ≤ a := by
      calc R.card ≤ (range a).card := card_le_card_of_injOn (fun i => (i:ℕ))
            (fun i hi => mem_coe.2 (mem_range.2 (mem_filter.1 hi).2)) (fun i _ j _ e => Fin.ext e)
        _ = a := card_range a
    refine (rank_le_card_of_support_subset A R fun i hi => ?_).trans hR
    by_contra hn
    refine hi (funext fun j => h0 i j ?_)
    by_contra h'
    exact hn (mem_coe.2 (mem_filter.2 ⟨mem_univ _, by omega⟩))
  · have := rank_sub_le A (Fin.castAdd m)
    rwa [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)),
      Fintype.card_fin] at this

/-- One triangle and nothing else. -/
theorem triangle_rank (m : ℕ) : (Matrix.of fun i j : Fin (3+m) =>
    if (i:ℕ) < 3 ∧ (j:ℕ) < 3 ∧ (i:ℕ) ≠ j then (1:ℝ) else 0).rank = 3 := by
  refine corner_rank _ (fun i j h => ite_eq_right (by omega)) ?_
  rw [det_fin_three]
  simp

/-- A complete multipartite graph has as many ranks as classes. -/
theorem multipartite_rank {m h : ℕ} (hh : 2 ≤ h) (hm : h ≤ m) :
    (Matrix.of fun i j : Fin m => if (i:ℕ) % h = (j:ℕ) % h then (0:ℝ) else 1).rank = h := by
  have h0 : 0 < h := by omega
  have e : (Matrix.of fun i j : Fin m => if (i:ℕ) % h = (j:ℕ) % h then (0:ℝ) else 1) =
      (comp h).submatrix (fun i : Fin m => (⟨i % h, Nat.mod_lt _ h0⟩ : Fin h))
        (fun i : Fin m => (⟨i % h, Nat.mod_lt _ h0⟩ : Fin h)) := by
    ext i j; simp [comp]
  rw [e, rank_merge _ _ fun k => ⟨⟨k, k.2.trans_le hm⟩, Fin.ext (Nat.mod_eq_of_lt k.2)⟩,
    rank_of_isUnit _ (comp_unit hh), Fintype.card_fin]

theorem ones_rank {m : ℕ} (hm : 1 ≤ m) : (Matrix.of fun _ _ : Fin m => (1:ℝ)).rank = 1 := by
  have e : (Matrix.of fun _ _ : Fin m => (1:ℝ)) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ).submatrix (fun _ => 0) (fun _ => 0) := by ext i j; simp
  rw [e, rank_merge _ _ fun k => ⟨⟨0, hm⟩, Subsingleton.elim _ _⟩, rank_one, Fintype.card_fin]

theorem near_ones_rank {m : ℕ} (hm : 2 ≤ m) :
    (Matrix.of fun i j : Fin m => if (i:ℕ) = 0 ∧ (j:ℕ) = 0 then (0:ℝ) else 1).rank = 2 := by
  have e : (Matrix.of fun i j : Fin m => if (i:ℕ) = 0 ∧ (j:ℕ) = 0 then (0:ℝ) else 1) =
      (!![0,1;1,1] : Matrix (Fin 2) (Fin 2) ℝ).submatrix (fun i : Fin m => if (i:ℕ) = 0 then 0 else 1)
        (fun i : Fin m => if (i:ℕ) = 0 then 0 else 1) := by
    ext i j
    by_cases hi : (i:ℕ) = 0 <;> by_cases hj : (j:ℕ) = 0 <;> simp [hi, hj]
  rw [e, rank_merge, rank_of_isUnit, Fintype.card_fin]
  · refine (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 ?_)
    rw [det_fin_two]; simp
  · intro k
    fin_cases k
    · exact ⟨⟨0, by omega⟩, by simp⟩
    · exact ⟨⟨1, by omega⟩, by simp⟩

end FiniteMath.SymmRate
