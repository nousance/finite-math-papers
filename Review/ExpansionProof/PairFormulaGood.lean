module

public import Review.ExpansionProof.PairFormulaCount
public import Review.ExpansionProof.Deletion

@[expose] public section

/-!
# A disjoint family of prescribed pairs

Delete the first member of a signed pair. When the remaining columns
are independent and the retained array is pair-free, the prescription is
unique, there is no row pair, and the rank is the number of retained
columns. This works in both shapes used for the singularity and cube estimates.
-/

noncomputable section
namespace FiniteMath.Boundary.Pairs

open Finset
open scoped Classical

variable {m l : ℕ}

def regular (x : Sample m l) : Prop :=
  full (mat (transpose x)) ∧ pairFree x

def good (a : Prescription (l+1)) (x : Sample m (l+1)) : Prop :=
  hit a x ∧ regular (dropCol a.1.val.1 x)

def hasGood (x : Sample m (l+1)) : Prop := ∃ a, good a x

private def related (v w : Fin m → ℤ) : Prop := v = w ∨ v = -w

private theorem related.symm {v w : Fin m → ℤ} (h : related v w) : related w v := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, neg_neg])

private theorem related.trans {u v w : Fin m → ℤ} (h : related u v) (k : related v w) :
    related u w := by
  rcases h with h | h <;> rcases k with k | k <;> simp [related, h, k]

private theorem hit_related {a : Prescription l} {x : Sample m l} (h : hit a x) :
    related (vector (x a.1.val.1)) (vector (x a.1.val.2)) := by
  rw [hit_iff] at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

private theorem retained_unique {x : Sample m (l+1)} {i j k : Fin (l+1)}
    (h : colsPairFree (dropCol i x)) (hj : j ≠ i) (hk : k ≠ i)
    (hr : related (vector (x j)) (vector (x k))) : j = k := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hk
  by_contra hne
  obtain ⟨h₁, h₂⟩ := h.2 j k (fun e => hne (congrArg _ e))
  exact hr.elim h₁ h₂

private theorem hit_edge_eq {x : Sample m (l+1)} {a b : Prescription (l+1)}
    (ha : good a x) (hb : hit b x) : a.1 = b.1 := by
  have h := ha.2.2.1
  have he := hit_related ha.1
  have hf := hit_related hb
  have hi := a.1.property
  have hj := b.1.property
  have hk : b.1.val.1 = a.1.val.1 := by
    by_contra hne
    by_cases hlast : b.1.val.2 = a.1.val.1
    · rw [hlast] at hf hj
      have h' := retained_unique h hne hi.ne' (hf.trans he)
      exact lt_asymm hi (h' ▸ hj)
    · exact hj.ne (retained_unique h hne hlast hf)
  rw [hk] at hf hj
  exact Subtype.ext (Prod.ext hk.symm (retained_unique h hi.ne' hj.ne' (he.symm.trans hf)))

private theorem sign_unique {v : Fin m → ℤ} (hv : v ≠ 0) {s t : Bool}
    (he : (if s then v else -v) = (if t then v else -v)) : s = t := by
  have hn : v ≠ -v := by
    intro h
    apply hv
    funext i
    have hi : v i = -v i := congrFun h i
    change v i = 0
    omega
  cases s <;> cases t <;> simp [hn, Ne.symm hn] at he ⊢

theorem good_unique {x : Sample m (l+1)} {a b : Prescription (l+1)}
    (ha : good a x) (hb : hit b x) : a = b := by
  obtain ⟨e, s⟩ := a
  obtain ⟨f, t⟩ := b
  have he : e = f := hit_edge_eq ha hb
  subst f
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq e.property.ne'
  have hn : vector (x e.val.2) ≠ 0 := by
    rw [← hk]
    exact ha.2.2.1.1 k
  exact Prod.ext rfl (sign_unique hn
    (((hit_iff _ x).mp ha.1).symm.trans ((hit_iff _ x).mp hb)))

theorem hasGood_pair {x : Sample m (l+1)} (h : hasGood x) : hasColPair x := by
  obtain ⟨a, ha⟩ := h
  exact (hasColPair_iff x).mpr ⟨a, ha.1⟩

theorem hasGood_no_row_pair {x : Sample m (l+1)} (h : hasGood x) :
    ¬ hasColPair (transpose x) := by
  obtain ⟨a, ha⟩ := h
  rintro ⟨i, j, hij, he⟩
  obtain ⟨h₁, h₂⟩ := ha.2.2.2.2 i j hij
  rcases he with he | he
  · exact h₁ (funext fun k => congrFun he (a.1.val.1.succAbove k))
  · exact h₂ (funext fun k => congrFun he (a.1.val.1.succAbove k))

/-- The equality is over the reals and does not require a rank assumption
on the completed array. -/
theorem hit_rank {x : Sample m (l+1)} {a : Prescription (l+1)} (h : hit a x) :
    ((mat x).map (Int.castRingHom ℝ)).rank =
      ((mat (transpose (dropCol a.1.val.1 x))).map (Int.castRingHom ℝ)).rank := by
  let i := a.1.val.1
  let j := a.1.val.2
  let s : ℝ := if a.2 then 1 else -1
  let u : Fin (l+1) → ℝ := Pi.single i 1 - Pi.single j s
  have hij : i ≠ j := a.1.property.ne
  have hi : u i ≠ 0 := by simp [u, hij]
  have hn : normal (transpose x) u := by
    rw [normal_iff_vecMul_eq_zero]
    unfold u
    rw [Matrix.sub_vecMul, Matrix.single_vecMul, Matrix.single_vecMul, one_smul, sub_eq_zero]
    rw [hit_iff] at h
    funext k
    change (vector (x i) k : ℝ) = s * (vector (x j) k : ℝ)
    unfold i j s
    rw [h]
    split <;> simp
  have hr := dropRow_rank_eq_of_normal (transpose x) u i hn hi
  rw [mat_transpose, Matrix.transpose_map, Matrix.rank_transpose] at hr
  exact hr.symm

theorem hasGood_rank {x : Sample m (l+1)} (h : hasGood x) :
    ((mat x).map (Int.castRingHom ℝ)).rank = l := by
  obtain ⟨a, ha⟩ := h
  exact (hit_rank ha.1).trans ((full_iff_real_rank_eq _).mp ha.2.1)

end FiniteMath.Boundary.Pairs
end
