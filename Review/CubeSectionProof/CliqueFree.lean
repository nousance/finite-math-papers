module

public import Review.CubeSectionProof.CliqueRemoval

@[expose] public section
/-!
# Removing unrestricted vertices and bounding the first missing edge
-/
noncomputable section
namespace CliqueCounts.Deletion
open Finset
open scoped Classical

variable {V : Type*}

def support (G : SimpleGraph V) (S : Finset V) :=
  S.filter fun x => (conflicts G S x).Nonempty

variable {G : SimpleGraph V} {S T : Finset V} {u v : V}

lemma support_sub : support G S ⊆ S := filter_subset _ _

lemma full_support (G : SimpleGraph V) (S : Finset V) :
    support G (support G S) = support G S := by
  apply Subset.antisymm support_sub
  intro x hx
  obtain ⟨hi,y,hy⟩ := mem_filter.mp hx
  have hys : y ∈ support G S := mem_filter.mpr
    ⟨(mem_conflicts.mp hy).1,⟨x,flip hi hy⟩⟩
  exact mem_filter.mpr ⟨hx,⟨y,mem_conflicts.mpr ⟨hys,(mem_conflicts.mp hy).2⟩⟩⟩

lemma support_mono (G : SimpleGraph V) (h : T ⊆ S) : support G T ⊆ support G S := by
  intro x hx
  obtain ⟨hi,y,hy⟩ := mem_filter.mp hx
  have a := mem_conflicts.mp hy
  exact mem_filter.mpr ⟨h hi,⟨y,mem_conflicts.mpr ⟨h a.1,a.2⟩⟩⟩

lemma restriction (G : SimpleGraph V) (h : T ⊆ S) :
    num G S ≤ 2^(#S-#T) * num G T ∧
      (support G S ⊆ T → num G S = 2^(#S-#T) * num G T) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S ⊆ T
    · rw [Subset.antisymm he h]
      simp
    obtain ⟨v,hv,hn⟩ := not_subset.mp he
    have ht : T ⊆ S.erase v := subset_erase.mpr (by exact ⟨h,hn⟩)
    have e : #S-#T = #(S.erase v)-#T + 1 := by
      have := card_erase_add_one hv
      have := card_le_card ht
      omega
    rw [split_count G hv,e,pow_succ',mul_assoc,two_mul]
    obtain ⟨hb,hc⟩ := ih (S.erase v) (erase_ssubset hv) ht
    refine ⟨Nat.add_le_add hb ((mono G sdiff_subset).trans hb),fun ha => ?_⟩
    have he : conflicts G S v = ∅ := by
      rw [←not_nonempty_iff_eq_empty]
      exact fun h => hn (ha (mem_filter.mpr ⟨hv,h⟩))
    rw [rest,he,sdiff_empty,hc ((support_mono G (erase_subset ..)).trans ha)]

lemma free (G : SimpleGraph V) (S : Finset V) :
    num G S = 2^(#S-#(support G S)) * num G (support G S) :=
  (restriction G support_sub).2 Subset.rfl

lemma odd_full (h : num G S % 2 = 1) : support G S = S := by
  apply eq_of_subset_of_card_le support_sub
  by_contra! lt
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : #S-#(support G S) ≠ 0)
  rw [free G S,hj,pow_succ',mul_assoc] at h
  omega

theorem gap (G : SimpleGraph V) (S : Finset V) :
    num G S = 2^#S ∨ 4*num G S ≤ 3*2^#S := by
  obtain he|⟨v,hv⟩ := eq_empty_or_nonempty (support G S)
  · have e : num G ∅ = 1 := by simp [num,family,filter_singleton]
    exact .inl (by rw [free G S,he,e]; simp)
  obtain ⟨hv,hn⟩ := mem_filter.mp hv
  have hc := card_pos.mpr hn
  have h := rest_size (G := G) hv
  have eq : #S = #(S.erase v) + 1 := (card_erase_add_one hv).symm
  have hle : 2^(#(rest G S v)+1) ≤ (2:ℕ)^#(S.erase v) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at hle
  right
  rw [split_count G hv,eq,pow_succ]
  have := trivial_bound G (S.erase v)
  have := trivial_bound G (rest G S v)
  omega

end CliqueCounts.Deletion
