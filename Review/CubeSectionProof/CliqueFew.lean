module

public import Review.CubeSectionProof.CliqueResidual

@[expose] public section
/-!
# The odd count 127 with at most three conflicts per vertex
-/
noncomputable section
namespace CliqueCounts.Deletion
open Finset
open scoped Classical

private lemma small_table : ∀ d t j : Fin 4,
    0 < d.val → t.val < d.val → j.val ≤ d.val*(d.val-1) → (0 < t.val → j.val = 0) →
    2^t.val * cap false (8-t.val) + 2^j.val * cap false (8-d.val-j.val) < 127 := by decide

private lemma small_split {d t j A B : ℕ} (hd : 0 < d) (hle : d ≤ 3)
    (he : A+B = 127) (ht : t ≤ d) (hj : j ≤ d*(d-1)) (hj' : j ≤ 8-d)
    (div : t > 0 → j = 0) (full : t = d → A = 2^d * B)
    (ha : A ≤ 2^t * cap false (8-t))
    (hb : B ≤ 2^j * cap false (8-d-j)) (bt : B ≤ 2^(8-d)) : False := by
  by_cases ht' : t = d
  · have := full ht'
    have h : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases h with rfl|rfl|rfl <;> norm_num at * <;> omega
  by_cases hn : j < 4
  · have h := small_table ⟨d,by omega⟩ ⟨t,by omega⟩ ⟨j,hn⟩ hd (by dsimp; omega) hj div
    dsimp at h
    omega
  have e : d = 3 := by
    have hz : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hz with rfl|rfl|rfl <;> omega
  have hz : t = 0 := by by_contra! h; have := div (by omega); omega
  subst d t
  norm_num [cap] at ha bt
  omega

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {v : V}

theorem few {d : ℕ} (hn : #S = 9) (hc : num G S = 127)
    (h : support G S = S) (hv : v ∈ S)
    (hd : Degree G S d) (hm : #(conflicts G S v) = d) (hle : d ≤ 3) : False := by
  let U := S.erase v
  let J := rest G S v
  have hs : 0 < d := hm ▸ card_pos.mpr (mem_filter.mp (show v ∈ support G S from h.symm ▸ hv)).2
  have hu : #U = 8 := by unfold U; have := card_erase_add_one hv; omega
  have hj : #J+d = 8 := by unfold J; have := rest_size (G := G) hv; omega
  have ht := residual_sub h hv
  have ha := card_le_card ht
  have hb : #(support G U) ≤ 8 := (card_le_card support_sub).trans hu.le
  have hz : #(support G J) ≤ #J := card_le_card support_sub
  let t := #U-#(support G U)
  let j := #J-#(support G J)
  have he : num G U+num G J = 127 := (split_count G hv).symm.trans hc
  have hdeg : Degree G S (degree false) := fun x hx => (hd _ hx).trans hle
  change #J ≤ #(support G U) at ha
  apply small_split (t := t) (j := j) hs hle he (by dsimp [t]; omega)
    (residual_free h hv hd hm) (by dsimp [j]; omega)
  · intro hp
    have hv' : num G U % 2 = 0 := by
      rw [free G U]
      obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      change (2^t * num G (support G U)) % 2 = 0
      rw [e,pow_succ',mul_assoc]; omega
    have hj' := odd_full (show num G J % 2 = 1 by omega)
    simp [j,hj']
  · intro htd
    have e : J = support G U := eq_of_subset_of_card_le ht (by dsimp [t] at htd; omega)
    rw [free G U,←e]
    congr 2
    omega
  · have le := with_free false hu.le (hdeg.sub (erase_subset ..))
    rw [show 8-t = #(support G U) by dsimp [t]; omega]
    exact le
  · rw [show 8-d-j = #(support G J) by dsimp [j]; omega]
    exact with_free false (by omega) (hdeg.sub rest_sub)
  · rw [show 8-d = #J by omega]
    exact trivial_bound _ _

end CliqueCounts.Deletion
