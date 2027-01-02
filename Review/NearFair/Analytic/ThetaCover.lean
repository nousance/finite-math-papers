module

public import Review.NearFair.Analytic.ThetaCanonical
public import Review.NearFair.Analytic.ThetaExclusion

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov
open _root_.NearFair
open scoped Classical

noncomputable section

theorem theta_iff_pairSums (x : Fin 6 → Bool) :
    theta x ↔ ∃ z : ℤ, ∀ j : Fin 3,
      signInt (x (pairIndex j false)) + signInt (x (pairIndex j true)) = z := by
  constructor
  · intro hx
    refine ⟨signInt (x 0) + signInt (x 1), ?_⟩
    intro j
    fin_cases j
    · rfl
    · exact hx.1.symm
    · exact hx.2.symm
  · rintro ⟨z, hz⟩
    exact ⟨(hz 0).trans (hz 1).symm, (hz 0).trans (hz 2).symm⟩

theorem theta_reindex_iff_partition (p : Fin 6 → Fin 6)
    (hp : Function.Injective p) (x : Fin 6 → Bool) :
    theta (fun i => x (p i)) ↔ ∃ z : ℤ, ∀ S ∈ pairPartition p,
      (∑ i ∈ S, signInt (x i)) = z := by
  have hpair (j : Fin 3) :
      (∑ i ∈ ({p (pairIndex j false), p (pairIndex j true)} : Finset (Fin 6)),
        signInt (x i)) =
      signInt (x (p (pairIndex j false))) + signInt (x (p (pairIndex j true))) := by
    rw [sum_pair]
    exact hp.ne (by fin_cases j <;> decide)
  rw [theta_iff_pairSums]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    intro S hS
    obtain ⟨j, _, rfl⟩ := mem_image.mp hS
    exact (hpair j).trans (hz j)
  · rintro ⟨z, hz⟩
    refine ⟨z, fun j => ?_⟩
    exact (hpair j).symm.trans (hz _ (mem_image.mpr ⟨j, mem_univ j, rfl⟩))

theorem theta_pairPartition_congr (p q : Fin 6 → Fin 6)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (he : pairPartition p = pairPartition q) (x : Fin 6 → Bool) :
    theta (fun i => x (p i)) ↔ theta (fun i => x (q i)) := by
  rw [theta_reindex_iff_partition p hp, theta_reindex_iff_partition q hq, he]

theorem signInt_xor_true (x : Bool) : signInt (xor true x) = -signInt x := by
  cases x <;> rfl

theorem theta_global_flip (b : Bool) (x : Fin 6 → Bool) :
    theta (fun i => xor b (x i)) ↔ theta x := by
  cases b
  · simp
  · simp only [theta, signInt_xor_true, ← neg_add, neg_inj]

/-- Every embedded, oriented theta event is represented by a canonical label.
The matching enumeration is finite; the reduction works in every ambient size. -/
theorem theta_has_canonical_label {m : ℕ} (e : Fin 6 ↪ Fin m)
    (σ : Fin 6 → Bool) :
    ∃ l : ThetaLabel m, ∀ v : Fin m → Bool,
      theta (fun i => xor (σ i) (v (e i))) ↔ thetaLabelPattern l v := by
  obtain ⟨π, hπ, he⟩ := exists_canonical_permutation e
  let E := Equiv.ofBijective π hπ
  let μ : Fin 6 → Bool := fun j => σ (E.symm j)
  have hμ (i : Fin 6) : μ (π i) = σ i := by
    change σ (E.symm (E i)) = σ i
    rw [E.symm_apply_apply]
  obtain ⟨t, ht⟩ := matchingPartition_complete π hπ
  let τ : Fin 5 → Bool := fun j => xor (μ 0) (μ j.succ)
  have hτ (j : Fin 6) : Fin.cons (α := fun _ : Fin 6 => Bool) false τ j = xor (μ 0) (μ j) := by
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · rfl
  refine ⟨(supportOfEmbedding e, (t, τ)), ?_⟩
  intro v
  let x : Fin 6 → Bool := fun j => xor (μ j) (v (selectedRows (supportOfEmbedding e) j))
  have hfirst : (fun i => xor (σ i) (v (e i))) = (fun i => x (π i)) := by
    funext i
    dsimp [x]
    rw [hμ, he]
  have hlast : thetaLabelPattern (supportOfEmbedding e, (t, τ)) v ↔
      theta (fun i => x (matchingOrder t i)) := by
    change theta (fun i => xor (Fin.cons (α := fun _ : Fin 6 => Bool) false τ (matchingOrder t i))
      (v (selectedRows (supportOfEmbedding e) (matchingOrder t i)))) ↔ _
    have hf : (fun i => xor (Fin.cons (α := fun _ : Fin 6 => Bool) false τ (matchingOrder t i))
        (v (selectedRows (supportOfEmbedding e) (matchingOrder t i)))) =
        (fun i => xor (μ 0) (x (matchingOrder t i))) := by
      funext i
      rw [hτ]
      exact Bool.xor_assoc _ _ _
    rw [hf]
    exact theta_global_flip (μ 0) _
  rw [hfirst, hlast]
  exact theta_pairPartition_congr π (matchingOrder t) hπ.1
    (matchingOrder_bijective t).1 ht x

/-- A theta relation on six injected rows contradicts actual theta exclusion. -/
theorem noThetaRows_forbids_embedded {m n : ℕ} (W : Fin m → Fin n → Bool)
    (hW : NoThetaRows W) (e : Fin 6 ↪ Fin m) (σ : Fin 6 → Bool)
    (hc : ∀ j, theta (fun i => xor (σ i) (W (e i) j))) : False := by
  obtain ⟨l, hl⟩ := theta_has_canonical_label e σ
  exact hW ⟨l, fun j => (hl _).mp (hc j)⟩

end

end FiniteMath.NearFair.Analytic
