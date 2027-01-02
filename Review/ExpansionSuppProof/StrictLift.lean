module

public import Review.ExpansionProof.Lift
public import Review.ExpansionProof.LiftCount
public import Review.ExpansionProof.Window

@[expose] public section

/-! # Signed lifts above half the maximal sign count

The library counts signed lifts at exactly half the maximal number of signs. The same
quotient by signed copies works above half, and the correspondence is again between
labelled objects.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp

open Module Finset Core Correction Place Lift
open scoped Classical

variable {m d k r s : ℕ}

theorem strict_iff_count {V : Space m} : V ∈ strict m d ↔
    signSpan V = V ∧ finrank ℝ V + d = m ∧ 2 ^ finrank ℝ V < 2 * (accepted V).card := by
  rw [mem_strict]
  refine and_congr_right fun _ => and_congr_right fun hd => ?_
  have he : (2 : ℕ)^m = 2^finrank ℝ V * 2^d := by rw [← pow_add, hd]
  rw [cutoff, fair, div_pow, one_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  norm_cast
  rw [he, pow_succ', ← mul_assoc, mul_comm (accepted V).card 2]
  exact Nat.mul_lt_mul_right (by positivity)

theorem nonempty_of_count {V : Space m} (h : 2 ^ finrank ℝ V < 2 * (accepted V).card) :
    (accepted V).Nonempty := by
  rw [← card_pos]
  exact Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at h
    exact absurd h (Nat.not_lt_zero _)

theorem strict_nonempty {V : Space m} (h : V ∈ strict m d) : (accepted V).Nonempty :=
  nonempty_of_count (strict_iff_count.mp h).2.2

variable {I : Finset (Fin k)} (h : I.card = s) (T : Space s)

theorem count_inflate : 2 ^ finrank ℝ (inflate h T) < 2 * (accepted (inflate h T)).card ↔
    2 ^ finrank ℝ T < 2 * (accepted T).card := by
  rw [card_inflate, dim_inflate, pow_add, ← mul_assoc]
  exact Nat.mul_lt_mul_right (by positivity)

theorem strict_inflate : inflate h T ∈ strict k r ↔ T ∈ strict s r := by
  simp only [strict_iff_count, defect_inflate, count_inflate]
  have hs (hf : 2 ^ finrank ℝ T < 2 * (accepted T).card) :
      signSpan (inflate h T) = inflate h T ↔ signSpan T = T := by
    simpa only [closed, gridSpan_sign] using closed_inflate h T (nonempty_of_count hf)
  exact ⟨fun ⟨hc, hd, hf⟩ => ⟨(hs hf).mp hc, hd, hf⟩,
    fun ⟨hc, hd, hf⟩ => ⟨(hs hf).mpr hc, hd, hf⟩⟩

/-- Spaces on distinct representatives. -/
def free (k r : ℕ) : Finset (Space k) := (strict k r).filter NoCopies

theorem mem_free {U : Space k} : U ∈ free k r ↔ U ∈ strict k r ∧ NoCopies U := mem_filter

/-- Fully active, copy-free spaces above half the maximal count. -/
def cores (s r : ℕ) : Finset (Space s) := (strict s r).filter Reduced

theorem mem_cores_strict : T ∈ cores s r ↔ T ∈ strict s r ∧ Reduced T := mem_filter

theorem free_inflate : inflate h T ∈ free k r ↔ T ∈ free s r := by
  rw [mem_free, strict_inflate, noCopies_inflate, mem_free]

theorem mem_cores_free : T ∈ cores s r ↔ T ∈ free s r ∧ active T = univ := by
  rw [cores, mem_filter, reduced_iff, mem_free]
  tauto

def freeAt (k r s : ℕ) : Finset (Space k) := (free k r).filter (fun U => (active U).card = s)

theorem mem_freeAt {U : Space k} : U ∈ freeAt k r s ↔ U ∈ free k r ∧ (active U).card = s := mem_filter

def freeLabels (U : freeAt k r s) : Labels k s :=
  ⟨active U.val, mem_powersetCard.mpr ⟨subset_univ _, (mem_freeAt.mp U.property).2⟩⟩

def readFree (U : freeAt k r s) : ↥(cores s r) :=
  let ha := (mem_freeAt.mp U.property).2
  ⟨shrink ha U.val, (mem_cores_free _).mpr
    ⟨(free_inflate ha _).mp (by rw [inflate_shrink ha U.val le_rfl]
                                exact (mem_freeAt.mp U.property).1),
      active_shrink ha U.val rfl⟩⟩

def placeFree (A : Labels k s) (T : cores s r) : ↥(freeAt k r s) :=
  let hT := (mem_cores_free T.val).mp T.property
  ⟨inflate (labels_card A) T.val, mem_freeAt.mpr
    ⟨(free_inflate _ _).mpr hT.1, by rw [(active_inflate _ _).mpr hT.2, labels_card]⟩⟩

theorem freeLabels_place (A : Labels k s) (T : cores s r) : freeLabels (placeFree A T) = A :=
  Subtype.ext ((active_inflate (labels_card A) T.val).mpr ((mem_cores_free T.val).mp T.property).2)

theorem readFree_place (A : Labels k s) (T : cores s r) : readFree (placeFree A T) = T := by
  apply Subtype.ext
  change shrink (labels_card (freeLabels (placeFree A T))) (inflate (labels_card A) T.val) = _
  rw [freeLabels_place, shrink_inflate]

theorem placeFree_read (U : freeAt k r s) : placeFree (freeLabels U) (readFree U) = U :=
  Subtype.ext (inflate_shrink (labels_card (freeLabels U)) U.val le_rfl)

def freeEquiv (k r s : ℕ) : ↥(freeAt k r s) ≃ Labels k s × ↥(cores s r) where
  toFun U := (freeLabels U, readFree U)
  invFun p := placeFree p.1 p.2
  left_inv := placeFree_read
  right_inv p := Prod.ext (freeLabels_place p.1 p.2) (readFree_place p.1 p.2)

theorem card_freeAt (k r s : ℕ) : (freeAt k r s).card = k.choose s * (cores s r).card := by
  simpa only [Fintype.card_prod, Fintype.card_coe, card_powersetCard, card_fin] using
    Fintype.card_congr (freeEquiv k r s)

variable (he : k + d = m + r)

include he in
theorem strict_liftSpace (C : SignedCopy m k) (U : Space k) :
    liftSpace C U ∈ strict m d ↔ U ∈ strict k r := by
  rw [strict_iff_count, strict_iff_count, spans_liftSpace, dim_liftSpace, card_liftSpace]
  exact and_congr_right fun _ => and_congr_left' (by omega)

/-- Listed spaces with k classes whose quotient uses exactly s of them. -/
def layerAt (m d k s : ℕ) : Finset (Space m) :=
  (strict m d).filter fun V => ∃ h : numClasses V = k,
    (active (forget (system (signing V h)) V)).card = s

theorem mem_layerAt {V : Space m} : V ∈ layerAt m d k s ↔ V ∈ strict m d ∧
    ∃ h : numClasses V = k, (active (forget (system (signing V h)) V)).card = s := mem_filter

include he in
theorem forget_free {V : Space m} (hV : V ∈ strict m d) (hk : numClasses V = k) :
    forget (system (signing V hk)) V ∈ free k r := by
  refine mem_free.mpr ⟨(strict_liftSpace he (system (signing V hk)) _).mp ?_,
    noCopies_forget V hk⟩
  rwa [liftSpace_forget _ _ (le_system V hk)]

theorem signing_place (q : Signing m k) {U : Space k} (hU : U ∈ free k r)
    (hk : numClasses (liftSpace (system q) U) = k) :
    signing (liftSpace (system q) U) hk = q :=
  signing_lift q U (mem_free.mp hU).2 (strict_nonempty (mem_free.mp hU).1) hk

theorem forget_place (q : Signing m k) {U : Space k} (hU : U ∈ free k r)
    (hk : numClasses (liftSpace (system q) U) = k) :
    forget (system (signing (liftSpace (system q) U) hk)) (liftSpace (system q) U) = U := by
  rw [signing_place q hU hk, forget_liftSpace]

def layerAtEquiv (he : k + d = m + r) (s : ℕ) :
    ↥(layerAt m d k s) ≃ Signing m k × ↥(freeAt k r s) where
  toFun V :=
    let h := mem_layerAt.mp V.property
    (signing V.val h.2.choose, ⟨forget (system (signing V.val h.2.choose)) V.val,
      mem_freeAt.mpr ⟨forget_free he h.1 h.2.choose, h.2.choose_spec⟩⟩)
  invFun p :=
    let hU := (mem_freeAt.mp p.2.property)
    let hk := numClasses_lift p.1 p.2.val (mem_free.mp hU.1).2
    ⟨liftSpace (system p.1) p.2.val, mem_layerAt.mpr
      ⟨(strict_liftSpace he _ _).mpr (mem_free.mp hU.1).1, hk, by
        rw [forget_place p.1 hU.1 hk]
        exact hU.2⟩⟩
  left_inv V := Subtype.ext (liftSpace_forget _ _ (le_system V.val (mem_layerAt.mp V.property).2.choose))
  right_inv p := by
    have hU := (mem_freeAt.mp p.2.property)
    have hk := numClasses_lift p.1 p.2.val (mem_free.mp hU.1).2
    exact Prod.ext (signing_place p.1 hU.1 hk) (Subtype.ext (forget_place p.1 hU.1 hk))

include he in
/-- The one-side count of Theorem B in terms of the number of cores. -/
theorem card_layerAt (s : ℕ) : (layerAt m d k s).card =
    2 ^ (m - k) * Nat.stirlingSecond m k * (k.choose s * (cores s r).card) := by
  have h := Fintype.card_congr (layerAtEquiv he s)
  rwa [Fintype.card_prod, card_signing, Fintype.card_coe, Fintype.card_coe, card_freeAt] at h

end FiniteMath.Boundary.Expansion.Supp
end
