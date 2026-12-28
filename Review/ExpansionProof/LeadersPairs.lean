module

public import Review.ExpansionProof.LiftFiber
public import Review.ExpansionProof.PartitionPairs

@[expose] public section

/-!
# A reduced core with disjoint signed pairs

A signed partition with as many copied representatives as deleted
positions has only singleton and two-element blocks. Its associated
copy space has maximum active support. This lets us count all such
partitions using the signed matching count. The original core occupies
exactly the singleton labels.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Leaders

open Finset Core Lift
open scoped Classical

variable {m k d r s t : ℕ}

/-- Signed pair systems, with any other labels left free. -/
def pairings (m k : ℕ) : Finset (Signing m k) :=
  univ.filter fun q => (copied (system q)).card = m-k

@[simp] theorem mem_pairings {q : Signing m k} :
    q ∈ pairings m k ↔ (copied (system q)).card = m-k := by simp [pairings]

theorem card_pairings (hm : k+t = m) :
    (pairings m k).card = m.choose (2*t) * Partition.aCoeff t (2*t) := by
  have hcopy : (pairings m k).card =
      ((Partition.family m t).filter (fun V => (active V).card = 2*t)).card := by
    refine card_bij (fun q _ => (system q).space) ?_ ?_ ?_
    · intro q hq
      refine mem_filter.mpr ⟨Partition.mem_family.mpr ⟨k, _, hm, rfl⟩, ?_⟩
      rw [card_active_space, mem_pairings.mp hq]
      omega
    · intro q _ z _ he
      obtain ⟨h₁, h₂⟩ := Partition.copies_injective q.property.1 q.property.2
        z.property.1 z.property.2 he
      exact Subtype.ext (Prod.ext h₁ h₂)
    · intro V hv
      obtain ⟨hw, ha⟩ := mem_filter.mp hv
      obtain ⟨l, C, hl, rfl⟩ := Partition.mem_family.mp hw
      have : l = k := by omega
      subst l
      let q : Signing m k := ⟨(Partition.least C, Partition.relative C),
        Partition.least_mem C, Partition.relative_mem C⟩
      have he : (system q).space = C.space := Partition.canonical C
      refine ⟨q, mem_pairings.mpr ?_, he⟩
      rw [← he, card_active_space] at ha
      omega
  rw [hcopy]
  simpa [Partition.aCoeff] using Partition.sum_active m t (2*t) (fun _ => 1)

private def choices (m k r : ℕ) :=
  (pairings m k).sigma fun q =>
    (distinct k r).filter fun U => active U = (copied (system q))ᶜ

private theorem card_choices (hm : k+t = m) (hk : s+t = k) :
    (choices m k r).card = m.choose (2*t) * Partition.aCoeff t (2*t) * (cores s r).card := by
  rw [choices, card_sigma, ← card_pairings hm]
  apply sum_const_nat
  intro q hq
  apply card_distinct_fiber
  rw [card_compl, Fintype.card_fin, mem_pairings.mp hq]
  omega

/-- The same bijection applies to both families. The support and gain
hypotheses enter only through the characterization of the selected lifts. -/
theorem card_of_lifts (S : Finset (Space m)) (he : k+d = m+r)
    (hm : k+t = m) (hk : s+t = k)
    (hmem : ∀ V ∈ S, V ∈ Correction.spanned m d ∧ coreDefect V = r)
    (hlift : ∀ q : Signing m k, ∀ U ∈ distinct k r,
      liftSpace (system q) U ∈ S ↔
        (copied (system q)).card = m-k ∧ active U = (copied (system q))ᶜ) :
    S.card = m.choose (2*t) * Partition.aCoeff t (2*t) * (cores s r).card := by
  rw [← card_choices hm hk]
  symm
  refine card_bij (fun z _ => liftSpace (system z.1) z.2) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hq, hu⟩ := mem_sigma.mp hz
    obtain ⟨hw, ha⟩ := mem_filter.mp hu
    exact (hlift z.1 z.2 hw).mpr ⟨mem_pairings.mp hq, ha⟩
  · intro z hz w hw hzw
    let U : distinct k r := ⟨z.2, (mem_filter.mp (mem_sigma.mp hz).2).1⟩
    let W : distinct k r := ⟨w.2, (mem_filter.mp (mem_sigma.mp hw).2).1⟩
    have h : buildLayer he z.1 U = buildLayer he w.1 W := Subtype.ext hzw
    have hq : z.1 = w.1 := by
      rw [← readSigning_buildLayer he z.1 U, h, readSigning_buildLayer]
    have hu : U = W := by
      rw [← readDistinct_buildLayer he z.1 U, h, readDistinct_buildLayer]
    exact Sigma.ext hq (heq_of_eq (congrArg Subtype.val hu))
  · intro V hv
    obtain ⟨hsp, hd⟩ := hmem V hv
    have hn : numClasses V = k := by
      have := (Correction.mem_spanned.mp hsp).2.1
      rw [numClasses_eq hsp, hd]
      omega
    let W : layer m d k := ⟨V, mem_layer.mpr ⟨hsp, hn⟩⟩
    let U := readDistinct he W
    let q := readSigning W
    have hV : liftSpace (system q) U.val = V := congrArg Subtype.val (buildLayer_read he W)
    obtain ⟨hq, ha⟩ := (hlift q U.val U.property).mp (hV.symm ▸ hv)
    exact ⟨⟨q, U.val⟩, mem_sigma.mpr
      ⟨mem_pairings.mpr hq, mem_filter.mpr ⟨U.property, ha⟩⟩, hV⟩

/-- With a core count equal to two thirds of the factorial of its
support, each new pair contributes exactly the factorial denominator. -/
theorem normalize {n c : ℕ} (hs : s + 2*t = m) (hc : 3*c = 2*s.factorial)
    (hn : n = m.choose (2*t) * Partition.aCoeff t (2*t) * c) :
    (n : ℝ) / m.factorial = 2 / (3 * (t.factorial : ℝ)) := by
  have h : n * (3 * t.factorial) = 2 * m.factorial := by
    calc
      _ = m.choose (2*t) * (t.factorial * Partition.aCoeff t (2*t)) * (3*c) := by
        rw [hn]
        ring
      _ = m.choose (2*t) * (2*t).factorial * (2 * (m-2*t).factorial) := by
        rw [Partition.aCoeff_top, hc, show m - 2*t = s by omega]
      _ = 2 * m.factorial := by
        rw [mul_left_comm _ 2, Nat.choose_mul_factorial_mul_factorial (by omega)]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast h

end FiniteMath.Boundary.Expansion.Leaders
end
