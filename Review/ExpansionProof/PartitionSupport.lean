module

public import Review.ExpansionProof.Partition
public import Review.ExpansionProof.PlaceSupport
public import Review.ExpansionProof.TriplesProfile

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Partition

open Module Finset Function Core Place
open scoped Classical

variable {m t d s : ℕ} {J : Finset (Fin m)} (h : J.card = s)
  {U U' : Space s} {V V' : Space m}

/-! # Support placement for copy systems and incidence weights

An incident plane contains the original allowed space, so it retains all
the free coordinates outside the active set. Removing those free factors
gives a bijection on both the copy systems and their incident planes.
-/

theorem family_iff :
    V ∈ family m t ↔ finrank ℝ V + t = m ∧ (accepted V).card = 2 ^ finrank ℝ V := by
  rw [family, mem_filter, Correction.mem_sign_pool]
  refine ⟨And.right, fun hv => ⟨?_, hv⟩⟩
  obtain ⟨C, he⟩ := (maximal_iff V).mp hv.2
  exact (congrArg signSpan he.symm).trans (C.span_eq.trans he)

theorem family_nonempty (hv : V ∈ family m t) : (accepted V).Nonempty := by
  rw [← card_pos, (family_iff.mp hv).2]
  positivity

theorem active_bound (hv : V ∈ family m t) : (active V).card ≤ 2 * t := by
  obtain ⟨k, C, hd, rfl⟩ := mem_family.mp hv
  let S := Sixth.Triples.nonsingletons C
  have h := sum_add_sum_compl S C.size
  have hs : ∑ j ∈ Sᶜ, C.size j = Sᶜ.card * 1 :=
    sum_const_nat fun j hj => Sixth.Triples.size_of_singleton C j (mem_compl.mp hj)
  rw [hs, card_compl, Fintype.card_fin, mul_one, Sixth.Triples.sum_size] at h
  have he := card_nsmul_le_sum S C.size 2 (fun j hj =>
    (Sixth.Triples.mem_nonsingletons C j).mp hj)
  rw [smul_eq_mul] at he
  change S.card * 2 ≤ ∑ i ∈ S, C.size i at he
  have hl : S.card ≤ k := by simpa using card_le_univ S
  rw [Sixth.Triples.card_active]
  change ∑ j ∈ S, C.size j ≤ 2 * t
  omega

theorem inflate_family :
    inflate h U ∈ family m t ↔ U ∈ family s t := by
  rw [family_iff, family_iff, defect_inflate, card_inflate, dim_inflate, pow_add]
  exact and_congr_right fun _ => mul_left_inj' (by positivity)

theorem inflate_mono (hu : U ≤ U') : inflate h U ≤ inflate h U' := by
  intro x hx
  exact (mem_inflate h U').mpr (hu ((mem_inflate h U).mp hx))

theorem shrink_mono (hv : V ≤ V') : shrink h V ≤ shrink h V' :=
  Submodule.map_mono hv

theorem active_subset (hle : inflate h U ≤ V) : active V ⊆ J := by
  intro i hi
  by_contra hn
  apply mem_active.mp hi
  apply hle
  rw [mem_inflate]
  have he : projLeft (labels h) (Pi.single i 1) = 0 := by
    funext j
    have hne : labels h (.inl j) ≠ i := fun he => hn (he ▸ labels_inl h j)
    simp [hne]
  rw [he]
  exact U.zero_mem

/-- Incidence is unchanged by adjoining unrestricted labels. -/
theorem r_inflate (hu : (accepted U).Nonempty) :
    Correction.r (inflate h U) = Correction.r U := by
  unfold Correction.r
  refine card_bij' (fun V _ => shrink h V) (fun W _ => inflate h W) ?_ ?_ ?_ ?_
  · intro V hv
    obtain ⟨hc, hl, hd⟩ := mem_filter.mp hv
    have ha := active_subset h hl
    refine mem_filter.mpr ⟨Correction.mem_pool.mpr
      (closed_shrink h V ha (Correction.mem_pool.mp hc)), ?_, ?_⟩
    · simpa only [shrink_inflate] using shrink_mono h hl
    · rw [dim_shrink h V ha, dim_inflate] at hd
      omega
  · intro W hw
    obtain ⟨hc, hl, hd⟩ := mem_filter.mp hw
    have hn := hu.mono (accepted_mono hl)
    refine mem_filter.mpr ⟨Correction.mem_pool.mpr
      ((closed_inflate h W hn).mpr (Correction.mem_pool.mp hc)), inflate_mono h hl, ?_⟩
    rw [dim_inflate, dim_inflate, hd]
    omega
  · exact fun V hv => inflate_shrink h V (active_subset h (mem_filter.mp hv).2.1)
  · exact fun W _ => shrink_inflate h W

def fullFamily (s t : ℕ) : Finset (Space s) := (family s t).filter (fun U => active U = univ)

include h in
theorem sum_fiber (t : ℕ) (f : ℕ → ℕ) :
    (∑ V ∈ (family m t).filter (fun V => active V = J), f (Correction.r V)) =
      ∑ U ∈ fullFamily s t, f (Correction.r U) := by
  refine sum_bij' (fun V _ => shrink h V) (fun U _ => inflate h U) ?_ ?_ ?_ ?_ ?_
  · intro V hv
    obtain ⟨hc, ha⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨?_, active_shrink h V ha⟩
    rwa [← inflate_family h, inflate_shrink h V ha.le]
  · intro U hu
    obtain ⟨hc, ha⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(inflate_family h).mpr hc, (active_inflate h U).mpr ha⟩
  · exact fun V hv => inflate_shrink h V (mem_filter.mp hv).2.le
  · exact fun U _ => shrink_inflate h U
  · intro V hv
    obtain ⟨hc, ha⟩ := mem_filter.mp hv
    have hn : shrink h V ∈ family s t := by
      rwa [← inflate_family h, inflate_shrink h V ha.le]
    have he := r_inflate h (family_nonempty hn)
    rw [inflate_shrink h V ha.le] at he
    exact congrArg f he

theorem sum_active (m t s : ℕ) (f : ℕ → ℕ) :
    (∑ V ∈ (family m t).filter (fun V => (active V).card = s), f (Correction.r V)) =
      m.choose s * ∑ U ∈ fullFamily s t, f (Correction.r U) := by
  let S := (family m t).filter (fun V => (active V).card = s)
  let T := powersetCard s (univ : Finset (Fin m))
  have ht : ∀ V ∈ S, active V ∈ T :=
    fun V hv => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hv).2⟩
  have hc : T.card = m.choose s := by
    rw [show T = _ from rfl, card_powersetCard, card_fin]
  rw [← sum_fiberwise_of_maps_to ht, ← hc, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun J hJ => ?_
  have hj : J.card = s := (mem_powersetCard.mp hJ).2
  have he : S.filter (fun V => active V = J) = (family m t).filter (fun V => active V = J) := by
    ext V
    simp only [S, mem_filter]
    exact ⟨fun ⟨⟨hv, _⟩, ha⟩ => ⟨hv, ha⟩,
      fun ⟨hv, ha⟩ => ⟨⟨hv, by rw [ha, hj]⟩, ha⟩⟩
  rw [he, sum_fiber hj]

theorem sum_choose (m t : ℕ) (f : ℕ → ℕ) :
    (∑ V ∈ family m t, f (Correction.r V)) =
      ∑ s ∈ range (2 * t + 1), m.choose s * ∑ U ∈ fullFamily s t, f (Correction.r U) := by
  have ht : ∀ V ∈ family m t, (active V).card ∈ range (2 * t + 1) :=
    fun _ hv => mem_range.mpr (Nat.lt_succ_of_le (active_bound hv))
  rw [← sum_fiberwise_of_maps_to ht]
  exact sum_congr rfl fun s _ => sum_active m t s f

def aCoeff (t s : ℕ) : ℕ := (fullFamily s t).card

def iCoeff (d s : ℕ) : ℕ := ∑ W ∈ fullFamily s (d+1), Correction.r W

/-- The two correction counts are polynomials in the number of labels,
expressed in the binomial basis with nonnegative integer coefficients. -/
theorem A_choose (t m : ℕ) :
    A t m = ∑ s ∈ range (2*t + 1), m.choose s * aCoeff t s := by
  simpa [card_family, aCoeff] using sum_choose m t (fun _ => 1)

theorem I_choose (d m : ℕ) :
    I d m = ∑ s ∈ range (2*(d+1) + 1), m.choose s * iCoeff d s := by
  rw [← sum_r, ← family_succ]
  exact sum_choose m (d+1) id

end FiniteMath.Boundary.Expansion.Partition
end
