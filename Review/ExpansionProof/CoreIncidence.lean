module
public import Review.ExpansionProof.CoreDirections

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Core

open Module Finset Function
open scoped Classical

variable {m k : ℕ}

/-!
# All sign-spanned immediate predecessors of a maximal relation system

In allowed-space coordinates the predecessors are one-dimensional
extensions. We count actual subspaces. Each accepts strictly more signs
than the original system, even at the non-strict cutoff.
-/

namespace SignedCopy

variable (C : SignedCopy m k)

def extend (v : Fin m → ℝ) : Space m := C.space ⊔ Submodule.span ℝ {v}

def incident : Finset (Space m) := (C.images.erase 0).image C.extend

theorem extend_le {V : Space m} {v : Fin m → ℝ} :
    C.extend v ≤ V ↔ C.space ≤ V ∧ v ∈ V := by
  rw [extend,sup_le_iff,Submodule.span_singleton_le_iff_mem]

theorem le_extend (v : Fin m → ℝ) : C.space ≤ C.extend v := le_sup_left

theorem mem_extend (v : Fin m → ℝ) : v ∈ C.extend v :=
  (C.extend_le.mp le_rfl).2

theorem residual_mem {V : Space m} (h : C.space ≤ V) (v : Fin m → ℝ) :
    C.residual v ∈ V ↔ v ∈ V :=
  V.sub_mem_iff_left (h (show C.lift (v ∘ C.rep) ∈ C.space from ⟨_,rfl⟩))

theorem extend_residual (v : Fin m → ℝ) : C.extend (C.residual v) = C.extend v := by
  apply le_antisymm
  · exact C.extend_le.mpr ⟨C.le_extend _, (C.residual_mem (C.le_extend _) _).mpr (C.mem_extend _)⟩
  · exact C.extend_le.mpr ⟨C.le_extend _, (C.residual_mem (C.le_extend _) _).mp (C.mem_extend _)⟩

theorem dim_extend {v : Fin m → ℝ} (h : v ∉ C.space) :
    finrank ℝ (C.extend v) = k + 1 := by
  rw [extend, Submodule.finrank_sup_span_singleton h, C.dim]

theorem incident_iff_extra {V : Space m} :
    V ∈ C.incident ↔ C.space ≤ V ∧ finrank ℝ V = k + 1 ∧
      ∃ x ∈ accepted V, x ∉ accepted C.space := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨hn,hv⟩ := mem_erase.mp hv
    obtain ⟨x,rfl⟩ := C.mem_images.mp hv
    rw [C.extend_residual]
    have hn' : signs x ∉ C.space := mt C.residual_eq_zero.mpr hn
    exact ⟨C.le_extend _,C.dim_extend hn',x,mem_accepted.mpr (C.mem_extend _),
      mt mem_accepted.mp hn'⟩
  · rintro ⟨hle,hd,x,hx,hn⟩
    have hn' : signs x ∉ C.space := mt mem_accepted.mpr hn
    refine mem_image.mpr ⟨C.residual (signs x), mem_erase.mpr
      ⟨mt C.residual_eq_zero.mp hn', C.mem_images.mpr ⟨x,rfl⟩⟩, ?_⟩
    rw [C.extend_residual]
    exact Submodule.eq_of_le_of_finrank_le
      (C.extend_le.mpr ⟨hle,mem_accepted.mp hx⟩) (hd.trans (C.dim_extend hn').symm).le

theorem incident_iff_strict {V : Space m} :
    V ∈ C.incident ↔ C.space ≤ V ∧ finrank ℝ V = k + 1 ∧ 2 ^ k < (accepted V).card := by
  rw [C.incident_iff_extra]
  refine and_congr_right fun h => and_congr_right fun _ => ?_
  rw [← C.card, ← ssubset_iff_of_subset (accepted_mono h)]
  refine ⟨card_lt_card, fun hl => ?_⟩
  exact ⟨accepted_mono h, fun he => hl.not_ge (card_le_card he)⟩

theorem incident_iff_closed {V : Space m} :
    V ∈ C.incident ↔ C.space ≤ V ∧ finrank ℝ V = k + 1 ∧ signSpan V = V := by
  constructor
  · intro h
    obtain ⟨hle,hd,hc⟩ := C.incident_iff_strict.mp h
    refine ⟨hle,hd,span_eq_of_strict ?_⟩
    rw [hd,pow_succ]
    omega
  · rintro ⟨hle,hd,hs⟩
    refine C.incident_iff_extra.mpr ⟨hle,hd,?_⟩
    by_contra! h
    have he : accepted V = accepted C.space := Subset.antisymm h (accepted_mono hle)
    have he' : signSpan V = signSpan C.space := by rw [signSpan,signSpan,he]
    rw [C.span_eq, hs] at he'
    rw [he',C.dim] at hd
    omega

theorem image_entry {v : Fin m → ℝ} (hv : v ∈ C.images) (i : Fin m) :
    v i = 0 ∨ v i = 2 ∨ v i = -2 := by
  obtain ⟨x,rfl⟩ := C.mem_images.mp hv
  rw [C.residual_apply]
  rcases sign_cases (x i) with h|h <;>
    rcases sign_cases (C.orient i) with h'|h' <;>
    rcases sign_cases (x (C.rep (C.block i))) with h''|h'' <;>
    norm_num [signs,h,h',h'']

/-- No two distinct non-antipodal nonzero subdivision vectors generate the same line. -/
theorem extend_eq_iff {v w : Fin m → ℝ}
    (hv : v ∈ C.images.erase 0) (hw : w ∈ C.images.erase 0) :
    C.extend v = C.extend w ↔ v = w ∨ v = -w := by
  obtain ⟨hvn,hv⟩ := mem_erase.mp hv
  obtain ⟨_,hw⟩ := mem_erase.mp hw
  constructor
  · intro h
    have hm : v ∈ C.extend w := h ▸ C.mem_extend v
    obtain ⟨u,hu,z,hz,huz⟩ := Submodule.mem_sup.mp hm
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
    have ha := congrArg C.residual huz
    rw [map_add,map_smul,C.residual_eq_zero.mpr hu,C.residual_of_mem hw,
      C.residual_of_mem hv,zero_add] at ha
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hvn (funext h)
    have hia : a * w i = v i := congrFun ha i
    have hs : a = 1 ∨ a = -1 := by
      rcases C.image_entry hv i with hv'|hv'|hv' <;>
        rcases C.image_entry hw i with hw'|hw'|hw' <;> grind
    rcases hs with rfl|rfl
    · exact Or.inl (by simpa using ha.symm)
    · exact Or.inr (by simpa using ha.symm)
  · rintro (rfl|rfl)
    · rfl
    · apply le_antisymm
      · exact C.extend_le.mpr ⟨C.le_extend _,(C.extend w).neg_mem (C.mem_extend _)⟩
      · refine C.extend_le.mpr ⟨C.le_extend _,?_⟩
        simpa using (C.extend (-w)).neg_mem (C.mem_extend (-w))

theorem card_fiber {V : Space m} (h : V ∈ C.incident) :
    ((C.images.erase 0).filter (fun v => C.extend v = V)).card = 2 := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  have hne := (mem_erase.mp hv).1
  have hnv : -v ∈ C.images.erase 0 :=
    mem_erase.mpr ⟨neg_ne_zero.mpr hne, C.neg_mem (mem_erase.mp hv).2⟩
  have he : (C.images.erase 0).filter (fun w => C.extend w = C.extend v) = {v,-v} := by
    ext w
    rw [mem_filter,mem_insert,mem_singleton]
    constructor
    · exact fun ⟨hw,he⟩ => (C.extend_eq_iff hw hv).mp he
    · intro h'
      have hw : w ∈ C.images.erase 0 := h'.elim (fun h => h.symm ▸ hv) (fun h => h.symm ▸ hnv)
      exact ⟨hw,(C.extend_eq_iff hw hv).mpr h'⟩
  rw [he, card_pair (fun he => hne (neg_eq_self.mp he.symm))]

/-- The full incidence count for every labelled signed copy system, including
singleton blocks. The left side counts actual closed one-dimensional extensions
with multiplicity two, plus the zero vector. -/
theorem card_incident : 2 * C.incident.card + 1 = ∏ j, (2 ^ C.size j - 1) := by
  have ht : Set.MapsTo C.extend (↑(C.images.erase 0)) (↑C.incident) :=
    fun _ h => mem_image_of_mem _ h
  have he := card_eq_sum_card_fiberwise ht
  rw [sum_congr rfl (fun V h => C.card_fiber h), sum_const, smul_eq_mul, mul_comm] at he
  rw [← he,card_erase_add_one C.zero_mem,C.card_images]

end SignedCopy

end FiniteMath.Boundary.Core
end
