module

public import Review.ExpansionSuppProof.Perp

@[expose] public section

/-! # Active coordinates of planes at half the leading mass

Real planes are allowed here. When the accepted signs do not span the allowed
space, their span is a copy system with one more relation and smaller support.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp

open Module Finset Core Correction Place Leaders
open scoped Classical

variable {m d s : ℕ}

def size (d : ℕ) : ℕ := if d = 1 then 5 else 2*d+4

theorem signSpan_copies {V : Space m} (hd : finrank ℝ V + d = m) (hf : fair V = cutoff d)
    (hn : signSpan V ≠ V) : signSpan V ∈ copies m d := by
  obtain ⟨k, C, hk, hc, -⟩ := half_copy ((fair_eq_half hd).mp hf) hn
  exact mem_copies.mpr ⟨k, C, by omega, hc⟩

theorem active_copies_le {W : Space m} (hW : W ∈ copies m d) : (active W).card ≤ 2*(d+1) :=
  Partition.active_bound (t := d+1) hW

theorem active_unspanned {V : Space m} (hd : finrank ℝ V + d = m) (hf : fair V = cutoff d)
    (hn : signSpan V ≠ V) : (active V).card ≤ 2*(d+1) :=
  (card_le_card (active_anti (signSpan_le V))).trans (active_copies_le (signSpan_copies hd hf hn))

theorem active_half_le (h1 : 1 ≤ d) {V : Space m} (hd : finrank ℝ V + d = m)
    (hf : fair V = cutoff d) : (active V).card ≤ size d := by
  by_cases hs : signSpan V = V
  · have hv : V ∈ spanned m d := mem_spanned.mpr ⟨hs, hd, hf⟩
    unfold size
    split
    · subst d
      exact (Lift.spanned_one hv).1.le
    · exact Lift.active_spanned_le hv
  · have := active_unspanned hd hf hs
    unfold size
    split <;> omega

/-- Extremal spaces on exactly the extremal number of labels. -/
def full (d : ℕ) : Finset (Space (size d)) :=
  (spanned (size d) d).filter fun V => active V = univ

theorem mem_full {V : Space (size d)} :
    V ∈ full d ↔ finrank ℝ V + d = size d ∧ fair V = cutoff d ∧ active V = univ := by
  rw [full, mem_filter, mem_spanned]
  constructor
  · exact fun ⟨⟨_, h, h'⟩, ha⟩ => ⟨h, h', ha⟩
  · rintro ⟨hd, hf, ha⟩
    refine ⟨⟨?_, hd, hf⟩, ha⟩
    by_contra hn
    have h := active_unspanned hd hf hn
    rw [ha, card_univ, Fintype.card_fin] at h
    unfold size at h
    split at h <;> omega

theorem full_card (h1 : 1 ≤ d) :
    3 * (d-2).factorial * (full d).card = 2 * (size d).factorial := by
  have key : ((full d).card : ℝ) / (size d).factorial = 2 / (3 * ((d-2).factorial : ℝ)) := by
    by_cases h : d = 1
    · subst d
      have hg : ∀ s, s = 2*1+3 → (((spanned s 1).filter fun V => active V = univ).card : ℝ) /
          s.factorial = Profile.U 1 := by
        rintro s rfl
        rw [← middle_coeff le_rfl]
        congr 2
        congr 1
        ext V
        rw [middle_full, mem_filter]
        exact and_congr_right fun hv => ⟨fun ha => ⟨ha, (Lift.spanned_one hv).2⟩, And.left⟩
      have := hg _ (show size 1 = 2*1+3 from rfl)
      rw [Profile.U] at this
      exact this
    · have hs : size d = 2*d+4 := ite_eq_right h
      have hg : ∀ s, s = 2*d+4 → (((spanned s d).filter fun V => active V = univ).card : ℝ) /
          s.factorial = Profile.L d := by
        rintro s rfl
        rw [← large_coeff]
        congr 2
        congr 1
        ext V
        rw [large_full, mem_filter]
      have := hg _ hs
      rw [Profile.L, ite_eq_left (by omega)] at this
      exact this
  rw [div_eq_div_iff (by positivity) (by positivity)] at key
  have : ((3 * (d-2).factorial * (full d).card : ℕ) : ℝ) = (2 * (size d).factorial : ℕ) := by
    push_cast
    linarith
  exact_mod_cast this

theorem full_nonempty (h1 : 1 ≤ d) : (full d).Nonempty := by
  rw [← card_pos]
  by_contra h
  have h0 : (full d).card = 0 := by omega
  have hc := full_card h1
  rw [h0, mul_zero] at hc
  exact absurd hc.symm (by positivity)

/-- Spaces with a prescribed active set are counted on that set alone. -/
theorem extremal_spaces {A : Finset (Fin m)} (h : A.card = size d) :
    ∃ L : Finset (Space m), L.card = (full d).card ∧
      ∀ V, V ∈ L ↔ finrank ℝ V + d = m ∧ fair V = cutoff d ∧ active V = A := by
  refine ⟨(full d).image (inflate h), card_image_of_injective _
    (Function.LeftInverse.injective (shrink_inflate h)), fun V => ?_⟩
  rw [mem_image]
  constructor
  · rintro ⟨U, hU, rfl⟩
    obtain ⟨hd, hf, ha⟩ := (mem_full).mp hU
    exact ⟨(defect_inflate h U d).mpr hd, (fair_inflate h U).trans hf, (active_inflate h U).mpr ha⟩
  · rintro ⟨hd, hf, ha⟩
    exact ⟨shrink h V, (mem_full).mpr ⟨(defect_shrink h V ha.le d).mpr hd,
      (fair_shrink h V ha.le).trans hf, active_shrink h V ha⟩, inflate_shrink h V ha.le⟩

theorem support_bound (h1 : 1 ≤ d) {H : Submodule ℝ (Fin m → ℝ)} (hd : finrank ℝ H = d)
    (hb : beta H = 1/2) : (univ.filter fun i => ∃ u ∈ H, u i ≠ 0).card ≤ size d := by
  rw [← active_perp]
  exact active_half_le h1 (finrank_perp_iff.mpr hd) ((beta_eq_half hd).mp hb)

theorem extremal_planes (h1 : 1 ≤ d) {A : Finset (Fin m)} (h : A.card = size d) :
    ∃ L : Finset (Submodule ℝ (Fin m → ℝ)),
      3 * (d-2).factorial * L.card = 2 * (size d).factorial ∧
      ∀ H, H ∈ L ↔ finrank ℝ H = d ∧ beta H = 1/2 ∧
        (univ.filter fun i => ∃ u ∈ H, u i ≠ 0) = A := by
  obtain ⟨L, hc, hL⟩ := extremal_spaces h
  refine ⟨L.image perp, ?_, fun H => ?_⟩
  · rw [card_image_of_injective _ perp_injective, hc, full_card h1]
  · rw [mem_image, ← active_perp]
    constructor
    · rintro ⟨V, hV, rfl⟩
      obtain ⟨hd, hf, ha⟩ := (hL V).mp hV
      have hd' : finrank ℝ (perp V) = d := by
        have := finrank_perp V
        omega
      rw [beta_eq_half hd', perp_perp]
      exact ⟨hd', hf, ha⟩
    · rintro ⟨hd, hb, ha⟩
      exact ⟨perp H, (hL _).mpr ⟨finrank_perp_iff.mpr hd, (beta_eq_half hd).mp hb, ha⟩, perp_perp H⟩

theorem extremal_exists (h1 : 1 ≤ d) (hm : size d ≤ m) :
    ∃ H : Submodule ℝ (Fin m → ℝ), finrank ℝ H = d ∧ beta H = 1/2 ∧
      (univ.filter fun i => ∃ u ∈ H, u i ≠ 0).card = size d := by
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (show size d ≤ (univ : Finset (Fin m)).card by simpa)
  obtain ⟨L, hc, hL⟩ := extremal_planes h1 hA
  have hn : L.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, mul_zero] at hc
    exact absurd hc.symm (by positivity)
  obtain ⟨H, hH⟩ := hn
  obtain ⟨h, h', ha⟩ := (hL H).mp hH
  exact ⟨H, h, h', by rw [ha, hA]⟩

/-- In eight coordinates and codimension two, the extremal planes are three equal
signed sums on classes of sizes two, two and four. -/
theorem eight {H : Submodule ℝ (Fin 8 → ℝ)} :
    finrank ℝ H = 2 ∧ beta H = 1/2 ∧ (univ.filter fun i => ∃ u ∈ H, u i ≠ 0) = univ ↔
      Classes.Equal224 (perp H) := by
  rw [Classes.equal224_iff, Sixth.mem_fullPlanes, Sixth.mem_planes, ← active_perp]
  have hq : cutoff 2 = 1/8 := by norm_num [cutoff]
  constructor
  · rintro ⟨hd, hb, ha⟩
    have hf := (beta_eq_half hd).mp hb
    have hs : signSpan (perp H) = perp H := by
      by_contra hn
      have h := active_unspanned (finrank_perp_iff.mpr hd) hf hn
      rw [ha, card_univ, Fintype.card_fin] at h
      omega
    rw [hq] at hf
    exact ⟨⟨⟨Sixth.closed_sign.mpr hs, finrank_perp_iff.mpr hd, hf.ge⟩, ha⟩, hf⟩
  · rintro ⟨⟨⟨-, hd, -⟩, ha⟩, hf⟩
    have hd' := finrank_perp_iff.mp hd
    exact ⟨hd', (beta_eq_half hd').mpr (hf.trans hq.symm), ha⟩

theorem eight_iff {H : Submodule ℝ (Fin 8 → ℝ)} :
    finrank ℝ H = 2 ∧ beta H = 1/2 ∧ (univ.filter fun i => ∃ u ∈ H, u i ≠ 0) = univ ↔
      ∃ (f : Fin 8 → Fin 3) (e : Fin 8 → Bool) (l : Fin 3),
        (∀ j, (univ.filter fun i => f i = j).card = if j = l then 4 else 2) ∧
        ∀ x, Satisfies H x ↔ ∀ j k, ∑ i with f i = j, sign (e i) * x i =
          ∑ i with f i = k, sign (e i) * x i := by
  rw [eight]
  refine exists_congr fun f => exists_congr fun e => ?_
  have h1 : Classes.plane f e = perp H ↔ ∀ x, Satisfies H x ↔ ∀ j k,
      ∑ i with f i = j, sign (e i) * x i = ∑ i with f i = k, sign (e i) * x i := by
    rw [SetLike.ext_iff]
    refine forall_congr' fun x => ?_
    rw [Classes.mem_plane_iff_const, mem_perp]
    exact iff_comm
  have h2 : Classes.EighthRow (Classes.block f 0).card (Classes.block f 1).card
      (Classes.block f 2).card ↔
      ∃ l, ∀ j, (univ.filter fun i => f i = j).card = if j = l then 4 else 2 := by
    change _ ↔ ∃ l, ∀ j, (Classes.block f j).card = _
    generalize hc : (fun j => (Classes.block f j).card) = c
    rw [show (Classes.block f 0).card = c 0 from congrFun hc 0,
      show (Classes.block f 1).card = c 1 from congrFun hc 1,
      show (Classes.block f 2).card = c 2 from congrFun hc 2]
    simp only [show ∀ j, (Classes.block f j).card = c j from congrFun hc]
    simp only [Fin.exists_fin_succ, Fin.forall_fin_succ, Classes.EighthRow]
    simp
    tauto
  rw [h1, h2, exists_and_right]

end FiniteMath.Boundary.Expansion.Supp
end
