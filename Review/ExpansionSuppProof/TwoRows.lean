module

public import Review.ExpansionSuppProof.CoreShape
public import Review.ExpansionProof.HexadCount

@[expose] public section

/-! # Reduced listed spaces with two equations -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp

open Module Finset Core Correction Classes Sixth
open scoped Classical

variable {s : ℕ} {f : Fin s → Fin 3} {b : Fin s → Bool}

theorem total_eq {x : Fin s → ℝ} (hx : x ∈ plane f b) (d e : Fin 3) :
    total f b d x = total f b e x := by
  obtain ⟨h1, h2⟩ := mem_plane.mp hx
  have h (d : Fin 3) : total f b d x = total f b 2 x := by
    fin_cases d
    · exact h1
    · exact h2
    · rfl
  exact (h d).trans (h e).symm

theorem solve_sign (a c : Bool) (x y : ℝ) (h : sign a * x = sign c * y) :
    x = sign (a == c) * y := by
  have ha : sign a * sign a = 1 := Core.sign_mul_self a
  rw [← sign_match, mul_assoc, ← h]
  linear_combination -x * ha

/-- Two singleton blocks are copies. -/
theorem copy_singles {d e : Fin 3} (hde : d ≠ e) (hd : (block f d).card = 1)
    (he : (block f e).card = 1) : ¬ Reduced (plane f b) := by
  intro hr
  obtain ⟨i, hi⟩ := card_eq_one.mp hd
  obtain ⟨j, hj⟩ := card_eq_one.mp he
  have hi' : f i = d := mem_block.mp (by rw [hi]; simp)
  have hj' : f j = e := mem_block.mp (by rw [hj]; simp)
  have h := hr.2 i j ⟨b i == b j, fun x hx => solve_sign _ _ _ _ (by
    have := total_eq hx d e
    simpa only [total, hi, hj, sum_singleton] using this)⟩
  exact hde (by rw [← hi', ← hj', h])

/-- A block of two is a copy pair when another block is empty. -/
theorem copy_empty {d e : Fin 3} (he : (block f e).card = 0) (hd : (block f d).card = 2) :
    ¬ Reduced (plane f b) := by
  intro hr
  obtain ⟨i, j, hij, h2⟩ := card_eq_two.mp hd
  refine hij (hr.2 i j ⟨b i == !b j, fun x hx => solve_sign _ _ _ _ ?_⟩)
  have := total_eq hx d e
  rw [total, total, h2, card_eq_zero.mp he, sum_empty, sum_pair hij] at this
  have hn : sign (!b j) = -sign (b j) := by
    cases b j <;> norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]
  rw [hn]
  linarith

/-- With at most one label in small blocks there are no copies. -/
theorem reduced_plane (h : ∀ i j, (block f (f i)).card < 3 → (block f (f j)).card < 3 → i = j) :
    Reduced (plane f b) := by
  refine ⟨fun i => by rw [active_plane]; exact mem_univ _, ?_⟩
  have big {i j : Fin s} (hij : i ≠ j) (hi : 3 ≤ (block f (f i)).card) :
      ¬ CopyAt (plane f b) i j := by
    rintro ⟨o, ho⟩
    obtain ⟨l, hl, hn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({i, j} : Finset (Fin s)).card < (block f (f i)).card from
        card_le_two.trans_lt (by omega))
    rw [mem_block] at hl
    simp only [mem_insert, mem_singleton, not_or] at hn
    let x : Fin s → ℝ := Pi.single i (Core.sign (b i)) - Pi.single l (Core.sign (b l))
    have hx : x ∈ plane f b := by simp [x, total_sub, total_single, hl]
    have := ho x hx
    simp [x, hij, Ne.symm hij, hn.1, hn.2, Ne.symm hn.1, Ne.symm hn.2, sign_ne_zero] at this
  intro i j hc
  by_contra hij
  by_cases hi : 3 ≤ (block f (f i)).card
  · exact big hij hi hc
  by_cases hj : 3 ≤ (block f (f j)).card
  · exact big (Ne.symm hij) hj (Lift.copy_symm hc)
  exact hij (h i j (by omega) (by omega))

theorem cutoff_two : cutoff 2 = 1/8 := by norm_num [cutoff]

theorem strict_two {V : Space s} (hV : V ∈ strict s 2) (ha : active V = univ) :
    ∃ f b, present f ∧ plane f b = V ∧
      StrictRow (block f 0).card (block f 1).card (block f 2).card (fair V) := by
  obtain ⟨hd, hf⟩ := strict_iff.mp hV
  rw [cutoff_two] at hf
  obtain ⟨f, b, hp, rfl⟩ := coverage (closed_if_large hd ha hf.le (Or.inl hf)) hd ha hf.le
    (Or.inl hf)
  refine ⟨f, b, hp, rfl, ?_⟩
  have hs := support_le_sixteen hd ha hf.le
  rw [← sum_card_block f] at hs
  exact (mass_strict_iff (card_pos.mpr hp.1) (card_pos.mpr hp.2) hs _).mp
    ⟨hf, (fair_plane f b).symm⟩

/-- Reduced spaces of codimension two, by the table of three signed blocks. -/
theorem cores_two {V : Space s} (hV : V ∈ cores s 2) :
    s = 6 ∨ (s = 7 ∨ s = 8) ∧ fair V = 9/64 := by
  obtain ⟨hst, hr⟩ := (mem_cores_strict V).mp hV
  obtain ⟨f, b, hp, rfl, h⟩ := strict_two hst (eq_univ_of_forall hr.1)
  have hs := sum_card_block f
  unfold StrictRow StrictShapes at h
  casesm* _ ∨ _
  all_goals
    rcases ‹_ ∧ _ ∧ _ ∧ _› with ⟨h0, h1, h2, h3⟩
    first
    | exact absurd hr (copy_singles (d := 0) (e := 1) (by decide) h0 h1)
    | exact absurd hr (copy_singles (d := 0) (e := 2) (by decide) h0 h2)
    | exact absurd hr (copy_singles (d := 1) (e := 2) (by decide) h1 h2)
    | exact absurd hr (copy_empty h2 h0)
    | exact absurd hr (copy_empty h2 h1)
    | exact Or.inl (by omega)
    | exact Or.inr ⟨by omega, h3⟩

theorem two_shape {V : Space s} (hV : V ∈ strict s 2) (ha : active V = univ)
    (hf : fair V = 9/64) : ∃ f b, present f ∧ plane f b = V ∧
      ((block f 0).card = 4 ∧ (block f 1).card = 4 ∧ (block f 2).card = 0 ∨
        (block f 0).card = 1 ∧ (block f 1).card = 3 ∧ (block f 2).card = 3) := by
  obtain ⟨f, b, hp, rfl, h⟩ := strict_two hV ha
  rw [hf] at h
  have hb (σ : Equiv.Perm (Fin 3)) (j : Fin 3) : block (σ ∘ f) (σ j) = block f j := by
    ext i
    simp [σ.injective.eq_iff]
  unfold StrictRow StrictShapes at h
  casesm* _ ∨ _
  all_goals
    rcases ‹_ ∧ _ ∧ _ ∧ _› with ⟨h0, h1, h2, h3⟩
    first
    | (exfalso; revert h3; norm_num; done)
    | exact ⟨f, b, hp, rfl, Or.inl ⟨h0, h1, h2⟩⟩
    | exact ⟨f, b, hp, rfl, Or.inr ⟨h0, h1, h2⟩⟩
    | (refine ⟨Equiv.swap 0 1 ∘ f, b, ?_, plane_relabel _ _ _, Or.inr ?_⟩
       · exact ⟨by have := hb (Equiv.swap 0 1) 1
                   rw [Equiv.swap_apply_right] at this
                   rw [this]; exact hp.2,
                by have := hb (Equiv.swap 0 1) 0
                   rw [Equiv.swap_apply_left] at this
                   rw [this]; exact hp.1⟩
       · have e1 := hb (Equiv.swap 0 1) 1
         have e0 := hb (Equiv.swap 0 1) 0
         have e2 := hb (Equiv.swap 0 1) 2
         rw [Equiv.swap_apply_right] at e1
         rw [Equiv.swap_apply_left] at e0
         rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at e2
         rw [e0, e1, e2]
         exact ⟨h1, h0, h2⟩)
    | (have e2 := hb (Equiv.swap 0 2) 2
       have e0 := hb (Equiv.swap 0 2) 0
       have e1 := hb (Equiv.swap 0 2) 1
       rw [Equiv.swap_apply_right] at e2
       rw [Equiv.swap_apply_left] at e0
       rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at e1
       refine ⟨Equiv.swap 0 2 ∘ f, b, ?_, plane_relabel _ _ _, Or.inr ?_⟩
       · refine ⟨?_, ?_⟩
         · rw [e2]
           exact card_pos.mp (by omega)
         · rw [e1]
           exact hp.2
       · rw [e0, e1, e2]
         exact ⟨h2, h1, h0⟩)

theorem strict_plane (hp : present f)
    (hm : 1/8 < mass (block f 0).card (block f 1).card (block f 2).card) :
    plane f b ∈ strict s 2 :=
  strict_iff.mpr ⟨dim_plane hp b, by rw [cutoff_two, fair_plane]; exact hm⟩

theorem mass_apart : mass 4 4 0 = 9/64 := ((mass_strict_iff (by decide) (by decide) (by decide)
  (9/64)).mpr (by unfold StrictRow StrictShapes; norm_num)).2

theorem mass_meeting : mass 1 3 3 = 9/64 := ((mass_strict_iff (by decide) (by decide) (by decide)
  (9/64)).mpr (by unfold StrictRow StrictShapes; norm_num)).2

theorem core_plane (hp : present f)
    (h : (block f 0).card = 4 ∧ (block f 1).card = 4 ∧ (block f 2).card = 0 ∨
      (block f 0).card = 1 ∧ (block f 1).card = 3 ∧ (block f 2).card = 3) :
    plane f b ∈ cores s 2 ∧ fair (plane f b) = 9/64 := by
  have hm : mass (block f 0).card (block f 1).card (block f 2).card = 9/64 := by
    rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rw [h0, h1, h2]
    · exact mass_apart
    · exact mass_meeting
  refine ⟨(mem_cores_strict _).mpr ⟨strict_plane hp (by rw [hm]; norm_num), reduced_plane ?_⟩,
    (fair_plane f b).trans hm⟩
  intro i j hi hj
  have hc (d : Fin 3) (hd : (block f d).card < 3) (hne : (block f d).Nonempty) :
      d = 0 ∧ (block f 0).card = 1 := by
    have := card_pos.mpr hne
    fin_cases d
    · refine ⟨rfl, ?_⟩
      change (block f 0).card < 3 at hd
      omega
    · change (block f 1).card < 3 at hd
      omega
    · change (block f 2).card < 3 at hd
      change 0 < (block f 2).card at this
      omega
  obtain ⟨h1, h2⟩ := hc _ hi ⟨i, mem_block.mpr rfl⟩
  obtain ⟨h3, -⟩ := hc _ hj ⟨j, mem_block.mpr rfl⟩
  obtain ⟨q, hq⟩ := card_eq_one.mp h2
  have hi' : i ∈ block f 0 := mem_block.mpr h1
  have hj' : j ∈ block f 0 := mem_block.mpr h3
  rw [hq, mem_singleton] at hi' hj'
  rw [hi', hj']

/-- The number of reduced spaces with two four-term circuits. -/
theorem card_two (hs : s = 7 ∨ s = 8) : (cores s 2).card = if s = 7 then 4480 else 2240 := by
  have h := class_sum s fun x => if x = 9/64 then 1 else 0
  have he : cores s 2 = ((fullPlanes s).filter (fun V => fair V ≠ 1/8 ∨ (s ≠ 6 ∧ s ≠ 7))).filter
      fun V => fair V = 9/64 := by
    ext V
    rw [mem_filter, mem_filter, mem_fullPlanes, mem_planes]
    constructor
    · intro hV
      have hf := ((cores_two hV).resolve_left (by omega)).2
      obtain ⟨hst, hr⟩ := (mem_cores_strict V).mp hV
      obtain ⟨hsp, hd, -⟩ := mem_strict.mp hst
      exact ⟨⟨⟨⟨by rwa [closed, gridSpan_sign], hd, by rw [hf]; norm_num⟩,
        eq_univ_of_forall hr.1⟩, Or.inl (by rw [hf]; norm_num)⟩, hf⟩
    · rintro ⟨⟨⟨⟨-, hd, -⟩, ha⟩, -⟩, hf⟩
      obtain ⟨f, b, hp, rfl, hb⟩ := two_shape
        (strict_iff.mpr ⟨hd, by rw [cutoff_two, hf]; norm_num⟩) ha hf
      exact (core_plane hp hb).1
  rw [he, card_filter]
  have hcast : ((∑ V ∈ (fullPlanes s).filter (fun V => fair V ≠ 1/8 ∨ (s ≠ 6 ∧ s ≠ 7)),
      if fair V = 9/64 then 1 else 0 : ℕ) : ℝ) = if s = 7 then 4480 else 2240 := by
    push_cast
    rw [h]
    rcases hs with rfl | rfl <;> norm_num [classWeight]
  rcases hs with rfl | rfl
  · norm_num at hcast ⊢
    exact_mod_cast hcast
  · norm_num at hcast ⊢
    exact_mod_cast hcast

end FiniteMath.Boundary.Expansion.Supp
end
