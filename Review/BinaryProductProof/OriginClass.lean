module

public import Review.BinaryProductProof.OriginModel
public import Review.BinaryProductProof.BinaryEquality

@[expose] public section

/-! # The classes of extremal pairs

The table of an extremal pair is the model with one row and one column chosen as origins.
The origin on the side of the points is a word or an isolated unit. -/

noncomputable section
namespace SignProjection.Origin

open Set Polytope
open scoped Classical
open Model (bit entry signedTable binaryTable Matches Either Classified)

variable {d m k s : ℕ} {A B A' B' : Set (Space d)}

/-! ## From the table to the explicit pairs -/

theorem of_represents (hp : Pair A B) (za : 0 ∈ A) (zb : 0 ∈ B)
    (u : Model.Point s k ≃ Bool × A) (v : Model.Test s k ≃ Bool × B)
    (e : ∀ i j, signedTable (binaryTable A B) (u i) (v j) = entry i j)
    (r : Represents A' B' (u.symm (false, ⟨0, za⟩)) (v.symm (false, ⟨0, zb⟩)))
    (sa : Submodule.span ℝ A' = ⊤) (sb : Submodule.span ℝ B' = ⊤) : Equivalent A B A' B' := by
  obtain ⟨f, g, rfl, rfl, val⟩ := r
  have rows : ∀ i, entry i (v.symm (false, ⟨0, zb⟩)) = 1 ↔ (u i).1 = false := by
    intro i
    rw [← e, v.apply_symm_apply]
    change bit (u i).1 * (bit false * (1 - 2 * ((u i).2.val ⬝ᵥ 0))) = 1 ↔ _
    rw [dotProduct_zero]
    cases (u i).1 <;> norm_num [bit]
  have cols : ∀ j, entry (u.symm (false, ⟨0, za⟩)) j = 1 ↔ (v j).1 = false := by
    intro j
    rw [← e, u.apply_symm_apply]
    change bit false * (bit (v j).1 * (1 - 2 * (0 ⬝ᵥ (v j).2.val))) = 1 ↔ _
    rw [zero_dotProduct]
    cases (v j).1 <;> norm_num [bit]
  have ra : range (fun x : A => f (u.symm (false, x))) =
      f '' {i | entry i (v.symm (false, ⟨0, zb⟩)) = 1} := by
    ext z; constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, (rows _).2 (by rw [u.apply_symm_apply]), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(u i).2, ?_⟩
      change f _ = f i
      rw [← (rows i).1 hi]; simp
  have rb : range (fun y : B => g (v.symm (false, y))) =
      g '' {j | entry (u.symm (false, ⟨0, za⟩)) j = 1} := by
    ext z; constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, (cols _).2 (by rw [v.apply_symm_apply]), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(v i).2, ?_⟩
      change g _ = g i
      rw [← (cols i).1 hi]; simp
  have := equivalent_of_table (a := fun x : A => x.val) (b := fun y : B => y.val)
    (a' := fun x : A => f (u.symm (false, x))) (b' := fun y : B => g (v.symm (false, y)))
    (fun x y => by
      rw [val _ _ ((rows _).2 (by rw [u.apply_symm_apply])) ((cols _).2 (by rw [v.apply_symm_apply])),
        ← e, u.apply_symm_apply, v.apply_symm_apply]
      change (1 - 1 * (1 * (1 - 2 * (x.val ⬝ᵥ y.val)))) / 2 = _
      ring)
    (by rw [Subtype.range_coe]; exact hp.1) (by rw [Subtype.range_coe]; exact hp.2.1)
    (by rw [ra]; exact sa) (by rw [rb]; exact sb)
  rwa [ra, rb, Subtype.range_coe, Subtype.range_coe] at this

/-! ## The explicit pairs span -/

theorem word_pair (m k : ℕ) : Pair (wordPoints (d := m + k) m) (wordTests m) := by
  rw [wordPoints_eq, wordTests_eq]
  refine ⟨span_top fun z h => ?_, span_top fun z h => ?_, ?_⟩
  · exact Pyramid.full z 0 fun x hx => by rw [dotProduct_comm]; exact h x hx
  · exact Wedge.full z 0 fun x hx => by rw [dotProduct_comm]; exact h x hx
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    rw [word_dot]; exact digit_or _

theorem corner_dot (o : Option (Fin k)) (z : Fin k → ℝ) :
    Wedge.corner o ⬝ᵥ z = o.elim 0 z := by
  rcases o with _ | l <;> simp [Wedge.corner]

theorem unit_pair (m k : ℕ) : Pair (unitPoints (d := m + 1 + k) (m + 1)) (unitTests (m + 1)) := by
  rw [unitPoints_eq, unitTests_eq]
  refine ⟨span_top fun z h => ?_, span_top fun z h => ?_, ?_⟩
  · rw [split z] at h ⊢
    set p := fun i => z (Fin.castAdd k i)
    set q := fun j => z (Fin.natAdd (m + 1) j)
    have hq : q = 0 := by
      funext j
      have := h _ ⟨.inr (some j), rfl⟩
      simpa [unitPoint, dot_append, corner_dot] using this
    have word : ∀ w : Fin m → Bool, p 0 + ∑ i, bit (w i) * p i.succ = 0 := by
      intro w
      have := h _ ⟨.inl w, rfl⟩
      rw [unitPoint, dot_append, zero_dotProduct, add_zero, dotProduct, Fin.sum_univ_succ] at this
      simpa [signWord, bit] using this
    have tail : ∀ i : Fin m, p i.succ = 0 := by
      intro i
      have a := word fun _ => false
      have b := word fun l => decide (l = i)
      have c : ∑ l : Fin m, bit (decide (l = i)) * p l.succ =
          ∑ l : Fin m, bit false * p l.succ - 2 * p i.succ := by
        rw [eq_sub_iff_add_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
          ← Finset.sum_erase_add (a := i) _ _ (Finset.mem_univ i)]
        rw [Finset.sum_congr rfl fun l hl => by
          rw [show decide (l = i) = false from decide_eq_false (Finset.ne_of_mem_erase hl)]]
        norm_num [bit]; ring
      rw [c] at b; linarith
    have head : p 0 = 0 := by
      have := word fun _ => false
      simpa [tail] using this
    have hp : p = 0 := funext fun i => Fin.cases head tail i
    rw [hp, hq, append_zero]
  · rw [split z] at h ⊢
    set p := fun i => z (Fin.castAdd k i)
    set q := fun j => z (Fin.natAdd (m + 1) j)
    have val : ∀ (i : Fin (m + 1)) (b : Bool) (τ : Fin k → Bool), (p 0 - bit b * p i) / 2 + (fun j => digit (τ j)) ⬝ᵥ q = 0 := by
      intro i b τ
      have := h _ ⟨((i, b), τ), rfl⟩
      rwa [unitTest, dot_append, dotProduct_comm, halfUnit_dot] at this
    have none : (fun _ : Fin k => digit false) ⬝ᵥ q = 0 := by simp [digit, dotProduct]
    have head : p 0 = 0 := by
      have := val 0 true fun _ => false
      rw [none] at this
      norm_num [bit] at this; linarith
    have hp : p = 0 := by
      funext i
      have := val i true fun _ => false
      rw [none, head] at this
      norm_num [bit] at this; exact this
    have hq : q = 0 := by
      funext j
      have := val 0 false fun l => decide (l = j)
      rw [show (fun l => digit (decide (l = j))) = (Pi.single j 1 : Fin k → ℝ) by
        funext l; by_cases e : l = j
        · subst e; simp [digit]
        · simp [digit, e], single_dotProduct] at this
      simpa [bit] using this
    rw [hp, hq, append_zero]
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    rw [unit_dot]; exact digit_or _

/-! ## Sizes -/

theorem word_sizes (m k : ℕ) : (wordPoints (d := m + k) m).ncard = 2 ^ m + k ∧
    (wordTests (d := m + k) m).ncard = (m + 1) * 2 ^ k := by
  rw [wordPoints_eq, wordTests_eq]
  constructor
  · rw [← image_univ, Pyramid.point_injective.injOn.ncard_image, ncard_univ, Nat.card_eq_fintype_card]
    simp
  · rw [← image_univ, Wedge.point_injective.injOn.ncard_image, ncard_univ, Nat.card_eq_fintype_card]
    simp

theorem unitPoint_injective : Function.Injective (unitPoint : UnitPoint m k → _) := by
  rintro (v | o) (w | o') e
  · congr 1; funext i
    have := congrFun (append_inj e).1 i.succ
    simpa [signWord] using bit_inj this
  · have := congrFun (append_inj e).1 0
    norm_num [signWord, bit] at this
  · have := congrFun (append_inj e).1 0
    norm_num [signWord, bit] at this
  · rw [Wedge.corner_injective (append_inj e).2]

theorem unitTest_injective : Function.Injective (unitTest : UnitTest m k → _) := by
  rintro ⟨⟨i, b⟩, τ⟩ ⟨⟨j, c⟩, ρ⟩ e
  obtain ⟨h, h'⟩ := append_inj e
  have hτ : τ = ρ := funext fun l => digit_inj (congrFun h' l)
  have dot : ∀ x : Fin (m + 1) → ℝ, bit b * x i = bit c * x j := by
    intro x
    have := congrArg (fun y => x ⬝ᵥ y) h
    simp only [halfUnit_dot] at this
    linarith
  have hb : b = c := bit_inj (by simpa using dot fun _ => 1)
  subst hb
  have hi : i = j := by
    by_contra ne
    have := dot (Pi.single i 1)
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm ne)] at this
    cases b <;> norm_num [bit] at this
  rw [hi, hτ]

theorem unit_sizes (m k : ℕ) : (unitPoints (d := m + 1 + k) (m + 1)).ncard = 2 ^ m + (k + 1) ∧
    (unitTests (d := m + 1 + k) (m + 1)).ncard = (m + 1) * 2 ^ (k + 1) := by
  rw [unitPoints_eq, unitTests_eq]
  constructor
  · rw [← image_univ, unitPoint_injective.injOn.ncard_image, ncard_univ, Nat.card_eq_fintype_card]
    simp
  · rw [← image_univ, unitTest_injective.injOn.ncard_image, ncard_univ, Nat.card_eq_fintype_card]
    simp [pow_succ]; ring

/-! ## The two pairs are different -/

theorem unit_special (m k : ℕ) :
    Special (unitPoints (d := m + 1 + k) (m + 1)) (unitTests (m + 1)) := by
  rw [unitPoints_eq, unitTests_eq]
  refine ⟨_, ⟨((0, true), fun _ => true), rfl⟩, ?_⟩
  rintro _ ⟨w | o, rfl⟩ ne
  · rw [unit_dot]; simp [unitValue, digit]
  · rcases o with _ | l
    · exact (ne append_zero).elim
    · rw [unit_dot]; simp [unitValue, digit]

theorem word_not_special (hm : 2 ≤ m) (hk : 1 ≤ k) :
    ¬ (Special (wordPoints (d := m + k) m) (wordTests m) ∨
      Special (wordTests (d := m + k) m) (wordPoints m)) := by
  rw [wordPoints_eq, wordTests_eq]
  rintro (⟨_, ⟨⟨o, τ⟩, rfl⟩, h⟩ | ⟨_, ⟨p, rfl⟩, h⟩)
  · obtain ⟨l, hl⟩ : ∃ l : Fin m, o ≠ some l := by
      by_cases e : o = some ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [e]; simp⟩
      · exact ⟨_, e⟩
    have := h _ ⟨.inl fun i => decide (i = l), rfl⟩ fun z => by
      have := congrFun z (Fin.castAdd k l)
      simp [Pyramid.point, digit] at this
    rw [word_dot] at this
    rcases o with _ | i
    · simp [wordValue, digit] at this
    · have ne : i ≠ l := fun e => hl (by rw [e])
      simp [wordValue, digit, ne] at this
  · rcases p with w | j
    · have := h _ ⟨(none, fun _ => true), rfl⟩ fun z => by
        have := congrFun z (Fin.natAdd m ⟨0, hk⟩)
        rw [Wedge.point, Fin.append_right] at this
        simp [digit] at this
      rw [dotProduct_comm, word_dot] at this
      simp [wordValue, digit] at this
    · have := h _ ⟨(some ⟨0, by omega⟩, fun _ => false), rfl⟩ fun z => by
        have := congrFun z (Fin.castAdd k ⟨0, by omega⟩)
        rw [Wedge.point, Fin.append_left] at this
        simp [Wedge.corner] at this
      rw [dotProduct_comm, word_dot] at this
      simp [wordValue, digit] at this

/-! ## Every matching pair is one of the two -/

theorem of_matches (hp : Pair A B) (za : 0 ∈ A) (zb : 0 ∈ B) (hs : 1 ≤ s) (dim : d + 1 = s + k)
    (h : Matches (signedTable (binaryTable A B)) s k) :
    Equivalent A B (wordPoints (s - 1)) (wordTests (s - 1)) ∨
      (1 ≤ k ∧ Equivalent A B (unitPoints s) (unitTests s)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [Nat.add_sub_cancel]
  obtain ⟨u, v, e⟩ := h
  have one : entry (u.symm (false, ⟨0, za⟩)) (v.symm (false, ⟨0, zb⟩)) = 1 := by
    rw [← e, u.apply_symm_apply, v.apply_symm_apply]
    change bit false * (bit false * (1 - 2 * ((0 : Space d) ⬝ᵥ 0))) = 1
    norm_num [bit]
  rcases hu : u.symm (false, ⟨0, za⟩) with w | c
  · left
    obtain rfl : d = m + k := by omega
    have p := word_pair m k
    refine of_represents hp za zb u v e ?_ p.1 p.2.1
    rw [hu] at one ⊢
    exact represents_word w _ one
  · right
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by have := c.1.isLt; omega⟩
    obtain rfl : d = m + 1 + k := by omega
    have p := unit_pair m k
    refine ⟨by omega, of_represents hp za zb u v e ?_ p.1 p.2.1⟩
    rw [hu] at one ⊢
    exact represents_unit c _ one

theorem Pair.swap (h : Pair A B) : Pair B A :=
  ⟨h.2.1, h.1, fun y hy x hx => by rw [dotProduct_comm]; exact h.2.2 x hx y hy⟩

theorem of_either (hp : Pair A B) (za : 0 ∈ A) (zb : 0 ∈ B) (hs : 1 ≤ s) (dim : d + 1 = s + k)
    (h : Either (signedTable (binaryTable A B)) s k) :
    Equivalent A B (wordPoints (s - 1)) (wordTests (s - 1)) ∨
      (1 ≤ k ∧ Equivalent A B (unitPoints s) (unitTests s)) := by
  rcases h with h | h
  · exact of_matches hp za zb hs dim h
  · have e : (fun j i => signedTable (binaryTable A B) i j) = signedTable (binaryTable B A) := by
      funext j i
      change bit i.1 * (bit j.1 * (1 - 2 * (i.2.val ⬝ᵥ j.2.val))) =
        bit j.1 * (bit i.1 * (1 - 2 * (j.2.val ⬝ᵥ i.2.val)))
      rw [dotProduct_comm]; ring
    rw [e] at h
    exact (of_matches hp.swap zb za hs dim h).imp .swap fun h => ⟨h.1, h.2.swap⟩

end SignProjection.Origin
