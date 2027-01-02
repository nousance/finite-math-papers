module

public import Review.ProductBoundaryProof.Deletion

@[expose] public section

/-! # The first loss for each word -/

noncomputable section
namespace SignProjection.Boundary

open Set SignProjection.Front SignProjection.Reconstruct SignProjection.Quota
open scoped Classical

/-- The first deletion size with a loss, and the number of ways. -/
def First (w : List Bool) (k e : ℕ) : Prop :=
  (∃ d, w = List.replicate (d+1) false ∧ k = 2^d ∧ e = (d+1)*(d+2)) ∨
    ∃ u r t, 1 ≤ r ∧ w = u ++ List.replicate r true ++ List.replicate t false ∧ k = 2^t ∧
      (u = [] ∧ e = r+1 ∨ u.getLast? = some false ∧ e = r)

theorem exists_first {w : List Bool} (h : w ≠ []) : ∃ k e, First w k e := by
  obtain ⟨u, t, rfl, hu⟩ := last_run false w
  by_cases empty : u = []
  · subst empty
    cases t with
    | zero => exact absurd rfl h
    | succ t => exact ⟨_, _, .inl ⟨t, by simp, rfl, rfl⟩⟩
  · obtain ⟨v, r, rfl, hv⟩ := last_run true u
    have r1 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | k
      · simp only [List.replicate_zero, List.append_nil] at hu empty
        rw [List.getLast?_eq_some_getLast empty] at hu hv
        cases q : v.getLast empty <;> rw [q] at hu hv
        · exact absurd rfl hu
        · exact absurd rfl hv
      · exact k
    by_cases ev : v = []
    · exact ⟨_, _, .inr ⟨v, r, t, r1, rfl, rfl, .inl ⟨ev, rfl⟩⟩⟩
    · refine ⟨_, _, .inr ⟨v, r, t, r1, rfl, rfl, .inr ⟨?_, rfl⟩⟩⟩
      rw [List.getLast?_eq_some_getLast ev] at hv ⊢
      cases q : v.getLast ev
      · rfl
      · rw [q] at hv; exact absurd rfl hv

theorem family_three {w : List Bool} (h : 2 ≤ w.length) : 2 < (family w).card := by
  have sub : ({∅, {0}, {1}} : Finset (Finset ℕ)) ⊆ family w := by
    intro D hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl
    · exact empty_family w
    · exact single_family (by omega)
    · exact single_family (by omega)
  have := Finset.card_le_card sub
  have three : ({∅, {0}, {1}} : Finset (Finset ℕ)).card = 3 := by decide
  omega

theorem least_tail {w : List Bool} {k e : ℕ} (h : Least w k e) (half : 2 * k < (family w).card)
    (t : ℕ) : Least (w ++ List.replicate t false) (2^t * k) e ∧
      2 * (2^t * k) < (family (w ++ List.replicate t false)).card := by
  induction t with
  | zero => simpa using ⟨h, half⟩
  | succ t ih =>
    rw [List.replicate_succ', ← List.append_assoc, pow_succ']
    refine ⟨by rw [mul_assoc]; exact least_isolated ih.1 ih.2, ?_⟩
    rw [card_isolated, mul_assoc]
    omega

theorem least_run {u : List Bool} (h : u = [] ∨ ∃ k e, 2 ≤ k ∧ Least u k e) (r : ℕ) :
    Least (u ++ List.replicate (r+1) true) 1 (if u = [] then r+2 else r+1) := by
  induction r with
  | zero =>
    rcases h with rfl | ⟨k, e, two, l⟩
    · exact least_universal least_nil le_rfl
    · have := least_universal l (by omega)
      have ne : u ≠ [] := by
        rintro rfl
        have a := l.1 (1, 0) (.inl one_ne_zero)
        have b := Finset.card_le_card (support_sub [] (1, 0))
        rw [family_nil, Finset.card_singleton] at b
        omega
      rw [if_neg (by omega)] at this
      rw [if_neg ne]; exact this
  | succ r ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    have := least_universal ih le_rfl
    rw [if_pos rfl] at this
    convert this using 1
    split_ifs <;> rfl

theorem two_append {u v : List Bool} (h : Two (u ++ v)) : Two u :=
  fun x y z e => h x y (z ++ v) (by rw [e]; rfl)

/-- The smallest supports for every word. -/
theorem least_first (n : ℕ) : ∀ {w : List Bool} {k e : ℕ}, w.length ≤ n → Two w → First w k e →
    Least w k e ∧ (2 ≤ w.length → w.getLast? = some false → 2 ≤ k) := by
  induction n with
  | zero =>
    intro w k e hw _ f
    rcases f with ⟨d, rfl, -⟩ | ⟨u, r, t, r1, rfl, -⟩
    · simp at hw
    · simp at hw; omega
  | succ n ih =>
    intro w k e hw two f
    rcases f with ⟨d, rfl, rfl, rfl⟩ | ⟨u, r, t, r1, rfl, rfl, hu⟩
    · refine ⟨least_cube d, fun h _ => ?_⟩
      rw [List.length_replicate] at h
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
    · have len : u.length + r + t ≤ n + 1 := by simp at hw; omega
      have before : u = [] ∨ ∃ k e, 2 ≤ k ∧ Least u k e := by
        rcases hu with ⟨rfl, -⟩ | ⟨last, -⟩
        · exact .inl rfl
        · right
          have ne : u ≠ [] := by rintro rfl; simp at last
          obtain ⟨k, e, f⟩ := exists_first ne
          have t' : Two u := two_append (two_append two)
          obtain ⟨l, big⟩ := ih (by omega) t' f
          refine ⟨k, e, big ?_ last, l⟩
          -- a word with one letter `false` before `true` is not normalized
          by_contra no
          obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1
            (show u.length = 1 by have := List.length_pos_iff.2 ne; omega)
          have hx : x = false := by simpa using last
          subst hx
          obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
          have := two false true (List.replicate m true ++ List.replicate t false) (by
            rw [List.replicate_succ]; rfl)
          simp at this
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      have run := least_run before m
      have he : (if u = [] then m + 2 else m + 1) = e := by
        rcases hu with ⟨rfl, rfl⟩ | ⟨last, rfl⟩
        · rfl
        · rw [if_neg (by rintro rfl; simp at last)]
      rw [he] at run
      cases t with
      | zero =>
        refine ⟨by simpa using run, fun _ last => ?_⟩
        rw [List.replicate_zero, List.append_nil, List.replicate_succ', ← List.append_assoc] at last
        simp at last
      | succ t =>
        have big : 2 ≤ (u ++ List.replicate (m+1) true).length := by
          rw [List.length_append, List.length_replicate]
          by_contra no
          have u0 : u.length = 0 := by omega
          obtain rfl := List.length_eq_zero_iff.1 u0
          obtain rfl : m = 0 := by simp at no; omega
          have := two true false (List.replicate t false) (by rw [List.replicate_succ]; rfl)
          simp at this
        have := (least_tail run (by have := family_three big; omega) (t+1)).1
        rw [mul_one] at this
        refine ⟨this, fun _ _ => ?_⟩
        rw [pow_succ]; have := Nat.one_le_two_pow (n := t); omega

/-! ## Counting the remaining sets -/

/-- No affine function vanishes on the set. -/
def Good (w : List Bool) (A : Finset (Finset ℕ)) : Prop :=
  ∀ c, NonZero w.length c → ∃ D ∈ A, eval c D ≠ 0

theorem delete_count {w : List Bool} {k e j : ℕ} (h : Least w k e) (hj : j ≤ k)
    (hq : j ≤ (family w).card) :
    {A | A ⊆ family w ∧ A.card = (family w).card - j ∧ Good w A}.ncard +
      (if j = k then e else 0) = (family w).card.choose j := by
  let κ : Finset (Finset ℕ) → Finset (Finset ℕ) := fun A => family w \ A
  have inv : ∀ A ⊆ family w, κ (κ A) = A := fun A hA => Finset.sdiff_sdiff_eq_self hA
  have sub (A) : κ A ⊆ family w := Finset.sdiff_subset
  have card : ∀ A ⊆ family w, (κ A).card = (family w).card - A.card :=
    fun A hA => Finset.card_sdiff_of_subset hA
  -- a set is bad if its complement contains a support
  have bad : ∀ A ⊆ family w, (¬ Good w (κ A) ↔ ∃ c, NonZero w.length c ∧ support w c ⊆ A) := by
    intro A hA
    unfold Good
    push Not
    refine exists_congr fun c => and_congr_right fun nz => ?_
    constructor
    · intro z D hD
      obtain ⟨m, ne⟩ := Finset.mem_filter.1 hD
      by_contra no
      exact ne (z D (Finset.mem_sdiff.2 ⟨m, no⟩))
    · intro s D hD
      obtain ⟨m, no⟩ := Finset.mem_sdiff.1 hD
      by_contra ne
      exact no (s (Finset.mem_filter.2 ⟨m, ne⟩))
  let P : Finset (Finset (Finset ℕ)) := (family w).powersetCard j
  have cP : P.card = (family w).card.choose j := Finset.card_powersetCard _ _
  have g : {A | A ⊆ family w ∧ A.card = (family w).card - j ∧ Good w A}.ncard =
      (P.filter fun A => Good w (κ A)).card := by
    rw [← ncard_coe_finset (P.filter _)]
    have i : InjOn κ {A | A ⊆ family w ∧ A.card = (family w).card - j ∧ Good w A} :=
      fun A hA B hB e => by rw [← inv A hA.1, e, inv B hB.1]
    rw [← i.ncard_image]
    · congr 1
      ext A
      constructor
      · rintro ⟨B, ⟨h1, h2, h3⟩, rfl⟩
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨sub B, ?_⟩, ?_⟩)
        · rw [card B h1, h2]; omega
        · rw [inv B h1]; exact h3
      · intro hA
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hA)
        obtain ⟨h3, h4⟩ := Finset.mem_powersetCard.1 h1
        exact ⟨κ A, ⟨sub A, by rw [card A h3, h4], h2⟩, inv A h3⟩
  have b : (P.filter fun A => ¬ Good w (κ A)).card = if j = k then e else 0 := by
    split_ifs with eq
    · subst eq
      rw [← h.2, ← ncard_coe_finset]
      congr 1
      ext A
      constructor
      · intro hA
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hA)
        obtain ⟨h3, h4⟩ := Finset.mem_powersetCard.1 h1
        obtain ⟨c, nz, s⟩ := (bad A h3).1 h2
        exact ⟨h4, c, nz, Finset.eq_of_subset_of_card_le s (by rw [h4]; exact h.1 c nz)⟩
      · rintro ⟨h4, c, nz, rfl⟩
        have h3 := support_sub w c
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨h3, h4⟩,
          (bad _ h3).2 ⟨c, nz, subset_rfl⟩⟩)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro A hA no
      obtain ⟨h3, h4⟩ := Finset.mem_powersetCard.1 hA
      obtain ⟨c, nz, s⟩ := (bad A h3).1 no
      have := h.1 c nz
      have := Finset.card_le_card s
      omega
  rw [g, ← b, ← cP]
  exact Finset.card_filter_add_card_filter_not _

/-! ## Back to vectors -/

theorem fin_bij {d : ℕ} : BijOn (Fin.val : Fin d → ℕ) (Finset.univ : Finset (Fin d))
    (Finset.range d) := by
  refine ⟨fun i _ => Finset.mem_coe.2 (Finset.mem_range.2 i.isLt), Fin.val_injective.injOn,
    fun i hi => ⟨⟨i, Finset.mem_range.1 (Finset.mem_coe.1 hi)⟩, by simp, rfl⟩⟩

theorem stables_bij {w : List Bool} {d : ℕ} (hw : w.length = d) :
    BijOn (fun D : Finset (Fin d) => D.image Fin.val) (Stables (fin w d)) (family w) := by
  subst hw
  convert image_bij Fin.val fin_bij (adj_compl fin_bij
    fun v _ u _ => placed_numbers (places w) w.length v u)
  rfl

theorem eval_image {d : ℕ} (c : Affine) (D : Finset (Fin d)) : eval c (D.image Fin.val) =
    (Fin.cons c.1 (fun i => c.2 i.val) : Fin (d+1) → ℝ) ⬝ᵥ indicator D := by
  rw [eval, Finset.sum_image Fin.val_injective.injOn, dotProduct, Fin.sum_univ_succ]
  simp only [indicator, Fin.cons_zero, Fin.cons_succ, mul_one, mul_ite, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem spanning_count {w : List Bool} {d : ℕ} (hw : w.length = d) (b : ℕ) :
    (spanning (fin w d) b).ncard = {A | A ⊆ family w ∧ A.card = b ∧ Good w A}.ncard := by
  have bij := stables_bij hw
  let ι : Finset (Fin d) → Finset ℕ := fun D => D.image Fin.val
  have inj : Function.Injective ι := Finset.image_injective Fin.val_injective
  have good (A : Finset (Finset (Fin d))) :
      Submodule.span ℝ (indicator '' (A : Set (Finset (Fin d)))) = ⊤ ↔ Good w (A.image ι) := by
    constructor
    · intro h c nz
      by_contra no
      push Not at no
      have z := Polytope.zero_of_span (z := (Fin.cons c.1 (fun i => c.2 i.val) : Fin (d+1) → ℝ)) h
        fun y hy => by
          obtain ⟨D, hD, rfl⟩ := hy
          rw [dotProduct_comm, ← eval_image]
          exact no _ (Finset.mem_image_of_mem _ hD)
      rcases nz with k | ⟨i, hi, k⟩
      · exact k (by simpa using congrFun z 0)
      · rw [hw] at hi
        have := congrFun z (Fin.succ ⟨i, hi⟩)
        rw [Fin.cons_succ] at this
        exact k this
    · intro h
      refine Polytope.span_top fun z hz => ?_
      by_contra ne
      let c : Affine := (z 0, fun i => if hi : i < d then z (Fin.succ ⟨i, hi⟩) else 0)
      have back : (Fin.cons c.1 (fun i => c.2 i.val) : Fin (d+1) → ℝ) = z := by
        funext i
        refine Fin.cases rfl (fun i => ?_) i
        change (if hi : i.val < d then z (Fin.succ ⟨i.val, hi⟩) else 0) = _
        rw [dif_pos i.isLt]
      obtain ⟨D, hD, k⟩ := h c (by
        by_contra no
        unfold NonZero at no
        push Not at no
        apply ne
        rw [← back]
        funext i
        refine Fin.cases no.1 (fun i => no.2 i.val (by rw [hw]; exact i.isLt)) i)
      obtain ⟨E, hE, rfl⟩ := Finset.mem_image.1 hD
      apply k
      change eval c (E.image Fin.val) = 0
      rw [eval_image, back, dotProduct_comm]
      exact hz _ ⟨E, hE, rfl⟩
  have inj' : Function.Injective fun A : Finset (Finset (Fin d)) => A.image ι :=
    Finset.image_injective inj
  rw [← ncard_image_of_injective _ inj']
  congr 1
  ext A
  constructor
  · rintro ⟨B, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨fun D hD => ?_, by rw [Finset.card_image_of_injective _ inj, h2], (good B).1 h3⟩
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hD
    exact bij.mapsTo (h1 hC)
  · rintro ⟨h1, h2, h3⟩
    have e : (((Stables (fin w d)).filter fun D => ι D ∈ A).image ι) = A := by
      ext D
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨C, ⟨-, hC⟩, rfl⟩; exact hC
      · intro hD
        obtain ⟨C, hC, rfl⟩ := bij.surjOn (h1 hD)
        exact ⟨C, ⟨hC, hD⟩, rfl⟩
    refine ⟨(Stables (fin w d)).filter fun D => ι D ∈ A, ⟨Finset.filter_subset _ _, ?_, ?_⟩, e⟩
    · rw [← h2, ← Finset.card_image_of_injective _ inj, e]
    · rw [good, e]; exact h3

/-- The number of ways to keep all but `j` columns. -/
theorem omit_count {w : List Bool} {d q k e j : ℕ} (hw : w.length = d) (n : Norm w)
    (hq : (run w (1,1)).2 = q) (f : First w k e) (hj : j ≤ k) :
    (spanning (fin w d) (q - j)).ncard + (if j = k then e else 0) = q.choose j := by
  have l := (least_first _ le_rfl n.1 f).1
  have card : (family w).card = q := by
    have := run_wordOf (places w) d
    rw [← hw, wordOf_places, hw] at this
    rw [← hq, this]
    have b := stables_bij hw
    have i := b.injOn.ncard_image
    rw [b.image_eq, ncard_coe_finset, ncard_coe_finset] at i
    exact i
  have kq : k ≤ (family w).card :=
    (l.1 (1, 0) (.inl one_ne_zero)).trans (Finset.card_le_card (support_sub w _))
  have := delete_count l hj (hj.trans kq)
  rw [card] at this
  rw [spanning_count hw]; exact this

end SignProjection.Boundary
