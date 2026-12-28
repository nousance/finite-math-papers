module

public import FiniteMath.LazyWalkMerge.LazyMergeCore
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

/-!
# The least cost of a labelling

A partition into a nonempty blocks is a surjective labelling with a labels. In odds a
block costs 1 + 2∏u. We compare the least cost of n labels in a blocks with the cost of
special labellings and with the least cost after merging two labels.
-/

noncomputable section
namespace FiniteMath.WalkNext

open Finset
open scoped Classical
open LazyWalk

variable {I B R : Type} [Fintype I]

/-- The product of the odds over one block. -/
def fib (u : I → ℝ) (f : I → B) (b : B) : ℝ := ∏ i, if f i = b then u i else 1

def lab [Fintype B] (u : I → ℝ) (f : I → B) : ℝ := ∏ b, (1 + 2 * fib u f b)

/-- The least cost with a blocks, and one if there are none. -/
def low (u : I → ℝ) (a : ℕ) : ℝ :=
  if a = 0 then 1 else sInf {K | ∃ f : I → Fin a, Function.Surjective f ∧ lab u f = K}

section Product

variable {g : I → ℝ}

theorem prod_le_one_entry (h0 : ∀ i, 0 ≤ g i) (h1 : ∀ i, g i ≤ 1) (i : I) : ∏ j, g j ≤ g i := by
  rw [← mul_prod_erase univ g (mem_univ i)]
  exact mul_le_of_le_one_right (h0 i) (prod_le_one₀ (fun _ _ => h0 _) fun _ _ => h1 _)

theorem prod_le_two_entries (h0 : ∀ i, 0 ≤ g i) (h1 : ∀ i, g i ≤ 1) {i j : I} (hij : i ≠ j) :
    ∏ l, g l ≤ g i * g j := by
  rw [← mul_prod_erase univ g (mem_univ i),
    ← mul_prod_erase (univ.erase i) g (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), ← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg (h0 i) (h0 j))
    (prod_le_one₀ (fun _ _ => h0 _) fun _ _ => h1 _)

end Product

variable {u : I → ℝ}

theorem fib_nonneg (h0 : ∀ i, 0 ≤ u i) (f : I → B) (b : B) : 0 ≤ fib u f b :=
  prod_nonneg fun i _ => by split; exacts [h0 i, zero_le_one]

theorem fib_le (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1/30) {f : I → B} {b : B} {i : I}
    (hi : f i = b) : fib u f b ≤ u i := by
  have h := prod_le_one_entry (g := fun i => if f i = b then u i else 1)
    (fun i => by split; exacts [h0 i, zero_le_one])
    (fun i => by split; exacts [(h1 i).trans (by norm_num), le_rfl]) i
  rwa [ite_eq_left hi] at h

theorem fib_le_two (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1/30) {f : I → B} {b : B} {i j : I}
    (hij : i ≠ j) (hi : f i = b) (hj : f j = b) : fib u f b ≤ u i * u j := by
  have h := prod_le_two_entries (g := fun i => if f i = b then u i else 1)
    (fun i => by split; exacts [h0 i, zero_le_one])
    (fun i => by split; exacts [(h1 i).trans (by norm_num), le_rfl]) hij
  rwa [ite_eq_left hi, ite_eq_left hj] at h

theorem lab_pos [Fintype B] (h0 : ∀ i, 0 ≤ u i) (f : I → B) : 0 < lab u f :=
  prod_pos fun b _ => by have := fib_nonneg h0 f b; positivity

theorem lab_equiv [Fintype B] {C : Type} [Fintype C] (E : B ≃ C) (f : I → B) :
    lab u (E ∘ f) = lab u f := by
  rw [lab, lab, ← E.prod_comp]
  refine prod_congr rfl fun b _ => ?_
  simp only [fib, Function.comp_apply, E.injective.eq_iff]

theorem costs_finite (u : I → ℝ) (a : ℕ) :
    {K | ∃ f : I → Fin a, Function.Surjective f ∧ lab u f = K}.Finite := by
  refine (Set.finite_range fun f : I → Fin a => lab u f).subset ?_
  rintro _ ⟨f, _, rfl⟩
  exact ⟨f, rfl⟩

theorem low_exists (u : I → ℝ) {a : ℕ} (ha : 0 < a) (hn : a ≤ Fintype.card I) :
    ∃ f : I → Fin a, Function.Surjective f ∧ lab u f = low u a := by
  rw [low, ite_eq_right ha.ne']
  refine Set.Nonempty.csInf_mem ?_ (costs_finite u a)
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin a) (β := I)
    (by rwa [Fintype.card_fin])
  exact ⟨_, Function.invFun g, Function.invFun_surjective g.injective, rfl⟩

theorem low_le [Fintype B] {f : I → B} (hf : Function.Surjective f) {a : ℕ}
    (hB : Fintype.card B = a) (ha : 0 < a) : low u a ≤ lab u f := by
  rw [low, ite_eq_right ha.ne']
  let E : B ≃ Fin a := Fintype.equivFinOfCardEq hB
  exact csInf_le (costs_finite u a).bddBelow ⟨E ∘ f, E.surjective.comp hf, lab_equiv E f⟩

theorem low_zero (u : I → ℝ) : low u 0 = 1 := ite_eq_left rfl

theorem low_pos (h0 : ∀ i, 0 ≤ u i) {a : ℕ} (hn : a ≤ Fintype.card I) : 0 < low u a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [low_zero]; exact one_pos
  · obtain ⟨f, _, h⟩ := low_exists u ha hn
    rw [← h]; exact lab_pos h0 f

/-- Put all labels outside S into one block with a member of S. -/
theorem low_attach (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1/30) {S : Finset I}
    (hS : S.Nonempty) {j : I} (hj : j ∉ S) :
    low u S.card ≤ ∏ i ∈ S, (1 + 2 * u i) ∧
      ((∀ i, 0 < u i) → low u S.card < ∏ i ∈ S, (1 + 2 * u i)) := by
  obtain ⟨i₀, hi₀⟩ := hS
  let f : I → S := fun i => if h : i ∈ S then ⟨i, h⟩ else ⟨i₀, hi₀⟩
  have hf (i : S) : f i = i := by simp [f]
  have hfj : f j = ⟨i₀, hi₀⟩ := by simp [f, hj]
  have hl : low u S.card ≤ lab u f :=
    low_le (show Function.Surjective f from fun i => ⟨(i:I), hf i⟩) (Fintype.card_coe S) (card_pos.mpr ⟨i₀, hi₀⟩)
  have hb (i : S) : 1 + 2 * fib u f i ≤ 1 + 2 * u i := by
    have := fib_le h0 h1 (hf i); linarith
  rw [← prod_coe_sort S]
  refine ⟨hl.trans (prod_le_prod₀ (fun i _ => ?_) fun i _ => hb i), fun hp => hl.trans_lt ?_⟩
  · have := fib_nonneg h0 f i; positivity
  · refine prod_lt_prod₀ (fun i _ => ?_) (fun i _ => hb i) ⟨⟨i₀, hi₀⟩, mem_univ _, ?_⟩
    · have := fib_nonneg h0 f i; positivity
    · have hne : i₀ ≠ j := fun h => hj (h ▸ hi₀)
      have h2 := fib_le_two h0 h1 hne (hf ⟨i₀, hi₀⟩) hfj
      have h3 : u i₀ * u j ≤ u i₀ * (1/30) := mul_le_mul_of_nonneg_left (h1 j) (h0 i₀)
      have h4 := hp i₀
      linarith

/-- Form t new pairs outside S and attach one further label to each member of J. -/
theorem low_pay (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1/30) {S J : Finset I} (hJ : J ⊆ S)
    {t : ℕ} (hc : S.card + 2*t + J.card ≤ Fintype.card I) (ha : 0 < S.card + t) :
    low u (S.card + t) ≤
      (∏ i ∈ S, if i ∈ J then 1 + u i / 15 else 1 + 2 * u i) * (451/450)^t := by
  have hO : Fintype.card ((Fin t × Bool) ⊕ J) ≤ Fintype.card (↥(Sᶜ : Finset I)) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_coe, Fintype.card_coe, card_compl]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hO
  have hgS (x) : (g x : I) ∉ S := mem_compl.mp (g x).2
  let G : S ⊕ ((Fin t × Bool) ⊕ J) → I := Sum.elim (fun i => i) (fun x => g x)
  have hG : Function.Injective G := by
    rintro (x | x) (y | y) h
    · exact congrArg _ (Subtype.ext h)
    · exact (hgS y (by have h' : (x:I) = g y := h; rw [← h']; exact x.2)).elim
    · exact (hgS x (by have h' : (g x:I) = y := h; rw [h']; exact y.2)).elim
    · exact congrArg _ (g.injective (Subtype.ext h))
  have hne : Nonempty (S ⊕ Fin t) := by
    rw [← Fintype.card_pos_iff, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    exact ha
  let b₀ : S ⊕ Fin t := hne.some
  let H : S ⊕ ((Fin t × Bool) ⊕ J) → S ⊕ Fin t :=
    Sum.elim Sum.inl (Sum.elim (fun x => .inr x.1) (fun j => .inl ⟨j, hJ j.2⟩))
  let f : I → S ⊕ Fin t := Function.extend G H (fun _ => b₀)
  have hf (x) : f (G x) = H x := hG.extend_apply _ _ _
  have hs : Function.Surjective f := by
    rintro (i | r)
    · exact ⟨_, hf (.inl i)⟩
    · exact ⟨_, hf (.inr (.inl (r, true)))⟩
  refine (low_le hs (by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]) ha).trans ?_
  rw [lab, Fintype.prod_sum_type, ← prod_coe_sort S]
  refine mul_le_mul (prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_) ?_
    (prod_nonneg fun r _ => ?_) (prod_nonneg fun i _ => ?_)
  · have := fib_nonneg h0 f (.inl i); positivity
  · split
    · next hi =>
      have hn : (i : I) ≠ g (.inr ⟨i, hi⟩) := fun h => hgS _ (h ▸ i.2)
      have h2 := fib_le_two h0 h1 hn (hf (.inl i)) (hf (.inr (.inr ⟨i, hi⟩)))
      have h2 : fib u f (.inl i) ≤ _ := h2
      have h3 := mul_le_mul_of_nonneg_left (h1 (g (.inr ⟨i, hi⟩))) (h0 i)
      linarith
    · have := fib_le h0 h1 (hf (.inl i))
      have : fib u f (.inl i) ≤ u i := this
      linarith
  · calc
      _ ≤ ∏ _r : Fin t, (451/450 : ℝ) := by
        refine prod_le_prod₀ (fun r _ => ?_) fun r _ => ?_
        · have := fib_nonneg h0 f (.inr r); positivity
        · have hn : (g (.inl (r, true)) : I) ≠ g (.inl (r, false)) := fun h => by
            have := g.injective (Subtype.ext h)
            simp at this
          have h2 := fib_le_two h0 h1 hn (hf (.inr (.inl (r, true)))) (hf (.inr (.inl (r, false))))
          have h2 : fib u f (.inr r) ≤ _ := h2
          have h3 := mul_le_mul (h1 (g (.inl (r, true)))) (h1 (g (.inl (r, false))))
            (h0 _) (by norm_num)
          linarith
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
  · have := fib_nonneg h0 f (.inr r); positivity
  · have := h0 i; split <;> positivity

/-! ### Merging two labels -/

variable [Fintype R]

/-- The odds after merging: a double step has the product of the two odds. -/
def merged (u : I → ℝ) (q : Merge.Order I R) : Option R → ℝ
  | none => u (q none) * u (q (some none))
  | some r => u (q (some (some r)))

omit [Fintype I] [Fintype R] in
theorem merged_nonneg (h0 : ∀ i, 0 ≤ u i) (q : Merge.Order I R) (i) : 0 ≤ merged u q i := by
  cases i
  · exact mul_nonneg (h0 _) (h0 _)
  · exact h0 _

omit [Fintype I] [Fintype R] in
theorem merged_pos (h0 : ∀ i, 0 < u i) (q : Merge.Order I R) (i) : 0 < merged u q i := by
  cases i
  · exact mul_pos (h0 _) (h0 _)
  · exact h0 _

omit [Fintype I] [Fintype R] in
theorem merged_le (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1/30) (q : Merge.Order I R) (i) :
    merged u q i ≤ 1/30 := by
  cases i
  · exact (mul_le_mul (h1 _) (h1 _) (h0 _) (by norm_num)).trans (by norm_num)
  · exact h1 _

/-- Both original labels take the block of the merged one. -/
theorem low_join (q : Merge.Order I R) {a : ℕ} (ha : a ≤ Fintype.card (Option R)) :
    low u a ≤ low (merged u q) a := by
  rcases Nat.eq_zero_or_pos a with rfl | hp
  · rw [low_zero, low_zero]
  obtain ⟨f, hf, h⟩ := low_exists (merged u q) hp ha
  let F : I → Fin a := fun i => (q.symm i).elim (f none) f
  have hF (x) : F (q x) = x.elim (f none) f := by simp [F]
  have hs : Function.Surjective F := fun c => by
    obtain ⟨x, rfl⟩ := hf c
    exact ⟨q (some x), hF _⟩
  refine (low_le hs (Fintype.card_fin a) hp).trans (le_of_eq ?_)
  rw [← h]
  refine prod_congr rfl fun c _ => ?_
  congr 2
  rw [fib, fib, ← q.prod_comp, Fintype.prod_option, Fintype.prod_option, Fintype.prod_option,
    ← mul_assoc]
  congr 1
  · simp only [hF, Option.elim_none, Option.elim_some, merged]
    split <;> simp
  · refine prod_congr rfl fun r _ => ?_
    simp only [hF, Option.elim_some, merged]
    congr

/-- One label keeps the block of the merged one and the other becomes a singleton. -/
theorem low_split (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1/30) (q : Merge.Order I R) {a : ℕ}
    (ha : a ≤ Fintype.card (Option R)) :
    low u (a+1) ≤ (16/15)^2 * low (merged u q) a := by
  rcases Nat.eq_zero_or_pos a with rfl | hp
  · rw [low_zero]
    have h := low_le (u := u) (f := fun _ : I => ()) (fun _ => ⟨q none, rfl⟩) rfl one_pos
    rw [lab, Fintype.prod_unique] at h
    have h2 := fib_le h0 h1 (f := fun _ : I => ()) (b := default) (i := q none) rfl
    have h3 := h1 (q none)
    refine h.trans ?_
    norm_num
    linarith
  obtain ⟨f, hf, h⟩ := low_exists (merged u q) hp ha
  let F : I → Option (Fin a) := fun i => (q.symm i).map f
  have hF (x) : F (q x) = x.map f := by simp [F]
  have hs : Function.Surjective F := by
    rintro (_ | c)
    · exact ⟨q none, hF _⟩
    · obtain ⟨x, rfl⟩ := hf c
      exact ⟨q (some x), hF _⟩
  refine (low_le hs (by rw [Fintype.card_option, Fintype.card_fin]) a.succ_pos).trans ?_
  rw [← h, lab, Fintype.prod_option, sq, mul_assoc]
  have hM := lab_pos (merged_nonneg h0 q) f
  refine mul_le_mul ?_ ?_ (prod_nonneg fun c _ => ?_) (by norm_num)
  · have h2 := fib_le h0 h1 (hF none)
    have h2 : fib u F none ≤ _ := h2
    have h3 := h1 (q none)
    linarith
  · have hc (c : Fin a) (hne : c ≠ f none) : fib u F (some c) = fib (merged u q) f c := by
      rw [fib, fib, ← q.prod_comp, Fintype.prod_option, Fintype.prod_option, Fintype.prod_option]
      simp only [hF, merged, Option.map_none, Option.map_some, Option.some.injEq, hne.symm,
        reduceCtorEq, ite_false, one_mul]
      refine prod_congr rfl fun r _ => ?_
      congr 1
    rw [lab, ← mul_prod_erase univ _ (mem_univ (f none)),
      ← mul_prod_erase univ (fun b => 1 + 2 * fib (merged u q) f b) (mem_univ (f none)),
      ← mul_assoc]
    refine mul_le_mul ?_ (le_of_eq (prod_congr rfl fun c hc' => ?_)) (prod_nonneg fun c _ => ?_) ?_
    · have h2 := fib_le h0 h1 (hF (some none))
      have h2 : fib u F (some (f none)) ≤ _ := h2
      have h3 := h1 (q (some none))
      have h4 := fib_nonneg (merged_nonneg h0 q) f (f none)
      linarith
    · rw [hc c (ne_of_mem_erase hc')]
    · have := fib_nonneg h0 F (some c); positivity
    · have h4 := fib_nonneg (merged_nonneg h0 q) f (f none)
      positivity
  · have := fib_nonneg h0 F (some c); positivity

end FiniteMath.WalkNext
