module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! # Matchings and overlaps in an equivalence relation with many classes -/

noncomputable section
namespace MarginMatch
open Finset
open scoped Classical

variable {V : Type} [Fintype V] (s : Setoid V)

/-- The number of classes. -/
def cls : ℕ := Fintype.card (Quotient s)

/-- A matching of k related pairs. -/
def Mat (k : ℕ) (ρ : Fin k × Bool ↪ V) : Prop := ∀ i, s (ρ (i, false)) (ρ (i, true))

lemma cls_remove (T : Finset V) (h : ∀ t ∈ T, ∃ u ∉ T, s t u) : cls s + #T ≤ Fintype.card V := by
  have : cls s ≤ Fintype.card {v // v ∉ T} := by
    apply Fintype.card_le_of_surjective (fun v : {v // v ∉ T} => (Quotient.mk s v.1))
    intro q
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    by_cases hv : v ∈ T
    · obtain ⟨u, hu, r⟩ := h v hv
      exact ⟨⟨u, hu⟩, (Quotient.sound r).symm⟩
    · exact ⟨⟨v, hv⟩, rfl⟩
  rw [Fintype.card_subtype_compl, Fintype.card_coe] at this
  have := card_le_univ T
  omega

lemma mat_cls {k : ℕ} {ρ : Fin k × Bool ↪ V} (h : Mat s k ρ) : cls s + k ≤ Fintype.card V := by
  have := cls_remove s (univ.image fun i => ρ (i, true)) (by
    intro t ht
    obtain ⟨i, -, rfl⟩ := mem_image.1 ht
    refine ⟨ρ (i, false), ?_, s.symm (h i)⟩
    intro h'
    obtain ⟨j, -, e⟩ := mem_image.1 h'
    have := congrArg Prod.snd (ρ.injective e)
    simp at this)
  rwa [card_image_of_injective _ (fun i j e => congrArg Prod.fst (ρ.injective e)), card_univ, Fintype.card_fin] at this

/-- With the smallest number of classes every related pair is a pair of the matching. -/
lemma mat_pair {k : ℕ} {ρ : Fin k × Bool ↪ V} (h : Mat s k ρ) (big : ¬ cls s + (k + 1) ≤ Fintype.card V)
    {u v : V} (ne : u ≠ v) (r : s u v) : ∃ i b, u = ρ (i, b) ∧ v = ρ (i, !b) := by
  let T : Finset V := univ.image fun i => ρ (i, true)
  have cT : #T = k := by
    rw [card_image_of_injective _ (fun i j e => congrArg Prod.fst (ρ.injective e)), card_univ, Fintype.card_fin]
  have nT : ∀ i, ρ (i, false) ∉ T := by
    intro i h'
    obtain ⟨j, -, e⟩ := mem_image.1 h'
    have := congrArg Prod.snd (ρ.injective e)
    simp at this
  have star : ∀ u, ∃ u', u' ∉ T ∧ s u u' ∧ (u = u' ∨ ∃ i, u = ρ (i, true) ∧ u' = ρ (i, false)) := by
    intro u
    by_cases hu : u ∈ T
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hu
      exact ⟨ρ (i, false), nT i, s.symm (h i), Or.inr ⟨i, rfl, rfl⟩⟩
    · exact ⟨u, hu, s.refl u, Or.inl rfl⟩
  obtain ⟨u', u1, u2, u3⟩ := star u
  obtain ⟨v', v1, v2, v3⟩ := star v
  by_cases e : u' = v'
  · subst e
    rcases u3 with u3 | ⟨i, u3, u4⟩ <;> rcases v3 with v3 | ⟨j, v3, v4⟩
    · exact absurd (u3.trans v3.symm) ne
    · exact ⟨j, false, u3.trans v4, v3⟩
    · exact ⟨i, true, u3, v3.trans u4⟩
    · have := congrArg Prod.fst (ρ.injective (u4.symm.trans v4))
      simp only at this
      subst this
      exact absurd (u3.trans v3.symm) ne
  · exfalso
    apply big
    have := cls_remove s (insert v' T) (by
      intro t ht
      have uu : u' ∉ insert v' T := by rw [mem_insert]; push Not; exact ⟨e, u1⟩
      rcases mem_insert.1 ht with rfl | ht
      · exact ⟨u', uu, s.trans (s.symm v2) (s.trans (s.symm r) u2)⟩
      · obtain ⟨i, -, rfl⟩ := mem_image.1 ht
        by_cases e2 : ρ (i, false) = v'
        · refine ⟨u', uu, s.trans (s.symm (h i)) ?_⟩
          rw [e2]
          exact s.trans (s.symm v2) (s.trans (s.symm r) u2)
        · refine ⟨ρ (i, false), ?_, s.symm (h i)⟩
          rw [mem_insert]; push Not; exact ⟨e2, nT i⟩)
    rwa [card_insert_of_notMem v1, cT] at this

/-- Permuting the pairs and swapping their ends. -/
def turn {k : ℕ} (ρ : Fin k × Bool ↪ V) (q : Equiv.Perm (Fin k) × (Fin k → Bool)) : Fin k × Bool ↪ V :=
  ⟨fun x => ρ (q.1 x.1, xor (q.2 x.1) x.2), by
    rintro ⟨i, b⟩ ⟨j, c⟩ e
    have e := ρ.injective e
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e
    obtain ⟨rfl, e⟩ := e
    simpa using e⟩

lemma turn_mat {k : ℕ} {ρ : Fin k × Bool ↪ V} (h : Mat s k ρ) (q) : Mat s k (turn ρ q) := by
  intro i
  show s (ρ (q.1 i, xor (q.2 i) false)) (ρ (q.1 i, xor (q.2 i) true))
  cases q.2 i
  · exact h _
  · exact s.symm (h _)

lemma turn_inj {k : ℕ} (ρ : Fin k × Bool ↪ V) : Function.Injective (turn ρ) := by
  rintro ⟨π, t⟩ ⟨π', t'⟩ e
  have : ∀ i, π i = π' i ∧ t i = t' i := by
    intro i
    have := ρ.injective (DFunLike.congr_fun e (i, false))
    simpa using this
  exact Prod.ext (Equiv.ext fun i => (this i).1) (funext fun i => (this i).2)

/-- Every matching is counted at least 2^k k! times. -/
lemma mat_many {k : ℕ} (h : ∃ ρ, Mat s k ρ) : 2 ^ k * k.factorial ≤ #{ρ : Fin k × Bool ↪ V | Mat s k ρ} := by
  obtain ⟨ρ, h⟩ := h
  have := card_le_card_of_injOn (s := (univ : Finset (Equiv.Perm (Fin k) × (Fin k → Bool))))
    (t := {ρ : Fin k × Bool ↪ V | Mat s k ρ}) (turn ρ) (fun q _ => by
      rw [mem_coe, mem_filter]; exact ⟨mem_univ _, turn_mat s h q⟩) (turn_inj ρ).injOn
  rw [card_univ, Fintype.card_prod, Fintype.card_perm] at this
  simpa [mul_comm] using this

/-- With the smallest number of classes it is counted exactly that often. -/
lemma mat_few {k : ℕ} (big : ¬ cls s + (k + 1) ≤ Fintype.card V) :
    #{ρ : Fin k × Bool ↪ V | Mat s k ρ} ≤ 2 ^ k * k.factorial := by
  by_cases h : ∃ ρ, Mat s k ρ
  swap
  · push Not at h
    rw [filter_eq_empty_iff.2 fun ρ _ => h ρ]; simp
  obtain ⟨ρ, h⟩ := h
  have : ({ρ : Fin k × Bool ↪ V | Mat s k ρ} : Finset _) ⊆
      (univ : Finset (Equiv.Perm (Fin k) × (Fin k → Bool))).image (turn ρ) := by
    intro ρ' h'
    have h' := (mem_filter.1 h').2
    choose π t h1 h2 using fun i => mat_pair s h big
      (u := ρ' (i, false)) (v := ρ' (i, true)) (fun e => by simpa using ρ'.injective e) (h' i)
    have all : ∀ i b, ρ' (i, b) = ρ (π i, xor (t i) b) := by
      intro i b
      cases b
      · simpa using h1 i
      · simpa using h2 i
    have inj : Function.Injective π := by
      intro i j e
      by_cases e2 : t i = t j
      · have : ρ' (i, false) = ρ' (j, false) := by rw [all, all, e, e2]
        exact congrArg Prod.fst (ρ'.injective this)
      · have : ρ' (i, false) = ρ' (j, true) := by
          rw [all, all, e]
          congr 2
          revert e2; cases t i <;> cases t j <;> simp
        exact congrArg Prod.fst (ρ'.injective this)
    refine mem_image.2 ⟨(Equiv.ofBijective π (Finite.injective_iff_bijective.1 inj), t), mem_univ _, ?_⟩
    ext ⟨i, b⟩
    exact (all i b).symm
  refine (card_le_card this).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_perm]
  simp [mul_comm]

/-- The s rows of a window contain k rows that are related to other rows of the window. -/
def Dep {W : Type} (r : W → W → Prop) (k : ℕ) : Prop :=
  ∃ T : Finset W, #T = k ∧ ∃ f : W → W, ∀ t ∈ T, f t ∉ T ∧ r t (f t)

/-- Few classes give a matching or a dependent window with 2k-1 elements. -/
lemma mat_or_dep {k : ℕ} (small : cls s + k ≤ Fintype.card V) (room : 2 * k - 1 ≤ Fintype.card V) :
    (∃ ρ, Mat s k ρ) ∨ ∃ ρ : Fin (2 * k - 1) ↪ V, Dep (fun i j => s (ρ i) (ρ j)) k := by
  let f : V → V := fun v => (Quotient.mk s v).out
  have rf : ∀ v, s v (f v) := fun v => s.symm (Quotient.mk_out v)
  have ff : ∀ v, f (f v) = f v := by
    intro v; show (Quotient.mk s (f v)).out = _
    rw [show Quotient.mk s (f v) = Quotient.mk s v from Quotient.sound (Quotient.mk_out v)]
  let B : Finset V := univ.filter fun v => f v ≠ v
  have cB : k ≤ #B := by
    have h1 : #(univ.filter fun v => ¬ f v ≠ v) ≤ cls s := by
      refine le_trans (card_le_card_of_injOn (t := univ) (fun v => Quotient.mk s v) (fun _ _ => mem_coe.2 (mem_univ _)) ?_) (le_of_eq card_univ)
      intro u hu v hv e
      have hu := (mem_filter.1 (mem_coe.1 hu)).2
      have hv := (mem_filter.1 (mem_coe.1 hv)).2
      push Not at hu hv
      rw [← hu, ← hv]; exact congrArg Quotient.out e
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => f v ≠ v)
    rw [card_univ] at h2
    have : #B = #(univ.filter fun v => f v ≠ v) := rfl
    omega
  obtain ⟨T, TB, cT⟩ := exists_subset_card_eq cB
  have fT : ∀ t, f t ∉ T := fun t h => (mem_filter.1 (TB h)).2 (ff t)
  by_cases inj : Set.InjOn f T
  · left
    let e : Fin k ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, cT])).symm
    refine ⟨⟨fun x => if x.2 then e x.1 else f (e x.1), ?_⟩, fun i => s.symm (rf _)⟩
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    cases b <;> cases c <;> simp only [if_true, Bool.false_eq_true, if_false] at h
    · rw [e.injective (Subtype.ext (inj (e i).2 (e j).2 h))]
    · exact absurd (h ▸ (e j).2) (fT _)
    · exact absurd (h ▸ (e i).2) (fT _)
    · rw [e.injective (Subtype.ext h)]
  · right
    have c1 : #(T.image f) < k := by
      rw [← cT]
      exact lt_of_le_of_ne card_image_le fun h => inj (card_image_iff.1 h)
    have c2 : #(T ∪ T.image f) ≤ 2 * k - 1 := by
      have := card_union_le T (T.image f); omega
    obtain ⟨U, sU, -, cU⟩ := exists_subsuperset_card_eq (subset_univ (T ∪ T.image f)) c2 (by rwa [card_univ])
    let e : Fin (2 * k - 1) ≃ U := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, cU])).symm
    have eU : ∀ v ∈ U, ∃ i, (e i : V) = v := fun v hv => ⟨e.symm ⟨v, hv⟩, by simp⟩
    let ρ : Fin (2 * k - 1) ↪ V := ⟨fun i => e i, fun i j h => e.injective (Subtype.ext h)⟩
    refine ⟨ρ, univ.filter fun i => (e i : V) ∈ T, ?_, fun i => if h : f (e i) ∈ U then e.symm ⟨f (e i), h⟩ else i, ?_⟩
    · refine Eq.trans ?_ cT
      apply card_bij (fun i _ => (e i : V))
      · intro i hi; exact (mem_filter.1 hi).2
      · intro i _ j _ h; exact e.injective (Subtype.ext h)
      · intro v hv
        obtain ⟨i, hi⟩ := eU v (sU (mem_union_left _ hv))
        exact ⟨i, mem_filter.2 ⟨mem_univ _, by rw [hi]; exact hv⟩, hi⟩
    · intro i hi
      have hi := (mem_filter.1 hi).2
      have h : f (e i) ∈ U := sU (mem_union_right _ (mem_image_of_mem _ hi))
      have e1 : (e (if h : f (e i) ∈ U then e.symm ⟨f (e i), h⟩ else i) : V) = f (e i) := by
        rw [dite_eq_left h, Equiv.apply_symm_apply]
      refine ⟨fun h' => fT (e i) ?_, ?_⟩
      · rw [← e1]; exact (mem_filter.1 h').2
      · show s (e i) (e _)
        rw [e1]; exact rf _

/-- A forest with k related edges leaves at most |V| - k classes. -/
lemma forest_cls {k : ℕ} (G : SimpleGraph V) (hG : G.IsAcyclic) (hk : G.edgeSet.ncard = k)
    (h : ∀ i j, G.Adj i j → s i j) : cls s + k ≤ Fintype.card V := by
  have h1 := hG.ncard_edgeSet_add_card_connectedComponent
  have reach : ∀ i j, G.Reachable i j → s i j := by
    rintro i j ⟨w⟩
    induction w with
    | nil => exact s.refl _
    | cons a _ ih => exact s.trans (h _ _ a) ih
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have h2 : cls s ≤ Nat.card G.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    let φ : G.ConnectedComponent → Quotient s :=
      Quot.lift (fun v => Quotient.mk s v) (fun i j r => Quotient.sound (reach i j r))
    apply Fintype.card_le_of_surjective φ
    intro q
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    exact ⟨G.connectedComponentMk v, rfl⟩
  rw [Nat.card_eq_fintype_card (α := V)] at h1
  omega

end MarginMatch
