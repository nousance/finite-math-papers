module

public import Review.CorankLowProof.Pairs

@[expose] public section

/-! # The family of opposite pairs -/

noncomputable section
namespace CorankLow

open Finset Matrix
open scoped Classical

variable {h m n c : ℕ}

/-- Every column is allowed and the exceptional one occurs. -/
def Fits (τ : Pairing h) (V : Fin (2*h) → Fin n → Bool) : Prop :=
  (∀ j, tr V j ∈ All τ) ∧ ∃ j, tr V j ∈ Exc τ

def Full (c : ℕ) (τ : Pairing h) (V : Fin (2*h) → Fin n → Bool) : Prop :=
  Fits τ V ∧ spanOf (Ord τ) ≤ colSpan V ∧ c < types (tr V)

def QJ (h n : ℕ) : Finset (Fin (2*h) → Fin n → Bool) := univ.filter fun V => ∃ τ, Fits τ V

def QF (h n c : ℕ) : Finset (Fin (2*h) → Fin n → Bool) := univ.filter fun V => ∃ τ, Full c τ V

theorem Full.span {τ : Pairing h} {V : Fin (2*h) → Fin n → Bool} (f : Full c τ V) :
    colSpan V = spanOf (All τ) := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    exact mem_spanOf (f.1.1 j)
  · rw [span_All]
    refine sup_le f.2.1 (Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_))
    obtain ⟨j, hj⟩ := f.1.2
    obtain ⟨e, he⟩ := mem_Exc.1 hj
    have : vec τ.2 = sg e • vec (tr V j) := by
      rw [he, sg_smul, smul_smul, sg_sq, one_smul]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem parity {a b c d e f : Bool} (h1 : xor a b = !(xor c d)) (h2 : xor a e = !(xor c f))
    (h3 : xor b e = !(xor d f)) : False := by
  revert h1 h2 h3
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem parity' {a b c d e : Bool} (h1 : xor (xor e a) b = !(xor (xor e c) d))
    (h2 : xor a b = xor false (xor c d)) : False := by
  revert h1 h2
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem two_at (hh : 3 ≤ h) (τ : Pairing h) (E : Finset (Col (2*h))) (hE : #E ≤ 2) (t : Bool)
    {p q : Fin (2*h)} (pq : p ≠ q) :
    ((τ.1.symm p).1 ≠ (τ.1.symm q).1 ∧
      ∃ v ∈ Ord τ, v ∉ E ∧ xor (τ.2 p) (v p) = xor t (xor (τ.2 q) (v q))) ∨
    ((τ.1.symm p).1 = (τ.1.symm q).1 ∧ (τ.1.symm p).2 = !(τ.1.symm q).2) := by
  by_cases e : (τ.1.symm p).1 = (τ.1.symm q).1
  · refine Or.inr ⟨e, ?_⟩
    have : (τ.1.symm p).2 ≠ (τ.1.symm q).2 := fun e' => pq (τ.1.symm.injective (Prod.ext e e'))
    revert this
    cases (τ.1.symm p).2 <;> cases (τ.1.symm q).2 <;> decide
  · refine Or.inl ⟨e, ?_⟩
    by_contra! no
    obtain ⟨⟨i, b⟩, hp⟩ := τ.1.surjective p
    obtain ⟨⟨k, d⟩, hq⟩ := τ.1.surjective q
    rw [← hp, ← hq, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at e
    change i ≠ k at e
    -- the words with a free value at a third pair and at `i`
    obtain ⟨l, hl⟩ : ∃ l : Fin h, l ∉ ({i, k} : Finset (Fin h)) := by
      by_contra! all
      have := card_le_card (show (univ : Finset (Fin h)) ⊆ {i, k} from fun x _ => all x)
      rw [card_univ, Fintype.card_fin] at this
      have := this.trans card_le_two
      omega
    rw [mem_insert, mem_singleton, not_or] at hl
    let w : Bool × Bool → Col (2*h) := fun x =>
      word τ (fun j => if j = i then xor x.1 b else if j = k then xor (xor x.1 t) d else x.2)
    have inj : Function.Injective w := by
      rintro ⟨x, y⟩ ⟨x', y'⟩ e
      have := word_inj τ e
      have a := congrFun this i
      have b := congrFun this l
      simp only [ite_true, hl.1, hl.2, ite_false] at a b
      rw [b]
      simpa using a
    have sub : univ.image w ⊆ E := by
      intro v hv
      obtain ⟨x, -, rfl⟩ := mem_image.1 hv
      by_contra hne
      refine no _ (mem_image_of_mem _ (mem_univ _)) hne ?_
      rw [← hp, ← hq, word_at, word_at]
      simp only [ite_true, e.symm, ite_false]
      cases τ.2 (τ.1 (i, b)) <;> cases τ.2 (τ.1 (k, d)) <;> cases x.1 <;> cases b <;> cases d <;>
        cases t <;> rfl
    have := card_le_card sub
    rw [card_image_of_injective _ inj] at this
    simp at this
    omega

theorem corrected {τ : Pairing h} {v : Col (2*h)} (hv : v ∈ Ord τ) {p q : Fin (2*h)}
    (h1 : (τ.1.symm p).1 = (τ.1.symm q).1) (h2 : (τ.1.symm p).2 = !(τ.1.symm q).2) :
    xor (τ.2 p) (v p) = !(xor (τ.2 q) (v q)) := by
  obtain ⟨z, -, rfl⟩ := mem_image.1 hv
  simp only [word, h1, h2]
  cases τ.2 p <;> cases τ.2 q <;> cases z (τ.1.symm q).1 <;> cases (τ.1.symm q).2 <;> rfl

/-- The allowed columns determine the pairs and the signs. -/
theorem unique (hh : 3 ≤ h) {τ σ : Pairing h} (e : All σ = All τ) :
    ∃ g, turn τ g = σ := by
  have h0 : 0 < h := by omega
  have pair_ne (i : Fin h) : σ.1 (i, true) ≠ σ.1 (i, false) := fun e => by
    have := σ.1.injective e
    simp at this
  -- the exceptional columns agree
  have ex : τ.2 ∈ Exc σ := by
    by_contra no
    have hδ : τ.2 ∈ Ord σ := by
      have : τ.2 ∈ All σ := e ▸ mem_union_right _ (mem_insert_self _ _)
      exact (mem_union.1 this).resolve_right no
    have d := mem_Ord.1 hδ ⟨0, h0⟩
    set p := σ.1 (⟨0, h0⟩, true)
    set q := σ.1 (⟨0, h0⟩, false)
    have oth {v : Col (2*h)} (hv : v ∈ Ord τ) (hE : v ∉ Exc σ) :
        xor (σ.2 p) (v p) = !(xor (σ.2 q) (v q)) := by
      have : v ∈ All σ := e ▸ mem_union_left _ hv
      exact mem_Ord.1 ((mem_union.1 this).resolve_right hE) ⟨0, h0⟩
    rcases two_at hh τ (Exc σ) (Exc_card h0 σ).le true (pair_ne ⟨0, h0⟩) with ⟨-, v, hv, hE, eq⟩ | ⟨h1, h2⟩
    · exact parity d (oth hv hE) (eq.trans (Bool.true_xor _))
    · obtain ⟨v, hv, hE⟩ : ∃ v ∈ Ord τ, v ∉ Exc σ := by
        by_contra! all
        have := card_le_card (show Ord τ ⊆ Exc σ from all)
        rw [Ord_card, Exc_card h0] at this
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hh
        omega
      exact parity d (oth hv hE) (corrected hv h1 h2)
  obtain ⟨c, hc⟩ := mem_Exc.1 ex
  have hc' : σ.2 = fun a => xor c (τ.2 a) := by
    rw [hc]; funext a; cases c <;> simp
  have eE : Exc σ = Exc τ := by
    ext v
    rw [mem_Exc, mem_Exc]
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨xor e c, by rw [hc']; funext a; exact (Bool.xor_assoc _ _ _).symm⟩
    · rintro ⟨e, rfl⟩
      exact ⟨xor e c, by rw [hc]; funext a; exact (Bool.xor_assoc _ _ _).symm⟩
  have eO : ∀ v ∈ Ord τ, v ∈ Ord σ := fun v hv => by
    have : v ∈ All σ := e ▸ mem_union_left _ hv
    exact (mem_union.1 this).resolve_right fun h => Exc_not_Ord h0 (eE ▸ h) hv
  have paired (i : Fin h) : (τ.1.symm (σ.1 (i, true))).1 = (τ.1.symm (σ.1 (i, false))).1 ∧
      (τ.1.symm (σ.1 (i, true))).2 = !(τ.1.symm (σ.1 (i, false))).2 := by
    rcases two_at hh τ ∅ (by simp) false (pair_ne i) with ⟨-, v, hv, -, eq⟩ | h
    · have a := mem_Ord.1 (eO v hv) i
      rw [hc'] at a
      exact (parity' a eq).elim
    · exact h
  let α : Fin h → Fin h := fun i => (τ.1.symm (σ.1 (i, false))).1
  let κ : Fin h → Bool := fun i => (τ.1.symm (σ.1 (i, false))).2
  have val (i : Fin h) (b : Bool) : τ.1.symm (σ.1 (i, b)) = (α i, xor (κ i) b) := by
    cases b
    · exact Prod.ext rfl (Bool.xor_false _).symm
    · refine Prod.ext (paired i).1 ?_
      rw [(paired i).2]
      exact (Bool.xor_true _).symm
  have inj : Function.Injective α := fun i k e => by
    have a := val i (κ i)
    have b := val k (κ k)
    rw [Bool.xor_self] at a b
    rw [e, ← b] at a
    exact (Prod.ext_iff.1 (σ.1.injective (τ.1.symm.injective a))).1
  refine ⟨(Equiv.ofBijective α (Finite.injective_iff_bijective.1 inj), κ, c), Prod.ext
    (Equiv.ext fun x => ?_) hc'.symm⟩
  change τ.1 (α x.1, xor (κ x.1) x.2) = σ.1 x
  rw [← val, Equiv.apply_symm_apply]

theorem turn_All (τ : Pairing h) (g) : All (turn τ g) = All τ := by
  rw [All, All, turn_Ord, turn_Exc]

theorem QJ_card (hh : 0 < h) : h.factorial * 2^(h+1) * #(QJ h n) ≤
    (2*h).factorial * 2^(2*h) * ((2^h+2)^n - (2^h)^n) := by
  refine (double_upper univ Fits (QJ h n) fun V hV => ?_).trans ?_
  · obtain ⟨τ, a, b⟩ := (mem_filter.1 hV).2
    rw [← turn_card, ← card_image_of_injective _ (turn_inj hh τ)]
    refine card_le_card fun σ hσ => ?_
    obtain ⟨g, -, rfl⟩ := mem_image.1 hσ
    exact mem_filter.2 ⟨mem_univ _, by
      rw [Fits, turn_All, turn_Exc]; exact ⟨a, b⟩⟩
  · rw [← pairing_card, ← smul_eq_mul #(univ : Finset (Pairing h))]
    refine sum_le_card_nsmul _ _ _ fun τ _ => ?_
    have e := cols_card (n := n) fun C => (∀ j, C j ∈ All τ) ∧ ∃ j, C j ∈ Exc τ
    have e' : #(univ.filter fun V : Fin (2*h) → Fin n → Bool => Fits τ V) =
      #(univ.filter fun C : Fin n → Col (2*h) => (∀ j, C j ∈ All τ) ∧ ∃ j, C j ∈ Exc τ) := by
      convert e
      exact Iff.rfl
    have s : (univ.filter fun C : Fin n → Col (2*h) => (∀ j, C j ∈ All τ) ∧ ∃ j, C j ∈ Exc τ) ⊆
        (univ.filter fun C => ∀ j, C j ∈ All τ) \ (univ.filter fun C => ∀ j, C j ∈ Ord τ) := by
      intro C hC
      obtain ⟨a, j, b⟩ := (mem_filter.1 hC).2
      exact mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, a⟩, fun h =>
        Exc_not_Ord hh b ((mem_filter.1 h).2 j)⟩
    have := card_le_card s
    have sub : (univ.filter fun C : Fin n → Col (2*h) => ∀ j, C j ∈ Ord τ) ⊆
        univ.filter fun C => ∀ j, C j ∈ All τ := fun C hC =>
      mem_filter.2 ⟨mem_univ _, fun j => mem_union_left _ ((mem_filter.1 hC).2 j)⟩
    rw [card_sdiff_of_subset sub, lists_card, lists_card, All_card hh, Ord_card] at this
    rw [← e'] at this
    convert this

theorem full_card (hh : 0 < h) (τ : Pairing h) (c : ℕ) :
    (2^h+2)^n ≤ #(univ.filter fun V : Fin (2*h) → Fin n → Bool => Full c τ V) +
      ((2^h)^n + (2^h)^(h-1) * (2^(h-1)+2)^n + (2^h+2)^c * (2*c)^n) := by
  have e := cols_card (n := n) fun C => ((∀ j, C j ∈ All τ) ∧ ∃ j, C j ∈ Exc τ) ∧
    spanOf (Ord τ) ≤ Submodule.span ℝ (Set.range fun j => vec (C j)) ∧ c < types C
  have e' : #(univ.filter fun V : Fin (2*h) → Fin n → Bool => Full c τ V) =
      #(univ.filter fun C : Fin n → Col (2*h) => ((∀ j, C j ∈ All τ) ∧ ∃ j, C j ∈ Exc τ) ∧
    spanOf (Ord τ) ≤ Submodule.span ℝ (Set.range fun j => vec (C j)) ∧ c < types C) := by
    convert e
    exact Iff.rfl
  rw [e']
  have g := gap (y := n) (W := Ord τ) (E := Exc τ) (d := h) hh (Ord_finrank τ)
    (univ.filter fun C => (∀ j, C j ∈ All τ) ∧
      ¬ spanOf (Ord τ) ≤ Submodule.span ℝ (Set.range fun j => vec (C j))) fun C hC => by
      obtain ⟨a, b⟩ := (mem_filter.1 hC).2
      refine ⟨fun j => mem_union.1 (a j), fun s => b (s ▸ ?_)⟩
      refine Submodule.span_mono ?_
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨j, rfl⟩ := (mem_filter.1 (mem_coe.1 hv)).2
      exact ⟨j, rfl⟩
  have ne : (All τ).Nonempty := ⟨τ.2, mem_union_right _ (mem_insert_self _ _)⟩
  have f := few (y := n) ne c
    (univ.filter fun C => (∀ j, C j ∈ All τ) ∧ types C ≤ c) fun C hC => (mem_filter.1 hC).2
  rw [Ord_card, Exc_card hh] at g
  rw [All_card hh] at f
  have o := lists_card (n := n) (Ord τ)
  rw [Ord_card] at o
  rw [← All_card hh τ, ← lists_card, All_card hh τ]
  refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add o.le g) f) _)
  refine (card_le_card fun C hC => ?_).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have a := (mem_filter.1 hC).2
  simp only [mem_union, mem_filter, mem_univ, true_and]
  by_cases x : ∃ j, C j ∈ Exc τ
  · by_cases s : spanOf (Ord τ) ≤ Submodule.span ℝ (Set.range fun j => vec (C j))
    · rcases lt_or_ge c (types C) with t | t
      · exact Or.inl ⟨⟨a, x⟩, s, t⟩
      · exact Or.inr (Or.inr ⟨a, t⟩)
    · exact Or.inr (Or.inl (Or.inr ⟨a, s⟩))
  · push Not at x
    exact Or.inr (Or.inl (Or.inl fun j => (mem_union.1 (a j)).resolve_right (x j)))

theorem QF_card (hh : 3 ≤ h) (c : ℕ) :
    (2*h).factorial * 2^(2*h) * (2^h+2)^n ≤ h.factorial * 2^(h+1) * #(QF h n c) +
      (2*h).factorial * 2^(2*h) *
        ((2^h)^n + (2^h)^(h-1) * (2^(h-1)+2)^n + (2^h+2)^c * (2*c)^n) := by
  have h0 : 0 < h := by omega
  have d := double_lower (c := h.factorial * 2^(h+1)) univ (Full c) (QF h n c) (fun V hV => ?_)
    fun τ _ V g => mem_filter.2 ⟨mem_univ _, τ, g⟩
  · refine le_trans ?_ (Nat.add_le_add_right d _)
    have k (x : ℕ) : #(univ : Finset (Pairing h)) * x = ∑ _τ : Pairing h, x := by
      rw [sum_const, smul_eq_mul]
    rw [← pairing_card, k, k, ← sum_add_distrib]
    exact sum_le_sum fun τ _ => full_card h0 τ c
  · obtain ⟨τ, f⟩ := (mem_filter.1 hV).2
    rw [← turn_card]
    refine le_trans (card_le_card (t := univ.image (turn τ)) fun σ hσ => ?_) card_image_le
    have f' := (mem_filter.1 hσ).2
    have s : spanOf (All σ) = spanOf (All τ) := f'.span.symm.trans f.span
    have e : All σ = All τ := by
      ext v
      exact ⟨fun hv => complete h0 τ (s ▸ mem_spanOf hv), fun hv => complete h0 σ (s ▸ mem_spanOf hv)⟩
    obtain ⟨g, hg⟩ := unique hh e
    exact mem_image.2 ⟨g, mem_univ _, hg⟩

theorem full_distinct {τ : Pairing h} {V : Fin (2*h) → Fin n → Bool} (f : Full c τ V) :
    Distinct V := by
  intro a b s
  by_contra ne
  obtain ⟨e, s⟩ := same_iff.1 s
  have key : ∀ v ∈ All τ, v a = xor e (v b) := by
    intro v hv
    have m : vec v ∈ colSpan V := f.span ▸ mem_spanOf hv
    unfold colSpan at m
    rw [← spanOf_cols _ f.1.1] at m
    have := relation_span (w := (Pi.single a 1 - sg e • Pi.single b 1 : Fin (2*h) → ℝ))
      (fun u hu => ?_) _ m
    · simp only [sub_dotProduct, smul_dotProduct, single_one_dotProduct, smul_eq_mul] at this
      refine sg_inj ?_
      rw [sg_xor]
      exact sub_eq_zero.1 this
    · obtain ⟨j, rfl⟩ := (mem_filter.1 hu).2
      simp only [sub_dotProduct, smul_dotProduct, single_one_dotProduct, smul_eq_mul]
      change sg (V a j) - sg e * sg (V b j) = 0
      rw [s, sg_xor, sub_self]
  have k0 := key _ (mem_union_right _ (mem_insert_self _ _) : τ.2 ∈ All τ)
  obtain ⟨z, hz⟩ : ∃ z : Col h, xor (z (τ.1.symm a).1) (τ.1.symm a).2 ≠
      xor (z (τ.1.symm b).1) (τ.1.symm b).2 := by
    by_cases i : (τ.1.symm a).1 = (τ.1.symm b).1
    · refine ⟨fun _ => false, fun h => ne (τ.1.symm.injective (Prod.ext i ?_))⟩
      simpa using h
    · refine ⟨fun x => if x = (τ.1.symm a).1 then (τ.1.symm a).2 else !(τ.1.symm b).2, ?_⟩
      simp [Ne.symm i]
  have k1 := key _ (mem_union_left _ (mem_image_of_mem _ (mem_univ z)) : word τ z ∈ All τ)
  change xor (τ.2 a) (xor (z (τ.1.symm a).1) (τ.1.symm a).2) =
    xor e (xor (τ.2 b) (xor (z (τ.1.symm b).1) (τ.1.symm b).2)) at k1
  rw [k0] at k1
  apply hz
  revert k1
  generalize xor (z (τ.1.symm a).1) (τ.1.symm a).2 = x
  generalize xor (z (τ.1.symm b).1) (τ.1.symm b).2 = y
  cases e <;> cases τ.2 b <;> cases x <;> cases y <;> decide

/-- The arrays of the family. -/
def famJ (h m n : ℕ) : Finset (Rows m n) := fam m (QJ h n)

def goodJ (h m n c : ℕ) : Finset (Rows m n) := fam m (QF h n c)

theorem goodJ_spec (h0 : 0 < h) {x : Rows m n} (hx : x ∈ goodJ h m n c) :
    (mat x).rank = h + 1 ∧ types x = 2*h ∧ c < types (tr x) := by
  obtain ⟨f, s, V, hV, hf, rfl⟩ := mem_fam.1 hx
  obtain ⟨τ, g⟩ := (mem_filter.1 hV).2
  refine ⟨?_, ?_, ?_⟩
  · rw [rank_build hf, rank_cols, g.span, All_finrank h0]
  · rw [types_build hf s (full_distinct g), Fintype.card_fin]
  · rw [types_col_build hf]
    exact g.2.2

theorem closed_QJ : Closed (QJ h n) := by
  intro V hV g
  obtain ⟨τ, a, k, b⟩ := (mem_filter.1 hV).2
  let σ : Pairing h := (τ.1.trans g.1.symm, fun a => xor (τ.2 (g.1 a)) (g.2 a))
  have at1 (x) : σ.1 x = g.1.symm (τ.1 x) := rfl
  have O (j) (hj : tr V j ∈ Ord τ) : tr (move g V) j ∈ Ord σ := by
    rw [mem_Ord] at hj ⊢
    intro i
    have := hj i
    have col (x) : xor (σ.2 (σ.1 x)) (tr (move g V) j (σ.1 x)) = xor (τ.2 (τ.1 x)) (tr V j (τ.1 x)) := by
      change xor (xor (τ.2 (g.1 (g.1.symm (τ.1 x)))) (g.2 (g.1.symm (τ.1 x))))
        (xor (g.2 (g.1.symm (τ.1 x))) (V (g.1 (g.1.symm (τ.1 x))) j)) = _
      rw [Equiv.apply_symm_apply]
      change _ = xor (τ.2 (τ.1 x)) (V (τ.1 x) j)
      cases τ.2 (τ.1 x) <;> cases g.2 (g.1.symm (τ.1 x)) <;> simp
    rw [col, col]
    exact this
  have E (j) (hj : tr V j ∈ Exc τ) : tr (move g V) j ∈ Exc σ := by
    obtain ⟨e, he⟩ := mem_Exc.1 hj
    refine mem_Exc.2 ⟨e, funext fun a => ?_⟩
    have := congrFun he (g.1 a)
    change V (g.1 a) j = xor e (τ.2 (g.1 a)) at this
    change xor (g.2 a) (V (g.1 a) j) = xor e (xor (τ.2 (g.1 a)) (g.2 a))
    rw [this]
    cases e <;> cases τ.2 (g.1 a) <;> cases g.2 a <;> rfl
  refine mem_filter.2 ⟨mem_univ _, σ, fun j => ?_, k, E k b⟩
  rcases mem_union.1 (a j) with h | h
  · exact mem_union_left _ (O j h)
  · exact mem_union_right _ (E j h)

end CorankLow
