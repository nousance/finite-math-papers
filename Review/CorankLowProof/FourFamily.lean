module

public import Review.CorankLowProof.FourRows
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-! # The family with a relation between four rows -/

noncomputable section
namespace CorankLow

open Finset Matrix
open scoped Classical

variable {l m n c : ℕ}

/-- Double counting, when every member of `B` has at least `c` descriptions. -/
theorem double_upper {T X : Type} [Fintype X] (S : Finset T) (R : T → X → Prop) (B : Finset X)
    (h : ∀ x ∈ B, c ≤ #(S.filter fun t => R t x)) :
    c * #B ≤ ∑ t ∈ S, #(univ.filter fun x => R t x) := by
  have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := (univ : Finset X)) R
  change ∑ t ∈ S, #(univ.filter fun x => R t x) = ∑ x, #(S.filter fun t => R t x) at e
  rw [e, mul_comm, ← smul_eq_mul]
  exact (card_nsmul_le_sum _ _ _ h).trans
    (sum_le_sum_of_subset (subset_univ _))

/-- Double counting, when every member of `B` has at most `c` descriptions. -/
theorem double_lower {T X : Type} [Fintype X] (S : Finset T) (R : T → X → Prop) (B : Finset X)
    (h : ∀ x ∈ B, #(S.filter fun t => R t x) ≤ c) (hR : ∀ t ∈ S, ∀ x, R t x → x ∈ B) :
    ∑ t ∈ S, #(univ.filter fun x => R t x) ≤ c * #B := by
  have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := (univ : Finset X)) R
  change ∑ t ∈ S, #(univ.filter fun x => R t x) = ∑ x, #(S.filter fun t => R t x) at e
  rw [e, mul_comm, ← smul_eq_mul, ← sum_subset (subset_univ B)]
  · exact sum_le_card_nsmul _ _ _ h
  · intro x _ hx
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun t ht hr => hx (hR t ht x hr))

theorem cols_card (K : (Fin n → Col l) → Prop) :
    #(univ.filter fun V : Fin l → Fin n → Bool => K (tr V)) = #(univ.filter K) := by
  refine card_equiv (Equiv.piComm fun _ _ => Bool) fun V => ?_
  simp only [mem_filter, mem_univ, true_and]
  rfl

theorem lists_card (W : Finset (Col l)) (n : ℕ) :
    #(univ.filter fun C : Fin n → Col l => ∀ j, C j ∈ W) = #W^n := by
  have : (univ.filter fun C : Fin n → Col l => ∀ j, C j ∈ W) = Fintype.piFinset fun _ => W := by
    ext; simp
  rw [this, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

def Obeys (τ : Rel l) (V : Fin l → Fin n → Bool) : Prop := ∀ j, tr V j ∈ Wr τ

def colSpan (V : Fin l → Fin n → Bool) : Submodule ℝ (Fin l → ℝ) :=
  Submodule.span ℝ (Set.range fun j => vec (tr V j))

theorem rank_cols (V : Fin l → Fin n → Bool) : (mat V).rank = Module.finrank ℝ (colSpan V) := by
  rw [← rank_tr, rank_rows]; rfl

/-- The columns span what the relation allows, and there are more than `c` types of them. -/
def Good (c : ℕ) (τ : Rel l) (V : Fin l → Fin n → Bool) : Prop :=
  Obeys τ V ∧ colSpan V = spanOf (Wr τ) ∧ c < types (tr V)

def QH (l n : ℕ) : Finset (Fin l → Fin n → Bool) := univ.filter fun V => ∃ τ ∈ rels l, Obeys τ V

def QG (l n c : ℕ) : Finset (Fin l → Fin n → Bool) := univ.filter fun V => ∃ τ ∈ rels l, Good c τ V

def negR (τ : Rel l) : Rel l := (τ.1, fun a => if a ∈ τ.1 then !(τ.2 a) else false)

theorem negR_mem {τ : Rel l} (h : τ ∈ rels l) : negR τ ∈ rels l := by
  simp only [rels, mem_filter, mem_univ, true_and, negR] at h ⊢
  exact ⟨h.1, fun a ha => by simp [ha]⟩

theorem rv_negR (τ : Rel l) : rv (negR τ) = -rv τ := by
  funext a
  by_cases h : a ∈ τ.1 <;> simp [rv, negR, h]

theorem Wr_negR (τ : Rel l) : Wr (negR τ) = Wr τ := by
  ext v; rw [mem_Wr, mem_Wr, rv_negR, neg_dotProduct, neg_eq_zero]

theorem rv_ne_zero {τ : Rel l} (h : τ ∈ rels l) : ∃ a ∈ τ.1, rv τ a = sg (τ.2 a) := by
  have : 0 < #τ.1 := by rw [(mem_filter.1 h).2.1]; norm_num
  obtain ⟨a, ha⟩ := card_pos.1 this
  exact ⟨a, ha, by simp [rv, ha]⟩

theorem negR_ne {τ : Rel l} (h : τ ∈ rels l) : negR τ ≠ τ := by
  intro e
  obtain ⟨a, ha, h⟩ := rv_ne_zero h
  have := congrFun (rv_negR τ) a
  rw [e, Pi.neg_apply, h] at this
  exact sg_ne _ (by linarith : sg (τ.2 a) = 0)

theorem rv_mem (τ : Rel l) (a : Fin l) : a ∈ τ.1 ↔ rv τ a ≠ 0 := by
  by_cases h : a ∈ τ.1 <;> simp [rv, h, sg_ne]

theorem rv_injOn {τ σ : Rel l} (h : τ ∈ rels l) (h' : σ ∈ rels l) (e : rv τ = rv σ) : τ = σ := by
  have s : τ.1 = σ.1 := by ext a; rw [rv_mem, rv_mem, e]
  refine Prod.ext s (funext fun a => ?_)
  by_cases ha : a ∈ τ.1
  · have := congrFun e a
    rw [rv, rv, ite_eq_left ha, ite_eq_left (s ▸ ha)] at this
    exact sg_inj this
  · rw [(mem_filter.1 h).2.2 a ha, (mem_filter.1 h').2.2 a (s ▸ ha)]

theorem rel_unique {τ σ : Rel l} (h : τ ∈ rels l) (h' : σ ∈ rels l)
    (k : ∀ v ∈ Wr τ, rv σ ⬝ᵥ vec v = 0) : σ = τ ∨ σ = negR τ := by
  obtain ⟨c, hc⟩ := Wr_dual h _ k
  obtain ⟨a, ha, e⟩ := rv_ne_zero h'
  have := congrFun hc a
  rw [e, Pi.smul_apply, smul_eq_mul] at this
  have hτ : a ∈ τ.1 := by
    rw [rv_mem]; intro z
    rw [z, mul_zero] at this
    exact sg_ne _ this
  rw [rv, ite_eq_left hτ] at this
  have : c = 1 ∨ c = -1 := by
    rcases sg_or (σ.2 a) with x | x <;> rcases sg_or (τ.2 a) with y | y <;> rw [x, y] at this
    · left; linarith
    · right; linarith
    · right; linarith
    · left; linarith
  rcases this with rfl | rfl
  · left; exact rv_injOn h' h (by rw [hc, one_smul])
  · right; exact rv_injOn h' (negR_mem h) (by rw [hc, rv_negR, neg_one_smul])

theorem Wr_finrank {τ : Rel l} (h : τ ∈ rels l) :
    Module.finrank ℝ (spanOf (Wr τ)) = l - 1 := by
  have lower := big (Z := spanOf (Wr τ)) (ρ := rv τ) fun w hw =>
    Wr_dual h w fun v hv => hw _ (mem_spanOf hv)
  have upper : Module.finrank ℝ (spanOf (Wr τ)) < l := by
    have ne : spanOf (Wr τ) ≠ ⊤ := fun t => by
      have := relation_span (W := Wr τ) (w := rv τ) (fun v hv => mem_Wr.1 hv) (rv τ)
        (by rw [t]; trivial)
      obtain ⟨a, ha, e⟩ := rv_ne_zero h
      rw [dotProduct_self_eq_zero] at this
      rw [this] at e
      exact sg_ne _ e.symm
    have := Submodule.finrank_lt (lt_top_iff_ne_top.2 ne).ne
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  omega

theorem QH_card : 2 * #(QH l n) ≤ 16 * l.choose 4 * (6 * 2^(l-4))^n := by
  refine (double_upper (rels l) Obeys (QH l n) fun V hV => ?_).trans ?_
  · obtain ⟨τ, h, ob⟩ := (mem_filter.1 hV).2
    rw [← card_pair (negR_ne h)]
    refine card_le_card fun σ hσ => ?_
    rcases mem_insert.1 hσ with rfl | hσ
    · exact mem_filter.2 ⟨negR_mem h, fun j => by rw [Wr_negR]; exact ob j⟩
    · rw [mem_singleton.1 hσ]
      exact mem_filter.2 ⟨h, ob⟩
  · rw [← rels_card, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun τ h => ?_
    rw [← Wr_card h, ← lists_card]
    have e := cols_card (n := n) fun C => ∀ j, C j ∈ Wr τ
    change #(univ.filter fun V : Fin l → Fin n → Bool => Obeys τ V) = _ at e
    convert e.le

theorem Wr_nonempty {τ : Rel l} (h : τ ∈ rels l) : (Wr τ).Nonempty := by
  rw [← card_pos, Wr_card h]; positivity

theorem good_card {τ : Rel l} (hl : 2 ≤ l) (h : τ ∈ rels l) (c : ℕ) :
    (6 * 2^(l-4))^n ≤ #(univ.filter fun V : Fin l → Fin n → Bool => Good c τ V) +
      ((6 * 2^(l-4))^(l-2) * (2^(l-2))^n + (6 * 2^(l-4))^c * (2*c)^n) := by
  have e := cols_card (n := n) fun C => (∀ j, C j ∈ Wr τ) ∧
    Submodule.span ℝ (Set.range fun j => vec (C j)) = spanOf (Wr τ) ∧ c < types C
  change #(univ.filter fun V : Fin l → Fin n → Bool => Good c τ V) = _ at e
  rw [e]
  have g := gap (y := n) (W := Wr τ) (E := ∅) (d := l-1) (by omega) (Wr_finrank h)
    (univ.filter fun C => (∀ j, C j ∈ Wr τ) ∧
      Submodule.span ℝ (Set.range fun j => vec (C j)) ≠ spanOf (Wr τ)) fun C hC => by
      obtain ⟨a, b⟩ := (mem_filter.1 hC).2
      exact ⟨fun j => Or.inl (a j), by rwa [spanOf_cols C a]⟩
  have f := few (y := n) (Wr_nonempty h) c
    (univ.filter fun C => (∀ j, C j ∈ Wr τ) ∧ types C ≤ c) fun C hC => (mem_filter.1 hC).2
  rw [Wr_card h] at f g
  rw [card_empty, add_zero, show l - 1 - 1 = l - 2 by omega] at g
  rw [← Wr_card h, ← lists_card, Wr_card h]
  refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add g f) _)
  refine (card_le_card fun C hC => ?_).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have a := (mem_filter.1 hC).2
  simp only [mem_union, mem_filter, mem_univ, true_and]
  by_cases s : Submodule.span ℝ (Set.range fun j => vec (C j)) = spanOf (Wr τ)
  · rcases lt_or_ge c (types C) with t | t
    · exact Or.inl ⟨a, s, t⟩
    · exact Or.inr (Or.inr ⟨a, t⟩)
  · exact Or.inr (Or.inl ⟨a, s⟩)

theorem QG_card (hl : 2 ≤ l) (c : ℕ) :
    16 * l.choose 4 * (6 * 2^(l-4))^n ≤ 2 * #(QG l n c) + 16 * l.choose 4 *
      ((6 * 2^(l-4))^(l-2) * (2^(l-2))^n + (6 * 2^(l-4))^c * (2*c)^n) := by
  have d := double_lower (c := 2) (rels l) (Good c) (QG l n c) (fun V hV => ?_)
    fun τ h V g => mem_filter.2 ⟨mem_univ _, τ, h, g⟩
  · refine le_trans ?_ (Nat.add_le_add_right d _)
    have k (x : ℕ) : #(rels l) * x = ∑ _τ ∈ rels l, x := by rw [sum_const, smul_eq_mul]
    rw [← rels_card, k, k, ← sum_add_distrib]
    exact sum_le_sum fun τ h => good_card hl h c
  · obtain ⟨τ, h, -, sp, -⟩ := (mem_filter.1 hV).2
    refine le_trans (card_le_card (t := {τ, negR τ}) fun σ hσ => ?_) card_le_two
    obtain ⟨h', ob, -⟩ := mem_filter.1 hσ
    rw [mem_insert, mem_singleton]
    refine rel_unique h h' fun v hv => ?_
    have : vec v ∈ colSpan V := sp ▸ mem_spanOf hv
    unfold colSpan at this
    rw [← spanOf_cols _ ob] at this
    exact relation_span (fun u hu => mem_Wr.1 (mem_filter.1 hu).1) _ this

theorem good_distinct {τ : Rel l} (h : τ ∈ rels l) {V : Fin l → Fin n → Bool} (g : Good c τ V) :
    Distinct V := by
  intro a b s
  by_contra ne
  obtain ⟨e, s⟩ := same_iff.1 s
  have : ∀ v ∈ Wr τ, (Pi.single a 1 - sg e • Pi.single b 1 : Fin l → ℝ) ⬝ᵥ vec v = 0 := by
    intro v hv
    have m : vec v ∈ colSpan V := g.2.1 ▸ mem_spanOf hv
    unfold colSpan at m
    rw [← spanOf_cols _ g.1] at m
    refine relation_span (fun u hu => ?_) _ m
    obtain ⟨j, rfl⟩ := (mem_filter.1 hu).2
    simp only [sub_dotProduct, smul_dotProduct, single_one_dotProduct, smul_eq_mul]
    change sg (V a j) - sg e * sg (V b j) = 0
    rw [s, sg_xor, sub_self]
  obtain ⟨k, hk⟩ := Wr_dual h _ this
  have two : #τ.1 ≤ 2 := by
    refine (card_le_card (t := {a, b}) fun x hx => ?_).trans card_le_two
    rw [mem_insert, mem_singleton]
    by_contra! no
    have e1 := congrFun hk x
    rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne no.1, Pi.single_eq_of_ne no.2, smul_zero,
      sub_zero, Pi.smul_apply, smul_eq_mul] at e1
    have k0 : k = 0 := (mul_eq_zero.1 e1.symm).resolve_right ((rv_mem τ x).1 hx)
    have e2 := congrFun hk a
    rw [k0, zero_smul, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne ne,
      smul_zero, sub_zero] at e2
    exact one_ne_zero e2
  rw [(mem_filter.1 h).2.1] at two
  omega

/-- The arrays of the family. -/
def famH (l m n : ℕ) : Finset (Rows m n) := fam m (QH l n)

def goodH (l m n c : ℕ) : Finset (Rows m n) := fam m (QG l n c)

theorem goodH_spec {x : Rows m n} (hx : x ∈ goodH l m n c) :
    (mat x).rank = l - 1 ∧ types x = l ∧ c < types (tr x) := by
  obtain ⟨f, s, V, hV, hf, rfl⟩ := mem_fam.1 hx
  obtain ⟨τ, h, g⟩ := (mem_filter.1 hV).2
  refine ⟨?_, ?_, ?_⟩
  · rw [rank_build hf, rank_cols, g.2.1, Wr_finrank h]
  · rw [types_build hf s (good_distinct h g), Fintype.card_fin]
  · rw [types_col_build hf]
    exact g.2.2

theorem closed_QH : Closed (QH l n) := by
  intro V hV g
  obtain ⟨τ, h, ob⟩ := (mem_filter.1 hV).2
  refine mem_filter.2 ⟨mem_univ _, (τ.1.map g.1.symm.toEmbedding,
    fun a => if g.1 a ∈ τ.1 then xor (τ.2 (g.1 a)) (g.2 a) else false), ?_, fun j => ?_⟩
  · refine mem_filter.2 ⟨mem_univ _, by rw [card_map]; exact (mem_filter.1 h).2.1, fun a ha => ?_⟩
    rw [mem_map_equiv, Equiv.symm_symm] at ha
    simp [ha]
  · have := mem_Wr.1 (ob j)
    rw [mem_Wr, ← this]
    rw [dotProduct, dotProduct]
    refine sum_equiv g.1 (by simp) fun a _ => ?_
    by_cases ha : g.1 a ∈ τ.1
    · simp only [rv, mem_map_equiv, Equiv.symm_symm, ha, ite_true, vec, tr, move, sg_xor]
      linear_combination (sg (τ.2 (g.1 a)) * sg (V (g.1 a) j)) * sg_sq (g.2 a)
    · simp [rv, mem_map_equiv, ha]

