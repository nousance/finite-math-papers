module

public import Review.CorankLowProof.Rank
public import Review.ProductComplete.Solution

@[expose] public section

/-! # Every array comes from a complete table -/

noncomputable section
namespace CorankLow

open Finset Matrix
open FiniteMath.Verification.ProductComplete (Table addRow SignRows SignPermuted classes signCount)
open scoped Classical

variable {m n a b j r : ℕ}

/-- Rows and columns of `x` are copies, up to sign, of lines of the table. -/
def Built {I J P Q : Type} (x : I → J → Bool) (T : P → Q → Bool) : Prop :=
  ∃ (f : I → P) (g : J → Q) (s : I → Bool) (t : J → Bool), ∀ i j,
    x i j = xor (s i) (xor (t j) (T (f i) (g j)))

theorem Built.tr {I J P Q : Type} {x : I → J → Bool} {T : P → Q → Bool} (h : Built x T) :
    Built (tr x) (tr T) := by
  obtain ⟨f, g, s, t, h⟩ := h
  refine ⟨g, f, t, s, fun j i => (h i j).trans ?_⟩
  change _ = xor (t j) (xor (s i) (T (f i) (g j)))
  cases s i <;> cases t j <;> simp

theorem Built.trans {I J P Q P' Q' : Type} {x : I → J → Bool} {T : P → Q → Bool}
    {S : P' → Q' → Bool} (h : Built x T) (h' : Built T S) : Built x S := by
  obtain ⟨f, g, s, t, h⟩ := h
  obtain ⟨f', g', s', t', h'⟩ := h'
  refine ⟨f' ∘ f, g' ∘ g, fun i => xor (s i) (s' (f i)), fun j => xor (t j) (t' (g j)),
    fun i j => ?_⟩
  rw [h, h']
  change _ = xor (xor (s i) (s' (f i))) (xor (xor (t j) (t' (g j))) (S (f' (f i)) (g' (g j))))
  cases s i <;> cases s' (f i) <;> cases t j <;> cases t' (g j) <;> simp

theorem built_card {P Q : Type} [Fintype P] [Fintype Q] (T : P → Q → Bool) :
    #(univ.filter fun x : Rows m n => Built x T) ≤
      2^(m+n) * (Fintype.card P^m * Fintype.card Q^n) := by
  let F : ((Fin m → P) × (Fin n → Q)) × ((Fin m → Bool) × (Fin n → Bool)) → Rows m n :=
    fun z i j => xor (z.2.1 i) (xor (z.2.2 j) (T (z.1.1 i) (z.1.2 j)))
  have : (univ.filter fun x : Rows m n => Built x T) ⊆ univ.image F := fun x hx => by
    obtain ⟨f, g, s, t, h⟩ := (mem_filter.1 hx).2
    exact mem_image.2 ⟨((f, g), (s, t)), mem_univ _, (funext fun i => funext fun j => (h i j).symm)⟩
  refine (card_le_card this).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [pow_add, mul_comm]

/-- Different lines, of which every row and column of `x` is a copy, at the rank of `x`. -/
structure Reduced (x : Rows m n) (T : Fin a → Fin b → Bool) : Prop where
  rows : Distinct T
  cols : Distinct (tr T)
  rank : (mat T).rank = (mat x).rank
  built : Built x T

theorem Reduced.tr {x : Rows m n} {T : Fin a → Fin b → Bool} (h : Reduced x T) :
    Reduced (tr x) (tr T) :=
  ⟨h.cols, h.rows, by rw [rank_tr, rank_tr, h.rank], h.built.tr⟩

theorem exists_reduced (x : Rows m n) :
    ∃ (a b : ℕ) (T : Fin a → Fin b → Bool), Reduced x T := by
  obtain ⟨f, s, V, hf, hV, e, -⟩ := exists_build x
  obtain ⟨g, t, W, hg, hW, e', -⟩ := exists_build (tr V)
  refine ⟨_, _, tr W, ?_, hW, ?_, f, g, s, t, fun i j => ?_⟩
  · intro p q h
    refine hV _ _ ?_
    have := (col_same hg t W p q).2 h
    rw [← e'] at this
    exact this
  · rw [rank_tr, ← rank_build hg t W, ← e', rank_tr]
    conv_rhs => rw [e, rank_build hf]
  · have h1 := congrFun (congrFun e i) j
    have h2 := congrFun (congrFun e' j) (f i)
    change x i j = xor (s i) (V (f i) j) at h1
    change V (f i) j = xor (t j) (W (g j) (f i)) at h2
    rw [h1, h2]
    rfl

/-- Lines of one table, up to sign, number at most half of the sign vectors in their span. -/
theorem size_le {T : Fin a → Fin b → Bool} (rows : Distinct T) (hb : 0 < b) :
    2 * a ≤ 2^(mat T).rank := by
  rw [rank_rows]
  refine le_trans ?_ (section_card _)
  let f : Bool × Fin a → Col b := fun z k => xor z.1 (T z.2 k)
  have inj : Function.Injective f := by
    rintro ⟨t, i⟩ ⟨t', i'⟩ h
    have h1 (j) : xor t (T i j) = xor t' (T i' j) := congrFun h j
    have ii : i = i' := rows _ _ (same_iff.2 ⟨xor t t', fun j => by
      have := h1 j
      revert this
      cases t <;> cases t' <;> cases T i j <;> cases T i' j <;> decide⟩)
    subst ii
    have : t = t' := by simpa using h1 ⟨0, hb⟩
    rw [this]
  have c : #(univ.image f) = 2 * a := by rw [card_image_of_injective _ inj]; simp
  rw [← c]
  refine card_le_card fun v hv => ?_
  obtain ⟨z, -, rfl⟩ := mem_image.1 hv
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  change vec (fun k => xor z.1 (T z.2 k)) ∈ _
  rw [sg_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z.2, rfl⟩)

theorem addRow_eq (T : Fin a → Fin b → Bool) (v : Fin b → Bool) :
    (addRow (mat T) (vec v)).rank = (mat (Fin.cons (α := fun _ => Fin b → Bool) v T)).rank := by
  have e : Set.range (addRow (mat T) (vec v)).row =
      Set.range fun i => vec (Fin.cons (α := fun _ => Fin b → Bool) v T i) := ?_
  · rw [rank_rows, ← Matrix.finrank_span_range_row, e]
  ext z
  constructor
  · rintro ⟨i | i, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨i.succ, rfl⟩
  · rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => exact ⟨none, rfl⟩
    | succ i => exact ⟨some i, rfl⟩

/-- A row that is missing can be adjoined. -/
theorem adjoin {x : Rows m n} {T : Fin a → Fin b → Bool} (h : Reduced x T)
    (no : ¬ SignRows (mat T)) : ∃ T' : Fin (a+1) → Fin b → Bool, Reduced x T' := by
  have dis : ∀ i j, (mat T).row i = (mat T).row j ∨ (mat T).row i = -(mat T).row j → i = j := by
    intro i j e
    refine h.rows _ _ (pair_eq.1 ?_)
    rcases e with e | e
    · exact congrArg pair e
    · change vec (T i) = -vec (T j) at e
      rw [e, pair, pair, neg_neg, Set.pair_comm]
  unfold SignRows at no
  rw [not_and] at no
  have no := no dis
  push Not at no
  obtain ⟨v, sv, rk, new⟩ := no
  let u : Fin b → Bool := fun j => bitOf (v j)
  have hu : vec u = v := funext fun j => sg_bitOf (sv j)
  rw [← hu, addRow_eq] at rk
  have new' (i) : ¬ Same (T i) u := by
    rintro (e | e)
    · exact (new i).1 (by rw [← hu, ← e]; rfl)
    · exact (new i).2 (by rw [← hu, ← vec_not, ← e]; rfl)
  refine ⟨Fin.cons (α := fun _ => Fin b → Bool) u T, ⟨fun i j => ?_, fun i j e => ?_, ?_, ?_⟩⟩
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact fun _ => rfl
      | succ j => exact fun e => absurd e.symm (new' j)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact fun e => absurd e (new' i)
      | succ j => exact fun e => congrArg _ (h.rows i j e)
  · refine h.cols _ _ ?_
    obtain ⟨t, e⟩ := same_iff.1 e
    exact same_iff.2 ⟨t, fun i => e i.succ⟩
  · rw [rk, h.rank]
  · obtain ⟨f, g, s, t, e⟩ := h.built
    exact ⟨fun i => (f i).succ, g, s, t, e⟩

theorem exists_complete (x : Rows m n) (hm : 0 < m) (hn : 0 < n) :
    ∃ (a b : ℕ) (T : Fin a → Fin b → Bool), Reduced x T ∧ SignRows (mat T) ∧
      SignRows (mat T).transpose := by
  let K : ℕ → Prop := fun N => ∃ (a b : ℕ) (T : Fin a → Fin b → Bool), Reduced x T ∧ a + b = N
  have pos {a b : ℕ} {T : Fin a → Fin b → Bool} (h : Reduced x T) : 0 < a ∧ 0 < b := by
    obtain ⟨f, g, -⟩ := h.built
    exact ⟨(f ⟨0, hm⟩).pos, (g ⟨0, hn⟩).pos⟩
  have bd : ∀ N, K N → N ≤ 2^((mat x).rank + 1) := by
    rintro N ⟨a, b, T, h, rfl⟩
    have h1 := size_le h.rows (pos h).2
    have h2 := size_le h.cols (pos h).1
    rw [rank_tr] at h2
    rw [h.rank] at h1 h2
    rw [pow_succ]
    omega
  obtain ⟨a, b, T, h⟩ := exists_reduced x
  have k0 : K (a + b) := ⟨a, b, T, h, rfl⟩
  have g := Nat.findGreatest_spec (P := K) (bd _ k0) k0
  obtain ⟨a, b, T, h, e⟩ := g
  refine ⟨a, b, T, h, ?_, ?_⟩
  · by_contra no
    obtain ⟨T', h'⟩ := adjoin h no
    have k : K (a + 1 + b) := ⟨_, _, T', h', rfl⟩
    have := Nat.le_findGreatest (bd _ k) k
    omega
  · by_contra no
    rw [← mat_tr] at no
    obtain ⟨T', h'⟩ := adjoin h.tr no
    have k : K (a + (b + 1)) := ⟨_, _, _, h'.tr, rfl⟩
    have := Nat.le_findGreatest (bd _ k) k
    omega

theorem rank_pos {x : Rows m n} (hm : 0 < m) (hn : 0 < n) : 1 ≤ (mat x).rank := by
  by_contra h
  have h := Nat.lt_one_iff.1 (not_le.1 h)
  rw [rank_rows, Submodule.finrank_eq_zero] at h
  have : vec (x ⟨0, hm⟩) ∈ (⊥ : Submodule ℝ (Fin n → ℝ)) := h ▸ Submodule.subset_span ⟨_, rfl⟩
  exact sg_ne _ (congrFun ((Submodule.mem_bot ℝ).1 this) ⟨0, hn⟩)

/-- Arrays whose complete tables have a bounded weight. -/
theorem class_sum (hm : 0 < m) (hn : 0 < n) (hr : 1 ≤ r) (K : ℕ) (X : Finset (Rows m n))
    (hX : ∀ x ∈ X, (mat x).rank ≤ r)
    (hK : ∀ x ∈ X, ∃ (a b : ℕ) (T : Fin a → Fin b → Bool), Reduced x T ∧ SignRows (mat T) ∧
      SignRows (mat T).transpose ∧ a^m * b^n ≤ K) :
    #X ≤ 2^(4 * r^2 * Nat.clog 2 (2*r)) * (2^(m+n) * K) := by
  obtain ⟨fin, bound⟩ := FiniteMath.Verification.ProductComplete.all_ranks hr
  have eqv := FiniteMath.Verification.ProductComplete.relations.2
  let S := FiniteMath.Verification.ProductComplete.signs
  -- the arrays of one class
  let G : Set Table → Finset (Rows m n) := fun c =>
    if h : ∃ t ∈ c, t.a^m * t.b^n ≤ K then
      univ.filter fun x => Built x fun i j => bitOf (h.choose.entry i j) else ∅
  have hG (c) : #(G c) ≤ 2^(m+n) * K := by
    by_cases h : ∃ t ∈ c, t.a^m * t.b^n ≤ K
    · have e : G c = univ.filter fun x => Built x fun i j => bitOf (h.choose.entry i j) :=
        dite_eq_left h
      rw [e]
      refine (built_card _).trans (Nat.mul_le_mul_left _ ?_)
      rw [Fintype.card_fin, Fintype.card_fin]
      exact h.choose_spec.2
    · have e : G c = ∅ := dite_eq_right h
      rw [e, card_empty]
      exact Nat.zero_le _
  let Cl : ℕ → Finset (Set Table) := fun j =>
    if h : (classes SignPermuted (S j)).Finite then h.toFinset else ∅
  have cCl (j) (hj : j ∈ Icc 1 r) : #(Cl j) = signCount j := by
    have e : Cl j = (fin j hj).toFinset := dite_eq_left (fin j hj)
    rw [e]
    exact (Set.ncard_eq_toFinset_card _ (fin j hj)).symm
  have cov : X ⊆ (Icc 1 r).biUnion fun j => (Cl j).biUnion G := by
    intro x hx
    obtain ⟨a, b, T, red, R, C, le⟩ := hK x hx
    have hj : (mat x).rank ∈ Icc 1 r := mem_Icc.2 ⟨rank_pos hm hn, hX x hx⟩
    let t : Table := ⟨a, b, mat T⟩
    have ht : t ∈ S (mat x).rank := ⟨red.rank, mat_signs T, R, C⟩
    let c : Set Table := {t' ∈ S (mat x).rank | SignPermuted t t'}
    have hc : c ∈ Cl (mat x).rank := by
      have e : Cl (mat x).rank = (fin _ hj).toFinset := dite_eq_left (fin _ hj)
      rw [e, Set.Finite.mem_toFinset]
      exact ⟨t, ht, rfl⟩
    refine mem_biUnion.2 ⟨_, hj, mem_biUnion.2 ⟨c, hc, ?_⟩⟩
    have h : ∃ t ∈ c, t.a^m * t.b^n ≤ K := ⟨t, ⟨ht, eqv.refl t⟩, le⟩
    have e : G c = univ.filter fun x => Built x fun i j => bitOf (h.choose.entry i j) :=
      dite_eq_left h
    rw [e]
    refine mem_filter.2 ⟨mem_univ _, red.built.trans ?_⟩
    obtain ⟨e, f, s, u, hs, hu, eq⟩ := h.choose_spec.1.2
    have sg' := h.choose_spec.1.1.2.1
    refine ⟨e, f, fun i => bitOf (s i), fun j => bitOf (u j), fun i j => sg_inj ?_⟩
    rw [sg_xor, sg_xor, sg_bitOf (hs i), sg_bitOf (hu j), sg_bitOf (sg' _ _), ← mul_assoc]
    exact eq i j
  calc #X ≤ ∑ j ∈ Icc 1 r, ∑ c ∈ Cl j, #(G c) :=
        (card_le_card cov).trans (card_biUnion_le.trans (sum_le_sum fun j _ => card_biUnion_le))
    _ ≤ ∑ j ∈ Icc 1 r, signCount j * (2^(m+n) * K) := by
        refine sum_le_sum fun j hj => ?_
        rw [← cCl j hj, ← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun c _ => hG c
    _ = (∑ j ∈ Icc 1 r, signCount j) * (2^(m+n) * K) := (sum_mul _ _ _).symm
    _ ≤ _ := by
        refine Nat.mul_le_mul_right _ (le_trans ?_ bound)
        exact sum_le_sum fun j _ => by omega

end CorankLow
