module

public import Review.BinaryProductProof.FrontOrigins
public import Review.BinaryProductProof.SpanningLabels

@[expose] public section

/-! # Positions of the positive entries and the largest capacity -/

noncomputable section
namespace SignProjection.Support

open Set Module SignProjection.Front SignProjection.Spanning
open scoped Classical

variable {d i j k a b q : ℕ}

theorem reach_le {m a b : ℕ} (h : Reach m a b) : a ≤ 2^m ∧ b ≤ 2^m := by
  induction h with
  | zero => simp
  | @double m a b _ ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
  | @succ m a b _ ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega

theorem basic_finite (d i j : ℕ) :
    {M : Matrix (Fin i) (Fin j) ℝ | Basic M ∧ M.rank = d}.Finite :=
  (binary_finite i j).subset fun _ h => h.1.1

theorem basic_below {M : Matrix (Fin i) (Fin j) ℝ} (h : Basic M) : Below M.rank (i+1, j+1) :=
  (Parity.basic_sizes.1 ⟨M, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩).2.2

/-- The zero-one vectors in the column span. -/
def available (M : Matrix (Fin i) (Fin j) ℝ) : Set (Fin i → ℝ) :=
  {v | (∀ x, v x = 0 ∨ v x = 1) ∧ v ∈ Submodule.span ℝ (range M.col)}

theorem available_finite (M : Matrix (Fin i) (Fin j) ℝ) : (available M).Finite :=
  (vectors_finite i).subset fun _ h => h.1

theorem zero_available (M : Matrix (Fin i) (Fin j) ℝ) : 0 ∈ available M :=
  ⟨fun _ => .inl rfl, Submodule.zero_mem _⟩

theorem col_available {M : Matrix (Fin i) (Fin j) ℝ} (h : Basic M) (y : Fin j) :
    M.col y ∈ available M := ⟨fun x => h.1 x y, Submodule.subset_span ⟨y, rfl⟩⟩

/-- Add all available columns. -/
theorem saturate {M : Matrix (Fin i) (Fin j) ℝ} (h : Basic M) :
    ∃ N : Matrix (Fin i) (Fin (capacity M - 1)) ℝ, Basic N ∧
      Submodule.span ℝ (range N.col) = Submodule.span ℝ (range M.col) := by
  have fin := (available_finite M).subset (diff_subset (t := {0}))
  have card : (available M \ {0}).ncard = capacity M - 1 :=
    ncard_diff_singleton_of_mem (zero_available M)
  let e : Fin (capacity M - 1) ≃ (available M \ {0} : Set (Fin i → ℝ)) :=
    (finCongr (by rw [← card, Nat.card_coe_set_eq])).trans
      (have := fin.to_subtype; (Finite.equivFin _).symm)
  let N : Matrix (Fin i) (Fin (capacity M - 1)) ℝ := fun x y => (e y).val x
  have col (y) : N.col y = (e y).val := rfl
  have mem (y : Fin j) : ∃ z, N.col z = M.col y :=
    ⟨e.symm ⟨M.col y, col_available h y, h.2.2.2.2 y⟩, by rw [col, e.apply_symm_apply]⟩
  refine ⟨N, ⟨fun x y => (e y).property.1.1 x, fun x x' eq => h.2.1 (funext fun y => ?_),
    fun y y' eq => e.injective (Subtype.ext eq), fun x eq => h.2.2.2.1 x (funext fun y => ?_),
    fun y => (e y).property.2⟩, le_antisymm (Submodule.span_le.2 ?_)
      (Submodule.span_mono ?_)⟩
  · obtain ⟨z, hz⟩ := mem y
    have := congrFun eq z
    change N.col z x = N.col z x' at this
    rwa [hz] at this
  · obtain ⟨z, hz⟩ := mem y
    have := congrFun eq z
    change N.col z x = 0 at this
    rwa [hz] at this
  · rintro _ ⟨y, rfl⟩
    exact (e y).property.1.2
  · rintro _ ⟨y, rfl⟩
    exact mem y

theorem rank_span {M : Matrix (Fin i) (Fin j) ℝ} {N : Matrix (Fin i) (Fin k) ℝ}
    (h : Submodule.span ℝ (range N.col) = Submodule.span ℝ (range M.col)) : N.rank = M.rank := by
  rw [← Matrix.finrank_span_range_col, h, Matrix.finrank_span_range_col]

theorem capacity_span {M : Matrix (Fin i) (Fin j) ℝ} {N : Matrix (Fin i) (Fin k) ℝ}
    (h : Submodule.span ℝ (range N.col) = Submodule.span ℝ (range M.col)) :
    capacity N = capacity M := by unfold capacity; rw [h]

theorem capacity_below {M : Matrix (Fin i) (Fin j) ℝ} (h : Basic M) :
    Below M.rank (i+1, capacity M) := by
  obtain ⟨N, hN, eq⟩ := saturate h
  have := basic_below hN
  rwa [rank_span eq, Nat.sub_add_cancel (by have := capacity_ge h; omega)] at this

/-- Keep a basis and enough other columns. -/
theorem retain {N : Matrix (Fin i) (Fin j) ℝ} (h : Basic N) (lo : N.rank ≤ k) (hi : k ≤ j) :
    ∃ M : Matrix (Fin i) (Fin k) ℝ, Basic M ∧
      Submodule.span ℝ (range M.col) = Submodule.span ℝ (range N.col) := by
  obtain ⟨f, hf, span, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range N.col)
  choose g hg using hf
  have card : (Finset.univ.image g).card ≤ k := by
    refine (Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, Matrix.finrank_span_range_col]; exact lo
  obtain ⟨S, sub, -, cS⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (Finset.univ.image g)) card (by simpa using hi)
  let s := S.orderEmbOfFin cS
  let M : Matrix (Fin i) (Fin k) ℝ := N.submatrix id s
  have eq : Submodule.span ℝ (range M.col) = Submodule.span ℝ (range N.col) := by
    refine le_antisymm (Submodule.span_mono ?_) ?_
    · rintro _ ⟨y, rfl⟩; exact ⟨s y, rfl⟩
    · rw [← span]
      refine Submodule.span_mono ?_
      rintro _ ⟨y, rfl⟩
      have : g y ∈ range s := by
        rw [Finset.range_orderEmbOfFin]
        exact sub (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      obtain ⟨z, hz⟩ := this
      exact ⟨z, by rw [← hg y, ← hz]; rfl⟩
  -- rows that agree on the kept columns agree
  have ext {x x' : Fin i} (e : M.row x = M.row x') : N.row x = N.row x' := by
    funext y
    have key : ∀ v ∈ Submodule.span ℝ (range M.col), v x = v x' := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv => obtain ⟨z, rfl⟩ := hv; exact congrFun e z
      | zero => rfl
      | add u v _ _ a b => rw [Pi.add_apply, Pi.add_apply, a, b]
      | smul c v _ a => rw [Pi.smul_apply, Pi.smul_apply, a]
    exact key (N.col y) (eq ▸ Submodule.subset_span ⟨y, rfl⟩)
  have nz {x : Fin i} (e : M.row x = 0) : N.row x = 0 := by
    funext y
    have key : ∀ v ∈ Submodule.span ℝ (range M.col), v x = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv => obtain ⟨z, rfl⟩ := hv; exact congrFun e z
      | zero => rfl
      | add u v _ _ a b => rw [Pi.add_apply, a, b, add_zero]
      | smul c v _ a => rw [Pi.smul_apply, a, smul_zero]
    exact key (N.col y) (eq ▸ Submodule.subset_span ⟨y, rfl⟩)
  exact ⟨M, ⟨fun x y => h.1 _ _, fun x x' e => h.2.1 (ext e),
    fun y y' e => s.injective (h.2.2.1 e), fun x e => h.2.2.2.1 x (nz e),
    fun y => h.2.2.2.2 (s y)⟩, eq⟩

/-- The largest second entry beside a first entry that is at least `a`. -/
def bound (d a : ℕ) : ℕ := sSup {q | ∃ u, (u, q) ∈ front d ∧ a ≤ u}

theorem bound_greatest (h : a ≤ 2^d) : IsGreatest {q | ∃ u, (u, q) ∈ front d ∧ a ≤ u}
    (bound d a) := by
  have bdd : BddAbove {q | ∃ u, (u, q) ∈ front d ∧ a ≤ u} :=
    ⟨2^d, fun q ⟨u, hu, _⟩ => (reach_le (front_reach hu)).2⟩
  have ne : {q | ∃ u, (u, q) ∈ front d ∧ a ≤ u}.Nonempty := by
    have r : Reach d (2^d) (d+1) := by
      clear h bdd
      induction d with
      | zero => exact .zero
      | succ d ih => rw [pow_succ']; exact ih.double
    obtain ⟨⟨u, q⟩, hq, le⟩ := r.le_front
    exact ⟨q, u, hq, h.trans le.1⟩
  exact ⟨Nat.sSup_mem ne bdd, fun q hq => le_csSup bdd hq⟩

theorem below_iff_bound (hb : 1 ≤ b) : Below d (a, b) ↔ a ≤ 2^d ∧ b ≤ bound d a := by
  constructor
  · rintro ⟨⟨u, q⟩, hq, le⟩
    have l1 : a ≤ u := le.1
    have l2 : b ≤ q := le.2
    have hu : a ≤ 2^d := l1.trans (reach_le (front_reach hq)).1
    exact ⟨hu, l2.trans ((bound_greatest hu).2 ⟨u, hq, l1⟩)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨u, hu, le⟩ := (bound_greatest h1).1
    exact ⟨(u, bound d a), hu, le, h2⟩

theorem basics_pos : 0 < basics d i j ↔ d ≤ i ∧ d ≤ j ∧ Below d (i+1, j+1) := by
  rw [← Parity.basic_sizes, basics, ncard_pos (basic_finite d i j)]
  constructor
  · rintro ⟨M, h, r⟩
    exact ⟨M, r, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · rintro ⟨M, r, h⟩
    exact ⟨M, h, r⟩

theorem J_pos : 0 < J d a b q ↔
    ∃ M : Matrix (Fin (a-1)) (Fin (b-1)) ℝ, Basic M ∧ M.rank = d ∧ capacity M = q := by
  have fin : {M : Matrix (Fin (a-1)) (Fin (b-1)) ℝ | Basic M ∧ M.rank = d ∧ capacity M = q}.Finite :=
    (basic_finite d _ _).subset fun M (h : Basic M ∧ M.rank = d ∧ capacity M = q) => ⟨h.1, h.2.1⟩
  rw [J, ncard_pos fin]
  rfl

/-- The largest capacity. -/
theorem capacity_greatest (ha : 1 ≤ a) (hb : 1 ≤ b) (h : 0 < basics d (a-1) (b-1)) :
    IsGreatest {q | 0 < J d a b q} (bound d a) := by
  obtain ⟨da, db, le⟩ := basics_pos.1 h
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at le
  obtain ⟨hu, hB⟩ := (below_iff_bound hb).1 le
  have upper : ∀ q, 0 < J d a b q → q ≤ bound d a := by
    intro q hq
    obtain ⟨M, hM, r, rfl⟩ := J_pos.1 hq
    have c := capacity_below hM
    rw [r, Nat.sub_add_cancel ha] at c
    exact ((below_iff_bound (by have := capacity_ge hM; omega)).1 c).2
  refine ⟨?_, fun q hq => upper q hq⟩
  have big : 0 < basics d (a-1) (bound d a - 1) := basics_pos.2 ⟨da, by omega, by
    rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel (by omega)]
    exact (below_iff_bound (by omega)).2 ⟨hu, le_rfl⟩⟩
  obtain ⟨N, hN, r⟩ := (ncard_pos (basic_finite _ _ _)).1 big
  obtain ⟨M, hM, eq⟩ := retain hN (k := b-1) (by omega) (by omega)
  have pos : 0 < J d a b (capacity M) := J_pos.2 ⟨M, hM, by rw [rank_span eq, r], rfl⟩
  have lo := capacity_ge hN
  rw [← capacity_span eq] at lo
  have : capacity M = bound d a := le_antisymm (upper _ pos) (by omega)
  rw [← this]; exact pos

end SignProjection.Support
