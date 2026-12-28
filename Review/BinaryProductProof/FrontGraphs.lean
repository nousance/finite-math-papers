module

public import Review.BinaryProductProof.FrontPairs

@[expose] public section

/-! # Numbers of cliques and stable sets

The pair of these numbers lies below `F_m` for every graph with `m` vertices, and in `F_m` only
for threshold graphs. The proof moves the edges of one vertex to another one as long as this
is possible. Neither number decreases, and at the end the neighbourhoods are nested. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

variable {V : Type}

/-! ## Cliques inside a set -/

theorem mem_cl {G : SimpleGraph V} {S K : Finset V} :
    K ∈ S.powerset.filter (fun K : Finset V => G.IsClique (K : Set V)) ↔
      K ⊆ S ∧ G.IsClique (K : Set V) := by
  rw [Finset.mem_filter, Finset.mem_powerset]

/-- The numbers in the statement files. -/
theorem cl_cliques [Fintype V] (G : SimpleGraph V) :
    {C : Set V | G.IsClique C}.ncard = cl G Finset.univ := by
  rw [cl, ← ncard_coe_finset, ← ncard_image_of_injective _ (Finset.coe_injective (α := V))]
  congr 1
  ext C
  simp only [mem_image, Finset.mem_coe, mem_cl, mem_ofPred_eq]
  exact ⟨fun h => ⟨C.toFinset, ⟨Finset.subset_univ _, by simpa using h⟩, by simp⟩,
    by rintro ⟨S, h, rfl⟩; exact h.2⟩

theorem cl_stable [Fintype V] (G : SimpleGraph V) :
    {S : Set V | G.IsIndepSet S}.ncard = cl Gᶜ Finset.univ := by
  rw [← cl_cliques]; simp only [SimpleGraph.isClique_compl]

theorem cl_empty (G : SimpleGraph V) : cl G ∅ = 1 := by
  rw [cl, Finset.powerset_empty, Finset.filter_true_of_mem, Finset.card_singleton]
  simp

theorem cl_pos (G : SimpleGraph V) (S : Finset V) : 0 < cl G S :=
  Finset.card_pos.2 ⟨∅, mem_cl.2 ⟨Finset.empty_subset _, by simp⟩⟩

theorem cl_vertex (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∉ S) :
    cl G (insert v S) = cl G S + cl G (S.filter (G.Adj v)) := by
  have split : (insert v S).powerset.filter (fun K : Finset V => G.IsClique (K : Set V)) =
      S.powerset.filter (fun K : Finset V => G.IsClique (K : Set V)) ∪
        ((S.filter (G.Adj v)).powerset.filter
          (fun K : Finset V => G.IsClique (K : Set V))).image (insert v) := by
    ext K
    rw [Finset.mem_union, Finset.mem_image, mem_cl, mem_cl]
    constructor
    · rintro ⟨sub, c⟩
      by_cases mem : v ∈ K
      · refine .inr ⟨K.erase v, mem_cl.2 ⟨fun a ha => ?_, ?_⟩, Finset.insert_erase mem⟩
        · obtain ⟨ne, ha⟩ := Finset.mem_erase.1 ha
          exact Finset.mem_filter.2 ⟨(Finset.mem_insert.1 (sub ha)).resolve_left ne,
            c mem ha (Ne.symm ne)⟩
        · exact c.subset (by exact_mod_cast Finset.erase_subset _ _)
      · exact .inl ⟨fun a ha => (Finset.mem_insert.1 (sub ha)).resolve_left
          fun e => mem (e ▸ ha), c⟩
    · rintro (⟨sub, c⟩ | ⟨L, hL, rfl⟩)
      · exact ⟨sub.trans (Finset.subset_insert _ _), c⟩
      · obtain ⟨sub, c⟩ := mem_cl.1 hL
        refine ⟨Finset.insert_subset_insert _ (sub.trans (Finset.filter_subset _ _)), ?_⟩
        rw [Finset.coe_insert]
        exact SimpleGraph.isClique_insert.2 ⟨c, fun b hb _ => (Finset.mem_filter.1 (sub hb)).2⟩
  have out : ∀ L ∈ (S.filter (G.Adj v)).powerset.filter
      (fun K : Finset V => G.IsClique (K : Set V)), v ∉ L := fun L hL mem =>
    hv (Finset.mem_filter.1 ((mem_cl.1 hL).1 mem)).1
  rw [cl, split, Finset.card_union_of_disjoint, Finset.card_image_of_injOn]
  · rfl
  · intro K hK L hL e
    rw [← Finset.erase_insert (out K hK), ← Finset.erase_insert (out L hL)]
    exact congrArg (fun M => M.erase v) e
  · rw [Finset.disjoint_left]
    intro K hK h
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.1 h
    exact hv ((mem_cl.1 hK).1 (Finset.mem_insert_self _ _))

theorem cl_join (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∉ S)
    (h : ∀ w ∈ S, G.Adj v w) : cl G (insert v S) = 2 * cl G S := by
  rw [cl_vertex G hv, Finset.filter_true_of_mem h, two_mul]

theorem cl_apart (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∉ S)
    (h : ∀ w ∈ S, ¬ G.Adj v w) : cl G (insert v S) = cl G S + 1 := by
  rw [cl_vertex G hv, Finset.filter_false_of_mem h, cl_empty]

theorem cl_mono {G H : SimpleGraph V} {S T : Finset V} (h : S ⊆ T)
    (le : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → H.Adj v w) : cl G S ≤ cl H T := by
  refine Finset.card_le_card fun K hK => ?_
  obtain ⟨sub, c⟩ := mem_cl.1 hK
  exact mem_cl.2 ⟨sub.trans h, fun v hv w hw ne => le v (sub hv) w (sub hw) (c hv hw ne)⟩

theorem cl_congr {G H : SimpleGraph V} {S : Finset V}
    (h : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w ↔ H.Adj v w) : cl G S = cl H S :=
  le_antisymm (cl_mono subset_rfl fun v hv w hw => (h v hv w hw).1)
    (cl_mono subset_rfl fun v hv w hw => (h v hv w hw).2)

theorem cl_union (G : SimpleGraph V) (S T : Finset V) :
    cl G S + cl G T = cl G (S ∩ T) + ((S ∪ T).powerset.filter fun K : Finset V =>
      G.IsClique (K : Set V) ∧ (K ⊆ S ∨ K ⊆ T)).card := by
  rw [cl, cl, ← Finset.card_union_add_card_inter, add_comm]
  congr 2
  · ext K
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
    tauto
  · ext K
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro (⟨h, c⟩ | ⟨h, c⟩)
      · exact ⟨h.trans Finset.subset_union_left, c, .inl h⟩
      · exact ⟨h.trans Finset.subset_union_right, c, .inr h⟩
    · rintro ⟨_, c, h | h⟩
      · exact .inl ⟨h, c⟩
      · exact .inr ⟨h, c⟩

theorem cl_super (G : SimpleGraph V) (S T : Finset V) :
    cl G S + cl G T ≤ cl G (S ∩ T) + cl G (S ∪ T) := by
  rw [cl_union]
  refine Nat.add_le_add_left (Finset.card_le_card fun K hK => ?_) _
  obtain ⟨sub, c, _⟩ := Finset.mem_filter.1 hK
  exact Finset.mem_filter.2 ⟨sub, c⟩

/-- The inequality is strict if some clique lies in the union and in neither set. -/
theorem cl_strict (G : SimpleGraph V) {S T K : Finset V} (c : G.IsClique (K : Set V))
    (sub : K ⊆ S ∪ T) (hS : ¬ K ⊆ S) (hT : ¬ K ⊆ T) :
    cl G S + cl G T < cl G (S ∩ T) + cl G (S ∪ T) := by
  rw [cl_union]
  refine Nat.add_lt_add_left (Finset.card_lt_card ⟨fun K hK => ?_, fun h => ?_⟩) _
  · obtain ⟨sub, c, _⟩ := Finset.mem_filter.1 hK
    exact Finset.mem_filter.2 ⟨sub, c⟩
  · have := (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 sub, c⟩))).2.2
    exact this.elim hS hT

/-- The cliques of an induced subgraph. -/
theorem cl_map {W : Type} (G : SimpleGraph W) (f : V ↪ W) (S : Finset V) :
    cl G (S.map f) = cl (G.comap f) S := by
  symm
  refine Finset.card_bij (fun K _ => K.map f) (fun K hK => ?_)
    (fun K _ L _ e => Finset.map_injective f e) fun K hK => ?_
  · obtain ⟨sub, c⟩ := mem_cl.1 hK
    refine mem_cl.2 ⟨Finset.map_subset_map.2 sub, ?_⟩
    intro a ha b hb ne
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
    exact c hv hw fun e => ne (by rw [e])
  · obtain ⟨sub, c⟩ := mem_cl.1 hK
    obtain ⟨L, hL, rfl⟩ := Finset.subset_map_iff.1 sub
    refine ⟨L, mem_cl.2 ⟨hL, fun v hv w hw ne => ?_⟩, rfl⟩
    exact c (Finset.mem_coe.2 (Finset.mem_map_of_mem f hv))
      (Finset.mem_coe.2 (Finset.mem_map_of_mem f hw)) (f.injective.ne ne)

/-! ## Moving the edges of one vertex to another -/

/-- The neighbours of `u` that are not adjacent to `w` become neighbours of `w` instead. -/
structure Compress (G H : SimpleGraph V) (u w : V) : Prop where
  ne : u ≠ w
  pair : H.Adj u w ↔ G.Adj u w
  rest : ∀ a b, a ≠ u → a ≠ w → b ≠ u → b ≠ w → (H.Adj a b ↔ G.Adj a b)
  low : ∀ v, v ≠ u → v ≠ w → (H.Adj u v ↔ G.Adj u v ∧ G.Adj w v)
  high : ∀ v, v ≠ u → v ≠ w → (H.Adj w v ↔ G.Adj u v ∨ G.Adj w v)

theorem Compress.compl {G H : SimpleGraph V} {u w : V} (c : Compress G H u w) :
    Compress Gᶜ Hᶜ w u where
  ne := c.ne.symm
  pair := by simp only [SimpleGraph.compl_adj, G.adj_comm w u, H.adj_comm w u, c.pair]
  rest a b h1 h2 h3 h4 := by simp only [SimpleGraph.compl_adj, c.rest a b h2 h1 h4 h3]
  low v h1 h2 := by
    simp only [SimpleGraph.compl_adj, c.high v h2 h1]
    have := h1.symm; have := h2.symm; tauto
  high v h1 h2 := by
    simp only [SimpleGraph.compl_adj, c.low v h2 h1]
    have := h1.symm; have := h2.symm; tauto

theorem Compress.exists (G : SimpleGraph V) {u w : V} (ne : u ≠ w) : ∃ H, Compress G H u w := by
  let s := Equiv.swap u w
  refine ⟨{
    Adj := fun a b => (G.Adj a b ∧ G.Adj (s a) (s b)) ∨
      ((a = w ∨ b = w) ∧ (G.Adj a b ∨ G.Adj (s a) (s b)))
    symm := ⟨fun a b h => by
      simp only [G.adj_comm b a, G.adj_comm (s b) (s a), or_comm (a := b = w)]; exact h⟩
    loopless := ⟨fun a h => by simp at h⟩ }, ne, ?_, ?_, ?_, ?_⟩
  · simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right, G.adj_comm w u]; tauto
  · intro a b h1 h2 h3 h4
    simp only [s, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]; tauto
  · intro v h1 h2
    simp only [s, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left]; tauto
  · intro v h1 h2
    simp only [s, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_right]; tauto

/-- The cliques sorted by two vertices. -/
theorem cl_pair (G : SimpleGraph V) {u w : V} (ne : u ≠ w) {O : Finset V} (hu : u ∉ O)
    (hw : w ∉ O) : cl G (insert u (insert w O)) =
      cl G O + (cl G (O.filter (G.Adj u)) + cl G (O.filter (G.Adj w))) +
        if G.Adj u w then cl G (O.filter (G.Adj u) ∩ O.filter (G.Adj w)) else 0 := by
  rw [cl_vertex G (by simp [ne, hu]), cl_vertex G hw, Finset.filter_insert]
  split_ifs with h
  · rw [cl_vertex G (by simp [hw]), Finset.filter_filter, ← Finset.filter_and]; ring
  · ring

variable [Fintype V]

theorem Compress.sum {G H : SimpleGraph V} {u w : V} (c : Compress G H u w) :
    ∃ S T : Finset V, S = ((Finset.univ.erase u).erase w).filter (G.Adj u) ∧
      T = ((Finset.univ.erase u).erase w).filter (G.Adj w) ∧
      cl H Finset.univ + (cl G S + cl G T) =
        cl G Finset.univ + (cl G (S ∩ T) + cl G (S ∪ T)) := by
  set O := (Finset.univ.erase u).erase w with hO
  have mem : ∀ {v}, v ∈ O ↔ v ≠ u ∧ v ≠ w := by simp [hO, and_comm]
  have all : (Finset.univ : Finset V) = insert u (insert w O) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_insert, mem, true_iff]; tauto
  have hu : u ∉ O := by simp [mem]
  have hw : w ∉ O := by simp [mem]
  have same : ∀ S ⊆ O, cl H S = cl G S := fun S sub => cl_congr fun a ha b hb =>
    c.rest a b (mem.1 (sub ha)).1 (mem.1 (sub ha)).2 (mem.1 (sub hb)).1 (mem.1 (sub hb)).2
  have low : O.filter (H.Adj u) = O.filter (G.Adj u) ∩ O.filter (G.Adj w) := by
    rw [← Finset.filter_and]
    exact Finset.filter_congr fun v hv => c.low v (mem.1 hv).1 (mem.1 hv).2
  have high : O.filter (H.Adj w) = O.filter (G.Adj u) ∪ O.filter (G.Adj w) := by
    rw [← Finset.filter_or]
    exact Finset.filter_congr fun v hv => c.high v (mem.1 hv).1 (mem.1 hv).2
  refine ⟨_, _, rfl, rfl, ?_⟩
  have sub : ∀ x, O.filter (G.Adj x) ⊆ O := fun x => Finset.filter_subset _ _
  have both : O.filter (G.Adj u) ∩ O.filter (G.Adj w) ∩ (O.filter (G.Adj u) ∪ O.filter (G.Adj w)) =
      O.filter (G.Adj u) ∩ O.filter (G.Adj w) :=
    Finset.inter_eq_left.2 (Finset.inter_subset_left.trans Finset.subset_union_left)
  rw [all, cl_pair H c.ne hu hw, cl_pair G c.ne hu hw, low, high, both, same O subset_rfl,
    same _ (Finset.inter_subset_left.trans (sub u)), same _ (Finset.union_subset (sub u) (sub w))]
  simp only [c.pair]
  ring

/-- (compress), l. 655: neither number decreases. -/
theorem Compress.le {G H : SimpleGraph V} {u w : V} (c : Compress G H u w) :
    cl G Finset.univ ≤ cl H Finset.univ := by
  obtain ⟨S, T, _, _, h⟩ := c.sum
  have := cl_super G S T
  omega

theorem Compress.lt {G H : SimpleGraph V} {u w p q : V} (c : Compress G H u w)
    (up : G.Adj u p) (wp : ¬ G.Adj w p) (wq : G.Adj w q) (uq : ¬ G.Adj u q) (pw : p ≠ w)
    (qu : q ≠ u) (pq : G.Adj p q) : cl G Finset.univ < cl H Finset.univ := by
  obtain ⟨S, T, hS, hT, h⟩ := c.sum
  have pS : p ∈ S := by simp [hS, up, pw, up.ne']
  have qT : q ∈ T := by simp [hT, wq, qu, wq.ne']
  have := cl_strict G (S := S) (T := T) (K := {p, q})
    (by rw [Finset.coe_pair]; exact SimpleGraph.isClique_pair.2 fun _ => pq)
    (by simp [Finset.insert_subset_iff, pS, qT])
    (fun sub => uq (by have := sub (show q ∈ _ by simp); simp [hS] at this; tauto))
    (fun sub => wp (by have := sub (show p ∈ _ by simp); simp [hT] at this; tauto))
  omega

/-! ## Nested graphs -/

/-- Of two neighbourhoods one contains the other, apart from the two vertices. -/
def Nested (G : SimpleGraph V) : Prop :=
  ∀ u w, (∀ v, v ≠ w → G.Adj u v → G.Adj w v) ∨ ∀ v, v ≠ u → G.Adj w v → G.Adj u v

/-- If the graph is not nested, then one of the numbers can be increased. -/
theorem improve {G : SimpleGraph V} (h : ¬ Nested G) : ∃ H : SimpleGraph V,
    cl G Finset.univ ≤ cl H Finset.univ ∧ cl Gᶜ Finset.univ ≤ cl Hᶜ Finset.univ ∧
    cl G Finset.univ + cl Gᶜ Finset.univ < cl H Finset.univ + cl Hᶜ Finset.univ := by
  simp only [Nested, not_forall, not_or] at h
  obtain ⟨u, w, ⟨p, pw, up, wp⟩, ⟨q, qu, wq, uq⟩⟩ := h
  have ne : u ≠ w := by rintro rfl; exact wp up
  obtain ⟨H, c⟩ := Compress.exists G ne
  have h1 := c.le
  have h2 := c.compl.le
  refine ⟨H, h1, h2, ?_⟩
  by_cases pq : G.Adj p q
  · have := c.lt up wp wq uq pw qu pq
    omega
  · have pq' : p ≠ q := by rintro rfl; exact uq up
    have := c.compl.lt (p := p) (q := q) ⟨pw.symm, wp⟩ (fun h => h.2 up) ⟨qu.symm, uq⟩
      (fun h => h.2 wq) up.ne' wq.ne' ⟨pq', pq⟩
    omega

/-- A nested graph has an isolated or a universal vertex, also inside any set. -/
theorem Nested.vertex {G : SimpleGraph V} (h : Nested G) {S : Finset V} (ne : S.Nonempty) :
    ∃ v ∈ S, (∀ w ∈ S, w ≠ v → G.Adj w v) ∨ ∀ w ∈ S, ¬ G.Adj w v := by
  obtain ⟨u, hu, max⟩ := S.exists_max_image (fun v => (S.filter (G.Adj v)).card) ne
  by_contra con
  push Not at con
  obtain ⟨⟨w, hw, wu, nwu⟩, -⟩ := con u hu
  obtain ⟨-, t, ht, tw⟩ := con w hw
  have ut : G.Adj u t := by
    by_contra nut
    have tu : t ≠ u := by rintro rfl; exact nwu tw.symm
    have sub := (h u w).resolve_right fun c => nut (c t tu tw.symm)
    refine absurd (max w hw) (not_le.2 (Finset.card_lt_card ⟨fun v hv => ?_, fun c => ?_⟩))
    · obtain ⟨hv, uv⟩ := Finset.mem_filter.1 hv
      exact Finset.mem_filter.2 ⟨hv, sub v (by rintro rfl; exact nwu uv.symm) uv⟩
    · exact nut (Finset.mem_filter.1 (c (Finset.mem_filter.2 ⟨ht, tw.symm⟩))).2
  have sub := (h u t).resolve_right fun c => nwu (c w wu tw).symm
  have key : insert u (insert w ((S.filter (G.Adj u)).erase t)) ⊆ S.filter (G.Adj t) := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact Finset.mem_filter.2 ⟨hu, ut.symm⟩
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact Finset.mem_filter.2 ⟨hw, tw⟩
    obtain ⟨vt, hv⟩ := Finset.mem_erase.1 hv
    obtain ⟨hv, uv⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_filter.2 ⟨hv, sub v vt uv⟩
  have count := Finset.card_le_card key
  rw [Finset.card_insert_of_notMem (by simp [wu.symm]),
    Finset.card_insert_of_notMem (by simp [G.adj_comm u w, nwu]),
    Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨ht, ut⟩)] at count
  have pos : 0 < (S.filter (G.Adj u)).card := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, ut⟩⟩
  have := max t ht
  omega

/-! ## Threshold graphs -/

/-- An order of the vertices is a function with different values. -/
theorem threshold_iff {G : SimpleGraph V} : Threshold G ↔ ∃ (e : V → ℕ) (U : Set V),
    Function.Injective e ∧ ∀ v w, e v < e w → (G.Adj v w ↔ w ∈ U) := by
  constructor
  · rintro ⟨e, U, h⟩
    exact ⟨fun v => e v, e ⁻¹' U, fun v w c => e.injective (Fin.ext c), fun v w lt => h v w lt⟩
  · rintro ⟨e, U, inj, h⟩
    let _ : LinearOrder V := LinearOrder.lift' e inj
    let o := Fintype.orderIsoFinOfCardEq V rfl
    refine ⟨o.symm.toEquiv, {i | o i ∈ U}, fun v w lt => ?_⟩
    have less : v < w := o.symm.lt_iff_lt.1 lt
    rw [h v w less]
    change w ∈ U ↔ o (o.symm w) ∈ U
    rw [o.apply_symm_apply]

theorem Nested.threshold {G : SimpleGraph V} (h : Nested G) : Threshold G := by
  have key : ∀ n, ∀ S : Finset V, S.card = n → ∃ (e : V → ℕ) (U : Set V),
      (∀ v ∈ S, e v < n) ∧ (S : Set V).InjOn e ∧
        ∀ v ∈ S, ∀ w ∈ S, e v < e w → (G.Adj v w ↔ w ∈ U) := by
    intro n
    induction n with
    | zero =>
      intro S hS
      rw [Finset.card_eq_zero] at hS
      subst hS
      exact ⟨fun _ => 0, ∅, by simp, by simp, by simp⟩
    | succ n ih =>
      intro S hS
      obtain ⟨v, hv, hyp⟩ := h.vertex (Finset.card_pos.1 (by omega : 0 < S.card))
      obtain ⟨e, U, low, inj, adj⟩ := ih (S.erase v) (by rw [Finset.card_erase_of_mem hv]; omega)
      have old : ∀ a ∈ S, a ≠ v → a ∈ S.erase v := fun a ha ne => Finset.mem_erase.2 ⟨ne, ha⟩
      refine ⟨Function.update e v n, if ∀ w ∈ S, w ≠ v → G.Adj w v then insert v U else U \ {v},
        fun a ha => ?_, fun a ha b hb e => ?_, fun a ha b hb lt => ?_⟩
      · by_cases av : a = v
        · simp [av]
        · rw [Function.update_of_ne av]; exact (low a (old a ha av)).trans (Nat.lt_succ_self _)
      · by_cases av : a = v <;> by_cases bv : b = v
        · rw [av, bv]
        · rw [av, Function.update_self, Function.update_of_ne bv] at e
          exact absurd (low b (old b hb bv)) (by omega)
        · rw [bv, Function.update_self, Function.update_of_ne av] at e
          exact absurd (low a (old a ha av)) (by omega)
        · rw [Function.update_of_ne av, Function.update_of_ne bv] at e
          exact inj (old a ha av) (old b hb bv) e
      · by_cases bv : b = v
        · subst bv
          have ab : a ≠ b := by rintro rfl; exact lt_irrefl _ lt
          split_ifs with all
          · simp [all a ha ab]
          · simp [(hyp.resolve_left all) a ha]
        · by_cases av : a = v
          · rw [av, Function.update_self, Function.update_of_ne bv] at lt
            exact absurd (low b (old b hb bv)) (by omega)
          · rw [Function.update_of_ne av, Function.update_of_ne bv] at lt
            rw [adj a (old a ha av) b (old b hb bv) lt]
            split_ifs <;> simp [bv]
  obtain ⟨e, U, _, inj, adj⟩ := key _ Finset.univ rfl
  exact threshold_iff.2 ⟨e, U, fun a b h => inj (by simp) (by simp) h, fun v w =>
    adj v (Finset.mem_univ _) w (Finset.mem_univ _)⟩

/-- The pair of a threshold graph is reached by steps, l. 653. -/
theorem Threshold.reach {G : SimpleGraph V} (t : Threshold G) :
    Reach (Fintype.card V) (cl G Finset.univ) (cl Gᶜ Finset.univ) := by
  obtain ⟨e, U, inj, h⟩ := threshold_iff.1 t
  rw [← Finset.card_univ]
  refine Finset.induction_on_max_value e (motive := fun S => Reach S.card (cl G S) (cl Gᶜ S))
    Finset.univ (by simpa only [cl_empty, Finset.card_empty] using Reach.zero) fun v S hv le ih => ?_
  have less : ∀ w ∈ S, e w < e v := fun w hw =>
    lt_of_le_of_ne (le w hw) (inj.ne (by rintro rfl; exact hv hw))
  rw [Finset.card_insert_of_notMem hv]
  by_cases mem : v ∈ U
  · have adj : ∀ w ∈ S, G.Adj v w := fun w hw => ((h w v (less w hw)).2 mem).symm
    rw [cl_join G hv adj, cl_apart Gᶜ hv fun w hw c => c.2 (adj w hw)]
    exact ih.double
  · have adj : ∀ w ∈ S, ¬ G.Adj v w := fun w hw c => mem ((h w v (less w hw)).1 c.symm)
    rw [cl_apart G hv adj, cl_join Gᶜ hv fun w hw => ⟨by rintro rfl; exact hv hw, adj w hw⟩]
    exact ih.succ

/-! ## Lemma 11 -/

theorem graph_below (G : SimpleGraph V) :
    Below (Fintype.card V) (cl G Finset.univ, cl Gᶜ Finset.univ) := by
  obtain ⟨H, ⟨h1, h2⟩, max⟩ := Set.exists_max_image
    {H : SimpleGraph V | cl G Finset.univ ≤ cl H Finset.univ ∧
      cl Gᶜ Finset.univ ≤ cl Hᶜ Finset.univ}
    (fun H => cl H Finset.univ + cl Hᶜ Finset.univ) (Set.toFinite _) ⟨G, le_rfl, le_rfl⟩
  have nested : Nested H := by
    by_contra c
    obtain ⟨H', h1', h2', lt⟩ := improve c
    exact absurd (max H' ⟨h1.trans h1', h2.trans h2'⟩) (not_le.2 lt)
  exact nested.threshold.reach.le_front.mono ⟨h1, h2⟩

theorem graph_threshold (G : SimpleGraph V)
    (h : (cl G Finset.univ, cl Gᶜ Finset.univ) ∈ front (Fintype.card V)) : Threshold G := by
  refine Nested.threshold ?_
  by_contra c
  obtain ⟨H, h1, h2, lt⟩ := improve c
  have := antichain h (Prod.mk_le_mk.2 ⟨h1, h2⟩) (graph_below H)
  obtain ⟨e1, e2⟩ := Prod.mk.inj this
  omega

/-! ## Every pair that steps reach -/

/-- Of two vertices the larger one decides whether they are adjacent. -/
def placed (U : Set ℕ) (m : ℕ) : SimpleGraph (Fin m) where
  Adj v w := v ≠ w ∧ max v.val w.val ∈ U
  symm := ⟨fun v w h => ⟨h.1.symm, by rw [max_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem placed_threshold (U : Set ℕ) (m : ℕ) : Threshold (placed U m) :=
  threshold_iff.2 ⟨Fin.val, {w | w.val ∈ U}, Fin.val_injective, fun v w lt => by
    change (v ≠ w ∧ max v.val w.val ∈ U) ↔ w.val ∈ U
    rw [max_eq_right lt.le]
    exact and_iff_right fun e => by rw [e] at lt; exact lt_irrefl _ lt⟩

theorem insert_univ {v : V} {S : Finset V} (h : ∀ w, w = v ∨ w ∈ S) :
    insert v S = Finset.univ :=
  Finset.eq_univ_iff_forall.2 fun w => Finset.mem_insert.2 (h w)

/-- One more vertex. -/
theorem placed_cl (U U' : Set ℕ) (m : ℕ) (same : ∀ i < m, i ∈ U' ↔ i ∈ U) :
    cl (placed U' (m+1)) Finset.univ = cl (placed U m) Finset.univ +
      if m ∈ U' then cl (placed U m) Finset.univ else 1 := by
  have old : (placed U' (m+1)).comap Fin.castSuccEmb = placed U m := by
    ext v w
    change (v.castSucc ≠ w.castSucc ∧ max v.val w.val ∈ U') ↔ v ≠ w ∧ max v.val w.val ∈ U
    rw [same _ (max_lt v.isLt w.isLt), (Fin.castSucc_injective m).ne_iff]
  have adj : ∀ v ∈ Finset.univ.map Fin.castSuccEmb, (placed U' (m+1)).Adj (Fin.last m) v ↔
      m ∈ U' := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hv
    change (Fin.last m ≠ i.castSucc ∧ max m i.val ∈ U') ↔ _
    rw [max_eq_left i.isLt.le]
    exact and_iff_right (Fin.castSucc_lt_last i).ne'
  have hv : Fin.last m ∉ Finset.univ.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  rw [← insert_univ (v := Fin.last m) (S := Finset.univ.map Fin.castSuccEmb) fun v =>
    (Fin.eq_castSucc_or_eq_last v).symm.imp id fun ⟨i, h⟩ => by simp [h]]
  split_ifs with h
  · rw [cl_join _ hv fun v hv => (adj v hv).2 h, cl_map, old, two_mul]
  · rw [cl_apart _ hv fun v hv c => h ((adj v hv).1 c), cl_map, old]

theorem placed_compl (U : Set ℕ) (m : ℕ) : (placed U m)ᶜ = placed Uᶜ m := by
  ext v w
  change (v ≠ w ∧ ¬ (v ≠ w ∧ max v.val w.val ∈ U)) ↔ v ≠ w ∧ max v.val w.val ∉ U
  tauto

/-- Every pair that steps reach is that of a threshold graph, l. 653. -/
theorem Reach.graph {m a b : ℕ} (h : Reach m a b) : ∃ G : SimpleGraph (Fin m), Threshold G ∧
    cl G Finset.univ = a ∧ cl Gᶜ Finset.univ = b := by
  suffices ∃ U : Set ℕ, cl (placed U m) Finset.univ = a ∧ cl (placed Uᶜ m) Finset.univ = b by
    obtain ⟨U, ha, hb⟩ := this
    exact ⟨placed U m, placed_threshold U m, ha, by rw [placed_compl, hb]⟩
  induction h with
  | zero => exact ⟨∅, by simp [Finset.univ_eq_empty, cl_empty], by
      simp [Finset.univ_eq_empty, cl_empty]⟩
  | @double m a b _ ih =>
    obtain ⟨U, ha, hb⟩ := ih
    refine ⟨insert m U, ?_, ?_⟩
    · rw [placed_cl U _ m fun i hi => by simp [hi.ne], ha, ite_eq_left (by simp), two_mul]
    · rw [placed_cl Uᶜ _ m fun i hi => by simp [hi.ne], hb, ite_eq_right (by simp)]
  | @succ m a b _ ih =>
    obtain ⟨U, ha, hb⟩ := ih
    refine ⟨U \ {m}, ?_, ?_⟩
    · rw [placed_cl U _ m fun i hi => by simp [hi.ne], ha, ite_eq_right (by simp)]
    · rw [placed_cl Uᶜ _ m fun i hi => by simp [hi.ne], hb, ite_eq_left (by simp), two_mul]

end SignProjection.Front
