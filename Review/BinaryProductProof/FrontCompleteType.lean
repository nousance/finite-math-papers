module

public import Review.BinaryProductProof.FrontCut

@[expose] public section

/-! # The type of a triangle

If there are as many points as cliques, then the number of cliques of each size is a difference of
dimensions of spaces of polynomials, and these spaces do not depend on the triangle. For a
threshold graph the alternating sum of these numbers shows whether there is an isolated vertex. So
all triangles agree in this. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

/-! ## The alternating number of cliques -/

section Graphs
variable {V : Type}

def cliqueSets (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  S.powerset.filter fun K : Finset V => G.IsClique (K : Set V)

theorem mem_cliqueSets {G : SimpleGraph V} {S K : Finset V} :
    K ∈ cliqueSets G S ↔ K ⊆ S ∧ G.IsClique (K : Set V) := mem_cl

/-- The sum of `(-1)^|K|` over the cliques inside a set. -/
def alt (G : SimpleGraph V) (S : Finset V) : ℤ := ∑ K ∈ cliqueSets G S, (-1)^K.card

theorem alt_vertex (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∉ S) :
    alt G (insert v S) = alt G S - alt G (S.filter (G.Adj v)) := by
  have split : cliqueSets G (insert v S) =
      cliqueSets G S ∪ (cliqueSets G (S.filter (G.Adj v))).image (insert v) := by
    ext K
    rw [Finset.mem_union, Finset.mem_image, mem_cliqueSets, mem_cliqueSets]
    constructor
    · rintro ⟨sub, c⟩
      by_cases mem : v ∈ K
      · refine .inr ⟨K.erase v, mem_cliqueSets.2 ⟨fun a ha => ?_, ?_⟩, Finset.insert_erase mem⟩
        · obtain ⟨ne, ha⟩ := Finset.mem_erase.1 ha
          exact Finset.mem_filter.2 ⟨(Finset.mem_insert.1 (sub ha)).resolve_left ne,
            c mem ha (Ne.symm ne)⟩
        · exact c.subset (by exact_mod_cast Finset.erase_subset _ _)
      · exact .inl ⟨fun a ha => (Finset.mem_insert.1 (sub ha)).resolve_left
          fun e => mem (e ▸ ha), c⟩
    · rintro (⟨sub, c⟩ | ⟨L, hL, rfl⟩)
      · exact ⟨sub.trans (Finset.subset_insert _ _), c⟩
      · obtain ⟨sub, c⟩ := mem_cliqueSets.1 hL
        refine ⟨Finset.insert_subset_insert _ (sub.trans (Finset.filter_subset _ _)), ?_⟩
        rw [Finset.coe_insert]
        exact SimpleGraph.isClique_insert.2 ⟨c, fun b hb _ => (Finset.mem_filter.1 (sub hb)).2⟩
  have out : ∀ L ∈ cliqueSets G (S.filter (G.Adj v)), v ∉ L := fun L hL mem =>
    hv (Finset.mem_filter.1 ((mem_cliqueSets.1 hL).1 mem)).1
  rw [alt, split, Finset.sum_union, Finset.sum_image, sub_eq_add_neg]
  · congr 1
    rw [alt, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun L hL => by
      rw [Finset.card_insert_of_notMem (out L hL), pow_succ]; ring
  · intro K hK L hL e
    rw [← Finset.erase_insert (out K hK), ← Finset.erase_insert (out L hL)]
    exact congrArg (fun M => M.erase v) e
  · rw [Finset.disjoint_left]
    intro K hK h
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.1 h
    exact hv ((mem_cliqueSets.1 hK).1 (Finset.mem_insert_self _ _))

theorem alt_empty (G : SimpleGraph V) : alt G ∅ = 1 := by
  have : cliqueSets G ∅ = {∅} := by
    ext K; rw [mem_cliqueSets, Finset.subset_empty, Finset.mem_singleton]
    exact and_iff_left_of_imp fun h => by rw [h]; simp
  rw [alt, this]; simp

/-- For a threshold graph with at least two vertices the sign of the sum shows whether there is an
isolated vertex. -/
theorem isolated_iff_alt [Fintype V] {G : SimpleGraph V} (t : Threshold G)
    (two : 2 ≤ Fintype.card V) : Isolated G ↔ alt G Finset.univ < 0 := by
  obtain ⟨e, U, inj, h⟩ := threshold_iff.1 t
  have step : ∀ (v : V) (S : Finset V), v ∉ S → (∀ w ∈ S, e w ≤ e v) →
      (v ∈ U → (∀ w ∈ S, G.Adj v w) ∧ alt G (insert v S) = 0) ∧
      (v ∉ U → (∀ w ∈ S, ¬ G.Adj v w) ∧ alt G (insert v S) = alt G S - 1) := by
    intro v S hv le
    have less : ∀ w ∈ S, e w < e v := fun w hw =>
      lt_of_le_of_ne (le w hw) (inj.ne (by rintro rfl; exact hv hw))
    refine ⟨fun mem => ?_, fun mem => ?_⟩
    · have adj : ∀ w ∈ S, G.Adj v w := fun w hw => ((h w v (less w hw)).2 mem).symm
      exact ⟨adj, by rw [alt_vertex G hv, Finset.filter_true_of_mem adj, sub_self]⟩
    · have adj : ∀ w ∈ S, ¬ G.Adj v w := fun w hw c => mem ((h w v (less w hw)).1 c.symm)
      exact ⟨adj, by rw [alt_vertex G hv, Finset.filter_false_of_mem adj, alt_empty]⟩
  have nonpos : ∀ S : Finset V, S.Nonempty → alt G S ≤ 0 := by
    intro S
    refine Finset.induction_on_max_value e (motive := fun S => S.Nonempty → alt G S ≤ 0) S
      (fun h => absurd h Finset.not_nonempty_empty) fun v S hv le ih _ => ?_
    by_cases mem : v ∈ U
    · exact ((step v S hv le).1 mem).2.le
    · rw [((step v S hv le).2 mem).2]
      rcases S.eq_empty_or_nonempty with rfl | ne
      · rw [alt_empty, sub_self]
      · linarith [ih ne]
  have ne : (Finset.univ : Finset V).Nonempty := Finset.card_pos.1 (by rw [Finset.card_univ]; omega)
  obtain ⟨v, -, max⟩ := Finset.univ.exists_max_image e ne
  have all : insert v (Finset.univ.erase v) = Finset.univ := Finset.insert_erase (Finset.mem_univ v)
  have rest : (Finset.univ.erase v).Nonempty := Finset.card_pos.1 (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega)
  have last := step v (Finset.univ.erase v) (Finset.notMem_erase _ _) fun w _ =>
    max w (Finset.mem_univ w)
  rw [all] at last
  by_cases mem : v ∈ U
  · obtain ⟨adj, value⟩ := last.1 mem
    rw [value]
    refine iff_of_false ?_ (lt_irrefl 0)
    rintro ⟨w, iso⟩
    by_cases e : w = v
    · subst e
      obtain ⟨x, hx⟩ := rest
      exact iso x (adj x hx)
    · exact iso v (adj w (Finset.mem_erase.2 ⟨e, Finset.mem_univ w⟩)).symm
  · obtain ⟨adj, value⟩ := last.2 mem
    refine iff_of_true ⟨v, fun w c => ?_⟩ (by rw [value]; linarith [nonpos _ rest])
    exact adj w (Finset.mem_erase.2 ⟨c.ne', Finset.mem_univ w⟩) c

theorem count_ncard {T : Type} [Fintype T] (p : T → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = {x | p x}.ncard := by
  rw [← ncard_coe_finset]; congr 1; ext x; simp

/-- The numbers of cliques with at most `k` vertices determine the sum. -/
theorem alt_eq [Fintype V] {G H : SimpleGraph V} (h' : ∀ k,
    {K : Finset V | G.IsClique ↑K ∧ K.card ≤ k}.ncard =
      {K : Finset V | H.IsClique ↑K ∧ K.card ≤ k}.ncard) :
    alt G Finset.univ = alt H Finset.univ := by
  have h : ∀ k, (Finset.univ.filter fun K : Finset V => G.IsClique ↑K ∧ K.card ≤ k).card =
      (Finset.univ.filter fun K : Finset V => H.IsClique ↑K ∧ K.card ≤ k).card := fun k => by
    rw [count_ncard, count_ncard, h']
  have level : ∀ (F : SimpleGraph V) k,
      (Finset.univ.filter fun K : Finset V => F.IsClique ↑K ∧ K.card ≤ k).card =
        ((cliqueSets F Finset.univ).filter fun K => K.card = k).card +
          (Finset.univ.filter fun K : Finset V => F.IsClique ↑K ∧ K.card < k).card := by
    intro F k
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext K
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_cliqueSets,
        Finset.subset_univ]
      rw [le_iff_eq_or_lt, and_or_left]
    · rw [Finset.disjoint_left]
      intro K h1 h2
      have := (Finset.mem_filter.1 h1).2
      have := (Finset.mem_filter.1 h2).2.2
      omega
  have below : ∀ k, (Finset.univ.filter fun K : Finset V => G.IsClique ↑K ∧ K.card < k).card =
      (Finset.univ.filter fun K : Finset V => H.IsClique ↑K ∧ K.card < k).card := by
    rintro (_ | k)
    · simp
    · simpa only [Nat.lt_succ_iff] using h k
  have same : ∀ k, ((cliqueSets G Finset.univ).filter fun K => K.card = k).card =
      ((cliqueSets H Finset.univ).filter fun K => K.card = k).card := fun k => by
    have := level G k; have := level H k; have := h k; have := below k; omega
  have fibre : ∀ F : SimpleGraph V, alt F Finset.univ = ∑ k ∈ Finset.range (Fintype.card V + 1),
      (((cliqueSets F Finset.univ).filter fun K => K.card = k).card : ℤ) * (-1)^k := by
    intro F
    rw [alt, ← Finset.sum_fiberwise_of_maps_to (g := fun K : Finset V => K.card)
      (t := Finset.range (Fintype.card V + 1))
      (fun K _ => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ K)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl fun K hK => by rw [(Finset.mem_filter.1 hK).2], Finset.sum_const,
      nsmul_eq_mul]
  rw [fibre, fibre]
  simp only [same]
end Graphs

/-! ## Polynomials of bounded degree -/

section Config
variable {m : ℕ} {X : Type} {Φ : Set (X → ℝ)}

/-- The products of at most `k` functions span the power of the space of the functions. -/
theorem power_span {ι : Type} {z : ι → X → ℝ} (bin : ∀ i, z i * z i = z i) (k : ℕ) :
    Submodule.span ℝ (monomial z '' {I | I.card ≤ k}) =
      Submodule.span ℝ (insert 1 (range z)) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span]
    congr 1
    ext f
    simp only [mem_image, mem_ofPred_eq, Nat.le_zero, Finset.card_eq_zero, exists_eq_left,
      monomial_empty, mem_singleton_iff, eq_comm]
  | succ k ih =>
    rw [pow_succ, ← ih, Submodule.span_mul_span]
    apply le_antisymm
    · refine Submodule.span_mono ?_
      rintro _ ⟨I, hI, rfl⟩
      rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · exact Set.mem_mul.2 ⟨_, ⟨∅, by simp, rfl⟩, 1, .inl rfl, mul_one _⟩
      · refine Set.mem_mul.2 ⟨_, ⟨I.erase i, ?_, rfl⟩, z i, .inr ⟨i, rfl⟩, ?_⟩
        · have hI : I.card ≤ k+1 := hI
          change (I.erase i).card ≤ k
          rw [Finset.card_erase_of_mem hi]; omega
        · rw [mul_comm, monomial_insert bin, Finset.insert_erase hi]
    · refine Submodule.span_mono ?_
      rintro _ h
      obtain ⟨_, ⟨I, hI, rfl⟩, g, hg, rfl⟩ := Set.mem_mul.1 h
      have hI : I.card ≤ k := hI
      rcases hg with rfl | ⟨i, rfl⟩
      · exact ⟨I, show I.card ≤ k+1 by omega, (mul_one _).symm⟩
      · refine ⟨insert i I, ?_, by rw [mul_comm, monomial_insert bin]⟩
        change (insert i I).card ≤ k+1
        have := Finset.card_insert_le i I
        omega

variable [Fintype X]

/-- Lemma 19 (a): the number of cliques with at most `k` elements is a dimension. -/
theorem clique_dim (c : Config m Φ) {φ : Fin m → X → ℝ} (f : Flag Φ φ) {w : Fin m → ℤ}
    (_hw : Weight w) (e : Fintype.card X = cl (graph w φ) Finset.univ) (k : ℕ) :
    (Finset.univ.filter fun K : Finset (Fin m) => (graph w φ).IsClique ↑K ∧ K.card ≤ k).card =
      finrank ℝ (Submodule.span ℝ (monomial φ '' {I | I.card ≤ k})) := by
  have bin : ∀ i, φ i * φ i = φ i := fun i => c.mul_self (f.1 i)
  have sep := fun x x' => c.flag_sep f (x := x) (x' := x')
  have mem := fun I => monomial_mem (w := w) bin (N := Finset.univ)
    (fun i h => absurd (Finset.mem_univ i) h) (H := graph w φ) (fun i _ j _ h => h) I
  let C := {K : Finset (Fin m) // (graph w φ).IsClique ↑K}
  have card : Fintype.card C = finrank ℝ (X → ℝ) := by
    rw [finrank_fintype_fun_eq_card, e, Fintype.card_subtype, cl, Finset.powerset_univ, count_ncard,
      count_ncard]
  have top : ⊤ ≤ Submodule.span ℝ (range fun K : C => monomial φ K.val) := by
    rw [← monomial_span bin sep, Submodule.span_le]
    rintro _ ⟨I, rfl⟩
    refine Submodule.span_mono ?_ (mem I)
    rintro _ ⟨K, ⟨-, h, -⟩, rfl⟩
    exact ⟨⟨K, h⟩, rfl⟩
  have indep := linearIndependent_of_top_le_span_of_card_eq_finrank top card
  let S := {K : C // K.val.card ≤ k}
  have small := finrank_span_eq_card (indep.comp (fun K : S => K.val) Subtype.val_injective)
  have same : Submodule.span ℝ (monomial φ '' {I | I.card ≤ k}) =
      Submodule.span ℝ (range ((fun K : C => monomial φ K.val) ∘ fun K : S => K.val)) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      refine Submodule.span_mono ?_ (mem I)
      rintro _ ⟨K, ⟨-, h, le⟩, rfl⟩
      exact ⟨⟨⟨K, h⟩, le.trans hI⟩, rfl⟩
    · refine Submodule.span_mono ?_
      rintro _ ⟨K, rfl⟩
      exact ⟨K.val.val, K.property, rfl⟩
  rw [same, small, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm

/-- Lemma 19 for two triangles, and for the two orders. -/
theorem same_type (c : Config m Φ) {φ ψ : Fin m → X → ℝ} (f : Flag Φ φ) (g : Flag Φ ψ)
    {w w' : Fin m → ℤ} (hw : Weight w) (hw' : Weight w')
    (e : Fintype.card X = cl (graph w φ) Finset.univ)
    (e' : Fintype.card X = cl (graph w' ψ) Finset.univ)
    (t : Threshold (graph w φ)) (t' : Threshold (graph w' ψ)) :
    Isolated (graph w φ) ↔ Isolated (graph w' ψ) := by
  match m, c, φ, ψ, w, w', f, g, hw, hw', e, e', t, t' with
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => exact ⟨fun ⟨v, _⟩ => v.elim0, fun ⟨v, _⟩ => v.elim0⟩
  | 1, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    refine iff_of_true ⟨0, fun w h => h.1 (Subsingleton.elim _ _)⟩
      ⟨0, fun w h => h.1 (Subsingleton.elim _ _)⟩
  | m + 2, c, φ, ψ, w, w', f, g, hw, hw', e, e', t, t' =>
    rw [isolated_iff_alt t (by simp), isolated_iff_alt t' (by simp), alt_eq fun k => ?_]
    rw [← count_ncard, ← count_ncard, clique_dim c f hw e, clique_dim c g hw' e', power_span fun i => c.mul_self (f.1 i),
      power_span fun i => c.mul_self (g.1 i), (c.basis f).2, (c.basis g).2]
end Config

end SignProjection.Front
