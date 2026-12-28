module

public import Review.BinaryProductProof.FrontConfig
public import Review.BinaryProductProof.FrontDefsLater

@[expose] public section

/-! # The first cut

The points where the first function of a triangle is zero form a smaller configuration. If the
numbers of points and of functions are equal to the numbers of cliques and of stable sets of the
graph, then this passes to the smaller configuration, and its graph is the graph without the first
vertex. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

/-! ## The lexicographic weight -/

theorem lex_succ {m : ℕ} (i : Fin m) : lex (m+1) i.succ = lex m i := by
  have : m+1-1-i.succ.val = m-1-i.val := by rw [Fin.val_succ]; omega
  rw [lex, lex, this]

theorem lex_neg {m : ℕ} (i : Fin m) : lex m i < 0 := by
  rw [lex]; exact neg_neg_of_pos (by positivity)

/-- Before the pair `{0, l+1}` come only pairs with the vertex `0`. -/
theorem lex_before {m : ℕ} {k k' : Fin (m+1)} (ne : k ≠ k') {l : Fin m}
    (lt : lex (m+1) k + lex (m+1) k' < lex (m+1) 0 + lex (m+1) l.succ) :
    ∃ j < l, (k = 0 ∧ k' = j.succ) ∨ (k = j.succ ∧ k' = 0) := by
  have order : ∀ {j : Fin m}, lex (m+1) j.succ < lex (m+1) l.succ → j < l := fun h => by
    rw [lex_succ, lex_succ] at h
    exact (lex_weight m).mono.lt_iff_lt.1 h
  refine Fin.cases (fun ne lt => ?_) (fun j ne lt => ?_) k ne lt
  · refine Fin.cases (fun ne _ => absurd rfl ne) (fun j _ lt => ?_) k' ne lt
    exact ⟨j, order (by linarith), .inl ⟨rfl, rfl⟩⟩
  · refine Fin.cases (fun _ lt => ?_) (fun j' _ lt => ?_) k' ne lt
    · exact ⟨j, order (by linarith), .inr ⟨rfl, rfl⟩⟩
    · exfalso
      have pos : 1 ≤ m := by have := j.isLt; omega
      have low : ∀ i : Fin m, -2^(m-1) ≤ lex m i := fun i => by
        rw [lex]
        exact neg_le_neg (pow_le_pow_right₀ (by norm_num) (by omega))
      have zero : lex (m+1) 0 = -2^(m-1) + -2^(m-1) := by
        rw [lex, show m+1-1-(0 : Fin (m+1)).val = (m-1)+1 by
          rw [Fin.val_zero]; omega, pow_succ]
        ring
      rw [lex_succ, lex_succ, lex_succ, zero] at lt
      linarith [low j, low j', lex_neg l]

/-! ## Numbers of cliques -/

section Graphs
variable {V : Type} [Fintype V]

/-- The cliques without and with the first vertex. -/
theorem cl_first {m : ℕ} (G : SimpleGraph (Fin (m+1))) {S : Finset (Fin m)}
    (hS : ∀ l, l ∈ S ↔ G.Adj 0 l.succ) : cl G Finset.univ =
    cl (G.comap Fin.succ) Finset.univ + cl (G.comap Fin.succ) S := by
  have : S = Finset.univ.filter fun l : Fin m => G.Adj 0 l.succ := by ext l; simp [hS]
  rw [this]
  have hv : (0 : Fin (m+1)) ∉ Finset.univ.map (Fin.succEmb m) := by simp [Fin.succ_ne_zero]
  rw [← insert_univ (v := 0) (S := Finset.univ.map (Fin.succEmb m)) fun v =>
    Fin.cases (.inl rfl) (fun i => .inr (by simp)) v, cl_vertex _ hv, Finset.filter_map, cl_map,
    cl_map]
  rfl

/-- A proper subgraph has fewer cliques. -/
theorem cl_graph_eq {G H : SimpleGraph V} (le : ∀ v w, G.Adj v w → H.Adj v w)
    (e : cl H Finset.univ ≤ cl G Finset.univ) : G = H := by
  have same := Finset.eq_of_subset_of_card_le (fun K hK => by
    rw [mem_cl] at hK ⊢
    exact ⟨hK.1, fun v hv w hw ne => le v w (hK.2 hv hw ne)⟩) e
  ext v w
  refine ⟨le v w, fun h => ?_⟩
  have mem : ({v, w} : Finset V) ∈ Finset.univ.powerset.filter
      (fun K : Finset V => H.IsClique (K : Set V)) :=
    mem_cl.2 ⟨Finset.subset_univ _, by
      rw [Finset.coe_pair]; exact SimpleGraph.isClique_pair.2 fun _ => h⟩
  rw [← same, mem_cl, Finset.coe_pair] at mem
  exact SimpleGraph.isClique_pair.1 mem.2 h.ne

omit [Fintype V] in
/-- A proper subset has fewer cliques. -/
theorem cl_set_eq {G : SimpleGraph V} {S T : Finset V} (sub : S ⊆ T) (e : cl G T ≤ cl G S) :
    S = T := by
  have same := Finset.eq_of_subset_of_card_le (fun K hK => by
    rw [mem_cl] at hK ⊢
    exact ⟨hK.1.trans sub, hK.2⟩) e
  refine sub.antisymm fun v hv => ?_
  have mem : ({v} : Finset V) ∈ T.powerset.filter (fun K : Finset V => G.IsClique (K : Set V)) :=
    mem_cl.2 ⟨Finset.singleton_subset_iff.2 hv, by simp⟩
  rw [← same, mem_cl] at mem
  exact Finset.singleton_subset_iff.1 mem.1

/-- An induced subgraph of a threshold graph is a threshold graph. -/
theorem Threshold.comap {W : Type} [Fintype W] {G : SimpleGraph W} (t : Threshold G) {f : V → W}
    (inj : Function.Injective f) : Threshold (G.comap f) := by
  obtain ⟨e, U, inj', h⟩ := threshold_iff.1 t
  exact threshold_iff.2 ⟨e ∘ f, f ⁻¹' U, inj'.comp inj, fun v w lt => h _ _ lt⟩
end Graphs

section Config
variable {m : ℕ} {X : Type} {Φ : Set (X → ℝ)}

/-! ## Lemma 15 -/

/-- An edge on a part where the first function is constant is an edge of the whole graph. -/
theorem graph_slice {φ : Fin (m+1) → X → ℝ} {S : Set X} {t : ℝ} (h : ∀ x ∈ S, φ 0 x = t)
    {i j : Fin m} (adj : (graph (lex m) fun i (x : S) => φ i.succ x.val).Adj i j) :
    (graph (lex (m+1)) φ).Adj i.succ j.succ := by
  refine ⟨(Fin.succ_injective m).ne adj.1, fun mem => adj.2 ?_⟩
  let T := LinearMap.funLeft ℝ ℝ (Subtype.val : S → X)
  have mem' := Submodule.mem_map_of_mem (f := T) mem
  rw [Submodule.map_span] at mem'
  have const : ∀ g : X → ℝ, T (φ 0 * g) = t • T g := fun g => funext fun x => by
    change φ 0 x.val * g x.val = t * g x.val; rw [h _ x.property]
  have single : ∀ k : Fin m, T (φ k.succ) ∈ Submodule.span ℝ ({1} ∪
      range (fun (i : Fin m) (x : S) => φ i.succ x.val) ∪ {f | ∃ k l, k ≠ l ∧
        lex m k + lex m l < lex m i + lex m j ∧
        f = (fun x : S => φ k.succ x.val) * fun x : S => φ l.succ x.val}) := fun k =>
    Submodule.subset_span (.inl (.inr ⟨k, rfl⟩))
  refine Submodule.span_le.2 ?_ mem'
  rintro _ ⟨g, (rfl | ⟨k, rfl⟩) | ⟨k, l, ne, lt, rfl⟩, rfl⟩
  · exact Submodule.subset_span (.inl (.inl rfl))
  · refine Fin.cases ?_ single k
    rw [← mul_one (φ 0), const]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (.inl (.inl rfl)))
  · refine Fin.cases (fun ne _ => ?_) (fun k ne lt => ?_) k ne lt
    · rw [const]
      refine Submodule.smul_mem _ _ (Fin.cases (fun ne => absurd rfl ne) (fun l _ => single l) l ne)
    · refine Fin.cases (fun _ _ => ?_) (fun l ne lt => ?_) l ne lt
      · rw [mul_comm, const]
        exact Submodule.smul_mem _ _ (single k)
      · simp only [lex_succ] at lt
        exact Submodule.subset_span (.inr ⟨k, l, fun e => ne (by rw [e]), lt, rfl⟩)

/-- The first vertex is adjacent to the set `N`. -/
theorem Config.adj_zero [Fintype X] {Φ : Set (X → ℝ)} (c : Config (m+1) Φ)
    {φ : Fin (m+1) → X → ℝ} (f : Flag Φ φ) {l : Fin m} (hl : l ∈ directions φ) :
    (graph (lex (m+1)) φ).Adj 0 l.succ := by
  refine ⟨(Fin.succ_ne_zero l).symm, fun mem => (Finset.mem_filter.1 hl).2 ?_⟩
  rw [Submodule.span_union, Submodule.mem_sup] at mem
  obtain ⟨a, ha, b, hb, sum⟩ := mem
  have value : ∀ x, a x + b x = φ 0 x * φ l.succ x := fun x => congrFun sum x
  -- the second part vanishes with the first function, and on `R` it is a combination
  let R := {x : X | φ 0 x = 1}
  have hb' : (∀ x, φ 0 x = 0 → b x = 0) ∧ (fun x : R => b x.val) ∈ Submodule.span ℝ
      ({1} ∪ {g | ∃ j < l, g = fun x : R => φ j.succ x.val}) := by
    clear sum value
    induction hb using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, k', ne, lt, rfl⟩ := hg
      obtain ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := lex_before ne lt
      · refine ⟨fun x hx => by simp [hx], Submodule.subset_span (.inr ⟨j, hj, funext fun x => ?_⟩)⟩
        change φ 0 x.val * _ = _; rw [show φ 0 x.val = 1 from x.property, one_mul]
      · refine ⟨fun x hx => by simp [hx], Submodule.subset_span (.inr ⟨j, hj, funext fun x => ?_⟩)⟩
        change _ * φ 0 x.val = _; rw [show φ 0 x.val = 1 from x.property, mul_one]
    | zero => exact ⟨fun _ _ => rfl, Submodule.zero_mem _⟩
    | add g g' _ _ h h' =>
      exact ⟨fun x hx => by simp [h.1 x hx, h'.1 x hx], Submodule.add_mem _ h.2 h'.2⟩
    | smul t g _ h => exact ⟨fun x hx => by simp [h.1 x hx], Submodule.smul_mem _ t h.2⟩
  have ha' : a ∈ Submodule.span ℝ Φ := by
    refine Submodule.span_mono ?_ ha
    rintro _ (rfl | ⟨k, rfl⟩)
    · exact c.one
    · exact f.1 k
  obtain ⟨t, ht⟩ := c.kernel f ha' fun x hx => by
    have := value x
    rwa [hb'.1 x hx, hx, zero_mul, add_zero] at this
  have split : (fun x : R => φ l.succ x.val) = t • 1 + fun x : R => b x.val := by
    funext x
    have := value x.val
    rw [show φ 0 x.val = 1 from x.property, one_mul, ht] at this
    rw [← this]
    simp [show φ 0 x.val = 1 from x.property]
  rw [split]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl))) hb'.2

variable [Fintype X]

/-- The points where the first function is one. -/
theorem Config.card_one (c : Config (m+1) Φ) {φ : Fin (m+1) → X → ℝ} (f : Flag Φ φ) :
    Fintype.card {x | φ 0 x = 1} ≤
      cl ((graph (lex (m+1)) φ).comap Fin.succ) (directions φ) := by
  refine card_le (w := lex m) (z := fun i (x : {x | φ 0 x = 1}) => φ i.succ x.val)
    (fun i => funext fun x => congrFun (c.mul_self (f.1 i.succ)) x.val) (fun x x' h => ?_)
    (fun i hi => ?_) fun i _ j _ adj => graph_slice (t := 1) (fun x hx => hx) adj
  · refine Subtype.ext (c.flag_sep f fun i => ?_)
    exact Fin.cases (x.property.trans x'.property.symm) h i
  · have := not_not.1 fun no => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, no⟩)
    refine Submodule.span_mono (union_subset_union_right _ ?_) this
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, (lex_weight m).mono hj, rfl⟩

/-- The functions that have a partner with the same restriction. -/
def doubles (Φ : Set (X → ℝ)) (φ : X → ℝ) : Set (X → ℝ) := {g | g ∈ Φ ∧ g + φ ∈ Φ}

omit [Fintype X] in
theorem doubles_zero (c : Config m Φ) {φ g : X → ℝ} (hg : g ∈ doubles Φ φ) {x : X}
    (hx : φ x = 1) : g x = 0 := by
  rcases c.bin g hg.1 x with e | e
  · exact e
  · have := c.bin _ hg.2 x
    rw [Pi.add_apply, e, hx] at this
    norm_num at this

theorem Config.doubles_card (c : Config (m+1) Φ) {φ : Fin (m+1) → X → ℝ} (f : Flag Φ φ) :
    (doubles Φ (φ 0)).ncard ≤
      2 * cl (graph (lex m) fun i (x : {x | φ 0 x = 0}) => φ i.succ x.val)ᶜ (directions φ)ᶜ := by
  obtain ⟨mem, p, q, hp, low, diag⟩ := f
  have f : Flag Φ φ := ⟨mem, p, q, hp, low, diag⟩
  let D := {g : X → ℝ | g ∈ doubles Φ (φ 0) ∧ g p = 0}
  have fin : D.Finite := c.finite.subset fun g h => h.1.1
  have half : (doubles Φ (φ 0)).ncard ≤ 2 * D.ncard := by
    have sub : doubles Φ (φ 0) ⊆ D ∪ (fun g => 1 - φ 0 - g) '' D := by
      intro g hg
      rcases c.bin g hg.1 p with e | e
      · exact .inl ⟨hg, e⟩
      · refine .inr ⟨1 - φ 0 - g, ⟨⟨?_, ?_⟩, by simp [hp, e]⟩, by simp⟩
        · rw [show 1 - φ 0 - g = 1 - (g + φ 0) by abel]; exact c.compl _ hg.2
        · rw [show 1 - φ 0 - g + φ 0 = 1 - g by abel]; exact c.compl _ hg.1
    calc _ ≤ _ := ncard_le_ncard sub (fin.union (fin.image _))
      _ ≤ _ := ncard_union_le _ _
      _ ≤ _ := by have := ncard_image_le (f := fun g => 1 - φ 0 - g) fin; omega
  refine half.trans (Nat.mul_le_mul_left 2 ?_)
  let _ : Fintype D := fin.fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  obtain ⟨C, upper, one, eval⟩ := c.coordinates mem hp low diag
  have eval : ∀ (g : D) x, g.val x = ∑ k, ∑ l, C k l * φ k x * g.val (q l) := fun g x =>
    eval g.val (Submodule.subset_span g.property.1.1) g.property.2 x
  have first : ∀ g : D, g.val (q 0) = 0 := fun g => doubles_zero c g.property.1 (diag 0)
  let e : Fin m → D → ℝ := fun i g => g.val (q i.succ)
  have bine : ∀ i, e i * e i = e i := fun i => funext fun g =>
    congrFun (c.mul_self g.property.1.1) (q i.succ)
  refine card_le (w := -lex m) bine (fun g g' h => ?_) (N := (directions φ)ᶜ) (fun i hi => ?_)
    fun i _ j _ adj => ⟨adj.1, fun adj' => ?_⟩
  · have same : ∀ l, g.val (q l) = g'.val (q l) := fun l =>
      Fin.cases ((first g).trans (first g').symm) h l
    exact Subtype.ext (funext fun x => by rw [eval g, eval g']; simp only [same])
  · -- a relation between the values of the functions, from the points of `R`
    have hi : i ∈ directions φ := by simpa using hi
    let R := {x : X | φ 0 x = 1}
    let T := LinearMap.funLeft ℝ ℝ (Subtype.val : R → X)
    obtain ⟨L, ne, ker⟩ := Submodule.exists_le_ker_of_notMem (Finset.mem_filter.1 hi).2
    have a0 : ∀ k < i.succ, L (T (φ k)) = 0 := fun k => by
      refine Fin.cases (fun _ => ?_) (fun j hj => ?_) k
      · refine ker (Submodule.subset_span (.inl ?_))
        exact funext fun x => x.property
      · exact ker (Submodule.subset_span (.inr ⟨j, Fin.succ_lt_succ_iff.1 hj, rfl⟩))
    let a := L (T (φ i.succ))
    have ha : a ≠ 0 := ne
    let b : Fin (m+1) → ℝ := fun l => ∑ k, C k l * L (T (φ k))
    have b0 : ∀ l < i.succ, b l = 0 := fun l hl => Finset.sum_eq_zero fun k _ => by
      rcases lt_or_ge l k with h | h
      · rw [upper k l h, zero_mul]
      · rw [a0 k (h.trans_lt hl), mul_zero]
    have b1 : b i.succ = a := by
      change ∑ k, C k i.succ * L (T (φ k)) = a
      rw [Finset.sum_eq_single i.succ]
      · rw [one, one_mul]
      · intro k _ hk
        rcases lt_or_gt_of_ne hk with h | h
        · rw [a0 k h, mul_zero]
        · rw [upper k _ h, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    have relation : ∀ g : D, ∑ l : Fin m, b l.succ * e l g = 0 := fun g => by
      have zero : T g.val = 0 := funext fun x => doubles_zero c g.property.1 x.property
      have expand : T g.val = ∑ k, ∑ l, (C k l * g.val (q l)) • T (φ k) := by
        funext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change g.val x.val = _
        rw [eval g]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
          change _ = C k l * g.val (q l) * φ k x.val; ring
      have := congrArg L (expand.symm.trans zero)
      rw [map_zero] at this
      simp only [map_sum, map_smul, smul_eq_mul] at this
      rw [Finset.sum_comm, Fin.sum_univ_succ] at this
      simp only [first g, mul_zero, zero_mul, Finset.sum_const_zero, zero_add] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    have solve : e i = ∑ l : Fin m, (if i < l then -(b l.succ / a) else 0) • e l := by
      funext g
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have split : ∀ l : Fin m, b l.succ * e l g = (if l = i then a * e i g else 0) +
          -a * ((if i < l then -(b l.succ / a) else 0) * e l g) := by
        intro l
        rcases lt_trichotomy l i with h | rfl | h
        · rw [b0 _ (Fin.succ_lt_succ_iff.2 h)]; simp [h.ne, h.not_gt]
        · simp [b1]
        · simp only [h.ne', h, ite_true, ite_false]; field_simp; ring
      have := relation g
      simp only [split, Finset.sum_add_distrib, ← Finset.mul_sum] at this
      rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)] at this
      have := mul_left_cancel₀ ha (show a * e i g = a * _ by linarith)
      exact this
    rw [solve]
    refine Submodule.sum_mem _ fun l _ => ?_
    split_ifs with h
    · refine Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨l, ?_, rfl⟩))
      exact neg_lt_neg ((lex_weight m).mono h)
    · rw [zero_smul]; exact Submodule.zero_mem _
  · refine two_orders (M := fun (x : {x | φ 0 x = 0}) (g : D) => g.val x.val)
      (fun x g => congrFun (c.mul_self g.property.1.1) x.val)
      (p := fun i (x : {x | φ 0 x = 0}) => φ i.succ x.val)
      (fun i => funext fun x => congrFun (c.mul_self (mem i.succ)) x.val) bine
      (C := fun k l => C k.succ l.succ) (fun k l h => upper _ _ (Fin.succ_lt_succ_iff.2 h))
      (fun k => one _) (fun x g => ?_) (lex_weight m) i j ⟨adj', adj⟩
    rw [eval g, Fin.sum_univ_succ, show φ 0 x.val = 0 from x.property]
    simp only [mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.sum_univ_succ, first g, mul_zero, zero_add]

/-- The numbers of functions before and after the cut. -/
theorem Config.functions_cut (c : Config (m+1) Φ) {φ : Fin (m+1) → X → ℝ} (f : Flag Φ φ) :
    Φ.ncard ≤ (trace Φ {x | φ 0 x = 0}).ncard + (doubles Φ (φ 0)).ncard := by
  let U := {g : X → ℝ | g ∈ Φ ∧ g - φ 0 ∉ Φ}
  have fin := c.finite
  have finD : (doubles Φ (φ 0)).Finite := fin.subset fun g h => h.1
  have sub : Φ ⊆ U ∪ (fun g => g + φ 0) '' doubles Φ (φ 0) := by
    intro g hg
    by_cases h : g - φ 0 ∈ Φ
    · exact .inr ⟨g - φ 0, ⟨h, by rwa [sub_add_cancel]⟩, sub_add_cancel _ _⟩
    · exact .inl ⟨hg, h⟩
  have first : U.ncard ≤ (trace Φ {x | φ 0 x = 0}).ncard := by
    refine ncard_le_ncard_of_injOn (fun g x => g x.val) (fun g hg => ⟨g, hg.1, rfl⟩) ?_
      (fin.image _)
    intro g hg g' hg' same
    obtain ⟨t, ht⟩ := c.kernel f (g := g - g')
      (Submodule.sub_mem _ (Submodule.subset_span hg.1) (Submodule.subset_span hg'.1))
      fun x hx => sub_eq_zero.2 (congrFun same ⟨x, hx⟩)
    obtain ⟨-, -, q, -, -, diag⟩ := f
    have value := congrFun ht (q 0)
    rw [Pi.sub_apply, Pi.smul_apply, diag, smul_eq_mul, mul_one] at value
    rcases c.bin g hg.1 (q 0) with a | a <;> rcases c.bin g' hg'.1 (q 0) with b | b <;>
      rw [a, b] at value
    · rw [← value, sub_zero, zero_smul] at ht; exact sub_eq_zero.1 ht
    · refine absurd ?_ hg'.2
      rw [← value, zero_sub, neg_one_smul] at ht
      rw [show g' - φ 0 = g by rw [sub_eq_add_neg, ← ht]; abel]; exact hg.1
    · refine absurd ?_ hg.2
      rw [← value, sub_zero, one_smul] at ht
      rw [← ht, sub_sub_cancel]; exact hg'.1
    · rw [← value, sub_self, zero_smul] at ht; exact sub_eq_zero.1 ht
  calc Φ.ncard ≤ _ := ncard_le_ncard sub ((fin.subset fun g (h : g ∈ U) => h.1).union (finD.image _))
    _ ≤ _ := ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add first (ncard_image_le finD)

/-- Lemma 15. -/
theorem Config.cut_graph (c : Config (m+1) Φ) {φ : Fin (m+1) → X → ℝ} (f : Flag Φ φ) :
    (∀ i j, (graph (lex m) fun i (x : {x | φ 0 x = 0}) => φ i.succ x.val).Adj i j →
      (graph (lex (m+1)) φ).Adj i.succ j.succ) ∧
    (∀ l ∈ directions φ, (graph (lex (m+1)) φ).Adj 0 l.succ) ∧
    Fintype.card {x | φ 0 x = 1} ≤
      cl (graph (lex (m+1)) φ) ((directions φ).map (Fin.succEmb m)) ∧
    Φ.ncard ≤ (trace Φ {x | φ 0 x = 0}).ncard +
      2 * cl (graph (lex m) fun i (x : {x | φ 0 x = 0}) => φ i.succ x.val)ᶜ
        (directions φ)ᶜ := by
  refine ⟨fun i j h => graph_slice (t := 0) (fun x hx => hx) h, fun l hl => c.adj_zero f hl, ?_,
    (c.functions_cut f).trans (Nat.add_le_add_left (c.doubles_card f) _)⟩
  rw [cl_map]
  exact c.card_one f

/-! ## Equality in both bounds -/

/-- Lemma 16. -/
theorem TightAt.cut (c : Config (m+1) Φ) {φ : Fin (m+1) → X → ℝ} (f : Flag Φ φ)
    (t : TightAt Φ φ) :
    TightAt (trace Φ {x | φ 0 x = 0}) (fun i x => φ i.succ x.val) ∧
    (graph (lex m) fun i (x : {x | φ 0 x = 0}) => φ i.succ x.val) =
      (graph (lex (m+1)) φ).comap Fin.succ ∧
    Fintype.card {x | φ 0 x = 1} =
      cl (graph (lex (m+1)) φ) (Finset.univ.filter ((graph (lex (m+1)) φ).Adj 0)) ∧
    ∀ l : Fin m, l ∈ directions φ ↔ (graph (lex (m+1)) φ).Adj 0 l.succ := by
  obtain ⟨sub, adj, -, functions⟩ := c.cut_graph f
  have points := c.card_one f
  have nonzero : φ 0 ≠ 0 := by
    obtain ⟨-, -, q, -, -, diag⟩ := f
    intro e
    have := diag 0
    rw [e] at this
    exact zero_ne_one this
  obtain ⟨points', functions'⟩ := (c.cut (f.1 0) nonzero).sizes f.cut (lex_weight m)
  set G := graph (lex (m+1)) φ
  set G' := graph (lex m) fun i (x : {x | φ 0 x = 0}) => φ i.succ x.val
  let S := Finset.univ.filter fun l : Fin m => G.Adj 0 l.succ
  have count := cl_first G (S := S) fun l => by simp [S]
  have count' := cl_first Gᶜ (S := Sᶜ) fun l => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    exact (and_iff_right (Fin.succ_ne_zero l).symm).symm
  have hcomp : Gᶜ.comap Fin.succ = (G.comap Fin.succ)ᶜ := by
    ext i j
    change (i.succ ≠ j.succ ∧ ¬ G.Adj i.succ j.succ) ↔ i ≠ j ∧ ¬ G.Adj i.succ j.succ
    rw [(Fin.succ_injective m).ne_iff]
  rw [hcomp] at count'
  have split : Fintype.card X = Fintype.card {x | φ 0 x = 0} + Fintype.card {x | φ 0 x = 1} := by
    have h1 := Fintype.card_subtype_compl fun x => φ 0 x = 0
    have h2 := Fintype.card_subtype_le fun x => φ 0 x = 0
    have h3 : Fintype.card {x | φ 0 x = 1} = Fintype.card {x // ¬ φ 0 x = 0} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
      rcases c.bin _ (f.1 0) x with e | e <;> simp [e]
    change _ = Fintype.card {x // φ 0 x = 0} + _
    omega
  have dir : directions φ ⊆ S := fun l hl =>
    Finset.mem_filter.2 ⟨Finset.mem_univ l, adj l hl⟩
  have le1 : cl G' Finset.univ ≤ cl (G.comap Fin.succ) Finset.univ := cl_le _ sub
  have le2 : cl (G.comap Fin.succ) (directions φ) ≤ cl (G.comap Fin.succ) S :=
    cl_mono dir fun _ _ _ _ h => h
  have total : Fintype.card X = cl G Finset.univ := t.points
  have eq1 : G' = G.comap Fin.succ := cl_graph_eq sub (by omega)
  have eq2 : directions φ = S := cl_set_eq (G := G.comap Fin.succ) dir (by omega)
  have half : Φ.ncard = 2 * cl Gᶜ Finset.univ := t.functions
  rw [← eq1] at count'
  rw [eq2] at functions
  have h1 : Fintype.card {x | φ 0 x = 0} = cl G' Finset.univ := by omega
  have h2 : (trace Φ {x | φ 0 x = 0}).ncard = 2 * cl G'ᶜ Finset.univ := by omega
  refine ⟨⟨h1, h2⟩, eq1, ?_, fun l => by rw [eq2]; simp [S]⟩
  have : Finset.univ.filter (G.Adj 0) = S.map (Fin.succEmb m) := by
    ext v
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine Fin.cases ?_ (fun l => ?_) v
    · exact ⟨fun h => absurd h (G.loopless.irrefl 0), fun ⟨l, _, e⟩ => absurd e (Fin.succ_ne_zero l)⟩
    · exact ⟨fun h => ⟨l, h, rfl⟩, fun ⟨l', h, e⟩ => by
        rwa [← Fin.succ_injective m e]⟩
  rw [this, cl_map]
  change _ = cl (G.comap Fin.succ) S
  omega

/-- Lemma 18 (a). -/
theorem Config.tight (c : Config m Φ) {φ : Fin m → X → ℝ} (f : Flag Φ φ) {b : ℕ}
    (hb : Φ.ncard = 2*b) (h : (Fintype.card X, b) ∈ front m) : Tight m Φ := by
  have key : ∀ ψ : Fin m → X → ℝ, Flag Φ ψ → Fintype.card X = cl (graph (lex m) ψ) Finset.univ ∧
      b = cl (graph (lex m) ψ)ᶜ Finset.univ := by
    intro ψ g
    obtain ⟨h1, h2⟩ := c.sizes g (lex_weight m)
    have below := graph_below (graph (lex m) ψ)
    rw [Fintype.card_fin] at below
    have := antichain h (Prod.mk_le_mk.2 ⟨h1, by omega⟩) below
    exact ⟨(Prod.mk.inj this).1.symm, (Prod.mk.inj this).2.symm⟩
  refine ⟨c, ⟨φ, f⟩, fun ψ g => ⟨(key ψ g).1, by rw [hb, (key ψ g).2]⟩, fun ψ g => ?_⟩
  refine graph_threshold _ ?_
  rw [Fintype.card_fin, ← (key ψ g).1, ← (key ψ g).2]
  exact h

/-- Lemma 18 (b). -/
theorem Tight.cut (t : Tight (m+1) Φ) {φ : Fin (m+1) → X → ℝ} (f : Flag Φ φ) :
    Tight m (trace Φ {x | φ 0 x = 0}) := by
  obtain ⟨-, -, q, -, -, diag⟩ := id f
  have nonzero : φ 0 ≠ 0 := fun e => by
    have := diag 0
    rw [e] at this
    exact zero_ne_one this
  have key : ∀ ψ : Fin m → {x | φ 0 x = 0} → ℝ, Flag (trace Φ {x | φ 0 x = 0}) ψ →
      TightAt (trace Φ {x | φ 0 x = 0}) ψ ∧ Threshold (graph (lex m) ψ) := by
    intro ψ g
    obtain ⟨φ', g', same⟩ := Flag.lift (f.1 0) (diag 0) g
    have eq : ψ = fun i (x : {x | φ 0 x = 0}) =>
        (Fin.cons (φ 0) φ' : Fin (m+1) → X → ℝ) i.succ x.val :=
      funext fun i => funext fun x => (same i x).symm
    obtain ⟨h1, h2, -⟩ := (t.tight _ g').cut t.toConfig g'
    rw [eq]
    refine ⟨h1, ?_⟩
    have := (t.threshold _ g').comap (Fin.succ_injective m)
    rw [← h2] at this
    exact this
  exact ⟨t.toConfig.cut (f.1 0) nonzero, ⟨_, f.cut⟩, fun ψ g => (key ψ g).1, fun ψ g => (key ψ g).2⟩

end Config

end SignProjection.Front
