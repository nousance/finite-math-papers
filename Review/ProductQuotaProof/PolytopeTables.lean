module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Review.BinaryProductProof.FrontExtremal
public import Review.ProductQuotaProof.SignedTable
public import Review.ProductQuotaProof.Classes

@[expose] public section

/-! # Sequentially Hanner polytopes and words

The vertices and the normals of the polytope of a word are, up to signs, the points and forms
of its cliques and stable sets. So an affine equivalence gives a signed equivalence of the
tables, and this determines the word. -/

noncomputable section
namespace SignProjection.Quota

open Set Module SignProjection.Front SignProjection.Polytope
open scoped Classical

variable {V : Type} {n : ℕ} {G H : SimpleGraph V} {S : Finset V}

theorem card_cliqueSets (G : SimpleGraph V) (S : Finset V) : (cliqueSets G S).card = cl G S := rfl

theorem mem_stable {I : Finset V} :
    I ∈ cliqueSets Gᶜ S ↔ I ⊆ S ∧ G.IsIndepSet (I : Set V) := by
  rw [mem_cliqueSets, SimpleGraph.isClique_compl]

/-- Only the edges inside `S` matter. -/
theorem factor_congr {Q : Set (Space n)} (h : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w ↔ H.Adj v w)
    (f : Factor G S Q) : Factor H S Q := by
  obtain ⟨P, L, value, points, forms, rep⟩ := f
  have cl {K : Finset V} (sub : K ⊆ S) (c : H.IsClique (K : Set V)) : G.IsClique (K : Set V) :=
    fun v hv w hw ne => (h v (sub hv) w (sub hw)).2 (c hv hw ne)
  have cl' {K : Finset V} (sub : K ⊆ S) (c : G.IsClique (K : Set V)) : H.IsClique (K : Set V) :=
    fun v hv w hw ne => (h v (sub hv) w (sub hw)).1 (c hv hw ne)
  have st {K : Finset V} (sub : K ⊆ S) (c : H.IsIndepSet (K : Set V)) :
      G.IsIndepSet (K : Set V) :=
    fun v hv w hw ne a => c hv hw ne ((h v (sub hv) w (sub hw)).1 a)
  have st' {K : Finset V} (sub : K ⊆ S) (c : G.IsIndepSet (K : Set V)) :
      H.IsIndepSet (K : Set V) :=
    fun v hv w hw ne a => c hv hw ne ((h v (sub hv) w (sub hw)).2 a)
  exact ⟨P, L, fun K I hK hI c s => value K I hK hI (cl hK c) (st hI s),
    fun z hz => points z fun K hK c => hz K hK (cl' hK c),
    fun z hz => forms z fun K hK c => hz K hK (st' hK c),
    fun z => (rep z).trans ⟨fun a I hI s => a I hI (st hI s), fun a I hI s => a I hI (st' hI s)⟩⟩

/-- A sequentially Hanner polytope with the table and the numbers of a graph. -/
structure Shape (G : SimpleGraph V) (S : Finset V) (Q : Set (Space n)) : Prop where
  hanner : Hanner Q
  factor : Factor G S Q
  vert : (vertices Q).ncard = 2 * cl G S
  face : (facets Q).ncard = 2 * cl Gᶜ S

theorem Shape.congr {Q : Set (Space n)} (s : Shape G S Q)
    (h : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w ↔ H.Adj v w) : Shape H S Q :=
  ⟨s.hanner, factor_congr h s.factor, by rw [s.vert, cl_congr h],
    by rw [s.face, cl_congr (G := Gᶜ) (H := Hᶜ) fun v hv w hw => by
      simp only [SimpleGraph.compl_adj, h v hv w hw]]⟩

theorem shape_empty (G : SimpleGraph V) : Shape G ∅ {x : Space 1 | x 0 ∈ Icc (-1 : ℝ) 1} :=
  ⟨.segment, factor_empty G, by rw [segment_twoLevel.2.2.1, cl_empty],
    by rw [segment_twoLevel.2.2.2, cl_empty]⟩

theorem Shape.universal {Q : Set (Space n)} (s : Shape G S Q) {v : V} (hv : v ∉ S)
    (all : ∀ w ∈ S, G.Adj w v) : Shape G (insert v S) (prismOver Q) := by
  obtain ⟨pos, two, sym⟩ := s.hanner.twoLevel
  obtain ⟨-, -, a, b⟩ := (two_steps two pos sym).1
  refine ⟨s.hanner.prism, s.factor.universal hv all, ?_, ?_⟩
  · rw [a, s.vert, cl_join _ hv fun w hw => (all w hw).symm]
  · rw [b, s.face, cl_apart Gᶜ hv fun w hw c => c.2 (all w hw).symm]; ring

theorem Shape.isolated {Q : Set (Space n)} (s : Shape G S Q) {v : V} (hv : v ∉ S)
    (no : ∀ w ∈ S, ¬ G.Adj w v) : Shape G (insert v S) (bipyramidOver Q) := by
  obtain ⟨pos, two, sym⟩ := s.hanner.twoLevel
  obtain ⟨-, -, a, b⟩ := (two_steps two pos sym).2
  refine ⟨s.hanner.bipyramid, s.factor.isolated s.hanner hv no, ?_, ?_⟩
  · rw [a, s.vert, cl_apart _ hv fun w hw c => no w hw c.symm]; ring
  · rw [b, s.face, cl_join Gᶜ hv fun w hw => ⟨fun e => hv (e ▸ hw), fun c => no w hw c.symm⟩]

theorem last_mem {U : Set ℕ} {k : ℕ} (h : k ∈ U) : ∀ w ∈ Finset.range k, (numbers U).Adj w k :=
  fun w hw => ⟨(Finset.mem_range.1 hw).ne, by rwa [max_eq_right (Finset.mem_range.1 hw).le]⟩

theorem last_notMem {U : Set ℕ} {k : ℕ} (h : k ∉ U) :
    ∀ w ∈ Finset.range k, ¬ (numbers U).Adj w k :=
  fun w hw c => h (by have := c.2; rwa [max_eq_right (Finset.mem_range.1 hw).le] at this)

theorem range_succ {G : SimpleGraph ℕ} {k : ℕ} {Q : Set (Space n)}
    {inst : DecidableEq ℕ} (h : Shape G (@insert ℕ (Finset ℕ) (@Finset.instInsert ℕ inst) k
      (Finset.range k)) Q) : Shape G (Finset.range (k+1)) Q := by
  rw [Finset.range_add_one]; convert h

/-- Every word has a polytope. -/
theorem exists_shape (U : Set ℕ) (m : ℕ) :
    ∃ Q : Set (Space (m+1)), Shape (numbers U) (Finset.range m) Q := by
  induction m with
  | zero => exact ⟨_, shape_empty _⟩
  | succ m ih =>
    obtain ⟨Q, s⟩ := ih
    by_cases h : m ∈ U
    · exact ⟨_, range_succ (s.universal Finset.notMem_range_self (last_mem h))⟩
    · exact ⟨_, range_succ (s.isolated Finset.notMem_range_self (last_notMem h))⟩

theorem numbers_congr {U U' : Set ℕ} {k : ℕ} (h : ∀ i, 0 < i → i < k → (i ∈ U ↔ i ∈ U')) :
    ∀ v ∈ Finset.range k, ∀ w ∈ Finset.range k, (numbers U).Adj v w ↔ (numbers U').Adj v w := by
  intro v hv w hw
  refine and_congr_right fun ne => h _ ?_ (max_lt (Finset.mem_range.1 hv) (Finset.mem_range.1 hw))
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · exact lt_max_of_lt_right (by omega)
  · exact lt_max_of_lt_left (by omega)

/-- Every sequentially Hanner polytope has a word. -/
theorem hanner_shape {d : ℕ} {Q : Set (Space d)} (h : Hanner Q) :
    ∃ U : Set ℕ, Shape (numbers U) (Finset.range (d-1)) Q := by
  induction h with
  | segment => exact ⟨∅, shape_empty _⟩
  | @prism d Q hQ ih =>
    obtain ⟨U, s⟩ := ih
    obtain ⟨k, rfl⟩ : ∃ k, d = k+1 := ⟨d-1, by have := hQ.twoLevel.1; omega⟩
    refine ⟨insert k U, ?_⟩
    change Shape _ (Finset.range (k+1)) _
    refine range_succ <| (s.congr (numbers_congr (U' := insert k U)
      fun i _ hi => ?_)).universal Finset.notMem_range_self (last_mem (mem_insert _ _))
    simp only [mem_insert_iff]
    exact ⟨Or.inr, fun h => h.resolve_left (by simp at hi; omega)⟩
  | @bipyramid d Q hQ ih =>
    obtain ⟨U, s⟩ := ih
    obtain ⟨k, rfl⟩ : ∃ k, d = k+1 := ⟨d-1, by have := hQ.twoLevel.1; omega⟩
    refine ⟨U \ {k}, ?_⟩
    change Shape _ (Finset.range (k+1)) _
    refine range_succ <| (s.congr (numbers_congr (U' := U \ {k})
      fun i _ hi => ?_)).isolated Finset.notMem_range_self (last_notMem fun h => h.2 rfl)
    simp only [mem_diff, mem_singleton_iff]
    exact ⟨fun h => ⟨h, by simp at hi; omega⟩, fun h => h.1⟩

/-! ## The vertices and the normals -/

/-- Points and their opposites. -/
theorem signed_card {ι : Type} (C : Finset ι) (P : ι → Space n) (u : Space n)
    (one : ∀ K ∈ C, u ⬝ᵥ P K = 1) (inj : InjOn P C) :
    {x | ∃ K ∈ C, x = P K ∨ x = -P K}.ncard = 2 * C.card := by
  have eq : {x | ∃ K ∈ C, x = P K ∨ x = -P K} = P '' C ∪ (fun K => -P K) '' C := by
    ext x
    constructor
    · rintro ⟨K, hK, rfl | rfl⟩
      · exact .inl ⟨K, hK, rfl⟩
      · exact .inr ⟨K, hK, rfl⟩
    · rintro (⟨K, hK, rfl⟩ | ⟨K, hK, rfl⟩)
      · exact ⟨K, hK, .inl rfl⟩
      · exact ⟨K, hK, .inr rfl⟩
  rw [eq, ncard_union_eq _ (C.finite_toSet.image _) (C.finite_toSet.image _),
    inj.ncard_image, InjOn.ncard_image (fun a ha b hb h => inj ha hb (neg_injective h)),
    ncard_coe_finset, two_mul]
  rw [disjoint_left]
  rintro _ ⟨K, hK, rfl⟩ ⟨K', hK', e⟩
  have := congrArg (u ⬝ᵥ ·) e
  simp only [dotProduct_neg, one K hK, one K' hK'] at this
  norm_num at this

/-- Points whose products with a spanning set are signs are extreme. -/
theorem sign_extreme {X N Q : Set (Space n)} (span : Submodule.span ℝ N = ⊤)
    (neg : ∀ y ∈ N, -y ∈ N) (sign : ∀ x ∈ X, ∀ y ∈ N, y ⬝ᵥ x = 1 ∨ y ⬝ᵥ x = -1) (sub : X ⊆ Q)
    (le : ∀ x ∈ Q, ∀ y ∈ N, y ⬝ᵥ x ≤ 1) : X ⊆ Q.extremePoints ℝ := by
  intro x hx
  refine ⟨sub hx, fun a ha b hb seg => ?_⟩
  obtain ⟨s, t, sp, tp, st, e⟩ := seg
  refine sub_eq_zero.1 (zero_of_span span fun y hy => ?_)
  have a1 := le a ha y hy
  have b1 := le b hb y hy
  have a2 := le a ha _ (neg y hy)
  have b2 := le b hb _ (neg y hy)
  rw [neg_dotProduct] at a2 b2
  have v : s * (y ⬝ᵥ a) + t * (y ⬝ᵥ b) = y ⬝ᵥ x := by
    rw [← e, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [dotProduct_sub, sub_eq_zero]
  rcases sign x hx y hy with one | one <;> rw [one] at v ⊢ <;> nlinarith

/-- A set is determined by its numbers of common elements with the singletons. -/
theorem set_eq {K K' : Finset V} (h : K ⊆ S) (h' : K' ⊆ S)
    (e : ∀ i ∈ S, (1 : ℝ) - 2 * ((K ∩ {i}).card : ℝ) = 1 - 2 * ((K' ∩ {i}).card : ℝ)) :
    K = K' := by
  have key : ∀ i ∈ S, i ∈ K ↔ i ∈ K' := by
    intro i hi
    have := e i hi
    by_cases a : i ∈ K <;> by_cases b : i ∈ K' <;>
      simp [a, b, Finset.inter_singleton_of_mem, Finset.inter_singleton_of_notMem] at this ⊢ <;>
      norm_num at this
  ext i
  exact ⟨fun a => (key i (h a)).1 a, fun a => (key i (h' a)).2 a⟩

theorem single_clique (G : SimpleGraph V) {i : V} (hi : i ∈ S) : {i} ∈ cliqueSets G S :=
  mem_cliqueSets.2 ⟨Finset.singleton_subset_iff.2 hi, by simp⟩

theorem empty_clique (G : SimpleGraph V) (S : Finset V) : ∅ ∈ cliqueSets G S :=
  mem_cliqueSets.2 ⟨Finset.empty_subset _, by simp⟩

/-- The points and forms of a table. -/
structure Rows (G : SimpleGraph V) (S : Finset V) (P L : Finset V → Space n) : Prop where
  value : ∀ K ∈ cliqueSets G S, ∀ I ∈ cliqueSets Gᶜ S,
    L I ⬝ᵥ P K = 1 - 2 * ((K ∩ I).card : ℝ)

variable {P L : Finset V → Space n}

theorem Rows.clique_inj (r : Rows G S P L) {K K' : Finset V} (h : K ∈ cliqueSets G S)
    (h' : K' ∈ cliqueSets G S) {s : ℝ} (e : P K = s • P K') : K = K' := by
  have one : s = 1 := by
    have a := r.value K h ∅ (empty_clique _ _)
    rw [e, dotProduct_smul, r.value K' h' ∅ (empty_clique _ _)] at a
    simpa using a
  rw [one, one_smul] at e
  refine set_eq (mem_cliqueSets.1 h).1 (mem_cliqueSets.1 h').1 fun i hi => ?_
  rw [← r.value K h _ (single_clique _ hi), ← r.value K' h' _ (single_clique _ hi), e]

theorem Rows.stable_inj (r : Rows G S P L) {K K' : Finset V} (h : K ∈ cliqueSets Gᶜ S)
    (h' : K' ∈ cliqueSets Gᶜ S) {s : ℝ} (e : L K = s • L K') : K = K' := by
  have one : s = 1 := by
    have a := r.value ∅ (empty_clique _ _) K h
    rw [e, smul_dotProduct, r.value ∅ (empty_clique _ _) K' h'] at a
    simpa using a
  rw [one, one_smul] at e
  refine set_eq (mem_cliqueSets.1 h).1 (mem_cliqueSets.1 h').1 fun i hi => ?_
  rw [Finset.inter_comm, ← r.value _ (single_clique _ hi) K h, Finset.inter_comm K',
    ← r.value _ (single_clique _ hi) K' h', e]

/-- The vertices and normals are the signed points and forms. -/
theorem Shape.rows {Q : Set (Space n)} (s : Shape G S Q) : ∃ P L : Finset V → Space n,
    Rows G S P L ∧ vertices Q = {x | ∃ K ∈ cliqueSets G S, x = P K ∨ x = -P K} ∧
      normals Q 0 = {y | ∃ I ∈ cliqueSets Gᶜ S, y = L I ∨ y = -L I} := by
  obtain ⟨P, L, value, points, forms, rep⟩ := s.factor
  obtain ⟨pos, two, sym⟩ := s.hanner.twoLevel
  obtain ⟨inner, -, hull, -⟩ := symmetric_pairing two pos sym
  have r : Rows G S P L := ⟨fun K hK I hI => by
    obtain ⟨a, b⟩ := mem_cliqueSets.1 hK
    obtain ⟨c, d⟩ := mem_stable.1 hI
    rw [value K I a c b d]⟩
  set X := {x | ∃ K ∈ cliqueSets G S, x = P K ∨ x = -P K} with hX
  set N := {y | ∃ I ∈ cliqueSets Gᶜ S, y = L I ∨ y = -L I} with hN
  have sgn : ∀ K ∈ cliqueSets G S, ∀ I ∈ cliqueSets Gᶜ S, L I ⬝ᵥ P K = 1 ∨ L I ⬝ᵥ P K = -1 :=
    fun K hK I hI => by rw [r.value K hK I hI]; exact entry_sign (inter_le hK hI)
  have sign : ∀ x ∈ X, ∀ y ∈ N, y ⬝ᵥ x = 1 ∨ y ⬝ᵥ x = -1 := by
    rintro _ ⟨K, hK, rfl | rfl⟩ _ ⟨I, hI, rfl | rfl⟩ <;> rcases sgn K hK I hI with e | e <;>
      simp [e]
  have negX : ∀ x ∈ X, -x ∈ X := by
    rintro _ ⟨K, hK, rfl | rfl⟩
    · exact ⟨K, hK, .inr rfl⟩
    · exact ⟨K, hK, .inl (neg_neg _)⟩
  have negN : ∀ x ∈ N, -x ∈ N := by
    rintro _ ⟨K, hK, rfl | rfl⟩
    · exact ⟨K, hK, .inr rfl⟩
    · exact ⟨K, hK, .inl (neg_neg _)⟩
  have spanX : Submodule.span ℝ X = ⊤ := span_top fun z hz => points z fun K a b => by
    rw [dotProduct_comm]; exact hz _ ⟨K, mem_cliqueSets.2 ⟨a, b⟩, .inl rfl⟩
  have spanN : Submodule.span ℝ N = ⊤ := span_top fun z hz => forms z fun K a b =>
    hz _ ⟨K, mem_stable.2 ⟨a, b⟩, .inl rfl⟩
  have rep' : ∀ z, z ∈ Q ↔ ∀ y ∈ N, y ⬝ᵥ z ≤ 1 := by
    intro z
    rw [rep]
    constructor
    · rintro h _ ⟨I, hI, rfl | rfl⟩
      · exact (abs_le.1 (h I (mem_stable.1 hI).1 (mem_stable.1 hI).2)).2
      · rw [neg_dotProduct]
        linarith [(abs_le.1 (h I (mem_stable.1 hI).1 (mem_stable.1 hI).2)).1]
    · intro h I a b
      have h1 := h _ ⟨I, mem_stable.2 ⟨a, b⟩, .inl rfl⟩
      have h2 := h _ ⟨I, mem_stable.2 ⟨a, b⟩, .inr rfl⟩
      rw [neg_dotProduct] at h2
      exact abs_le.2 ⟨by linarith, h1⟩
  have sub : X ⊆ Q := fun x hx => (rep' x).2 fun y hy => by
    rcases sign x hx y hy with e | e <;> rw [e]
    norm_num
  have subN : N ⊆ dual Q 0 := fun y hy x hx => by rw [sub_zero]; exact (rep' x).1 hx y hy
  refine ⟨P, L, r, (eq_of_subset_of_ncard_le ?_ ?_ two.1.finite).symm,
    (eq_of_subset_of_ncard_le ?_ ?_ two.1.normals_finite).symm⟩
  · exact sign_extreme spanN negN sign sub fun x hx => (rep' x).1 hx
  · rw [s.vert, signed_card _ P (L ∅) (fun K hK => by
      rw [r.value K hK ∅ (empty_clique _ _)]; simp)
      (fun K hK K' hK' e => r.clique_inj hK hK' (s := 1) (by rw [one_smul]; exact e)),
      card_cliqueSets]
  · exact sign_extreme spanX negX (fun y hy x hx => by rw [dotProduct_comm]; exact sign x hx y hy)
      subN fun y hy x hx => by
        have := hy x (sub hx); rwa [sub_zero, dotProduct_comm] at this
  · rw [← two.1.facets_card pos inner, s.face, signed_card _ L (P ∅) (fun K hK => by
      rw [dotProduct_comm, r.value ∅ (empty_clique _ _) K hK]; simp)
      (fun K hK K' hK' e => r.stable_inj hK hK' (s := 1) (by rw [one_smul]; exact e)),
      card_cliqueSets]

end SignProjection.Quota
