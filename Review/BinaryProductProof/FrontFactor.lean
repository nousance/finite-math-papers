module

public import Review.BinaryProductProof.FrontHanner

@[expose] public section

/-! # Factorizations of the tables of threshold graphs

The numbers `1 - 2 |K ∩ I|` for the cliques `K` and the stable sets `I` of a threshold graph are
the values of linear forms at points. The set where all these forms lie between `-1` and `1` is a
sequentially Hanner polytope. The vertices are added one at a time. An isolated vertex gives the
bipyramid and a universal one the prism. -/

noncomputable section
namespace SignProjection.Front

open Set Module SignProjection.Polytope
open scoped Classical

variable {V : Type} {n : ℕ} {G : SimpleGraph V} {S : Finset V} {v : V}

/-- The table of the cliques and stable sets inside `S` as values of forms at points, and `Q` as
the set where the forms are small. -/
def Factor (G : SimpleGraph V) (S : Finset V) (Q : Set (Space n)) : Prop :=
  ∃ P L : Finset V → Space n,
    (∀ K I : Finset V, K ⊆ S → I ⊆ S → G.IsClique (K : Set V) → G.IsIndepSet (I : Set V) →
      L I ⬝ᵥ P K = 1 - 2 * ((K ∩ I).card : ℝ)) ∧
    (∀ z, (∀ K : Finset V, K ⊆ S → G.IsClique (K : Set V) → z ⬝ᵥ P K = 0) → z = 0) ∧
    (∀ z, (∀ I : Finset V, I ⊆ S → G.IsIndepSet (I : Set V) → L I ⬝ᵥ z = 0) → z = 0) ∧
    ∀ z, z ∈ Q ↔ ∀ I : Finset V, I ⊆ S → G.IsIndepSet (I : Set V) → |L I ⬝ᵥ z| ≤ 1

theorem factor_empty (G : SimpleGraph V) :
    Factor G ∅ {x : Space 1 | x 0 ∈ Icc (-1 : ℝ) 1} := by
  have one : ∀ z : Space 1, (1 : Space 1) ⬝ᵥ z = z 0 := fun z => by simp [dotProduct]
  have one' : ∀ z : Space 1, z ⬝ᵥ (1 : Space 1) = z 0 := fun z => by simp [dotProduct]
  have ext : ∀ z : Space 1, z 0 = 0 → z = 0 := fun z h => funext fun i => by
    rw [Subsingleton.elim i 0, h]; rfl
  refine ⟨fun _ => 1, fun _ => 1, fun K I hK _ _ _ => ?_, fun z h => ?_, fun z h => ?_, fun z => ?_⟩
  · rw [Finset.subset_empty.1 hK, one]; simp
  · exact ext z (by simpa only [one'] using h ∅ (Finset.empty_subset _) (by simp))
  · exact ext z (by simpa only [one] using h ∅ (Finset.empty_subset _) (by simp))
  · simp only [one]
    constructor
    · exact fun h _ _ _ => abs_le.2 h
    · exact fun h => abs_le.1 (h ∅ (Finset.empty_subset _) (by simp))

/-! ## Two descriptions by forms -/

/-- If two families of forms have the same unit ball, then a bound for one is a bound for the
other. -/
theorem same_bound {A B : Set (Space n)}
    (same : ∀ x : Space n, (∀ a ∈ A, |a ⬝ᵥ x| ≤ 1) → ∀ b ∈ B, |b ⬝ᵥ x| ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    {x : Space n} (h : ∀ a ∈ A, |a ⬝ᵥ x| ≤ c) : ∀ b ∈ B, |b ⬝ᵥ x| ≤ c := by
  intro b hb
  refine le_of_forall_pos_le_add fun e he => ?_
  have p : 0 < c + e := by linarith
  have scale : ∀ y : Space n, |y ⬝ᵥ ((c+e)⁻¹ • x)| ≤ 1 ↔ |y ⬝ᵥ x| ≤ c + e := fun y => by
    rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 p), inv_mul_le_one₀ p]
  exact (scale b).1 (same _ (fun a ha => (scale a).2 ((h a ha).trans (by linarith))) b hb)

/-- The bipyramid in terms of any forms that describe the base. -/
theorem mem_bipyramid {Q : Set (Space n)} (h : Hanner Q) {B : Set (Space n)}
    (rep : ∀ x, x ∈ Q ↔ ∀ b ∈ B, |b ⬝ᵥ x| ≤ 1) (ne : B.Nonempty) (x : Space n) (t : ℝ) :
    extend x t ∈ bipyramidOver Q ↔ ∀ b ∈ B, |b ⬝ᵥ x| + |t| ≤ 1 := by
  obtain ⟨pos, two, sym⟩ := h.twoLevel
  obtain ⟨L, count, -, repL, -, bip⟩ := linear_forms two pos sym
  have repL : ∀ x, x ∈ Q ↔ ∀ a ∈ (↑L : Set (Space n)), |a ⬝ᵥ x| ≤ 1 := fun x => by
    conv_lhs => rw [repL]
    rfl
  -- there is a form in `L`, since `Q` has a facet
  have neL : (↑L : Set (Space n)).Nonempty := by
    obtain ⟨o, ho⟩ := two.1.interior_nonempty
    have : (normals Q o).Nonempty := by
      by_contra no
      rw [not_nonempty_iff_eq_empty] at no
      have span := two.1.normals_span ho
      rw [no, Submodule.span_empty] at span
      have rank := congrArg (fun V : Submodule ℝ (Space n) => finrank ℝ V) span
      simp only [finrank_bot, finrank_top, finrank_fin_fun] at rank
      omega
    obtain ⟨y, hy⟩ := this
    have fin : (facets Q).Finite := (two.1.bij pos ho).finite_iff_finite.1 two.1.normals_finite
    have : 0 < (facets Q).ncard := (ncard_pos fin).2 ⟨_, two.1.facet pos hy⟩
    exact Finset.coe_nonempty.2 (Finset.card_pos.1 (by omega))
  rw [bip]
  have key : ∀ {A B : Set (Space n)}, A.Nonempty → (∀ y, y ∈ Q ↔ ∀ a ∈ A, |a ⬝ᵥ y| ≤ 1) →
      (∀ y, y ∈ Q ↔ ∀ b ∈ B, |b ⬝ᵥ y| ≤ 1) → (∀ a ∈ A, |a ⬝ᵥ x| + |t| ≤ 1) →
      ∀ b ∈ B, |b ⬝ᵥ x| + |t| ≤ 1 := by
    intro A B ⟨a, ha⟩ rA rB h b hb
    have c : 0 ≤ 1 - |t| := by linarith [h a ha, abs_nonneg (a ⬝ᵥ x)]
    have := same_bound (fun y hy => (rB y).1 ((rA y).2 hy)) c (x := x)
      (fun a ha => by linarith [h a ha]) b hb
    linarith
  exact ⟨key neL repL rep, key ne rep repL⟩

theorem abs_pair {u t : ℝ} : |u| + |t| ≤ 1 ↔ |u + t| ≤ 1 ∧ |u - t| ≤ 1 := by
  constructor
  · intro h
    exact ⟨(abs_add_le u t).trans h, (abs_sub u t).trans h⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨a, b⟩ := abs_le.1 h1
    obtain ⟨c, e⟩ := abs_le.1 h2
    rcases abs_cases u with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases abs_cases t with ⟨h', -⟩ | ⟨h', -⟩ <;>
      rw [h, h'] <;> linarith

/-! ## One more vertex -/

theorem erase_sub {K : Finset V} (h : K ⊆ insert v S) : K.erase v ⊆ S := fun _ hx =>
  Finset.mem_of_mem_insert_of_ne (h (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)

theorem sub_of_notMem {K : Finset V} (h : K ⊆ insert v S) (hv : v ∉ K) : K ⊆ S := by
  rw [← Finset.erase_eq_of_notMem hv]; exact erase_sub h

theorem erase_inter {K I : Finset V} (h : v ∉ K) : K ∩ I.erase v = K ∩ I := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_erase]
  exact ⟨fun a => ⟨a.1, a.2.2⟩, fun a => ⟨a.1, fun e => h (e ▸ a.1), a.2⟩⟩

theorem coe_erase_sub (K : Finset V) : ((K.erase v : Finset V) : Set V) ⊆ K :=
  Finset.coe_subset.2 (Finset.erase_subset _ _)

/-- An isolated vertex. -/
theorem Factor.isolated {Q : Set (Space n)} (h : Factor G S Q) (hQ : Hanner Q) (hv : v ∉ S)
    (iso : ∀ w ∈ S, ¬ G.Adj w v) : Factor G (insert v S) (bipyramidOver Q) := by
  obtain ⟨P, L, value, points, forms, rep⟩ := h
  have old : ∀ {I : Finset V}, I ⊆ S → I ⊆ insert v S := fun h => h.trans (Finset.subset_insert _ _)
  have notin : ∀ {I : Finset V}, I ⊆ S → v ∉ I := fun h e => hv (h e)
  -- a clique with the new vertex has no other one
  have single : ∀ {K : Finset V}, K ⊆ insert v S → G.IsClique (K : Set V) → v ∈ K → K = {v} := by
    intro K sub cl mem
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem, fun w hw => ?_⟩
    by_contra ne
    exact iso w (Finset.mem_of_mem_insert_of_ne (sub hw) ne) (cl hw mem ne)
  have more : ∀ {I : Finset V}, I ⊆ S → G.IsIndepSet (I : Set V) →
      G.IsIndepSet ((insert v I : Finset V) : Set V) := by
    intro I sub st
    rw [Finset.coe_insert]
    refine st.insert fun w hw _ => ⟨fun a => iso w (sub hw) a.symm, fun a => iso w (sub hw) a⟩
  obtain ⟨P', P1, P0⟩ : ∃ P' : Finset V → Space (n+1), (∀ K, v ∈ K → P' K = extend 0 1) ∧
      ∀ K, v ∉ K → P' K = extend (P K) 0 :=
    ⟨fun K => if v ∈ K then extend 0 1 else extend (P K) 0, fun K h => by simp [h],
      fun K h => by simp [h]⟩
  obtain ⟨L', L1, L0⟩ : ∃ L' : Finset V → Space (n+1),
      (∀ I, v ∈ I → L' I = extend (L (I.erase v)) (-1)) ∧ ∀ I, v ∉ I → L' I = extend (L I) 1 :=
    ⟨fun I => if v ∈ I then extend (L (I.erase v)) (-1) else extend (L I) 1,
      fun I h => by simp [h], fun I h => by simp [h]⟩
  refine ⟨P', L', ?_, ?_, ?_, ?_⟩
  · intro K I hK hI cl st
    by_cases hvK : v ∈ K
    · rw [P1 K hvK, single hK cl hvK]
      by_cases hvI : v ∈ I
      · rw [L1 I hvI, extend_dot, dotProduct_zero, Finset.singleton_inter_of_mem hvI]; norm_num
      · rw [L0 I hvI, extend_dot, dotProduct_zero, Finset.singleton_inter_of_notMem hvI]; norm_num
    · rw [P0 K hvK]
      by_cases hvI : v ∈ I
      · rw [L1 I hvI, extend_dot, mul_zero, add_zero,
          value K _ (sub_of_notMem hK hvK) (erase_sub hI) cl (st.mono (coe_erase_sub I)),
          erase_inter hvK]
      · rw [L0 I hvI, extend_dot, mul_zero, add_zero,
          value K _ (sub_of_notMem hK hvK) (sub_of_notMem hI hvI) cl st]
  · intro z hz
    obtain ⟨u, t, rfl⟩ := exists_extend z
    have t0 : t = 0 := by
      have := hz {v} (by simp) (by simp)
      rwa [P1 _ (Finset.mem_singleton_self v), extend_dot, dotProduct_zero, zero_add,
        mul_one] at this
    have u0 : u = 0 := points u fun K hK cl => by
      have := hz K (old hK) cl
      rwa [P0 _ (notin hK), extend_dot, mul_zero, add_zero] at this
    rw [t0, u0, extend_zero]
  · intro z hz
    obtain ⟨u, t, rfl⟩ := exists_extend z
    have both : ∀ I : Finset V, I ⊆ S → G.IsIndepSet (I : Set V) →
        L I ⬝ᵥ u + t = 0 ∧ L I ⬝ᵥ u - t = 0 := by
      intro I hI st
      have a := hz I (old hI) st
      have b := hz (insert v I) (Finset.insert_subset_insert _ hI) (more hI st)
      rw [L0 _ (notin hI), extend_dot] at a
      rw [L1 _ (Finset.mem_insert_self _ _), Finset.erase_insert (notin hI), extend_dot] at b
      exact ⟨by linarith, by linarith⟩
    have t0 : t = 0 := by
      obtain ⟨a, b⟩ := both ∅ (Finset.empty_subset _) (by simp)
      linarith
    have u0 : u = 0 := forms u fun I hI st => by
      obtain ⟨a, b⟩ := both I hI st
      linarith
    rw [t0, u0, extend_zero]
  · intro z
    obtain ⟨u, t, rfl⟩ := exists_extend z
    rw [mem_bipyramid hQ (B := L '' {I | I ⊆ S ∧ G.IsIndepSet (I : Set V)})
      (fun x => by rw [rep, forall_mem_image]; exact ⟨fun h I hI => h I hI.1 hI.2,
        fun h I a b => h ⟨a, b⟩⟩) ⟨_, ∅, ⟨Finset.empty_subset _, by simp⟩, rfl⟩, forall_mem_image]
    constructor
    · intro h I hI st
      by_cases hvI : v ∈ I
      · rw [L1 I hvI, extend_dot, neg_one_mul, ← sub_eq_add_neg]
        exact (abs_pair.1 (h ⟨erase_sub hI, st.mono (coe_erase_sub I)⟩)).2
      · rw [L0 I hvI, extend_dot, one_mul]
        exact (abs_pair.1 (h ⟨sub_of_notMem hI hvI, st⟩)).1
    · rintro h I ⟨hI, st⟩
      have a := h I (old hI) st
      have b := h (insert v I) (Finset.insert_subset_insert _ hI) (more hI st)
      rw [L0 _ (notin hI), extend_dot, one_mul] at a
      rw [L1 _ (Finset.mem_insert_self _ _), Finset.erase_insert (notin hI), extend_dot,
        neg_one_mul, ← sub_eq_add_neg] at b
      exact abs_pair.2 ⟨a, b⟩

/-- A universal vertex. -/
theorem Factor.universal {Q : Set (Space n)} (h : Factor G S Q) (hv : v ∉ S)
    (all : ∀ w ∈ S, G.Adj w v) : Factor G (insert v S) (prismOver Q) := by
  obtain ⟨P, L, value, points, forms, rep⟩ := h
  have old : ∀ {I : Finset V}, I ⊆ S → I ⊆ insert v S := fun h => h.trans (Finset.subset_insert _ _)
  have notin : ∀ {I : Finset V}, I ⊆ S → v ∉ I := fun h e => hv (h e)
  -- a stable set with the new vertex has no other one
  have single : ∀ {I : Finset V}, I ⊆ insert v S → G.IsIndepSet (I : Set V) → v ∈ I → I = {v} := by
    intro I sub st mem
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem, fun w hw => ?_⟩
    by_contra ne
    exact st hw mem ne (all w (Finset.mem_of_mem_insert_of_ne (sub hw) ne))
  have more : ∀ {K : Finset V}, K ⊆ S → G.IsClique (K : Set V) →
      G.IsClique ((insert v K : Finset V) : Set V) := by
    intro K sub cl
    rw [Finset.coe_insert]
    exact cl.insert fun w hw _ => (all w (sub hw)).symm
  obtain ⟨P', P1, P0⟩ : ∃ P' : Finset V → Space (n+1),
      (∀ K, v ∈ K → P' K = extend (P (K.erase v)) (-1)) ∧ ∀ K, v ∉ K → P' K = extend (P K) 1 :=
    ⟨fun K => if v ∈ K then extend (P (K.erase v)) (-1) else extend (P K) 1,
      fun K h => by simp [h], fun K h => by simp [h]⟩
  obtain ⟨L', L1, L0⟩ : ∃ L' : Finset V → Space (n+1), (∀ I, v ∈ I → L' I = extend 0 1) ∧
      ∀ I, v ∉ I → L' I = extend (L I) 0 :=
    ⟨fun I => if v ∈ I then extend 0 1 else extend (L I) 0, fun I h => by simp [h],
      fun I h => by simp [h]⟩
  refine ⟨P', L', ?_, ?_, ?_, ?_⟩
  · intro K I hK hI cl st
    by_cases hvI : v ∈ I
    · rw [L1 I hvI, single hI st hvI]
      by_cases hvK : v ∈ K
      · rw [P1 K hvK, extend_dot, zero_dotProduct, Finset.inter_singleton_of_mem hvK]; norm_num
      · rw [P0 K hvK, extend_dot, zero_dotProduct, Finset.inter_singleton_of_notMem hvK]; norm_num
    · rw [L0 I hvI]
      by_cases hvK : v ∈ K
      · rw [P1 K hvK, extend_dot, zero_mul, add_zero,
          value _ I (erase_sub hK) (sub_of_notMem hI hvI) (cl.subset (coe_erase_sub K)) st,
          Finset.inter_comm, erase_inter hvI, Finset.inter_comm]
      · rw [P0 K hvK, extend_dot, zero_mul, add_zero,
          value K I (sub_of_notMem hK hvK) (sub_of_notMem hI hvI) cl st]
  · intro z hz
    obtain ⟨u, t, rfl⟩ := exists_extend z
    have both : ∀ K : Finset V, K ⊆ S → G.IsClique (K : Set V) →
        u ⬝ᵥ P K + t = 0 ∧ u ⬝ᵥ P K - t = 0 := by
      intro K hK cl
      have a := hz K (old hK) cl
      have b := hz (insert v K) (Finset.insert_subset_insert _ hK) (more hK cl)
      rw [P0 _ (notin hK), extend_dot] at a
      rw [P1 _ (Finset.mem_insert_self _ _), Finset.erase_insert (notin hK), extend_dot] at b
      exact ⟨by linarith, by linarith⟩
    have t0 : t = 0 := by
      obtain ⟨a, b⟩ := both ∅ (Finset.empty_subset _) (by simp)
      linarith
    have u0 : u = 0 := points u fun K hK cl => by
      obtain ⟨a, b⟩ := both K hK cl
      linarith
    rw [t0, u0, extend_zero]
  · intro z hz
    obtain ⟨u, t, rfl⟩ := exists_extend z
    have t0 : t = 0 := by
      have := hz {v} (by simp) (by simp)
      rwa [L1 _ (Finset.mem_singleton_self v), extend_dot, zero_dotProduct, zero_add,
        one_mul] at this
    have u0 : u = 0 := forms u fun I hI st => by
      have := hz I (old hI) st
      rwa [L0 _ (notin hI), extend_dot, zero_mul, add_zero] at this
    rw [t0, u0, extend_zero]
  · intro z
    obtain ⟨u, t, rfl⟩ := exists_extend z
    rw [mem_prism, rep]
    constructor
    · rintro ⟨h, ht⟩ I hI st
      by_cases hvI : v ∈ I
      · rwa [L1 I hvI, extend_dot, zero_dotProduct, zero_add, one_mul]
      · rw [L0 I hvI, extend_dot, zero_mul, add_zero]
        exact h I (sub_of_notMem hI hvI) st
    · intro h
      constructor
      · intro I hI st
        have := h I (old hI) st
        rwa [L0 _ (notin hI), extend_dot, zero_mul, add_zero] at this
      · have := h {v} (by simp) (by simp)
        rwa [L1 _ (Finset.mem_singleton_self v), extend_dot, zero_dotProduct, zero_add,
          one_mul] at this

/-- The first `k` vertices of a threshold graph. -/
theorem threshold_factor_step [Fintype V] (e : V ≃ Fin (Fintype.card V))
    (U : Set (Fin (Fintype.card V))) (h : ∀ v w, e v < e w → (G.Adj v w ↔ e w ∈ U)) :
    ∀ k, k ≤ Fintype.card V → ∃ Q : Set (Space (k+1)), Hanner Q ∧
      Factor G (Finset.univ.filter fun v => (e v : ℕ) < k) Q := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨_, .segment, ?_⟩
    have : (Finset.univ.filter fun v => (e v : ℕ) < 0) = ∅ := by ext; simp
    rw [this]; exact factor_empty G
  | succ k ih =>
    intro hk
    obtain ⟨Q, hQ, f⟩ := ih (by omega)
    let v := e.symm ⟨k, hk⟩
    have ev : e v = ⟨k, hk⟩ := e.apply_symm_apply _
    have set : (Finset.univ.filter fun w => (e w : ℕ) < k+1) =
        insert v (Finset.univ.filter fun w => (e w : ℕ) < k) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro lt
        rcases Nat.lt_succ_iff_lt_or_eq.1 lt with a | a
        · exact .inr a
        · refine .inl (e.injective (Fin.ext ?_)); rw [ev]; exact a
      · rintro (rfl | a)
        · rw [ev]; exact Nat.lt_succ_self k
        · omega
    have no : v ∉ Finset.univ.filter fun w => (e w : ℕ) < k := by simp [ev]
    have lt : ∀ w ∈ Finset.univ.filter (fun w => (e w : ℕ) < k), e w < e v := fun w hw => by
      rw [ev]; exact (Finset.mem_filter.1 hw).2
    rw [set]
    by_cases hU : e v ∈ U
    · exact ⟨_, hQ.prism, f.universal no fun w hw => (h w v (lt w hw)).2 hU⟩
    · exact ⟨_, hQ.bipyramid, f.isolated hQ no fun w hw a => hU ((h w v (lt w hw)).1 a)⟩

/-- The table of a threshold graph on `m` vertices belongs to a sequentially Hanner polytope of
dimension `m + 1`. -/
theorem threshold_factor {m : ℕ} {G : SimpleGraph (Fin m)} (t : Threshold G) :
    ∃ Q : Set (Space (m+1)), Hanner Q ∧ Factor G Finset.univ Q := by
  obtain ⟨e, U, h⟩ := t
  have := threshold_factor_step e U h m (Fintype.card_fin m).ge
  have set : (Finset.univ.filter fun v => (e v : ℕ) < m) = Finset.univ := by
    refine Finset.filter_true_of_mem fun v _ => ?_
    exact (e v).isLt.trans_le (Fintype.card_fin m).le
  rwa [set] at this

end SignProjection.Front
