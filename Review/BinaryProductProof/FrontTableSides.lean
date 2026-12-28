module

public import Review.BinaryProductProof.FrontDual

@[expose] public section

/-! # Two operations on the table of a graph

If the exchange of points and functions leads to the table of a graph, then the table before the
exchange is that of the complement. If all points but one have the table of a graph, and each of
the functions there has two extensions, then the whole table is that of the graph with one more
isolated vertex. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

variable {m : ℕ} {X : Type} {Φ : Set (X → ℝ)}

/-- The numbers `1 - 2 |K ∩ I|` for all cliques `K` determine the set `I`, even up to a sign. -/
theorem sign_unique {H : SimpleGraph (Fin m)} {I J : Finset (Fin m)} {s t : ℝ}
    (hs : s = 1 ∨ s = -1) (h : ∀ K : Finset (Fin m), H.IsClique (K : Set (Fin m)) →
      s * (1 - 2 * ((K ∩ I).card : ℝ)) = t * (1 - 2 * ((K ∩ J).card : ℝ))) : I = J ∧ s = t := by
  have st : s = t := by simpa using h ∅ (by simp)
  refine ⟨?_, st⟩
  subst st
  have s0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  ext v
  have := mul_left_cancel₀ s0 (h {v} (by simp))
  by_cases a : v ∈ I <;> by_cases b : v ∈ J <;> simp [a, b] at this ⊢
  norm_num at this

theorem eval_injective (c : Config m Φ) (p : X) :
    Function.Injective fun (x : X) (φ : At Φ p) => φ.val x := fun x x' h => c.sep x x' fun g hg => by
  rcases c.bin g hg p with e | e
  · exact congrFun h ⟨g, hg, e⟩
  · have := congrFun h ⟨1 - g, c.compl g hg, by simp [e]⟩
    simpa using this

theorem sign_mul_self {s : ℝ} (h : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases h with rfl | rfl <;> norm_num

theorem sign_mul {s t : ℝ} (h : s = 1 ∨ s = -1) (h' : t = 1 ∨ t = -1) :
    s * t = 1 ∨ s * t = -1 := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> norm_num

/-- The table of the other side is that of the complement. -/
theorem IsTable.transpose (c : Config m Φ) (p : X) {H : SimpleGraph (Fin m)}
    (t : IsTable (dual Φ p) H) : IsTable Φ Hᶜ := by
  obtain ⟨e, r, hr, iff⟩ := t
  have some := fun x => (iff fun φ => φ.val x).1 ⟨x, .inl rfl⟩
  choose I s stable hs eq using some
  -- the sets `I x` are all stable sets, each of them once
  have unique : ∀ x (J : Finset (Fin m)) (t : ℝ), (t = 1 ∨ t = -1) → (∀ φ : At Φ p,
      1 - 2 * φ.val x = t * r φ * (1 - 2 * (((e φ).val ∩ J).card : ℝ))) → I x = J ∧ s x = t := by
    intro x J t ht h
    refine sign_unique (H := H) (hs x) fun K hK => ?_
    have a := eq x (e.symm ⟨K, hK⟩)
    have b := h (e.symm ⟨K, hK⟩)
    rw [e.apply_symm_apply] at a b
    have sq := sign_mul_self (hr (e.symm ⟨K, hK⟩))
    have := a.symm.trans b
    calc s x * (1 - 2 * ((K ∩ I x).card : ℝ)) =
          r (e.symm ⟨K, hK⟩) * (s x * r (e.symm ⟨K, hK⟩) * (1 - 2 * ((K ∩ I x).card : ℝ))) := by
          rw [show ∀ a b c : ℝ, a * (b * a * c) = a * a * (b * c) by intros; ring, sq, one_mul]
      _ = r (e.symm ⟨K, hK⟩) * (t * r (e.symm ⟨K, hK⟩) * (1 - 2 * ((K ∩ J).card : ℝ))) := by
          rw [this]
      _ = _ := by
          rw [show ∀ a b c : ℝ, a * (b * a * c) = a * a * (b * c) by intros; ring, sq, one_mul]
  have inj : Function.Injective I := by
    intro x x' h
    apply eval_injective c p
    have zero : (1 : ℝ) - 2 * (0 : X → ℝ) x = 1 - 2 * (0 : X → ℝ) x' := rfl
    have a := eq x ⟨0, c.zero, rfl⟩
    have b := eq x' ⟨0, c.zero, rfl⟩
    have ss : s x = s x' := by
      rw [← h] at b
      have := a.symm.trans (zero.trans b)
      have ne : r ⟨0, c.zero, rfl⟩ * (1 - 2 * (((e ⟨0, c.zero, rfl⟩).val ∩ I x).card : ℝ)) ≠ 0 := by
        intro h0
        rw [mul_assoc, h0] at a
        simp at a
      rw [mul_assoc, mul_assoc] at this
      exact mul_right_cancel₀ ne this
    funext φ
    have a := eq x φ
    have b := eq x' φ
    rw [← h, ← ss, ← a] at b
    change φ.val x = φ.val x'
    linarith
  have surj : ∀ J : Finset (Fin m), H.IsIndepSet (J : Set (Fin m)) → ∃ x, I x = J := by
    intro J hJ
    let g : At Φ p → ℝ := fun φ => (1 - r φ * (1 - 2 * (((e φ).val ∩ J).card : ℝ))) / 2
    have mem : g ∈ dual Φ p := (iff g).2 ⟨J, 1, hJ, .inl rfl, fun φ => by simp only [g]; ring⟩
    obtain ⟨x, h | h⟩ := mem
    · refine ⟨x, (unique x J 1 (.inl rfl) fun φ => ?_).1⟩
      have := congrFun h φ
      simp only [g] at this
      linarith
    · refine ⟨x, (unique x J (-1) (.inr rfl) fun φ => ?_).1⟩
      have := congrFun h φ
      simp only [g] at this
      linarith
  have clique : ∀ x, Hᶜ.IsClique (I x : Set (Fin m)) := fun x =>
    H.isClique_compl.2 (stable x)
  let e' : X ≃ {K : Finset (Fin m) // Hᶜ.IsClique (K : Set (Fin m))} :=
    Equiv.ofBijective (fun x => ⟨I x, clique x⟩) ⟨fun x x' h => inj (congrArg Subtype.val h),
      fun J => by
        obtain ⟨x, hx⟩ := surj J.val (H.isClique_compl.1 J.property)
        exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨e', s, hs, fun g => ⟨fun hg => ?_, ?_⟩⟩
  · -- the function itself or its difference from one vanishes at `p`
    have at_p : ∀ φ : At Φ p, Hᶜ.IsIndepSet ((e φ).val : Set (Fin m)) ∧
        ∀ x, 1 - 2 * φ.val x = r φ * s x * (1 - 2 * (((e' x).val ∩ (e φ).val).card : ℝ)) :=
      fun φ => ⟨H.isIndepSet_compl.2 (e φ).property, fun x => by
        rw [eq x φ, Finset.inter_comm, mul_comm (r φ)]; rfl⟩
    rcases c.bin g hg p with h | h
    · obtain ⟨a, b⟩ := at_p ⟨g, hg, h⟩
      exact ⟨_, _, a, hr _, b⟩
    · obtain ⟨a, b⟩ := at_p ⟨1 - g, c.compl g hg, by simp [h]⟩
      refine ⟨_, -r ⟨1 - g, c.compl g hg, by simp [h]⟩, a, ?_, fun x => ?_⟩
      · rcases hr ⟨1 - g, c.compl g hg, by simp [h]⟩ with h | h <;> simp [h]
      · have := b x
        simp only [Pi.sub_apply, Pi.one_apply] at this
        linarith
  · rintro ⟨J, σ, hJ, hσ, h⟩
    have hJ : H.IsClique (J : Set (Fin m)) := H.isIndepSet_compl.1 hJ
    set φ := e.symm ⟨J, hJ⟩ with hφ
    have value : ∀ x, 1 - 2 * g x = σ * r φ * (1 - 2 * φ.val x) := fun x => by
      rw [eq x φ, h x, hφ, e.apply_symm_apply, Finset.inter_comm]
      change σ * s x * (1 - 2 * ((J ∩ I x).card : ℝ)) = _
      rw [show ∀ a b c d : ℝ, a * b * (c * b * d) = b * b * (a * c * d) by intros; ring,
        sign_mul_self (hr _), one_mul]
    rcases sign_mul hσ (hr φ) with h1 | h1
    · have : g = φ.val := funext fun x => by
        have := value x
        rw [h1] at this; linarith
      rw [this]; exact φ.property.1
    · have : g = 1 - φ.val := funext fun x => by
        have := value x
        rw [h1] at this
        simp only [Pi.sub_apply, Pi.one_apply]; linarith
      rw [this]; exact c.compl _ φ.property.1

/-! ## One more isolated vertex -/

/-- The graph with one more vertex, which is isolated and comes first. -/
def apart (H : SimpleGraph (Fin m)) : SimpleGraph (Fin (m+1)) := H.map (Fin.succEmb m)

theorem apart_succ {H : SimpleGraph (Fin m)} {i j : Fin m} :
    (apart H).Adj i.succ j.succ ↔ H.Adj i j :=
  SimpleGraph.map_adj_apply (f := Fin.succEmb m)

theorem apart_zero {H : SimpleGraph (Fin m)} (j : Fin (m+1)) : ¬ (apart H).Adj 0 j := by
  rintro ⟨-, u, v, -, h, -⟩
  exact Fin.succ_ne_zero u h

/-- The vertices of a set other than the first. -/
def rest (K : Finset (Fin (m+1))) : Finset (Fin m) := Finset.univ.filter fun i => i.succ ∈ K

theorem mem_rest {K : Finset (Fin (m+1))} {i : Fin m} : i ∈ rest K ↔ i.succ ∈ K := by simp [rest]

theorem map_rest {K : Finset (Fin (m+1))} (h : 0 ∉ K) : (rest K).map (Fin.succEmb m) = K := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [h, Fin.succ_ne_zero]
  · simp [mem_rest]

theorem map_inter_card (K : Finset (Fin m)) (I : Finset (Fin (m+1))) :
    (K.map (Fin.succEmb m) ∩ I).card = (K ∩ rest I).card := by
  rw [← Finset.card_map (Fin.succEmb m)]
  congr 1
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Fin.succ_ne_zero]
  · simp [mem_rest]

theorem apart_clique {H : SimpleGraph (Fin m)} {K : Finset (Fin (m+1))} :
    (apart H).IsClique (K : Set (Fin (m+1))) ↔
      K = {0} ∨ 0 ∉ K ∧ H.IsClique (rest K : Set (Fin m)) := by
  constructor
  · intro h
    by_cases h0 : 0 ∈ K
    · refine .inl (Finset.eq_singleton_iff_unique_mem.2 ⟨h0, fun i hi => ?_⟩)
      by_contra ne
      exact apart_zero i (h h0 hi (Ne.symm ne))
    · refine .inr ⟨h0, fun i hi j hj ne => ?_⟩
      exact apart_succ.1 (h (mem_rest.1 hi) (mem_rest.1 hj) fun e => ne (Fin.succ_injective _ e))
  · rintro (rfl | ⟨h0, h⟩)
    · simp
    · rw [← map_rest h0]
      intro k hk l hl ne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hl
      exact apart_succ.2 (h hi hj fun e => ne (by rw [e]))

theorem apart_stable {H : SimpleGraph (Fin m)} {I : Finset (Fin (m+1))} :
    (apart H).IsIndepSet (I : Set (Fin (m+1))) ↔ H.IsIndepSet (rest I : Set (Fin m)) := by
  constructor
  · intro h i hi j hj ne a
    exact h (mem_rest.1 hi) (mem_rest.1 hj) (fun e => ne (Fin.succ_injective _ e))
      (apart_succ.2 a)
  · intro h i hi j hj ne
    induction i using Fin.cases with
    | zero => exact apart_zero j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact fun a => apart_zero _ a.symm
      | succ j =>
        exact fun a => h (mem_rest.2 hi) (mem_rest.2 hj) (fun e => ne (by rw [e])) (apart_succ.1 a)

theorem apart_threshold {H : SimpleGraph (Fin m)} (t : Threshold H) : Threshold (apart H) := by
  obtain ⟨e, U, inj, h⟩ := threshold_iff.1 t
  have large : ∀ i, e i < ∑ i, e i + 1 := fun i =>
    Nat.lt_succ_of_le (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  refine threshold_iff.2 ⟨Fin.cons (∑ i, e i + 1) e, Fin.succ '' U, ?_, fun v w => ?_⟩
  · intro v w
    refine Fin.cases ?_ (fun v => ?_) v <;> refine Fin.cases ?_ (fun w => ?_) w
    · exact fun _ => rfl
    · intro h; exact absurd h (large w).ne'
    · intro h; exact absurd h (large v).ne
    · intro h; exact congrArg Fin.succ (inj h)
  · refine Fin.cases ?_ (fun v => ?_) v <;> refine Fin.cases ?_ (fun w => ?_) w
    · intro h; exact absurd h (lt_irrefl _)
    · intro h; exact absurd h (large w).asymm
    · refine fun _ => iff_of_false (fun a => apart_zero _ a.symm) ?_
      rintro ⟨u, -, h⟩; exact Fin.succ_ne_zero u h
    · intro lt
      rw [apart_succ, h v w lt, (Fin.succ_injective m).mem_set_image]

theorem threshold_compl {V : Type} [Fintype V] {G : SimpleGraph V} (t : Threshold G) :
    Threshold Gᶜ := by
  obtain ⟨e, U, h⟩ := t
  refine ⟨e, Uᶜ, fun v w lt => ?_⟩
  rw [SimpleGraph.compl_adj, h v w lt]
  exact ⟨fun a => a.2, fun a => ⟨fun e => lt.ne (by rw [e]), a⟩⟩

/-- The table with one more point `r`, if the function that is one only at `r` is a combination. -/
theorem IsTable.apart {r : X} (a : Apex Φ r) (bin : ∀ g ∈ Φ, ∀ x, g x = 0 ∨ g x = 1)
    (complete : ∀ g ∈ Submodule.span ℝ Φ, (∀ x, g x = 0 ∨ g x = 1) → g ∈ Φ)
    {H : SimpleGraph (Fin m)} (t : IsTable (trace Φ {x | x ≠ r}) H) :
    IsTable Φ (Front.apart H) := by
  obtain ⟨e, s, hs, iff⟩ := t
  have img : ∀ x : {x | x ≠ r},
      (Front.apart H).IsClique ((e x).val.map (Fin.succEmb m) : Set (Fin (m+1))) := fun x => by
    refine apart_clique.2 (.inr ⟨by simp [Fin.succ_ne_zero], ?_⟩)
    have : rest ((e x).val.map (Fin.succEmb m)) = (e x).val := by ext i; simp [mem_rest]
    rw [this]; exact (e x).property
  let f : X → {K : Finset (Fin (m+1)) // (Front.apart H).IsClique (K : Set (Fin (m+1)))} :=
    fun x => if h : x = r then ⟨{0}, apart_clique.2 (.inl rfl)⟩
      else ⟨(e ⟨x, h⟩).val.map (Fin.succEmb m), img ⟨x, h⟩⟩
  have fr : (f r).val = {0} := by simp [f]
  have fx : ∀ x : {x | x ≠ r}, (f x.val).val = (e x).val.map (Fin.succEmb m) := fun x => by
    have : ¬ x.val = r := x.property
    simp [f, this]
  have zero : ∀ x : {x | x ≠ r}, (0 : Fin (m+1)) ∉ (f x.val).val := fun x => by
    rw [fx]; simp [Fin.succ_ne_zero]
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      by_cases hx : x = r <;> by_cases hy : y = r
      · rw [hx, hy]
      · refine absurd ?_ (zero ⟨y, hy⟩)
        rw [← h, hx, fr]; simp
      · refine absurd ?_ (zero ⟨x, hx⟩)
        rw [h, hy, fr]; simp
      · have h' : (f x).val = (f y).val := by rw [h]
        rw [fx ⟨x, hx⟩, fx ⟨y, hy⟩] at h'
        have := e.injective (Subtype.ext (Finset.map_injective _ h'))
        exact congrArg Subtype.val this
    · rintro ⟨K, hK⟩
      rcases apart_clique.1 hK with rfl | ⟨h0, h⟩
      · exact ⟨r, Subtype.ext fr⟩
      · refine ⟨(e.symm ⟨rest K, h⟩).val, Subtype.ext ?_⟩
        rw [fx, e.apply_symm_apply]; exact map_rest h0
  let s' : X → ℝ := fun x => if h : x = r then 1 else s ⟨x, h⟩
  have sr : s' r = 1 := by simp [s']
  have sx : ∀ x : {x | x ≠ r}, s' x.val = s x := fun x => by
    have : ¬ x.val = r := x.property
    simp [s', this]
  -- the values of a stable set at the old points
  have old : ∀ (I : Finset (Fin (m+1))) (x : {x | x ≠ r}),
      ((f x.val).val ∩ I).card = ((e x).val ∩ rest I).card := fun I x => by
    rw [fx, map_inter_card]
  refine ⟨Equiv.ofBijective f bij, s', fun x => ?_, fun g => ⟨fun hg => ?_, ?_⟩⟩
  · by_cases h : x = r
    · rw [h, sr]; exact .inl rfl
    · rw [sx ⟨x, h⟩]; exact hs _
  · obtain ⟨I, t, hI, ht, value⟩ := (iff _).1 ⟨g, hg, rfl⟩
    have r1 : rest (I.map (Fin.succEmb m)) = I := by ext i; simp [mem_rest]
    have r2 : rest (insert 0 (I.map (Fin.succEmb m))) = I := by
      ext i; simp [mem_rest, Fin.succ_ne_zero]
    have gr : 1 - 2 * g r = t ∨ 1 - 2 * g r = -t := by
      rcases bin g hg r with h | h <;> rcases ht with h' | h' <;> rw [h, h'] <;> norm_num
    rcases gr with gr | gr
    · refine ⟨I.map (Fin.succEmb m), t, apart_stable.2 (by rwa [r1]), ht, fun x => ?_⟩
      change 1 - 2 * g x = t * s' x * (1 - 2 * (((f x).val ∩ _).card : ℝ))
      by_cases h : x = r
      · subst h
        rw [sr, fr, gr]
        have : ({0} : Finset (Fin (m+1))) ∩ I.map (Fin.succEmb m) = ∅ := by
          ext i; simp only [Finset.mem_inter, Finset.mem_singleton]; simp
          rintro rfl; simp [Fin.succ_ne_zero]
        rw [this]; simp
      · rw [sx ⟨x, h⟩, old _ ⟨x, h⟩, r1]; exact value ⟨x, h⟩
    · refine ⟨insert 0 (I.map (Fin.succEmb m)), t, apart_stable.2 (by rwa [r2]), ht, fun x => ?_⟩
      change 1 - 2 * g x = t * s' x * (1 - 2 * (((f x).val ∩ _).card : ℝ))
      by_cases h : x = r
      · subst h
        rw [sr, fr, gr]
        have : ({0} : Finset (Fin (m+1))) ∩ insert 0 (I.map (Fin.succEmb m)) = {0} := by
          ext i; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert]
          exact ⟨fun h => h.1, fun h => ⟨h, .inl h⟩⟩
        rw [this]; simp; ring
      · rw [sx ⟨x, h⟩, old _ ⟨x, h⟩, r2]; exact value ⟨x, h⟩
  · rintro ⟨I, t, hI, ht, value⟩
    have value : ∀ x, 1 - 2 * g x = t * s' x * (1 - 2 * (((f x).val ∩ I).card : ℝ)) := value
    obtain ⟨φ, hφ, eq⟩ := (iff fun x => g x.val).2 ⟨rest I, t, apart_stable.1 hI, ht, fun x => by
      rw [value, sx, old]⟩
    have eq : ∀ x, x ≠ r → φ x = g x := fun x hx => congrFun eq ⟨x, hx⟩
    have gr : g r = 0 ∨ g r = 1 := by
      have := value r
      rw [sr, fr] at this
      by_cases h : 0 ∈ I
      · rw [Finset.singleton_inter_of_mem h, Finset.card_singleton] at this
        push_cast at this
        rcases ht with rfl | rfl
        · right; linarith
        · left; linarith
      · rw [Finset.singleton_inter_of_notMem h, Finset.card_empty] at this
        push_cast at this
        rcases ht with rfl | rfl
        · left; linarith
        · right; linarith
    refine complete g ?_ fun x => ?_
    · have : g = φ + (g r - φ r) • (Pi.single r 1 : X → ℝ) := by
        funext x
        by_cases h : x = r
        · subst h; simp
        · simp [Pi.single_eq_of_ne h, eq x h]
      rw [this]
      exact add_mem (Submodule.subset_span hφ) (Submodule.smul_mem _ _ a)
    · by_cases h : x = r
      · rw [h]; exact gr
      · rw [← eq x h]; exact bin φ hφ x

end SignProjection.Front
