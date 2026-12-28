module

public import Review.ProductParityGraphsProof.Determined
public import Review.ProductQuotaProof.Optimum
public import Review.ProductQuotaProof.Words

@[expose] public section

/-! # Isomorphism classes of graphs and normal words -/

noncomputable section
namespace SignProjection.Quota

open Set SignProjection.Front
open scoped Classical

/-- The places of the letters `true`. -/
def places (w : List Bool) : Set ℕ := {i | w[i]? = some true}

def wordOf (U : Set ℕ) (m : ℕ) : List Bool := (List.range m).map fun i => decide (i ∈ U)

@[simp] theorem wordOf_length (U : Set ℕ) (m : ℕ) : (wordOf U m).length = m := by simp [wordOf]

theorem wordOf_places (w : List Bool) : wordOf (places w) w.length = w := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [wordOf, List.getElem_map, List.getElem_range, places, mem_setOf_eq]
  rw [List.getElem?_eq_getElem h2]
  cases w[i] <;> simp

theorem wordOf_congr {U U' : Set ℕ} {m : ℕ} (h : ∀ i < m, i ∈ U ↔ i ∈ U') :
    wordOf U m = wordOf U' m := by
  refine List.map_congr_left fun i hi => ?_
  simp [h i (List.mem_range.1 hi)]

theorem wordOf_succ (U : Set ℕ) (m : ℕ) : wordOf U (m+1) = wordOf U m ++ [decide (m ∈ U)] := by
  simp [wordOf, List.range_succ]

theorem mem_places_wordOf {U : Set ℕ} {m i : ℕ} (hi : i < m) : i ∈ places (wordOf U m) ↔ i ∈ U := by
  simp [places, wordOf, List.getElem?_range hi]

theorem places_zero {k : ℕ} {w : List Bool} (h : w ∈ Normal k) : 0 ∉ places w := by
  intro c
  apply h.2
  rw [List.head?_eq_getElem?]
  exact c

/-- Removing the place `0` gives a normal word. -/
theorem wordOf_normal (U : Set ℕ) (m : ℕ) : wordOf (U \ {0}) m ∈ Normal m := by
  refine ⟨by simp, ?_⟩
  cases m with
  | zero => simp [wordOf]
  | succ m => simp [wordOf, List.range_succ_eq_map]

/-- The two counts of the graph of a word. -/
theorem run_wordOf (U : Set ℕ) (m : ℕ) : run (wordOf U m) (1,1) =
    (cl (placed U m) Finset.univ, cl (placed U m)ᶜ Finset.univ) := by
  induction m with
  | zero => simp [wordOf, Finset.univ_eq_empty, cl_empty]
  | succ m ih =>
    rw [wordOf_succ, run_snoc, ih, placed_compl, placed_compl,
      placed_cl U U m fun _ _ => Iff.rfl, placed_cl Uᶜ Uᶜ m fun _ _ => Iff.rfl]
    by_cases h : m ∈ U
    · have h' : m ∉ Uᶜ := fun c => c h
      simp [h, two_mul]
    · have h' : m ∈ Uᶜ := h
      simp [h, two_mul]

theorem cl_iso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : cl G Finset.univ = cl H Finset.univ := by
  have : G = H.comap e.toEquiv.toEmbedding := by
    ext v w; exact e.map_adj_iff.symm
  rw [this, ← cl_map, Finset.map_univ_equiv]

def isoCompl {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : Gᶜ ≃g Hᶜ :=
  ⟨e.toEquiv, by
    intro a b
    simp only [SimpleGraph.compl_adj]
    rw [show H.Adj (e.toEquiv a) (e.toEquiv b) ↔ G.Adj a b from e.map_adj_iff,
      e.toEquiv.injective.ne_iff]⟩

theorem cliqueNumber_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) : cliqueNumber G k = cliqueNumber H k := by
  have : {C : Finset W | H.IsClique ↑C ∧ C.card = k} =
      (fun C : Finset V => C.map e.toEquiv.toEmbedding) '' {C | G.IsClique ↑C ∧ C.card = k} := by
    ext C
    constructor
    · rintro ⟨c, h⟩
      refine ⟨C.map e.symm.toEquiv.toEmbedding, ⟨?_, by simpa using h⟩, ?_⟩
      · intro a ha b hb ne
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        exact e.symm.map_adj_iff.2 (c ha' hb' fun h => ne (by rw [h]))
      · change (C.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = C
        rw [Finset.map_map]
        convert Finset.map_refl
        ext x; exact e.toEquiv.apply_symm_apply x
    · rintro ⟨C, ⟨c, h⟩, rfl⟩
      refine ⟨?_, by simpa using h⟩
      intro a ha b hb ne
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact e.map_adj_iff.2 (c ha' hb' fun h => ne (by rw [h]))
  rw [cliqueNumber, cliqueNumber, this,
    ncard_image_of_injective _ (Finset.map_injective _)]

theorem placed_numbers (U : Set ℕ) (m : ℕ) (v w : Fin m) :
    (placed U m).Adj v w ↔ (numbers U).Adj v.val w.val :=
  and_congr_left fun _ => by rw [ne_eq, ne_eq, Fin.ext_iff]

theorem placed_congr {U U' : Set ℕ} {m : ℕ} (h : ∀ i, 0 < i → i < m → (i ∈ U ↔ i ∈ U')) :
    placed U m = placed U' m := by
  ext v w
  rw [placed_numbers, placed_numbers]
  refine and_congr_right fun ne => h _ ?_ (max_lt v.isLt w.isLt)
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · exact lt_max_of_lt_right (by omega)
  · exact lt_max_of_lt_left (by omega)

/-- Isomorphic graphs of words have the same letters after the first. -/
theorem letters_of_iso {U U' : Set ℕ} {m : ℕ} (e : placed U m ≃g placed U' m) :
    ∀ i, 0 < i → i < m → (i ∈ U ↔ i ∈ U') := by
  refine word_eq ?_
  rw [← word_cliquePoly (G := placed U m) (Equiv.refl _) (placed_numbers U m),
    ← word_cliquePoly (G := placed U' m) (Equiv.refl _) (placed_numbers U' m)]
  ext k
  rw [cliquePoly_coeff, cliquePoly_coeff, cliqueNumber_iso e]

theorem normal_eq {k : ℕ} {w w' : List Bool} (h : w ∈ Normal k) (h' : w' ∈ Normal k)
    (e : ∀ i, 0 < i → i < k → (i ∈ places w ↔ i ∈ places w')) : w = w' := by
  rw [← wordOf_places w, ← wordOf_places w', h.1, h'.1]
  refine wordOf_congr fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · exact iff_of_false (places_zero h) (places_zero h')
  · exact e i pos hi

/-- Every threshold graph on `Fin m` is that of a normal word. -/
theorem normal_of_threshold {m : ℕ} {G : SimpleGraph (Fin m)} (t : Threshold G) :
    ∃ w ∈ Normal m, Nonempty (G ≃g placed (places w) m) := by
  obtain ⟨e, U, h⟩ := t.word
  let w := wordOf (U \ {0}) m
  refine ⟨w, wordOf_normal U m, ?_⟩
  have same : placed U m = placed (places w) m := placed_congr fun i pos hi => by
    rw [mem_places_wordOf hi]
    exact ⟨fun h => ⟨h, by simp; omega⟩, fun h => h.1⟩
  rw [← same]
  refine ⟨⟨e.trans (finCongr (Fintype.card_fin m)), ?_⟩⟩
  intro a b
  rw [placed_numbers, h]
  rfl

/-- The pair of an answer is a maximal pair. -/
theorem Correct.front {k x : ℕ} {a : Answer} (h : Correct k x a) :
    (a.1, a.2.1) ∈ front k := by
  have r := run_reach (decode k a.2.2.2)
  rw [decode_length, h.letters] at r
  obtain ⟨⟨p, q⟩, hq, le⟩ := r.le_front
  obtain ⟨w, hw, e⟩ := reach_word (front_reach hq)
  have l1 : a.1 ≤ p := le.1
  have l2 : a.2.1 ≤ q := le.2
  have := h.top w hw (by rw [e]; exact h.enough.trans l1)
  rw [e] at this
  unfold Before at this
  have : p = a.1 ∧ q = a.2.1 := by simp only at this; omega
  rw [← this.1, ← this.2]; exact hq

/-- The number of isomorphism classes of graphs with a maximal pair. -/
theorem class_count {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ front m) :
    ((fun G : SimpleGraph (Fin m) => {H : SimpleGraph (Fin m) | Nonempty (G ≃g H)}) ''
      {G | (cl G Finset.univ, cl Gᶜ Finset.univ) = p}).ncard = wordCount m p := by
  let S := {w ∈ Normal m | run w (1,1) = p}
  let Φ : List Bool → Set (SimpleGraph (Fin m)) := fun w =>
    {H | Nonempty (placed (places w) m ≃g H)}
  have pair {w : List Bool} (h : w ∈ Normal m) : run w (1,1) =
      (cl (placed (places w) m) Finset.univ, cl (placed (places w) m)ᶜ Finset.univ) := by
    rw [← run_wordOf]
    conv_lhs => rw [← wordOf_places w, h.1]
  have eq : (fun G : SimpleGraph (Fin m) => {H : SimpleGraph (Fin m) | Nonempty (G ≃g H)}) ''
      {G | (cl G Finset.univ, cl Gᶜ Finset.univ) = p} = Φ '' S := by
    ext c
    constructor
    · rintro ⟨G, hG, rfl⟩
      have t : Threshold G := graph_threshold G (by
        rw [Fintype.card_fin]; rw [show (cl G Finset.univ, cl Gᶜ Finset.univ) = p from hG]; exact hp)
      obtain ⟨w, hw, ⟨e⟩⟩ := normal_of_threshold t
      refine ⟨w, ⟨hw, ?_⟩, ?_⟩
      · rw [pair hw, ← cl_iso e, ← cl_iso (isoCompl e)]; exact hG
      · ext H
        exact ⟨fun ⟨f⟩ => ⟨e.trans f⟩, fun ⟨f⟩ => ⟨e.symm.trans f⟩⟩
    · rintro ⟨w, ⟨hw, h⟩, rfl⟩
      exact ⟨placed (places w) m, (pair hw).symm.trans h, rfl⟩
  rw [eq, wordCount]
  refine InjOn.ncard_image fun w hw w' hw' h => ?_
  have : placed (places w') m ∈ Φ w := by
    rw [show Φ w = Φ w' from h]; exact ⟨SimpleGraph.Iso.refl⟩
  obtain ⟨e⟩ := this
  exact normal_eq hw.1 hw'.1 (letters_of_iso e)

end SignProjection.Quota
