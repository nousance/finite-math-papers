module

public import Review.CliqueMoreProof.CliqueRest
public import Review.CliqueMoreProof.CliqueSets

@[expose] public section
/-!
# The constructed graph has the prescribed number of cliques
-/
namespace CliqueMore
open Finset
open scoped Classical

variable {n y N s g m z : ℕ}

/-- The parameters leave enough vertices and a large enough target. -/
structure Fits (n y N s g m z : ℕ) : Prop where
  step : 0 < s
  checks : 0 < g ∨ m = 0
  low : g ≤ m
  room : N < 2^g
  core : m ≤ 2^N
  below : m ≤ z
  target : y < 2^(z+1)
  order : m + g + before N s g m N + (z-m) + (z-place N s g m N) + 1 ≤ n
  large : 2^m + total N s g m (word N s g m y (place N s g m N)) +
    free n N s g m * 2^place N s g m N ≤ y

/-- The graph on all natural numbers. The first n vertices are the ones that count. -/
def graph (n y N s g m : ℕ) : SimpleGraph ℕ where
  Adj u v := matrix n y N s g m u v = true
  symm := ⟨fun u v h => by
    unfold matrix at *
    rcases lt_trichotomy u v with h' | h' | h' <;> simp_all [Nat.lt_asymm]⟩
  loopless := ⟨fun u h => by simp [matrix] at h⟩

lemma graph_adj {u v : ℕ} (h : v < u) : (graph n y N s g m).Adj u v ↔
    edge N s g m (place N s g m N) (word N s g m y (place N s g m N))
      (excess y (place N s g m N) m (total N s g m (word N s g m y (place N s g m N))) (free n N s g m))
      (free n N s g m) u v = true := by
  simp only [graph, matrix, h, if_true]

lemma before_mono : Monotone (before N s g m) := fun _ _ h =>
  sum_le_sum_of_subset (range_mono h)

lemma before_succ (h : ℕ) : before N s g m (h+1) = before N s g m h + weight N s g m h := sum_range_succ _ _

/-- Adjacency of a vertex of block h to an earlier vertex. -/
lemma edge_block {b w x f h k v : ℕ} (hh : h < N) (hk : k < weight N s g m h) :
    edge N s g m b w x f (m+f+g+before N s g m h+k) v = true ↔
      if v < m then link w g (place N s g m h) (wide N s h) (rows N s g m h) v k = true
      else m+f+g+before N s g m h ≤ v ∧ v < m+f+g+before N s g m h + (wide N s h + 2*g) := by
  unfold edge
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), decide_eq_true_iff,
    show m+f+g+before N s g m h+k-(m+f+g) = before N s g m h + k by omega]
  constructor
  · rintro ⟨h', _, h1, h2, h3⟩
    have : h' = h := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := before_mono (N := N) (s := s) (g := g) (m := m) (show h'+1 ≤ h by omega)
        rw [before_succ] at this; omega
      · have := before_mono (N := N) (s := s) (g := g) (m := m) (show h+1 ≤ h' by omega)
        rw [before_succ] at this; omega
    subst this
    rw [Nat.add_sub_cancel_left] at h3
    split_ifs at h3 ⊢
    · exact h3
    · simpa using h3
  · intro h3
    refine ⟨h, mem_range.mpr hh, by omega, by omega, ?_⟩
    rw [Nat.add_sub_cancel_left]
    split_ifs at h3 ⊢
    · exact h3
    · simpa using h3

section
variable (H : Fits n y N s g m z)
include H

lemma Fits.bm : place N s g m N ≤ m := place_le H.low N

lemma Fits.order_eq : m + free n N s g m + g + before N s g m N = n := by
  have := H.order; unfold free; omega

lemma Fits.divides : 2^place N s g m N ∣
    y - (2^m + total N s g m (word N s g m y (place N s g m N))) := by
  have h := (word_spec (N := N) (s := s) H.low H.room y le_rfl).2
  have hb := H.bm
  apply (Nat.modEq_iff_dvd' (by have := H.large; omega)).mp
  refine Nat.ModEq.trans ?_ h
  have : 2^m ≡ 0 [MOD 2^place N s g m N] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hb)
  simpa using this.add_right (total N s g m (word N s g m y (place N s g m N)))

/-- The free vertices contribute exactly what the blocks leave. -/
lemma Fits.sum_free :
    (0 < excess y (place N s g m N) m (total N s g m (word N s g m y (place N s g m N))) (free n N s g m)) ∧
    ∑ j ∈ range (free n N s g m), 2^degree (place N s g m N) m
      (excess y (place N s g m N) m (total N s g m (word N s g m y (place N s g m N))) (free n N s g m)) j =
      y - (2^m + total N s g m (word N s g m y (place N s g m N))) := by
  obtain ⟨d, hd⟩ := H.divides
  have h1 := H.large
  have h2 := H.order
  have h3 := H.order_eq
  have h4 := H.below
  have hb := H.bm
  have ht := H.target
  set b := place N s g m N
  set c := total N s g m (word N s g m y b)
  set f := free n N s g m
  have q := Nat.two_pow_pos b
  have hf : f ≤ d := by
    refine Nat.le_of_mul_le_mul_left ?_ q
    rw [← hd, mul_comm]; omega
  have he : excess y b m c f = d - (f-1) := by rw [excess, hd, Nat.mul_div_cancel_left _ q]
  have hf0 : 0 < f := by omega
  have hx : 0 < excess y b m c f := by rw [he]; omega
  refine ⟨hx, ?_⟩
  have hs := rest_sum (b := b) (m := m) hx f
  have hu : excess y b m c f + (z-m) + 2^(m-b) ≤ 2^(z+1-b) := by
    have h5 : d + 2^(m-b) ≤ 2^(z+1-b) := by
      refine Nat.le_of_mul_le_mul_left ?_ q
      rw [mul_add, ← pow_add, ← pow_add, Nat.add_sub_of_le hb, Nat.add_sub_of_le (by omega), ← hd]
      omega
    omega
  rw [rest_end hx hb h4 hu (by omega)] at hs
  have : ∑ j ∈ range f, 2^(min (m+j-b) ((rest b m (excess y b m c f) j).size-1)) = d := by omega
  rw [hd, ← this, mul_sum]
  exact sum_congr rfl fun j _ => by rw [degree, pow_add]

theorem Fits.count : cl (graph n y N s g m) (range n) = y := by
  obtain ⟨hx, hsum⟩ := H.sum_free
  have hb := H.bm
  have hn := H.order_eq
  have hl := H.low
  have hlarge := H.large
  have adj {u v : ℕ} (h : v < u) := graph_adj (n := n) (y := y) (N := N) (s := s) (g := g) (m := m) h
  set G := graph n y N s g m
  set b := place N s g m N
  set w := word N s g m y b
  set c := total N s g m w with hc
  set f := free n N s g m
  set x := excess y b m c f
  have core : G.IsClique (range m : Set ℕ) := by
    intro u hu v hv hne
    simp only [coe_range, Set.mem_Iio] at hu hv
    rcases lt_or_gt_of_ne hne with h | h
    · exact ((adj h).mpr (by simp [edge, hv])).symm
    · exact (adj h).mpr (by simp [edge, hu])
  have free_adj {j v : ℕ} (hj : j < f) (hv : v < m+j) : G.Adj (m+j) v ↔ v < degree b m x j := by
    rw [adj hv, edge, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, decide_eq_true_iff]
  have stageA : ∀ j ≤ f, cl G (range (m+j)) = 2^m + ∑ i ∈ range j, 2^degree b m x i := by
    intro j hj
    induction j with
    | zero => simpa using cl_complete core
    | succ j ih =>
      have hd := degree_le (x := x) hb j
      rw [← add_assoc, range_add_one, cl_attach (A := range (degree b m x j)) (by simp), ih (by omega), card_range,
        sum_range_succ, add_assoc]
      · ext v
        simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨h1, h2⟩; exact (free_adj (by omega) h1).mp h2
        · intro h; exact ⟨by omega, (free_adj (by omega) (by omega)).mpr h⟩
      · have key {u v : ℕ} (hu : u < degree b m x j) (hv : v < u) : G.Adj u v := by
          rcases lt_or_ge u m with h | h
          · exact core (by simpa using h) (by simp; omega) (by omega)
          · obtain ⟨h1, h2⟩ := chain hx hb h hu
            have := (free_adj (j := u-m) (v := v) (by omega) (by omega)).mpr (by omega)
            rwa [Nat.add_sub_of_le h] at this
        intro u hu v hv hne
        simp only [coe_range, Set.mem_Iio] at hu hv
        rcases lt_or_gt_of_ne hne with h | h
        · exact (key hv h).symm
        · exact key hu h
  have stageB : ∀ j ≤ g, cl G (range (m+f+j)) = 2^m + ∑ i ∈ range f, 2^degree b m x i +
      ∑ i ∈ range j, 2^(i + if w.testBit i then 1 else 0) := by
    intro j hj
    induction j with
    | zero => simpa using stageA f le_rfl
    | succ j ih =>
      have hd : (j + if w.testBit j then 1 else 0) ≤ m := by split_ifs <;> omega
      rw [← add_assoc, range_add_one,
        cl_attach (A := range (j + if w.testBit j then 1 else 0)) (by simp), ih (by omega), card_range,
        sum_range_succ, add_assoc]
      · ext v
        simp only [mem_filter, mem_range]
        have e {v : ℕ} (hv : v < m+f+j) : G.Adj (m+f+j) v ↔ v < j + if w.testBit j then 1 else 0 := by
          rw [adj hv, edge, if_neg (by omega), if_neg (by omega), if_pos (by omega),
            Nat.add_sub_cancel_left, decide_eq_true_iff]
        constructor
        · rintro ⟨h1, h2⟩; exact (e h1).mp h2
        · intro h; exact ⟨by omega, (e (by omega)).mpr h⟩
      · exact core.subset (by simpa using hd)
  have stageC : ∀ h ≤ N, cl G (range (m+f+g+before N s g m h)) = 2^m + ∑ i ∈ range f, 2^degree b m x i +
      ∑ i ∈ range g, 2^(i + if w.testBit i then 1 else 0) +
      ∑ i ∈ range h, added w g m (place N s g m i) (wide N s i) (rows N s g m i) := by
    intro h hh
    induction h with
    | zero => simpa [before] using stageB g le_rfl
    | succ h ih =>
      rw [before_succ, sum_range_succ, ← add_assoc, ← add_assoc, ← ih (by omega)]
      set E := m+f+g+before N s g m h with hE
      have hmE : m ≤ E := by omega
      by_cases h0 : rows N s g m h = 0
      · simp [weight, h0, added]
      have hw : weight N s g m h = wide N s h + 2*g + rows N s g m h := if_neg h0
      have eb {k v : ℕ} (hk : k < weight N s g m h) (hv : v < E+k) := (adj hv).trans
        (edge_block (b := b) (w := w) (x := x) (f := f) (v := v) (show h < N by omega) hk)
      have glue := cl_union (G := G) (A := range E) (B := range m ∪ Ico E (E + weight N s g m h)) (by
        intro u hu hu' v hv hv' ha
        simp only [mem_range, mem_union, mem_Ico, not_or, not_lt] at hu hu' hv hv'
        have hv2 := hv.resolve_left (by omega)
        have := (eb (k := v-E) (v := u) (by omega) (by omega)).mp (by
          rw [Nat.add_sub_of_le hv2.1]; exact ha.symm)
        rw [if_neg (by omega)] at this
        omega)
      rw [show range E ∪ (range m ∪ Ico E (E + weight N s g m h)) = range (E + weight N s g m h) by
          ext u; simp only [mem_union, mem_range, mem_Ico]; omega,
        show range E ∩ (range m ∪ Ico E (E + weight N s g m h)) = range m by
          ext u; simp only [mem_union, mem_inter, mem_range, mem_Ico]; omega,
        cl_complete core, card_range] at glue
      have block : cl G (range m ∪ Ico E (E + weight N s g m h)) =
          whole w g m (place N s g m h) (wide N s h) (rows N s g m h) := by
        rw [hw, ← add_assoc]
        rw [cl_block E (wide N s h + 2*g) (rows N s g m h) core (fun d hd => by
          have := mem_range.mp hd; omega)]
        · unfold whole
          refine sum_congr rfl fun i hi => sum_congr rfl fun T _ => ?_
          have hi := mem_range.mp hi
          rw [seen_eq]
          congr 2
          ext d
          simp only [mem_filter, mem_range]
          refine and_congr_right fun hd => ?_
          unfold Sees
          refine and_congr ?_ (forall_congr' fun k => forall_congr' fun hk => imp_congr_right fun _ => ?_)
          · by_cases hit : i = rows N s g m h
            · simp [hit]
            · simp only [hit, false_or]
              rw [G.adj_comm, add_assoc, eb (by omega) (by omega), if_pos hd]
          · rw [G.adj_comm, eb (by omega) (by omega), if_pos hd]
        · have key {k l : ℕ} (hk : k < wide N s h + 2*g) (hl : l < k) : G.Adj (E+k) (E+l) := by
            rw [eb (by omega) (by omega), if_neg (by omega)]; omega
          intro k hk l hl hne
          rcases lt_or_gt_of_ne hne with h | h
          · exact (key hl h).symm
          · exact key hk h
        · intro k hk i hi
          rw [add_assoc, eb (by omega) (by omega), if_neg (by omega)]; omega
        · have key {i j : ℕ} (hi : i < rows N s g m h) (hj : j < i) :
              ¬ G.Adj (E+(wide N s h + 2*g)+i) (E+(wide N s h + 2*g)+j) := by
            rw [add_assoc E _ i, eb (by omega) (by omega), if_neg (by omega)]; omega
          intro i hi j hj ha
          rcases lt_trichotomy i j with h | h | h
          · exact key hj h ha.symm
          · subst h; exact G.loopless.irrefl _ ha
          · exact key hi h ha
      rw [block] at glue
      have h1 := whole_ge (w := w) (g := g) (m := m) (a := place N s g m h) (ℓ := wide N s h) (t := rows N s g m h)
      rw [added_eq (by omega)]
      omega
  have final := stageC N le_rfl
  rw [hn, hsum, add_assoc _ (∑ i ∈ range g, _)] at final
  rw [final, hc]
  unfold total
  unfold total at hc
  omega

/-- The same as a graph on `Fin n`. -/
theorem Fits.realizes : ∃ G : SimpleGraph (Fin n),
    #(univ.filter fun S : Finset (Fin n) => G.IsClique (S : Set (Fin n))) = y ∧
    ∀ i j, G.Adj i j ↔ matrix n y N s g m i j = true :=
  ⟨(graph n y N s g m).comap Fin.val, (card_cl _ _ fun _ _ => Iff.rfl).trans H.count, fun _ _ => Iff.rfl⟩

end
end CliqueMore
