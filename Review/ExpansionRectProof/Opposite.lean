module

public import Review.ExpansionProof.ExpansionDefs

@[expose] public section

/-!
# Systems on opposite sides at arbitrary codimension

A space of codimension at least a determines a coordinates from the other
ones. Expose the free rows first and charge the column system there. The
row system then prescribes the remaining a rows.
-/

noncomputable section
namespace FiniteMath.Boundary.LinkSteps

open Finset Module Expansion
open scoped Classical

variable {m n k l a b : ℕ} {r p q u : ℝ}

private theorem word_injective {y z : Word m} (h : ∀ i, letter (y i) = letter (z i)) : y = z := by
  funext i
  have hi := h i
  generalize y i = a at *
  generalize z i = b at *
  fin_cases a <;> fin_cases b <;> norm_num [letter] at *

theorem weight_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hru : r ≤ u) (hpu : p ≤ u) (hqu : q ≤ u)
    (x : Sample m l) : weight r p q x ≤ u^(m*l) := by
  have hcol (y : Word m) : colMass r p q y ≤ u^m := by
    calc _ ≤ ∏ _i : Fin m, u := prod_le_prod₀ (fun _ _ => entryMass_nonneg hr hp hq _) (fun i _ => by
          generalize y i = c
          fin_cases c
          · exact hru
          · exact hpu
          · exact hqu)
      _ = _ := by simp
  calc _ ≤ ∏ _j : Fin l, u^m :=
        prod_le_prod₀ (fun _ _ => colMass_nonneg hr hp hq _) (fun j _ => hcol (x j))
    _ = _ := by simp [pow_mul]

/-- An event with at most one sample costs one weight. -/
theorem prob_single_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hru : r ≤ u) (hpu : p ≤ u)
    (hqu : q ≤ u) {Q : Sample m l → Prop} (hQ : ∀ y z, Q y → Q z → y = z) :
    prob r p q Q ≤ u^(m*l) := by
  by_cases h : ∃ y, Q y
  · obtain ⟨y, hy⟩ := h
    rw [prob, Fintype.sum_eq_single y (fun z hz => ite_eq_right fun h => hz (hQ z y h hy)),
      ite_eq_left hy]
    exact weight_le hr hp hq hru hpu hqu y
  · have : prob r p q Q = 0 := sum_eq_zero fun y _ => ite_eq_right fun hy => h ⟨y, hy⟩
    rw [this]
    exact pow_nonneg (hr.trans hru) _

/-- Choose m−a rows that determine every vector of V. -/
theorem free_rows (V : Core.Space m) (h : finrank ℝ V + a ≤ m) :
    ∃ (s : Fin (m-a) → Fin m) (t : Fin a → Fin m), Function.Injective s ∧ Function.Injective t ∧
      (∀ i j, s i ≠ t j) ∧ ∀ x ∈ V, ∀ y ∈ V, (∀ i, x (s i) = y (s i)) → x = y := by
  obtain ⟨P⟩ := Core.exists_chart V
  have hc : (univ.image P.idx).card = finrank ℝ V := by
    rw [card_image_of_injective _ P.idx.injective, card_univ, Fintype.card_fin]
  obtain ⟨F, hF, hcard⟩ := exists_superset_card_eq (s := univ.image P.idx) (n := m-a)
    (by omega) (by rw [Fintype.card_fin]; omega)
  have hc' : Fᶜ.card = a := by rw [card_compl, Fintype.card_fin, hcard]; omega
  refine ⟨F.orderEmbOfFin hcard, Fᶜ.orderEmbOfFin hc', (F.orderEmbOfFin hcard).injective,
    (Fᶜ.orderEmbOfFin hc').injective, fun i j he => ?_, fun x hx y hy hxy => ?_⟩
  · exact mem_compl.mp (Fᶜ.orderEmbOfFin_mem hc' j) (he ▸ F.orderEmbOfFin_mem hcard i)
  · have he : (⟨x, hx⟩ : V) = ⟨y, hy⟩ := by
      apply P.read.injective
      funext j
      rw [P.read_apply, P.read_apply]
      have hj : P.idx j ∈ Set.range (F.orderEmbOfFin hcard) := by
        rw [range_orderEmbOfFin]
        exact hF (mem_image_of_mem _ (mem_univ j))
      obtain ⟨i, hi⟩ := hj
      rw [← hi]
      exact hxy i
    exact congrArg Subtype.val he

/-- A test on the free rows and the occurrence of V. -/
theorem occurs_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : r+p+q = 1)
    (hru : r ≤ u) (hpu : p ≤ u) (hqu : q ≤ u)
    {V : Core.Space m} {s : Fin k → Fin m} {t : Fin a → Fin m}
    (hs : Function.Injective s) (ht : Function.Injective t) (hst : ∀ i j, s i ≠ t j)
    (hV : ∀ x ∈ V, ∀ y ∈ V, (∀ i, x (s i) = y (s i)) → x = y) (E : Sample k n → Prop) :
    prob r p q (fun x : Sample m n => occurs V x ∧ E (subSample s id x)) ≤
      prob r p q E * u^(a*n) := by
  let Q (y : Sample k n) (z : Sample a n) := ∃ x : Sample m n,
    occurs V x ∧ subSample s id x = y ∧ subSample t id x = z
  have hQ (y : Sample k n) (z z' : Sample a n) (h : Q y z) (h' : Q y z') : z = z' := by
    obtain ⟨x, hx, hy, rfl⟩ := h
    obtain ⟨x', hx', hy', rfl⟩ := h'
    have he : x = x' := by
      funext j
      refine word_injective fun i => ?_
      have h₀ := hV _ (hx j) _ (hx' j) (fun i => by
        have := congrFun (congrFun (hy.trans hy'.symm) j) i
        change (letter (x j (s i)) : ℝ) = letter (x' j (s i))
        rw [show x j (s i) = x' j (s i) from this])
      exact Int.cast_injective (α := ℝ) (congrFun h₀ i)
    rw [he]
  refine le_trans (prob_mono hr hp hq (F := fun x : Sample m n =>
    E (readBlock (Prod.map id s) x) ∧ Q (readBlock (Prod.map id s) x) (readBlock (Prod.map id t) x))
    fun x h => ⟨h.2, x, h.1, rfl, rfl⟩) ?_
  exact prob_blocks_and_le hr hp hq hsum (Function.injective_id.prodMap hs)
    (Function.injective_id.prodMap ht) (fun i j h => hst i.2 j.2 (congrArg Prod.snd h)) E Q
    (fun y _ => prob_single_le hr hp hq hru hpu hqu (hQ y))

theorem actual_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : r+p+q = 1)
    (hru : r ≤ u) (hpu : p ≤ u) (hqu : q ≤ u) (V : Core.Space m) (h : finrank ℝ V + a ≤ m) :
    actual r p q V ≤ u^a := by
  obtain ⟨s, t, hs, ht, hst, hV⟩ := free_rows V h
  have := occurs_le (n := 1) hr hp hq hsum hru hpu hqu hs ht hst hV (fun _ => True)
  simpa only [and_true, prob_occurs, pow_one, prob_true hsum, one_mul, mul_one] using this

theorem opposite_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : r+p+q = 1)
    (hru : r ≤ u) (hpu : p ≤ u) (hqu : q ≤ u) (V : Core.Space m) (U : Core.Space n)
    (hV : finrank ℝ V + a ≤ m) (hU : finrank ℝ U + b ≤ n) :
    prob r p q (fun x : Sample m n => occurs V x ∧ occurs U (transpose x)) ≤
      u^(a*n + b*(m-a)) := by
  obtain ⟨s, t, hs, ht, hst, h⟩ := free_rows V hV
  refine le_trans (prob_mono hr hp hq (F := fun x : Sample m n =>
    occurs V x ∧ (fun y => occurs U (transpose y)) (subSample s id x))
    fun x h => ⟨h.1, fun i => h.2 (s i)⟩) ?_
  refine (occurs_le hr hp hq hsum hru hpu hqu hs ht hst h
    (fun y => occurs U (transpose y))).trans ?_
  rw [prob_transpose (occurs U), prob_occurs, mul_comm, pow_add, pow_mul u b]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hr.trans hru) _)
  refine pow_le_pow_left₀ ?_ (actual_le hr hp hq hsum hru hpu hqu U hU) _
  refine sum_nonneg fun y _ => ?_
  split
  · exact colMass_nonneg hr hp hq _
  · exact le_rfl

end FiniteMath.Boundary.LinkSteps
end
