module

public import Review.NearFair.Fiber
public import Review.NearFair.CopyAssembly

@[expose] public section

/-!
# Intersections of distinct first-scale row labels

Distinct supports expose a fresh constrained coordinate. Equal supports are
handled by finite Boolean identities on three or four coordinates.
-/

namespace NearFair

open Finset Tikhomirov

noncomputable section

instance triplePatternDecidable (a b : Bool) : DecidablePred (triplePattern a b) :=
  fun x => inferInstanceAs (Decidable (x 1 = xor a (x 0) ∧ x 2 = xor b (x 0)))

instance pairPatternDecidable (t : Fin 3) (a b : Bool) : DecidablePred (pairPattern t a b) := by
  intro x
  unfold pairPattern
  split <;> infer_instance

theorem triplePattern_unique (a b : Bool) (x y : Fin 3 → Bool)
    (hx : triplePattern a b x) (hy : triplePattern a b y) (h0 : x 0 = y 0) : x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact hx.1.trans ((congrArg (xor a) h0).trans hy.1.symm)
  · exact hx.2.trans ((congrArg (xor b) h0).trans hy.2.symm)

def pairDependent (t : Fin 3) (i : Fin 4) : Prop :=
  if t = 0 then i = 1 ∨ i = 3 else i = 2 ∨ i = 3

instance pairDependentDecidable (t : Fin 3) : DecidablePred (pairDependent t) :=
  fun i => inferInstanceAs (Decidable (if t = 0 then i = 1 ∨ i = 3 else i = 2 ∨ i = 3))

theorem pairDependent_card (t : Fin 3) : Fintype.card {i // pairDependent t i} = 2 := by
  fin_cases t <;> decide

theorem pairPattern_unique (t : Fin 3) (a b : Bool) (x y : Fin 4 → Bool)
    (hx : pairPattern t a b x) (hy : pairPattern t a b y)
    (hkeep : ∀ i, ¬pairDependent t i → x i = y i) : x = y := by
  fin_cases t
  all_goals funext i; fin_cases i
  all_goals first
    | exact hkeep _ (by decide)
    | exact hx.1.trans ((congrArg (xor a) (hkeep _ (by decide))).trans hy.1.symm)
    | exact hx.2.trans ((congrArg (xor b) (hkeep _ (by decide))).trans hy.2.symm)

theorem triplePattern_mass_le {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h) (a b : Bool) :
    columnMass p (triplePattern a b) ≤ h ^ 2 := by
  have hc : Fintype.card {i : Fin 3 // i ≠ 0} = 2 := by decide
  rw [← hc]
  apply columnMass_le_of_unique_fibers hp0 hp1 hh hp hpc (fun i : Fin 3 => i ≠ 0)
  intro x y hx hy hkeep
  exact triplePattern_unique a b x y hx hy (hkeep 0 (by simp))

theorem pairPattern_mass_le {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h) (t : Fin 3) (a b : Bool) :
    columnMass p (pairPattern t a b) ≤ h ^ 2 := by
  rw [← pairDependent_card t]
  apply columnMass_le_of_unique_fibers hp0 hp1 hh hp hpc (pairDependent t)
  exact pairPattern_unique t a b

def copy2Support {n : ℕ} : Copy2Label n → Finset (Fin n)
  | Sum.inl (s, _, _ ) => s.val
  | Sum.inr (s, _, _, _) => s.val

theorem selectedRows_mem {n r : ℕ} (s : RowSupport n r) (i : Fin r) :
    selectedRows s i ∈ s.val := s.val.orderEmbOfFin_mem s.property i

theorem exists_selectedRows {n r : ℕ} (s : RowSupport n r) {i : Fin n}
    (hi : i ∈ s.val) : ∃ j, selectedRows s j = i := by
  have hr : Set.range (selectedRows s) = (s.val : Set (Fin n)) :=
    s.val.range_orderEmbOfFin s.property
  have hi' : i ∈ (s.val : Set (Fin n)) := hi
  rw [← hr] at hi'
  exact hi'

theorem copy2Pattern_mass_le {n : ℕ} {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h) (l : Copy2Label n) :
    columnMass p (copy2Pattern l) ≤ h ^ 2 := by
  rcases l with ⟨s, a, b⟩ | ⟨s, t, a, b⟩
  · rw [copy2Pattern_inl, columnMass_embedding]
    exact triplePattern_mass_le hp0 hp1 hh hp hpc a b
  · rw [copy2Pattern_inr, columnMass_embedding]
    exact pairPattern_mass_le hp0 hp1 hh hp hpc t a b

theorem copy2Pattern_update_outside {n : ℕ} (l : Copy2Label n) (j : Fin n)
    (hj : j ∉ copy2Support l) (x : Fin n → Bool) (b : Bool) :
    copy2Pattern l (Function.update x j b) ↔ copy2Pattern l x := by
  have hrestrict {r : ℕ} (s : RowSupport n r) (h : j ∉ s.val) :
      (fun i => Function.update x j b (selectedRows s i)) = (fun i => x (selectedRows s i)) := by
    funext i
    have hne : selectedRows s i ≠ j := by
      intro he
      apply h
      rw [← he]
      exact selectedRows_mem s i
    exact Function.update_of_ne hne b x
  rcases l with ⟨s, a, c⟩ | ⟨s, t, a, c⟩
  · change triplePattern a c (fun i => Function.update x j b (selectedRows s i)) ↔ _
    rw [hrestrict s hj]
    rfl
  · change pairPattern t a c (fun i => Function.update x j b (selectedRows s i)) ↔ _
    rw [hrestrict s hj]
    rfl

theorem triplePattern_neighbor (a b : Bool) (i : Fin 3) :
    ∃ j : Fin 3, j ≠ i ∧ ∃ c : Bool, ∀ x,
      triplePattern a b x → x i = xor c (x j) := by
  revert a b i
  unfold triplePattern
  decide

theorem pairPattern_neighbor (t : Fin 3) (a b : Bool) (i : Fin 4) :
    ∃ j : Fin 4, j ≠ i ∧ ∃ c : Bool, ∀ x,
      pairPattern t a b x → x i = xor c (x j) := by
  revert t a b i
  decide

theorem copy2Pattern_neighbor {n : ℕ} (l : Copy2Label n) (i : Fin n)
    (hi : i ∈ copy2Support l) :
    ∃ j : Fin n, j ≠ i ∧ ∃ c : Bool, ∀ x,
      copy2Pattern l x → x i = xor c (x j) := by
  rcases l with ⟨s, a, b⟩ | ⟨s, t, a, b⟩
  · obtain ⟨i', rfl⟩ := exists_selectedRows s hi
    obtain ⟨j, hji, c, hc⟩ := triplePattern_neighbor a b i'
    exact ⟨selectedRows s j, (selectedRows s).injective.ne hji, c,
      fun x hx => hc (fun k => x (selectedRows s k)) hx⟩
  · obtain ⟨i', rfl⟩ := exists_selectedRows s hi
    obtain ⟨j, hji, c, hc⟩ := pairPattern_neighbor t a b i'
    exact ⟨selectedRows s j, (selectedRows s).injective.ne hji, c,
      fun x hx => hc (fun k => x (selectedRows s k)) hx⟩

theorem copy2Pattern_inter_fresh_le {n : ℕ} {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h) (l l' : Copy2Label n)
    (i : Fin n) (hi : i ∈ copy2Support l') (hni : i ∉ copy2Support l) :
    columnMass p (fun x => copy2Pattern l x ∧ copy2Pattern l' x) ≤ h ^ 3 := by
  obtain ⟨j, hji, c, hc⟩ := copy2Pattern_neighbor l' i hi
  have hm : columnMass p (fun x => copy2Pattern l x ∧ copy2Pattern l' x) ≤
      columnMass p (fun x => copy2Pattern l x ∧ x i = xor c (x j)) :=
    prob_mono (isLaw_bernVec hp0 hp1 (Fin n)).nonneg
      (fun x hx => ⟨hx.1, hc x hx.2⟩)
  have hb := columnMass_copy_and_le hp0 hp1 hh hp hpc (copy2Pattern l) c hji
    (copy2Pattern_update_outside l i hni)
  calc columnMass p (fun x => copy2Pattern l x ∧ copy2Pattern l' x)
      ≤ h * columnMass p (copy2Pattern l) := hm.trans hb
    _ ≤ h * h ^ 2 := mul_le_mul_of_nonneg_left (copy2Pattern_mass_le hp0 hp1 hh hp hpc l) hh
    _ = h ^ 3 := by ring

theorem triplePattern_inter_false (a b a' b' : Bool) (hne : (a, b) ≠ (a', b')) :
    ∀ x, ¬(triplePattern a b x ∧ triplePattern a' b' x) := by
  revert a b a' b'
  decide

theorem pairPattern_inter_unique (t t' : Fin 3) (a b a' b' : Bool)
    (hne : (t, a, b) ≠ (t', a', b')) (x y : Fin 4 → Bool)
    (hx : pairPattern t a b x ∧ pairPattern t' a' b' x)
    (hy : pairPattern t a b y ∧ pairPattern t' a' b' y) (h0 : x 0 = y 0) : x = y := by
  revert t t' a b a' b' x y
  decide

theorem copy2Pattern_inter_same_support_le {n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (l l' : Copy2Label n) (hne : l ≠ l') (hs : copy2Support l = copy2Support l') :
    columnMass p (fun x => copy2Pattern l x ∧ copy2Pattern l' x) ≤ h ^ 3 := by
  rcases l with ⟨s, a, b⟩ | ⟨s, t, a, b⟩
  · rcases l' with ⟨s', a', b'⟩ | ⟨s', t', a', b'⟩
    · have hss : s = s' := Subtype.ext hs
      subst s'
      have hab : (a, b) ≠ (a', b') := by
        intro he
        apply hne
        congr 2
      have hf : ∀ x, ¬(copy2Pattern (Sum.inl (s, a, b)) x ∧
          copy2Pattern (Sum.inl (s, a', b')) x) := by
        intro x
        exact triplePattern_inter_false a b a' b' hab (fun i => x (selectedRows s i))
      simpa [columnMass, prob, ind, hf] using pow_nonneg hh 3
    · have hc := congrArg Finset.card hs
      change s.val.card = s'.val.card at hc
      rw [s.property, s'.property] at hc
      omega
  · rcases l' with ⟨s', a', b'⟩ | ⟨s', t', a', b'⟩
    · have hc := congrArg Finset.card hs
      change s.val.card = s'.val.card at hc
      rw [s.property, s'.property] at hc
      omega
    · have hss : s = s' := Subtype.ext hs
      subst s'
      have hab : (t, a, b) ≠ (t', a', b') := by
        intro he
        apply hne
        congr 2
      let P := fun x : Fin 4 → Bool => pairPattern t a b x ∧ pairPattern t' a' b' x
      change columnMass p (fun x => P (fun i => x (selectedRows s i))) ≤ _
      rw [columnMass_embedding]
      have hc : Fintype.card {i : Fin 4 // i ≠ 0} = 3 := by decide
      rw [← hc]
      apply columnMass_le_of_unique_fibers hp0 hp1 hh hp hpc (fun i : Fin 4 => i ≠ 0)
      intro x y hx hy hkeep
      exact pairPattern_inter_unique t t' a b a' b' hab x y hx hy (hkeep 0 (by simp))

/-- Distinct canonical row labels have joint single-column probability at
most the cube of the largest atom, uniformly throughout the bias interval. -/
theorem copy2Pattern_inter_le {n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (l l' : Copy2Label n) (hne : l ≠ l') :
    columnMass p (fun x => copy2Pattern l x ∧ copy2Pattern l' x) ≤ h ^ 3 := by
  classical
  by_cases hs : copy2Support l = copy2Support l'
  · exact copy2Pattern_inter_same_support_le hp0 hp1 hh hp hpc l l' hne hs
  · by_cases hsub : copy2Support l' ⊆ copy2Support l
    · have hnsub : ¬copy2Support l ⊆ copy2Support l' := fun hh' => hs (subset_antisymm hh' hsub)
      obtain ⟨i, hi, hni⟩ := not_subset.mp hnsub
      have hb := copy2Pattern_inter_fresh_le hp0 hp1 hh hp hpc l' l i hi hni
      have he : columnMass p (fun x => copy2Pattern l x ∧ copy2Pattern l' x) =
          columnMass p (fun x => copy2Pattern l' x ∧ copy2Pattern l x) :=
        prob_congr _ (fun _ => and_comm)
      exact he ▸ hb
    · obtain ⟨i, hi, hni⟩ := not_subset.mp hsub
      exact copy2Pattern_inter_fresh_le hp0 hp1 hh hp hpc l l' i hi hni

end

end NearFair
