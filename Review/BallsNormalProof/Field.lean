module

public import Review.BallsNormalProof.Tables

@[expose] public section

/-! # The Gaussian field of the scores -/

noncomputable section
namespace BallsNormal
open Finset MeasureTheory
open scoped Classical ENNReal

variable {n : ℕ} {I J : Finset (Fin n)}

def lift (A : Finset I) : Finset (Fin n) := A.map (Function.Embedding.subtype _)

def place (I J : Finset (Fin n)) : Free I ⊕ Free J → Bool × Finset (Fin n)
  | .inl A => (true, lift A.1)
  | .inr A => (false, lift A.1)

lemma place_inj : Function.Injective (place I J) := by
  rintro (A | A) (B | B) h
  · have := (Prod.ext_iff.1 h).2
    exact congrArg Sum.inl (Subtype.ext (map_injective _ this))
  · exact absurd (Prod.ext_iff.1 h).1 (by simp [place])
  · exact absurd (Prod.ext_iff.1 h).1 (by simp [place])
  · have := (Prod.ext_iff.1 h).2
    exact congrArg Sum.inr (Subtype.ext (map_injective _ this))

/-- The two families of coordinates of the field are independent standard normal families. -/
lemma field_law (I J : Finset (Fin n)) (U : Set ((Free I → ℝ) × (Free J → ℝ))) (hU : MeasurableSet U) :
    (gauss (Bool × Finset (Fin n))).real
      {ξ | ((fun A => ξ (place I J (Sum.inl A)), fun A => ξ (place I J (Sum.inr A))) : (Free I → ℝ) × (Free J → ℝ)) ∈ U} =
      ((gauss (Free I)).prod (gauss (Free J))).real U := by
  have h1 := marginal (place I J) place_inj
  have h2 := measurePreserving_sumPiEquivProdPi (X := fun _ : Free I ⊕ Free J => ℝ) (fun _ => ProbabilityTheory.gaussianReal 0 1)
  have m1 : Measurable (fun ξ : Bool × Finset (Fin n) → ℝ => fun a => ξ (place I J a)) := by fun_prop
  have m2 := h2.measurable
  have h3 : ((gauss (Free I)).prod (gauss (Free J))) = Measure.map
      (fun ξ : Bool × Finset (Fin n) → ℝ => ((fun A => ξ (place I J (Sum.inl A)), fun A => ξ (place I J (Sum.inr A))) :
        (Free I → ℝ) × (Free J → ℝ))) (gauss (Bool × Finset (Fin n))) := by
    have e := h2.map_eq
    change _ = (gauss (Free I)).prod (gauss (Free J)) at e
    rw [← e]
    change Measure.map _ (gauss (Free I ⊕ Free J)) = _
    rw [← h1, Measure.map_map m2 m1]
    rfl
  have m3 : Measurable (fun ξ : Bool × Finset (Fin n) → ℝ => ((fun A => ξ (place I J (Sum.inl A)), fun A => ξ (place I J (Sum.inr A))) :
        (Free I → ℝ) × (Free J → ℝ))) := by fun_prop
  rw [h3, map_measureReal_apply m3 hU]
  rfl

lemma lift_card (A : Finset I) : #(lift A) = #A := card_map _

lemma lift_sub (A : Finset I) (T : Finset (Fin n)) : lift A ⊆ T ↔ A ⊆ inside I T := by
  constructor
  · intro h i hi; exact (mem_inside i).2 (h (mem_map.2 ⟨i, hi, rfl⟩))
  · intro h i hi
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hi
    exact (mem_inside a).1 (h ha)

/-- A score of the field in the coordinates over I. -/
lemma field_sum {h : ℕ} {p : ℝ} {f : ℕ → ℝ} (ξ : Bool × Finset (Fin n) → ℝ) (side : Bool) {T : Finset (Fin n)}
    (hT : T ⊆ I) : field h p f ξ (side, T) = ∑ A : Free I, alpha h p f I T A * ξ (side, lift A.1) := by
  unfold field alpha
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  symm
  refine sum_bij (fun A _ => lift A.1) ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_filter, mem_powerset, lift_card]
    exact ⟨(lift_sub _ _).2 (mem_filter.1 hA).2, A.2⟩
  · intro A _ B _ h; exact Subtype.ext (map_injective _ h)
  · intro B hB
    rw [mem_filter, mem_powerset] at hB
    have e : lift (inside I B) = B := by
      ext i; unfold lift; rw [mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact (mem_inside a).1 ha
      · intro hi; exact ⟨⟨i, hT (hB.1 hi)⟩, (mem_inside _).2 hi, rfl⟩
    refine ⟨⟨inside I B, by rw [← lift_card, e]; exact hB.2⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, e⟩
    exact (lift_sub _ _).1 (by rw [e]; exact hB.1)
  · intro A _; rw [lift_card]

/-- The rows and the columns that occur in a list of indices. -/
def rowsOf {k : ℕ} (L : Fin k → Bool × Finset (Fin n)) : Finset (Fin n) := univ.biUnion fun i => if (L i).1 then (L i).2 else ∅
def colsOf {k : ℕ} (L : Fin k → Bool × Finset (Fin n)) : Finset (Fin n) := univ.biUnion fun i => if (L i).1 then ∅ else (L i).2

lemma rows_card {k h : ℕ} {L : Fin k → Bool × Finset (Fin n)} (hL : ∀ i, #(L i).2 = h) :
    #(rowsOf L) ≤ k * h ∧ #(colsOf L) ≤ k * h := by
  have e : (k * h : ℕ) = ∑ _i : Fin k, h := by simp
  constructor
  · refine card_biUnion_le.trans ?_
    rw [e]; refine sum_le_sum fun i _ => ?_
    split_ifs; exacts [(hL i).le, by simp]
  · refine card_biUnion_le.trans ?_
    rw [e]; refine sum_le_sum fun i _ => ?_
    split_ifs; exacts [by simp, (hL i).le]

/-- The coefficients of a family of combinations in the coordinates of the two strips. -/
def alphaR {k T : ℕ} (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (L : Fin k → Bool × Finset (Fin n)) (c : Fin T → Fin k → ℝ)
    (I : Finset (Fin n)) (a : Fin T) (A : Free I) : ℝ := ∑ i, if (L i).1 then c a i * alpha h p f I (L i).2 A else 0
def alphaC {k T : ℕ} (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (L : Fin k → Bool × Finset (Fin n)) (c : Fin T → Fin k → ℝ)
    (I : Finset (Fin n)) (a : Fin T) (A : Free I) : ℝ := ∑ i, if (L i).1 then 0 else c a i * alpha h p f I (L i).2 A

lemma split_form {k T h : ℕ} {p : ℝ} {f : ℕ → ℝ} (L : Fin k → Bool × Finset (Fin n)) (c : Fin T → Fin k → ℝ)
    (x : Free I → ℝ) (y : Free J → ℝ) (a : Fin T) :
    form (alphaR h p f L c I) x a + form (alphaC h p f L c J) y a =
      ∑ i, c a i * (if (L i).1 then ∑ A, alpha h p f I (L i).2 A * x A else ∑ A, alpha h p f J (L i).2 A * y A) := by
  unfold form alphaR alphaC
  simp only [sum_mul]
  rw [sum_comm, sum_comm (s := (univ : Finset (Free J))), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs
  · simp only [zero_mul, sum_const_zero, add_zero, mul_sum]
    exact sum_congr rfl fun A _ => by ring
  · simp only [zero_mul, sum_const_zero, zero_add, mul_sum]
    exact sum_congr rfl fun A _ => by ring

lemma field_pairs {k T h : ℕ} {p : ℝ} {f : ℕ → ℝ} (L : Fin k → Bool × Finset (Fin n)) (c : Fin T → Fin k → ℝ) (t : Fin T → ℝ) :
    (gauss (Bool × Finset (Fin n))).real {ξ | ∀ a, t a < ∑ i, c a i * field h p f ξ (L i)} =
      ((gauss (Free (rowsOf L))).prod (gauss (Free (colsOf L)))).real
        (pairs (alphaR h p f L c (rowsOf L)) (alphaC h p f L c (colsOf L)) t) := by
  rw [← field_law _ _ _ (pairs_meas _ _ _)]
  congr 1
  ext ξ
  simp only [pairs, Set.mem_setOf_eq, split_form]
  refine forall_congr' fun a => ?_
  have : ∀ i, field h p f ξ (L i) = if (L i).1 then
      ∑ A, alpha h p f (rowsOf L) (L i).2 A * ξ (place (rowsOf L) (colsOf L) (Sum.inl A)) else
      ∑ A, alpha h p f (colsOf L) (L i).2 A * ξ (place (rowsOf L) (colsOf L) (Sum.inr A)) := by
    intro i
    by_cases hi : (L i).1 = true
    · rw [if_pos hi]
      have sub : (L i).2 ⊆ rowsOf L := by
        intro x hx; exact mem_biUnion.2 ⟨i, mem_univ _, by rw [if_pos hi]; exact hx⟩
      have := field_sum (h := h) (p := p) (f := f) ξ true sub
      refine Eq.trans ?_ this
      congr 1; exact Prod.ext hi rfl
    · rw [if_neg hi]
      have hi' : (L i).1 = false := by simpa using hi
      have sub : (L i).2 ⊆ colsOf L := by
        intro x hx; exact mem_biUnion.2 ⟨i, mem_univ _, by rw [if_neg hi]; exact hx⟩
      have := field_sum (h := h) (p := p) (f := f) ξ false sub
      refine Eq.trans ?_ this
      congr 1; exact Prod.ext hi' rfl
  simp only [this]

lemma alpha_bound {k T h : ℕ} {η p B : ℝ} (η0 : 0 < η) (p0 : η ≤ p) (p1 : p ≤ 1 - η) {f : ℕ → ℝ} (hf : Nonaffine h f)
    (L : Fin k → Bool × Finset (Fin n)) (c : Fin T → Fin k → ℝ) (hc : ∀ a i, |c a i| ≤ B) (B0 : 0 ≤ B)
    (I : Finset (Fin n)) (a : Fin T) (A : Free I) :
    |alphaR h p f L c I a A| ≤ k * (B * ((1 / η) ^ h * (1 / η) ^ h)) ∧
      |alphaC h p f L c I a A| ≤ k * (B * ((1 / η) ^ h * (1 / η) ^ h)) := by
  set G := (1 / η) ^ h * (1 / η) ^ h
  have G0 : 0 ≤ G := by positivity
  have al : ∀ T, |alpha h p f I T A| ≤ G := by
    intro T; unfold alpha; split_ifs
    · exact coef_bound η0 p0 p1 hf _
    · simpa using G0
  have e : (k : ℝ) * (B * G) = ∑ _i : Fin k, B * G := by simp
  have t : ∀ i, |c a i * alpha h p f I (L i).2 A| ≤ B * G := fun i => by
    rw [abs_mul]; exact mul_le_mul (hc a i) (al _) (abs_nonneg _) B0
  have z : |(0 : ℝ)| ≤ B * G := by rw [abs_zero]; positivity
  rw [e]
  constructor
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    split_ifs; exacts [t i, z]
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    split_ifs; exacts [z, t i]

end BallsNormal
