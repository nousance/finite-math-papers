module

public import Review.ExpansionSuppMoreProof.Sections
public import Review.ExpansionSuppMoreProof.Count
public import Review.ExpansionSuppProof.Moments
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

/-! # A continuous family of planes at the cutoff -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.SuppMore

open Module Finset FiniteMath.Verification.ExpansionSuppSpaces
open scoped Classical

variable {m k d : ℕ} {t : ℝ}

theorem rows_val (b : Fin d → Bool) (i : Fin d) {k : Fin m} {a : ℕ} (h : k.val = a) : rows m d b t i k =
    if i.val = 0 then if a = 0 then t else if a = 1 then 1 - t else if a = 2 then -1 else 0
    else if a = 2 * i.val + 1 then 1 else if a = 2 * i.val + 2 then - sign (b i) else 0 := by
  subst h
  rfl

section
variable (hm : 2 * d + 1 ≤ m) (b : Fin d → Bool)
include hm

/-- Coordinate number a. -/
def at' (a : ℕ) (ha : a < 2 * d + 1) : Fin m := ⟨a, by omega⟩

theorem row_zero (i : Fin d) (hi : i.val = 0) (x : Fin m → ℝ) (t : ℝ) :
    ∑ k, rows m d b t i k * x k = t * x (at' hm 0 (by omega)) + (1 - t) * x (at' hm 1 (by omega)) -
      x (at' hm 2 (by omega)) := by
  rw [sum_three (i := at' hm 0 (by omega)) (j := at' hm 1 (by omega)) (l := at' hm 2 (by omega))]
  · simp [rows, hi, at', sub_eq_add_neg]
  · simp [at']
  · simp [at']
  · simp [at']
  · intro k h1 h2 h3
    simp only [at', ne_eq, Fin.ext_iff] at h1 h2 h3
    simp [rows, hi, h1, h2, h3]

theorem row_pair (i : Fin d) (hi : i.val ≠ 0) (x : Fin m → ℝ) (t : ℝ) :
    ∑ k, rows m d b t i k * x k = x (at' hm (2 * i.val + 1) (by omega)) -
      sign (b i) * x (at' hm (2 * i.val + 2) (by omega)) := by
  rw [sum_two (i := at' hm (2 * i.val + 1) (by omega)) (j := at' hm (2 * i.val + 2) (by omega))]
  · simp [rows, hi, at', sub_eq_add_neg]
  · simp [at']
  · intro k h1 h2
    simp only [at', ne_eq, Fin.ext_iff] at h1 h2
    simp [rows, hi, h1, h2]

/-- The private coordinate of row i. -/
def own (i : Fin d) : Fin m := if h : i.val = 0 then at' hm 2 (by omega) else at' hm (2 * i.val + 1) (by omega)

theorem own_ne (i : Fin d) : rows m d b t i (own hm i) ≠ 0 := by
  unfold own
  split <;> simp_all [rows, at']

theorem own_eq (i j : Fin d) (hij : i ≠ j) : rows m d b t i (own hm j) = 0 := by
  have := Fin.val_ne_of_ne hij
  unfold own
  by_cases h : j.val = 0
  · rw [dite_eq_left h, rows_val b i (a := 2) rfl, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  · rw [dite_eq_right h, rows_val b i (a := 2 * j.val + 1) rfl]
    split
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem finrank_family (t : ℝ) : finrank ℝ (family m d b t) = d := by
  rw [family, finrank_of_private _ (own hm) (own_ne hm b) (own_eq hm b), Fintype.card_fin]

omit hm in
theorem satisfies_family (t : ℝ) (x : Fin m → ℝ) :
    Satisfies (family m d b t) x ↔ ∀ i, ∑ k, rows m d b t i k * x k = 0 :=
  satisfies_span _ _

omit hm in
theorem sign_average {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (a b c : Bool) :
    t * sign a + (1 - t) * sign b - sign c = 0 ↔ a = c ∧ b = c := by
  cases a <;> cases b <;> cases c <;> simp [sign] <;> (try intro) <;> linarith

omit hm in
theorem sign_pair (a b c : Bool) : sign a - sign b * sign c = 0 ↔ a = (b == c) := by
  cases a <;> cases b <;> cases c <;> norm_num [sign]

/-- The words which satisfy the family, for each t strictly between 0 and 1. -/
theorem family_words (hd : 1 ≤ d) (h0 : 0 < t) (h1 : t < 1) (x : Fin m → Bool) :
    Satisfies (family m d b t) (fun i => sign (x i)) ↔
      (x (at' hm 0 (by omega)) = x (at' hm 2 (by omega)) ∧
        x (at' hm 1 (by omega)) = x (at' hm 2 (by omega))) ∧
      ∀ i : Fin d, i.val ≠ 0 → x (at' hm (2 * i.val + 1) (by omega)) =
        (b i == x (at' hm (2 * i.val + 2) (by omega))) := by
  rw [satisfies_family]
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · have := h ⟨0, hd⟩
      rw [row_zero hm b _ rfl] at this
      exact (sign_average h0 h1 _ _ _).mp this
    · have := h i
      rw [row_pair hm b i hi] at this
      exact (sign_pair _ _ _).mp this
  · rintro ⟨h2, h3⟩ i
    by_cases hi : i.val = 0
    · rw [row_zero hm b i hi]
      exact (sign_average h0 h1 _ _ _).mpr h2
    · rw [row_pair hm b i hi]
      exact (sign_pair _ _ _).mpr (h3 i hi)

theorem count_family (hd : 1 ≤ d) (h0 : 0 < t) (h1 : t < 1) :
    (univ.filter fun x : Fin m → Bool => Satisfies (family m d b t) fun i => sign (x i)).card *
      2 ^ (d + 1) = 2 ^ m := by
  let p : Option (Fin d) → Fin m := fun o => match o with
    | none => at' hm 1 (by omega)
    | some i => if i.val = 0 then at' hm 0 (by omega) else at' hm (2 * i.val + 1) (by omega)
  let f : Option (Fin d) → (Fin m → Bool) → Bool := fun o x => match o with
    | none => x (at' hm 2 (by omega))
    | some i => if i.val = 0 then x (at' hm 2 (by omega)) else b i == x (at' hm (2 * i.val + 2) (by omega))
  have pval : ∀ i : Fin d, (p (some i)).val = if i.val = 0 then 0 else 2 * i.val + 1 := by
    intro i
    simp only [p]
    split <;> rfl
  have hodd : ∀ o, (p o).val = 0 ∨ (p o).val % 2 = 1 := by
    intro o
    cases o with
    | none => right; rfl
    | some i => rw [pval]; split <;> omega
  have hp : Function.Injective p := by
    intro o o' h
    have h := congrArg Fin.val h
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some i =>
        rw [pval] at h
        change 1 = _ at h
        split at h <;> omega
    | some i =>
      cases o' with
      | none =>
        rw [pval] at h
        change _ = 1 at h
        split at h <;> omega
      | some j =>
        rw [pval, pval] at h
        congr 1
        apply Fin.ext
        split at h <;> split at h <;> omega
  have hoff : ∀ a (ha : a < 2 * d + 1), a ≠ 0 → a % 2 = 0 → at' hm a ha ∉ Set.range p := by
    rintro a ha h1 h2 ⟨o, ho⟩
    have := hodd o
    rw [ho] at this
    change a = 0 ∨ a % 2 = 1 at this
    omega
  have h := card_fixed p hp f (by
    intro o x y hxy
    cases o with
    | none => exact hxy _ (hoff 2 (by omega) (by omega) (by omega))
    | some i =>
      simp only [f]
      split
      · exact hxy _ (hoff 2 (by omega) (by omega) (by omega))
      · rw [hxy _ (hoff (2 * i.val + 2) (by omega) (by omega) (by omega))])
  rw [Fintype.card_option, Fintype.card_fin] at h
  refine Eq.trans (congrArg (fun s : Finset (Fin m → Bool) => s.card * 2 ^ (d+1)) ?_) h
  ext x
  rw [mem_filter, mem_filter, family_words hm b hd h0 h1]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨h2, h3⟩, h4⟩ o
    cases o with
    | none => exact h3
    | some i =>
      by_cases hi : i.val = 0
      · simp only [p, f, ite_eq_left hi]
        exact h2
      · simp only [p, f, ite_eq_right hi]
        exact h4 i hi
  · intro h
    refine ⟨⟨h (some ⟨0, hd⟩), h none⟩, fun i hi => ?_⟩
    have := h (some i)
    simpa only [p, f, ite_eq_right hi] using this

theorem mass_family (hd : 1 ≤ d) (h0 : 0 < t) (h1 : t < 1) :
    mass (family m d b t) = (1/2) ^ (d+1) := by
  have h := count_family hm b hd h0 h1
  have h' : ((univ.filter fun x : Fin m → Bool =>
      Satisfies (family m d b t) fun i => sign (x i)).card : ℝ) * 2 ^ (d+1) = 2 ^ m := by
    exact_mod_cast h
  rw [mass, one_div_pow, div_eq_div_iff (by positivity) (by positivity), h', one_mul]

theorem cutoff (hd : 1 ≤ d) (h0 : 0 < t) (h1 : t < 1) :
    finrank ℝ (family m d b t) = d ∧ mass (family m d b t) = (1/2) ^ (d+1) ∧
      beta (family m d b t) = 1/2 ∧
      ∀ x : Fin m → Bool, Satisfies (family m d b t) (fun i => sign (x i)) ↔
        ∀ i j : Fin m, (i.val < 2 ∧ j.val = 2 → x i = x j) ∧
          ∀ l : Fin d, 1 ≤ l.val → i.val = 2 * l.val + 1 → j.val = 2 * l.val + 2 →
            sign (x i) = sign (b l) * sign (x j) := by
  refine ⟨finrank_family hm b t, mass_family hm b hd h0 h1, ?_, fun x => ?_⟩
  · rw [beta, finrank_family hm b t, mass_family hm b hd h0 h1, pow_succ, one_div_pow]
    field_simp
  · rw [family_words hm b hd h0 h1]
    constructor
    · rintro ⟨⟨h2, h3⟩, h4⟩ i j
      refine ⟨fun ⟨hi, hj⟩ => ?_, fun l hl hi hj => ?_⟩
      · have ej : j = at' hm 2 (by omega) := Fin.ext hj
        rcases Nat.lt_or_ge i.val 1 with h | h
        · rw [ej, show i = at' hm 0 (by omega) from Fin.ext (by change _ = 0; omega)]
          exact h2
        · rw [ej, show i = at' hm 1 (by omega) from Fin.ext (by change _ = 1; omega)]
          exact h3
      · have := (sign_pair _ _ _).mpr (h4 l (by omega))
        rw [show i = at' hm (2 * l.val + 1) (by omega) from Fin.ext hi,
          show j = at' hm (2 * l.val + 2) (by omega) from Fin.ext hj]
        linarith
    · intro h
      refine ⟨⟨(h _ _).1 ⟨by simp [at'], rfl⟩, (h _ _).1 ⟨by simp [at'], rfl⟩⟩, fun i hi => ?_⟩
      have := (h (at' hm (2 * i.val + 1) (by omega)) (at' hm (2 * i.val + 2) (by omega))).2 i
        (by omega) rfl rfl
      exact (sign_pair _ _ _).mp (by linarith)

/-- The plane determines t: test it on the solution with coordinates 1, 0, t. -/
theorem family_injective (hd : 1 ≤ d) : Function.Injective (family m d b) := by
  intro s t h
  let x : Fin m → ℝ := fun k => if k.val = 0 then 1 else if k.val = 2 then s else 0
  have hx : Satisfies (family m d b s) x := by
    rw [satisfies_family]
    intro i
    by_cases hi : i.val = 0
    · rw [row_zero hm b i hi]
      simp [x, at']
    · rw [row_pair hm b i hi]
      simp only [x, at']
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
  rw [h, satisfies_family] at hx
  have := hx ⟨0, hd⟩
  rw [row_zero hm b _ rfl] at this
  simp [x, at'] at this
  linarith

end

theorem continuous_rows (b : Fin d → Bool) : Continuous (rows m d b) := by
  refine continuous_pi fun i => continuous_pi fun k => ?_
  unfold rows
  split_ifs <;> fun_prop

theorem varying (hd : 1 ≤ d) (hm : 2 * d + 1 ≤ m) (b : Fin d → Bool) :
    Continuous (rows m d b) ∧ Set.InjOn (family m d b) (Set.Ioo 0 1) :=
  ⟨continuous_rows b, (family_injective hm b hd).injOn⟩

theorem mass_old (H : Plane m) : mass H = Supp.S.mass 0 0 H := by
  rw [Supp.S.fair_eq, mass_signs, solutions_eq]
  rfl

theorem beta_old (H : Plane m) : beta H = Supp.S.beta H := by
  rw [beta, Supp.S.beta, mass_old]

theorem uncountable (hd : 1 ≤ d) :
    (2 * d + 1 ≤ m → ¬ {H : Plane m | finrank ℝ H = d ∧ 1/2 ≤ beta H}.Countable) ∧
      {H : Plane m | finrank ℝ H = d ∧ 1/2 < beta H}.Finite := by
  refine ⟨fun hm hc => ?_, ?_⟩
  · let b : Fin d → Bool := fun _ => true
    have h : (Set.Ioo (0:ℝ) 1).Countable := by
      refine Set.MapsTo.countable_of_injOn (f := family m d b) ?_ (family_injective hm b hd).injOn hc
      intro t ht
      obtain ⟨h1, -, h2, -⟩ := cutoff hm b hd ht.1 ht.2
      exact ⟨h1, h2.ge⟩
    exact absurd (Cardinal.Real.Ioo_countable_iff.mp h) (by norm_num)
  · refine (Supp.S.finite_list m d).subset ?_
    intro H hH
    exact ⟨hH.1, beta_old H ▸ hH.2⟩

end FiniteMath.Boundary.Expansion.SuppMore
end
