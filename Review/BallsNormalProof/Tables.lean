module

public import Review.BallsNormalProof.Score
public import Review.BallsNormalProof.Product
public import Review.BallsStripProof.Answer

@[expose] public section

/-! # Scores of a table and the two strips -/

noncomputable section
namespace BallsNormal
open Finset MeasureTheory
open BallsStrip (Table Regular tables Segments corner segments fillings independent conditional mem_fillings ones_eq)
open scoped Classical ENNReal

/-- The entry at line i of a side and position j: side true means rows. -/
def entry {n : ℕ} (X : Table n) (side : Bool) (i j : Fin n) : Bool := if side then X i j else X j i

def ones {n : ℕ} (X : Table n) (I : Bool × Finset (Fin n)) (j : Fin n) : ℕ := #{i ∈ I.2 | entry X I.1 i j = true}

/-- The normalized score W. -/
def score {n : ℕ} (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (X : Table n) (I : Bool × Finset (Fin n)) : ℝ :=
  ∑ j, res h p f (ones X I j)

def field {n : ℕ} (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (ξ : Bool × Finset (Fin n) → ℝ) (I : Bool × Finset (Fin n)) : ℝ :=
  ∑ A ∈ I.2.powerset with 2 ≤ #A, coef h p (res h p f) #A * ξ (I.1, A)

variable {n d : ℕ} {I J : Finset (Fin n)}

/-- The words of the row segments and of the column segments. -/
def wordR (s : Segments I J) (j : {j // j ∉ J}) : Finset I := univ.filter fun i => s.1 i j = true
def wordC (s : Segments I J) (i : {i // i ∉ I}) : Finset J := univ.filter fun j => s.2 i j = true

lemma mem_wordR (s : Segments I J) (j : {j // j ∉ J}) (i : I) : i ∈ wordR s j ↔ s.1 i j = true := by simp [wordR]
lemma mem_wordC (s : Segments I J) (i : {i // i ∉ I}) (j : J) : j ∈ wordC s i ↔ s.2 i j = true := by simp [wordC]

lemma mem_linesF {S K : Type} [Fintype S] [Fintype K] {w : S → ℕ} {f : K → Finset S} :
    f ∈ linesF K w ↔ ∀ i, #{j | i ∈ f j} = w i := by simp [linesF]

def weightR (d : ℕ) (z : I → J → Bool) (i : I) : ℕ := d - #{j | z i j = true}
def weightC (d : ℕ) (z : I → J → Bool) (j : J) : ℕ := d - #{i | z i j = true}

lemma sub_card {n : ℕ} (I : Finset (Fin n)) {m : ℕ} (h : #I ≤ m) (P : I → Bool) : #{i | P i = true} ≤ m :=
  (card_le_univ _).trans (by rw [Fintype.card_coe]; exact h)

/-- The independent law is the product of the laws of the two word lists. -/
lemma independent_eq {m : ℕ} (hI : #I ≤ m) (hJ : #J ≤ m) (hd : m ≤ d) (z : I → J → Bool)
    (P : ({j // j ∉ J} → Finset I) × ({i // i ∉ I} → Finset J) → Prop) :
    independent d z (fun s => P (wordR s, wordC s)) =
      (#{f ∈ linesF {j // j ∉ J} (weightR d z) ×ˢ linesF {i // i ∉ I} (weightC d z) | P f} : ℝ) /
        (#(linesF {j // j ∉ J} (weightR d z)) * #(linesF {i // i ∉ I} (weightC d z))) := by
  have key : ∀ P : ({j // j ∉ J} → Finset I) × ({i // i ∉ I} → Finset J) → Prop,
      #{s ∈ fillings d z | P (wordR s, wordC s)} =
      #{f ∈ linesF {j // j ∉ J} (weightR d z) ×ˢ linesF {i // i ∉ I} (weightC d z) | P f} := by
    intro P
    have b1 : ∀ i, #{j | z i j = true} ≤ d := fun i => (sub_card J hJ (z i)).trans hd
    have b2 : ∀ j, #{i | z i j = true} ≤ d := fun j => (sub_card I hI fun i => z i j).trans hd
    have mem : ∀ s : Segments I J, s ∈ fillings d z ↔
        (wordR s, wordC s) ∈ linesF {j // j ∉ J} (weightR d z) ×ˢ linesF {i // i ∉ I} (weightC d z) := by
      intro s
      rw [mem_product, mem_linesF, mem_linesF]
      have q1 : ∀ i, #{j | i ∈ wordR s j} = #{j | s.1 i j = true} := fun i => by
        congr 1; ext j; simp [mem_wordR]
      have q2 : ∀ j, #{i | j ∈ wordC s i} = #{i | s.2 i j = true} := fun i => by
        congr 1; ext j; simp [mem_wordC]
      have q3 : s ∈ fillings d z ↔ (∀ i, #{j | z i j = true} + #{j | s.1 i j = true} = d) ∧
          ∀ j, #{i | z i j = true} + #{i | s.2 i j = true} = d := by simp [fillings]
      rw [q3]
      simp only [q1, q2, weightR, weightC]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun i => by have := h1 i; omega, fun j => by have := h2 j; omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun i => by have := h1 i; have := b1 i; omega, fun j => by have := h2 j; have := b2 j; omega⟩
    refine card_nbij' (fun s => (wordR s, wordC s))
      (fun f => (fun i j => decide (i ∈ f.1 j), fun i j => decide (j ∈ f.2 i))) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hs)
      exact mem_coe.2 (mem_filter.2 ⟨(mem s).1 h1, h2⟩)
    · intro f hf
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hf)
      set s : Segments I J := (fun i j => decide (i ∈ f.1 j), fun i j => decide (j ∈ f.2 i)) with hs
      have e : (wordR s, wordC s) = f := by
        refine Prod.ext ?_ ?_
        · funext j; ext i; simp [wordR, hs]
        · funext j; ext i; simp [wordC, hs]
      refine mem_coe.2 (mem_filter.2 ⟨(mem s).2 (by rw [e]; exact h1), ?_⟩)
      rw [e]; exact h2
    · intro s _
      refine Prod.ext ?_ ?_
      · funext i j; simp [wordR]
      · funext i j; simp [wordC]
    · intro f _
      refine Prod.ext ?_ ?_
      · funext j; ext i; simp [wordR]
      · funext j; ext i; simp [wordC]
  unfold independent
  rw [key P]
  have := key fun _ => True
  simp only [filter_true] at this
  rw [this, card_product]; push_cast; rfl

/-- The part of a line set inside I, as a set of elements of I. -/
def inside (I T : Finset (Fin n)) : Finset I := univ.filter fun i => i.1 ∈ T

lemma mem_inside {T : Finset (Fin n)} (i : I) : i ∈ inside I T ↔ i.1 ∈ T := by simp [inside]

lemma inside_card {T : Finset (Fin n)} (h : T ⊆ I) : #(inside I T) = #T := by
  unfold inside
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1; ext i; simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hi; exact ⟨⟨i, h hi⟩, hi, rfl⟩

lemma ones_row {X : Table n} {T : Finset (Fin n)} (h : T ⊆ I) (j : {j // j ∉ J}) :
    ones X (true, T) j = #(inside I T ∩ wordR (segments I J X) j) := by
  unfold ones
  rw [← card_map (Function.Embedding.subtype _) (s := _ ∩ _)]
  congr 1; ext i
  rw [mem_filter, mem_map]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨i, h h1⟩, mem_inter.2 ⟨(mem_inside _).2 h1, (mem_wordR _ _ _).2 (by simpa [entry, segments] using h2)⟩, rfl⟩
  · rintro ⟨a, h1, rfl⟩
    obtain ⟨h1, h2⟩ := mem_inter.1 h1
    exact ⟨(mem_inside _).1 h1, by simpa [entry, segments] using (mem_wordR _ _ _).1 h2⟩

lemma ones_col {X : Table n} {T : Finset (Fin n)} (h : T ⊆ J) (j : {i // i ∉ I}) :
    ones X (false, T) j = #(inside J T ∩ wordC (segments I J X) j) := by
  unfold ones
  rw [← card_map (Function.Embedding.subtype _) (s := _ ∩ _)]
  congr 1; ext i
  rw [mem_filter, mem_map]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨i, h h1⟩, mem_inter.2 ⟨(mem_inside _).2 h1, (mem_wordC _ _ _).2 (by simpa [entry, segments] using h2)⟩, rfl⟩
  · rintro ⟨a, h1, rfl⟩
    obtain ⟨h1, h2⟩ := mem_inter.1 h1
    exact ⟨(mem_inside _).1 h1, by simpa [entry, segments] using (mem_wordC _ _ _).1 h2⟩

/-- The coefficients of the score of T in the coordinates over I. -/
def alpha (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (I T : Finset (Fin n)) (A : Free I) : ℝ :=
  if A.1 ⊆ inside I T then coef h p (res h p f) #A.1 else 0

/-- One strip: the score is close to the linear form in the coordinates. -/
lemma strip_score {η p : ℝ} {h m : ℕ} (η0 : 0 < η) (p0 : η ≤ p) (p1 : p ≤ 1 - η) {f : ℕ → ℝ} (hf : Nonaffine h f)
    (hJ : #J ≤ m) (hm : m < n) {T : Finset (Fin n)} (hT : #T = h) (hTI : T ⊆ I) (o : Fin n → ℕ) (ho : ∀ j, o j ≤ h)
    (y : {j // j ∉ J} → Finset I) (hy : ∀ j : {j // j ∉ J}, o j = #(inside I T ∩ y j)) :
    |(∑ j, res h p f (o j)) / Real.sqrt n - ∑ A, alpha h p f I T A * vec p y A| ≤ 2 * m * (1 / η) ^ h / Real.sqrt n := by
  have pp : 0 < p := by linarith
  have pp1 : p < 1 := by linarith
  have h2 := nonaffine_two hf
  set G : ℝ := (1 / η) ^ h with hG
  have G0 : 0 < G := by positivity
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have c : Fintype.card {j // j ∉ J} = n - #J := by
    have := Fintype.card_subtype_compl (fun i => i ∈ J)
    rw [this, Fintype.card_fin, Fintype.card_coe]
  set k := Fintype.card {j // j ∉ J} with hk
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have kn : (k : ℝ) + m ≥ n := by exact_mod_cast (by omega : n ≤ k + m)
  have kn' : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
  have rk : 0 < Real.sqrt k := Real.sqrt_pos.2 k0
  have rn : 0 < Real.sqrt n := Real.sqrt_pos.2 n0
  have rkn : Real.sqrt k ≤ Real.sqrt n := Real.sqrt_le_sqrt kn'
  have sk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt k0.le
  have sn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt n0.le
  set Z := ∑ j : {j // j ∉ J}, res h p f (o j) with hZ
  have split : ∑ j, res h p f (o j) = ∑ j ∈ J, res h p f (o j) + Z := by
    rw [← sum_add_sum_compl J]
    congr 1
    exact Finset.sum_subtype _ (by simp) _
  have form : ∑ A, alpha h p f I T A * vec p y A = Z / Real.sqrt k := by
    unfold vec
    simp only [← mul_div_assoc]
    rw [← sum_div, ← hk]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have e := expand_sub pp pp1 (by omega) (res h p f) (res_bit pp pp1 (by omega) f) (res_mean pp pp1 f) (inside I T)
      (by rw [inside_card hTI, hT]) (y j)
    rw [hy j]
    exact Eq.trans (sum_congr rfl fun A _ => by unfold alpha; congr) (e.symm.trans (by congr!))
  have b1 : |∑ j ∈ J, res h p f (o j)| ≤ m * G := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _j ∈ J, G := sum_le_sum fun j _ => res_bound η0 p0 p1 hf (ho j)
      _ = #J * G := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have b2 : |Z| ≤ k * G := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _j : {j // j ∉ J}, G := sum_le_sum fun j _ => res_bound η0 p0 p1 hf (ho j)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  rw [split, form]
  have e : (∑ j ∈ J, res h p f (o j) + Z) / Real.sqrt n - Z / Real.sqrt k =
      (∑ j ∈ J, res h p f (o j) - Z * ((Real.sqrt n - Real.sqrt k) / Real.sqrt k)) / Real.sqrt n := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos rn]
  gcongr
  refine (abs_sub _ _).trans ?_
  have b3 : (Real.sqrt n - Real.sqrt k) / Real.sqrt k ≤ m / k := by
    rw [div_le_div_iff₀ rk k0]
    have h5 : (Real.sqrt n - Real.sqrt k) * (Real.sqrt n + Real.sqrt k) = n - k := by linear_combination sn - sk
    have h6 : (Real.sqrt n - Real.sqrt k) * Real.sqrt k ≤ m := by nlinarith
    calc _ = (Real.sqrt n - Real.sqrt k) * Real.sqrt k * Real.sqrt k := by linear_combination (-(Real.sqrt n - Real.sqrt k)) * sk
      _ ≤ _ := by gcongr
  have b4 : 0 ≤ (Real.sqrt n - Real.sqrt k) / Real.sqrt k := div_nonneg (by linarith) rk.le
  have b5 : |Z * ((Real.sqrt n - Real.sqrt k) / Real.sqrt k)| ≤ m * G := by
    rw [abs_mul, abs_of_nonneg b4]
    calc _ ≤ k * G * (m / k) := mul_le_mul b2 b3 b4 (by positivity)
      _ = _ := by field_simp
  linarith

end BallsNormal
