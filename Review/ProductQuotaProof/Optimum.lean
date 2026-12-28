module

public import Mathlib.Data.Set.Finite.List
public import Review.ProductQuotaProof.Letters

@[expose] public section

/-! # The recursion for a prescribed number of cliques -/

noncomputable section
namespace SignProjection.Quota

/-- An answer `(c, s, n, w)`: the two counts, the number of words and one word, read as binary
digits. -/
abbrev Answer := ℕ × ℕ × ℕ × ℕ

def universal (a : Answer) : Answer := ⟨a.1 * 2, a.2.1 + 1, a.2.2.1, a.2.2.2 * 2 + 1⟩
def isolated (a : Answer) : Answer := ⟨a.1 + 1, a.2.1 * 2, a.2.2.1, a.2.2.2 * 2⟩

/-- The better answer: more stable sets, then more cliques. The numbers are added at a tie. -/
def join : Option Answer → Option Answer → Option Answer
  | none, b => b
  | some a, none => some a
  | some a, some b =>
    if a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧ a.1 < b.1 then some b
    else if a.2.1 = b.2.1 ∧ a.1 = b.1 then some (a.1, a.2.1, a.2.2.1 + b.2.2.1, a.2.2.2)
    else some a

def best : ℕ → ℕ → Option Answer
  | 0, x => if x ≤ 1 then some ⟨1, 1, 1, 0⟩ else none
  | k + 1, x => if x ≤ k + 2 then some ⟨k + 2, 2^(k+1), 1, 0⟩ else
      join ((best k ((x+1)/2)).map universal) ((best k (x-1)).map isolated)

/-- The word with the given binary digits, the last letter being the last digit. -/
def decode : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, n => decode k (n/2) ++ [decide (n % 2 = 1)]

@[simp] theorem decode_length (k n : ℕ) : (decode k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [decode, ih]

theorem decode_zero (k : ℕ) : decode k 0 = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [decode, Nat.zero_div, ih, List.replicate_succ']; simp

theorem run_snoc (w : List Bool) (x : Bool) (p : ℕ × ℕ) : run (w ++ [x]) p = step x (run w p) :=
  run_append w [x] p

/-- The words with `k` letters that do not begin with `true`. -/
def Normal (k : ℕ) : Set (List Bool) := {w | w.length = k ∧ w.head? ≠ some true}

theorem normal_finite (k : ℕ) : (Normal k).Finite :=
  (List.finite_length_eq Bool k).subset fun _ h => h.1

/-- Every word has the pair of a normal one. -/
theorem normalize_word {k : ℕ} {w : List Bool} (h : w.length = k) :
    ∃ v ∈ Normal k, run v (1,1) = run w (1,1) := by
  cases w with
  | nil => exact ⟨[], ⟨h, by simp⟩, rfl⟩
  | cons x w => exact ⟨false :: w, ⟨h, by simp⟩, run_first _ _ _⟩

theorem snoc_normal {k : ℕ} (pos : 1 ≤ k) {w : List Bool} {x : Bool} :
    w ++ [x] ∈ Normal (k+1) ↔ w ∈ Normal k := by
  cases w with
  | nil => simp [Normal]; omega
  | cons y w => simp [Normal]

/-- The number of stable sets is at most `2^k`, with equality only for the word without
universal vertices. -/
theorem stable_le {k : ℕ} {w : List Bool} (h : w ∈ Normal k) :
    (run w (1,1)).2 ≤ 2^k ∧ ((run w (1,1)).2 = 2^k → w = List.replicate k false) := by
  induction k generalizing w with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 h.1
    simp
  | succ k ih =>
    obtain ⟨v, x, rfl⟩ : ∃ v x, w = v ++ [x] := by
      refine ⟨w.dropLast, w.getLast ?_, (List.dropLast_append_getLast _).symm⟩
      intro e; have := h.1; rw [e] at this; simp at this
    rw [run_snoc]
    rcases Nat.eq_zero_or_pos k with rfl | pos
    · have : v = [] := by
        have := h.1; simp at this; exact this
      subst this
      cases x
      · simp
      · exact absurd h.2 (by simp)
    · obtain ⟨a, b⟩ := ih ((snoc_normal pos).1 h)
      have two : 2 ≤ 2^k := by
        calc 2 = 2^1 := rfl
          _ ≤ 2^k := Nat.pow_le_pow_right (by norm_num) pos
      rw [pow_succ]
      cases x
      · simp only [step_false]
        refine ⟨by omega, fun e => ?_⟩
        rw [b (by omega), List.replicate_succ']
      · simp only [step_true]
        exact ⟨by omega, fun e => by omega⟩

/-- `a` is at most `b` in the order that compares the second entries first. -/
def Before (a b : ℕ × ℕ) : Prop := a.2 < b.2 ∨ a.2 = b.2 ∧ a.1 ≤ b.1

theorem Before.trans {a b c : ℕ × ℕ} (h : Before a b) (h' : Before b c) : Before a c := by
  unfold Before at *; omega
theorem Before.antisymm {a b : ℕ × ℕ} (h : Before a b) (h' : Before b a) : a = b := by
  unfold Before at *; exact Prod.ext (by omega) (by omega)
theorem Before.refl (a : ℕ × ℕ) : Before a a := Or.inr ⟨rfl, le_rfl⟩
theorem Before.step {a b : ℕ × ℕ} (h : Before a b) (x : Bool) : Before (step x a) (step x b) := by
  unfold Before at *; cases x <;> simp <;> omega
theorem step_inj {a b : ℕ × ℕ} {x : Bool} (h : step x a = step x b) : a = b := by
  cases x <;> simp at h <;> exact Prod.ext (by omega) (by omega)

/-- The number of normal words with a pair. -/
def wordCount (k : ℕ) (p : ℕ × ℕ) : ℕ := {w ∈ Normal k | run w (1,1) = p}.ncard

/-- What an answer for at least `x` cliques means. -/
structure Correct (k x : ℕ) (a : Answer) : Prop where
  enough : x ≤ a.1
  top : ∀ w : List Bool, w.length = k → x ≤ (run w (1,1)).1 →
    Before (run w (1,1)) (a.1, a.2.1)
  number : a.2.2.1 = wordCount k (a.1, a.2.1)
  letters : run (decode k a.2.2.2) (1,1) = (a.1, a.2.1)

/-- Words of length `k+1` by their last letter. -/
theorem count_last {k : ℕ} (pos : 1 ≤ k) (p : ℕ × ℕ) : wordCount (k+1) p =
    {w ∈ Normal k | step true (run w (1,1)) = p}.ncard +
      {w ∈ Normal k | step false (run w (1,1)) = p}.ncard := by
  have fin (x : Bool) : ({w ∈ Normal k | step x (run w (1,1)) = p}).Finite :=
    (normal_finite k).subset fun _ h => h.1
  have inj (x : Bool) : Function.Injective fun w : List Bool => w ++ [x] := fun a b h => by
    simpa using h
  have eq : {w ∈ Normal (k+1) | run w (1,1) = p} =
      (fun w => w ++ [true]) '' {w ∈ Normal k | step true (run w (1,1)) = p} ∪
      (fun w => w ++ [false]) '' {w ∈ Normal k | step false (run w (1,1)) = p} := by
    ext w
    constructor
    · rintro ⟨h, e⟩
      obtain ⟨v, x, rfl⟩ : ∃ v x, w = v ++ [x] := by
        refine ⟨w.dropLast, w.getLast ?_, (List.dropLast_append_getLast _).symm⟩
        intro e; have := h.1; rw [e] at this; simp at this
      rw [run_snoc] at e
      cases x
      · exact Or.inr ⟨v, ⟨(snoc_normal pos).1 h, e⟩, rfl⟩
      · exact Or.inl ⟨v, ⟨(snoc_normal pos).1 h, e⟩, rfl⟩
    · rintro (⟨v, ⟨h, e⟩, rfl⟩ | ⟨v, ⟨h, e⟩, rfl⟩)
      · exact ⟨(snoc_normal pos).2 h, by rw [run_snoc, e]⟩
      · exact ⟨(snoc_normal pos).2 h, by rw [run_snoc, e]⟩
  rw [wordCount, eq, Set.ncard_union_eq _ ((fin _).image _) ((fin _).image _),
    Set.ncard_image_of_injective _ (inj _), Set.ncard_image_of_injective _ (inj _)]
  rw [Set.disjoint_left]
  rintro _ ⟨v, -, rfl⟩ ⟨v', -, h⟩
  simp at h

theorem count_empty (k : ℕ) : wordCount k (k+1, 2^k) = 1 := by
  have : {w ∈ Normal k | run w (1,1) = (k+1, 2^k)} = {List.replicate k false} := by
    ext w
    constructor
    · rintro ⟨h, e⟩
      exact (stable_le h).2 (by rw [e])
    · rintro rfl
      refine ⟨⟨by simp, by cases k <;> simp [List.replicate_succ]⟩, ?_⟩
      rw [run_isolated]; simp [add_comm]
  rw [wordCount, this, Set.ncard_singleton]

/-- The answer for a small number of cliques: the graph without edges. -/
theorem correct_empty {k x : ℕ} (h : x ≤ k + 1) : Correct k x ⟨k+1, 2^k, 1, 0⟩ where
  enough := h
  top w hw _ := by
    obtain ⟨v, hv, e⟩ := normalize_word hw
    obtain ⟨a, b⟩ := stable_le hv
    rw [← e]
    rcases a.lt_or_eq with lt | eq
    · exact Or.inl lt
    · rw [b eq, run_isolated]
      exact Or.inr ⟨by simp, by simp [add_comm]⟩
  number := (count_empty k).symm
  letters := by rw [decode_zero, run_isolated]; simp [add_comm]

theorem universal_word {k : ℕ} {a : Answer} (h : run (decode k a.2.2.2) (1,1) = (a.1, a.2.1)) :
    run (decode (k+1) (universal a).2.2.2) (1,1) = ((universal a).1, (universal a).2.1) := by
  have : decode (k+1) (universal a).2.2.2 = decode k a.2.2.2 ++ [true] := by
    change decode k ((a.2.2.2 * 2 + 1)/2) ++ [decide ((a.2.2.2 * 2 + 1) % 2 = 1)] = _
    rw [show (a.2.2.2 * 2 + 1)/2 = a.2.2.2 by omega]
    congr 2
    simp
  rw [this, run_snoc, h, step_true, universal, mul_comm]

theorem isolated_word {k : ℕ} {a : Answer} (h : run (decode k a.2.2.2) (1,1) = (a.1, a.2.1)) :
    run (decode (k+1) (isolated a).2.2.2) (1,1) = ((isolated a).1, (isolated a).2.1) := by
  have : decode (k+1) (isolated a).2.2.2 = decode k a.2.2.2 ++ [false] := by
    change decode k ((a.2.2.2 * 2)/2) ++ [decide ((a.2.2.2 * 2) % 2 = 1)] = _
    rw [show (a.2.2.2 * 2)/2 = a.2.2.2 by omega]
    congr 2
    simp
  rw [this, run_snoc, h, step_false, isolated, mul_comm]

/-- Joining the answers for the two last letters. -/
theorem join_correct {k x : ℕ} (pos : 1 ≤ k) (big : 1 ≤ x) {a b : Option Answer}
    (ha : ∀ a' ∈ a, Correct k ((x+1)/2) a') (hb : ∀ b' ∈ b, Correct k (x-1) b')
    (na : a = none → 2^k < (x+1)/2) (nb : b = none → 2^k < x-1) :
    (∀ c ∈ join (a.map universal) (b.map isolated), Correct (k+1) x c) ∧
    (join (a.map universal) (b.map isolated) = none → 2^(k+1) < x) := by
  have cap (w : List Bool) (h : w.length = k) : (run w (1,1)).1 ≤ 2^k := by
    obtain ⟨v, hv, e⟩ := normalize_word (w := w.map not) (by simpa using h)
    have := (stable_le hv).1
    rw [e, show ((1,1) : ℕ × ℕ) = (1,1).swap from rfl, run_swap] at this
    exact this
  -- the words with last letter `y`
  have side (y : Bool) {o : Option Answer} {z : ℕ} (ho : ∀ a' ∈ o, Correct k z a')
      (no : o = none → 2^k < z) (hz : ∀ q : ℕ × ℕ, x ≤ (step y q).1 → z ≤ q.1) (w : List Bool)
      (hw : w.length = k) (hx : x ≤ (step y (run w (1,1))).1) :
      ∃ a' ∈ o, Before (step y (run w (1,1))) (step y (a'.1, a'.2.1)) := by
    cases o with
    | none => have := no rfl; have := hz _ hx; have := cap w hw; omega
    | some a' => exact ⟨a', rfl, ((ho a' rfl).top w hw (hz _ hx)).step y⟩
  have sideT := side true ha na (fun q h => by simp at h; omega)
  have sideF := side false hb nb (fun q h => by simp at h; omega)
  -- counting
  have num (y : Bool) {z : ℕ} {a' : Answer} (hc : Correct k z a') :
      {w ∈ Normal k | step y (run w (1,1)) = step y (a'.1, a'.2.1)}.ncard = a'.2.2.1 := by
    rw [hc.number, wordCount]; congr 1; ext w
    refine and_congr_right fun _ => ⟨fun e => step_inj e, fun e => ?_⟩
    rw [show run w (1,1) = _ from e]
  have none' (y : Bool) {o : Option Answer} {p : ℕ × ℕ}
      (s : ∀ w : List Bool, w.length = k → x ≤ (step y (run w (1,1))).1 →
        ∃ a' ∈ o, Before (step y (run w (1,1))) (step y (a'.1, a'.2.1)))
      (hp : x ≤ p.1) (lt : ∀ a' ∈ o, ¬ Before p (step y (a'.1, a'.2.1))) :
      {w ∈ Normal k | step y (run w (1,1)) = p}.ncard = 0 := by
    have fin : ({w ∈ Normal k | step y (run w (1,1)) = p}).Finite :=
      (normal_finite k).subset fun _ h => h.1
    rw [Set.ncard_eq_zero fin, Set.eq_empty_iff_forall_notMem]
    rintro w ⟨h, e⟩
    obtain ⟨a', h1, h2⟩ := s w h.1 (by rw [e]; exact hp)
    rw [e] at h2
    exact lt a' h1 h2
  -- any candidate that dominates both sides
  have finish {c : Answer} (enough : x ≤ c.1)
      (tT : ∀ a' ∈ a, Before (step true (a'.1, a'.2.1)) (c.1, c.2.1))
      (tF : ∀ b' ∈ b, Before (step false (b'.1, b'.2.1)) (c.1, c.2.1))
      (number : c.2.2.1 = wordCount (k+1) (c.1, c.2.1))
      (word : run (decode (k+1) c.2.2.2) (1,1) = (c.1, c.2.1)) : Correct (k+1) x c := by
    refine ⟨enough, fun w hw hx => ?_, number, word⟩
    obtain ⟨v, y, rfl⟩ : ∃ v y, w = v ++ [y] := by
      refine ⟨w.dropLast, w.getLast ?_, (List.dropLast_append_getLast _).symm⟩
      intro e; rw [e] at hw; simp at hw
    have hv : v.length = k := by simpa using hw
    rw [run_snoc] at hx ⊢
    cases y
    · obtain ⟨b', h1, h2⟩ := sideF v hv hx; exact h2.trans (tF b' h1)
    · obtain ⟨a', h1, h2⟩ := sideT v hv hx; exact h2.trans (tT a' h1)
  have uni (a' : Answer) : step true (a'.1, a'.2.1) =
      ((universal a').1, (universal a').2.1) := by simp [universal, mul_comm]
  have iso (a' : Answer) : step false (a'.1, a'.2.1) =
      ((isolated a').1, (isolated a').2.1) := by simp [isolated, mul_comm]
  cases a with
  | none =>
    cases b with
    | none =>
      refine ⟨by simp [join], fun _ => ?_⟩
      have := na rfl; rw [pow_succ]; omega
    | some b' =>
      have hb' := hb b' rfl
      have e := hb'.enough
      refine ⟨?_, by simp [join]⟩
      rintro c hc
      obtain rfl : isolated b' = c := by simpa [join] using hc
      have en : x ≤ (isolated b').1 := by simp only [isolated]; omega
      refine finish en (by simp) (fun d hd => ?_) ?_ (isolated_word hb'.letters)
      · obtain rfl : b' = d := by simpa using hd
        rw [iso]; exact Before.refl _
      · rw [count_last pos, none' true sideT en (by simp), ← iso, num false hb', zero_add]; rfl
  | some a' =>
    have ha' := ha a' rfl
    have ea := ha'.enough
    have ena : x ≤ (universal a').1 := by simp only [universal]; omega
    cases b with
    | none =>
      refine ⟨?_, by simp [join]⟩
      rintro c hc
      obtain rfl : universal a' = c := by simpa [join] using hc
      refine finish ena (fun d hd => ?_) (by simp) ?_ (universal_word ha'.letters)
      · obtain rfl : a' = d := by simpa using hd
        rw [uni]; exact Before.refl _
      · rw [count_last pos, none' false sideF ena (by simp), ← uni, num true ha', add_zero]; rfl
    | some b' =>
      have hb' := hb b' rfl
      have eb := hb'.enough
      have enb : x ≤ (isolated b').1 := by simp only [isolated]; omega
      simp only [Option.map_some, join]
      split_ifs with h1 h2
      · refine ⟨?_, by simp⟩
        rintro c hc
        obtain rfl : isolated b' = c := by simpa using hc
        refine finish enb (fun d hd => ?_) (fun d hd => ?_) ?_ (isolated_word hb'.letters)
        · obtain rfl : a' = d := by simpa using hd
          rw [uni]; unfold Before; simp only; omega
        · obtain rfl : b' = d := by simpa using hd
          rw [iso]; exact Before.refl _
        · rw [count_last pos, none' true sideT enb (fun d hd => ?_), ← iso, num false hb', zero_add]
          · rfl
          · obtain rfl : a' = d := by simpa using hd
            rw [uni]; unfold Before; simp only; omega
      · refine ⟨?_, by simp⟩
        rintro c hc
        obtain rfl : ((universal a').1, (universal a').2.1, (universal a').2.2.1 + (isolated b').2.2.1, (universal a').2.2.2) = c := by
          simpa using hc
        have same : step true (a'.1, a'.2.1) = step false (b'.1, b'.2.1) := by
          rw [uni, iso]; exact Prod.ext h2.2 h2.1
        refine finish ena (fun d hd => ?_) (fun d hd => ?_) ?_ (universal_word ha'.letters)
        · obtain rfl : a' = d := by simpa using hd
          rw [uni]; exact Before.refl _
        · obtain rfl : b' = d := by simpa using hd
          rw [← same, uni]; exact Before.refl _
        · rw [count_last pos]
          simp only
          rw [← uni, num true ha', same, num false hb']; rfl
      · refine ⟨?_, by simp⟩
        rintro c hc
        obtain rfl : universal a' = c := by simpa using hc
        refine finish ena (fun d hd => ?_) (fun d hd => ?_) ?_ (universal_word ha'.letters)
        · obtain rfl : a' = d := by simpa using hd
          rw [uni]; exact Before.refl _
        · obtain rfl : b' = d := by simpa using hd
          rw [iso]; unfold Before; simp only; omega
        · rw [count_last pos, none' false sideF ena (fun d hd => ?_), ← uni, num true ha', add_zero]
          · rfl
          · obtain rfl : b' = d := by simpa using hd
            rw [iso]; unfold Before; simp only; omega

theorem best_correct (k x : ℕ) :
    (∀ a ∈ best k x, Correct k x a) ∧ (best k x = none → 2^k < x) := by
  induction k generalizing x with
  | zero =>
    by_cases h : x ≤ 1
    · rw [best, if_pos h]
      refine ⟨?_, by simp⟩
      rintro a ha
      obtain rfl : _ = a := by simpa using ha
      exact correct_empty (k := 0) h
    · rw [best, if_neg h]
      exact ⟨by simp, fun _ => by simpa using h⟩
  | succ k ih =>
    by_cases h : x ≤ k + 2
    · rw [best, if_pos h]
      refine ⟨?_, by simp⟩
      rintro a ha
      obtain rfl : _ = a := by simpa using ha
      exact correct_empty (k := k+1) h
    · rw [best, if_neg h]
      rcases Nat.eq_zero_or_pos k with rfl | pos
      · have h1 : best 0 ((x+1)/2) = none := by rw [best, if_neg (by omega)]
        have h2 : best 0 (x-1) = none := by rw [best, if_neg (by omega)]
        rw [h1, h2]
        exact ⟨by simp [join], fun _ => by simp; omega⟩
      · exact join_correct pos (by omega) (ih _).1 (ih _).1 (ih _).2 (ih _).2

end SignProjection.Quota
