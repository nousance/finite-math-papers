module

public import Review.CubeSectionSearchProof.Bits
public import Review.CubeSectionThresholdProof.ThresholdBase

@[expose] public section
/-! # Words of circuits, and a primitive recursive evaluation -/

noncomputable section
namespace CubeSearch
open Finset FiniteMath.Verification
open CubeSectionThresholds (Circuit)
open scoped Classical

lemma pfoldr {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ] {f : α → List β} {g : α → σ}
    {h : α → β → σ → σ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec fun p : α × (β × σ) => h p.1 p.2.1 p.2.2) :
    Primrec fun a => (f a).foldr (h a) (g a) := Primrec.list_foldr hf hg (h := fun a p => h a p.1 p.2) hh
macro_rules | `(tactic| prim_step) => `(tactic| (with_reducible refine pfoldr ?_ ?_ ?_ <;> beta_reduce))

/-- The word of a circuit in Polish notation. -/
def word {n : ℕ} : Circuit (Fin n) → List (ℕ × ℕ)
  | .input i => [(0, i)]
  | .not c => (1, 1) :: word c
  | .and m f => (2, m) :: (List.ofFn fun i => word (f i)).flatten
  | .or m f => (3, m) :: (List.ofFn fun i => word (f i)).flatten

/-- Reading a word from the right. -/
def parse (n : ℕ) : List (ℕ × ℕ) → Option (List (Circuit (Fin n)))
  | [] => some []
  | t :: w => (parse n w).bind fun l =>
    if h : t.1 = 0 ∧ t.2 < n then some (.input ⟨t.2, h.2⟩ :: l)
    else if h : t.1 = 1 ∧ t.2 = 1 ∧ 1 ≤ l.length then some (.not l[0] :: l.drop 1)
    else if h : t.1 = 2 ∧ t.2 ≤ l.length then some (.and t.2 (fun i => l[i]) :: l.drop t.2)
    else if h : t.1 = 3 ∧ t.2 ≤ l.length then some (.or t.2 (fun i => l[i]) :: l.drop t.2)
    else none

lemma take_ofFn {β : Type} (l : List β) (m : ℕ) (h : m ≤ l.length) :
    l.take m = List.ofFn fun i : Fin m => l[i] := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2; simp

lemma parse_flat {n : ℕ} (w : List (ℕ × ℕ)) : ∀ l, parse n w = some l → (l.map word).flatten = w := by
  induction w with
  | nil => intro l h; simp only [parse, Option.some.injEq] at h; subst h; rfl
  | cons t w ih =>
    intro l h
    rw [parse, Option.bind_eq_some_iff] at h
    obtain ⟨l', hl', h⟩ := h
    have h0 := ih l' hl'
    have hsplit : ∀ m, ((l'.take m).map word).flatten ++ ((l'.drop m).map word).flatten = w := by
      intro m; rw [← List.flatten_append, ← List.map_append, List.take_append_drop, h0]
    obtain ⟨t1, t2⟩ := t
    split_ifs at h with h1 h1 h1 h1 <;> simp only [Option.some.injEq] at h <;> subst h
    · simp only [List.map_cons, List.flatten_cons, word, h0, List.cons_append, List.nil_append]
      rw [show t1 = 0 from h1.1]
    · have := hsplit 1
      rw [take_ofFn l' 1 h1.2.2] at this
      simp only [List.map_cons, List.flatten_cons, word]
      simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil] at this
      exact (congrArg ((1, 1) :: ·) this).trans (congrArg (· :: w) (Prod.ext h1.1.symm h1.2.1.symm))
    · have := hsplit t2
      rw [take_ofFn l' t2 h1.2, List.map_ofFn] at this
      simp only [List.map_cons, List.flatten_cons, word]
      exact (congrArg ((2, t2) :: ·) this).trans (congrArg (· :: w) (Prod.ext h1.1.symm rfl))
    · have := hsplit t2
      rw [take_ofFn l' t2 h1.2, List.map_ofFn] at this
      simp only [List.map_cons, List.flatten_cons, word]
      exact (congrArg ((3, t2) :: ·) this).trans (congrArg (· :: w) (Prod.ext h1.1.symm rfl))

lemma parse_ofFn {n m : ℕ} (f : Fin m → Circuit (Fin n))
    (ih : ∀ i w, parse n (word (f i) ++ w) = (parse n w).map (f i :: ·)) (w : List (ℕ × ℕ)) :
    parse n ((List.ofFn fun i => word (f i)).flatten ++ w) = (parse n w).map (List.ofFn f ++ ·) := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [List.ofFn_succ, List.flatten_cons, List.append_assoc, ih, ihm _ fun i => ih i.succ, List.ofFn_succ (f := f)]
    cases parse n w <;> simp

lemma parse_word {n : ℕ} (C : Circuit (Fin n)) : ∀ w, parse n (word C ++ w) = (parse n w).map (C :: ·) := by
  have hget : ∀ (m : ℕ) (f : Fin m → Circuit (Fin n)) (l : List (Circuit (Fin n))) (i : Fin m)
      (h : (i:ℕ) < (List.ofFn f ++ l).length), (List.ofFn f ++ l)[(i:ℕ)] = f i := by
    intro m f l i h; rw [List.getElem_append_left (by simp)]; simp
  induction C with
  | input i =>
    intro w
    rw [word, List.cons_append, List.nil_append, parse]
    cases parse n w <;> simp
  | not c ih =>
    intro w
    rw [word, List.cons_append, parse, ih]
    cases parse n w <;> simp
  | and m f ih =>
    intro w
    rw [word, List.cons_append, parse, parse_ofFn f ih]
    cases parse n w with
    | none => simp
    | some l =>
      simp only [Option.map_some, Option.bind_some]
      rw [dite_eq_right (by simp), dite_eq_right (by simp), dite_eq_left (by simp)]
      simp only [Option.some.injEq, List.cons.injEq]
      refine ⟨?_, by simp⟩
      congr 1; funext i; exact hget m f l i _
  | or m f ih =>
    intro w
    rw [word, List.cons_append, parse, parse_ofFn f ih]
    cases parse n w with
    | none => simp
    | some l =>
      simp only [Option.map_some, Option.bind_some]
      rw [dite_eq_right (by simp), dite_eq_right (by simp), dite_eq_right (by simp), dite_eq_left (by simp)]
      simp only [Option.some.injEq, List.cons.injEq]
      refine ⟨?_, by simp⟩
      congr 1; funext i; exact hget m f l i _

lemma parse_word' {n : ℕ} (C : Circuit (Fin n)) : parse n (word C) = some [C] := by
  have := parse_word C []
  rw [List.append_nil] at this
  rw [this]; simp [parse]

/-- A word determines the circuit. -/
theorem word_inj {n : ℕ} : Function.Injective (word (n := n)) := by
  intro C C' h
  have h1 := parse_word' C
  rw [h, parse_word' C'] at h1
  simpa using h1.symm

/-! ## The evaluation -/

def mx (l : List (ℕ × ℕ)) : ℕ := l.foldr (fun p m => max p.2 m) 0
def sm (l : List (ℕ × ℕ)) : ℕ := l.foldr (fun p m => p.1 + m) 0

lemma pmx {α : Type} [Primcodable α] {l : α → List (ℕ × ℕ)} (h : Primrec l) : Primrec fun a => mx (l a) := by
  have h1 : Primrec fun l : List (ℕ × ℕ) => mx l := by unfold mx; prim
  exact h1.comp h
lemma psm {α : Type} [Primcodable α] {l : α → List (ℕ × ℕ)} (h : Primrec l) : Primrec fun a => sm (l a) := by
  have h1 : Primrec fun l : List (ℕ × ℕ) => sm l := by unfold sm; prim
  exact h1.comp h
macro_rules | `(tactic| prim_step) => `(tactic| with_reducible first | refine pmx ?_ | refine psm ?_)

/-- One step of the stack machine: pairs of a value and a depth. -/
def step (n z : ℕ) (t : ℕ × ℕ) (s : ℕ × List (ℕ × ℕ)) : ℕ × List (ℕ × ℕ) :=
  if s.1 = 1 ∧ t.1 = 0 ∧ t.2 < n then (1, (bit z t.2, 0) :: s.2)
  else if s.1 = 1 ∧ t.1 = 1 ∧ t.2 = 1 ∧ 1 ≤ s.2.length then
    (1, (1 - sm (s.2.take 1), mx (s.2.take 1) + 1) :: s.2.drop 1)
  else if s.1 = 1 ∧ t.1 = 2 ∧ t.2 ≤ s.2.length then
    (1, (if sm (s.2.take t.2) = t.2 then 1 else 0, mx (s.2.take t.2) + 1) :: s.2.drop t.2)
  else if s.1 = 1 ∧ t.1 = 3 ∧ t.2 ≤ s.2.length then
    (1, (if sm (s.2.take t.2) = 0 then 0 else 1, mx (s.2.take t.2) + 1) :: s.2.drop t.2)
  else (0, [])

def run (n z : ℕ) (w : List (ℕ × ℕ)) : ℕ × List (ℕ × ℕ) := w.foldr (step n z) (1, [])

lemma prun {α : Type} [Primcodable α] {n z : α → ℕ} {w : α → List (ℕ × ℕ)} (hn : Primrec n) (hz : Primrec z)
    (hw : Primrec w) : Primrec fun a => run (n a) (z a) (w a) := by
  have h1 : Primrec fun a : (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × List (ℕ × ℕ))) => step a.1.1 a.1.2 a.2.1 a.2.2 := by
    unfold step; prim
  have h2 : Primrec fun a : (ℕ × ℕ) × List (ℕ × ℕ) => run a.1.1 a.1.2 a.2 :=
    Primrec.list_foldr (f := fun a : (ℕ × ℕ) × List (ℕ × ℕ) => a.2) (g := fun _ => ((1, []) : ℕ × List (ℕ × ℕ)))
      (h := fun a p => step a.1.1 a.1.2 p.1 p.2) (by prim) (by prim)
      (h1.comp (g := fun a : ((ℕ × ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × List (ℕ × ℕ))) => (a.1.1, a.2)) (by prim))
  exact h2.comp ((hn.pair hz).pair hw)
macro_rules | `(tactic| prim_step) => `(tactic| with_reducible refine prun ?_ ?_ ?_)

/-- The input bits with the number `z`. -/
def zb (n z : ℕ) : Fin n → Bool := fun i => decide (bit z i = 1)

def stat {n : ℕ} (z : ℕ) (C : Circuit (Fin n)) : ℕ × ℕ := ((C.eval (zb n z)).toNat, C.depth)

lemma sm_ofFn {m : ℕ} (g : Fin m → ℕ × ℕ) : sm (List.ofFn g) = ∑ i, (g i).1 := by
  induction m with
  | zero => simp [sm]
  | succ m ih => rw [List.ofFn_succ, Fin.sum_univ_succ, ← ih]; rfl

lemma mx_ofFn {m : ℕ} (g : Fin m → ℕ × ℕ) : mx (List.ofFn g) = univ.sup fun i => (g i).2 := by
  induction m with
  | zero => simp [mx]
  | succ m ih =>
    rw [List.ofFn_succ, Fin.univ_succ, sup_cons, sup_map]
    have := ih fun i => g i.succ
    change max _ (mx _) = _
    rw [this]; rfl

lemma and_val {m : ℕ} (e : Fin m → Bool) :
    (if ∑ i, (e i).toNat = m then 1 else 0 : ℕ) = (decide (∀ i, e i = true)).toNat := by
  have key : (∑ i, (e i).toNat = m) ↔ ∀ i, e i = true := by
    have := sum_eq_sum_iff_of_le (s := univ) fun i _ => Bool.toNat_le (e i)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    rw [this]; simp
  by_cases h : ∀ i, e i = true
  · rw [ite_eq_left (key.mpr h), decide_eq_true h]; rfl
  · rw [ite_eq_right (mt key.mp h), decide_eq_false h]; rfl

lemma or_val {m : ℕ} (e : Fin m → Bool) :
    (if ∑ i, (e i).toNat = 0 then 0 else 1 : ℕ) = (decide (∃ i, e i = true)).toNat := by
  have key : (∑ i, (e i).toNat = 0) ↔ ¬ ∃ i, e i = true := by rw [sum_eq_zero_iff]; simp
  by_cases h : ∃ i, e i = true
  · rw [ite_eq_right (fun h' => key.mp h' h), decide_eq_true h]; rfl
  · rw [ite_eq_left (key.mpr h), decide_eq_false h]; rfl

lemma not_val (e : Bool) : 1 - e.toNat = (!e).toNat := by cases e <;> rfl

lemma run_eq (n z : ℕ) (w : List (ℕ × ℕ)) :
    run n z w = match parse n w with | none => (0, []) | some l => (1, l.map (stat z)) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    change step n z t (run n z w) = _
    rw [ih, parse]
    cases hp : parse n w with
    | none => simp [step]
    | some l =>
      obtain ⟨t1, t2⟩ := t
      have htake : ∀ m, ∀ hm : m ≤ l.length, (l.map (stat z)).take m =
          List.ofFn fun i : Fin m => stat z (l[(i:ℕ)]'(i.2.trans_le hm)) := by
        intro m hm
        rw [← List.map_take, take_ofFn l m hm, List.map_ofFn]; rfl
      simp only [Option.bind_some, step, true_and, List.length_map]
      by_cases h1 : t1 = 0 ∧ t2 < n
      · rw [ite_eq_left h1, dite_eq_left h1]
        simp only [List.map_cons, stat, Circuit.eval, Circuit.depth, zb]
        rcases bit_le z t2 with h | h <;> simp [h]
      rw [ite_eq_right h1, dite_eq_right h1]
      by_cases h2 : t1 = 1 ∧ t2 = 1 ∧ 1 ≤ l.length
      · rw [ite_eq_left h2, dite_eq_left h2, htake 1 h2.2.2, sm_ofFn, mx_ofFn]
        rw [univ_unique, sum_singleton, sup_singleton]
        change (1, _) = (1, stat z _ :: (List.drop _ l).map (stat z))
        rw [List.map_drop]
        exact congrArg (Prod.mk 1) (congrArg₂ List.cons (Prod.ext (not_val _) rfl) rfl)
      rw [ite_eq_right h2, dite_eq_right h2]
      by_cases h3 : t1 = 2 ∧ t2 ≤ l.length
      · rw [ite_eq_left h3, dite_eq_left h3, htake t2 h3.2, sm_ofFn, mx_ofFn]
        change (1, _) = (1, stat z _ :: (List.drop _ l).map (stat z))
        rw [List.map_drop]
        exact congrArg (Prod.mk 1) (congrArg₂ List.cons (Prod.ext
          (and_val fun i : Fin t2 => (l[(i:ℕ)]'(i.2.trans_le h3.2)).eval (zb n z)) rfl) rfl)
      rw [ite_eq_right h3, dite_eq_right h3]
      by_cases h4 : t1 = 3 ∧ t2 ≤ l.length
      · rw [ite_eq_left h4, dite_eq_left h4, htake t2 h4.2, sm_ofFn, mx_ofFn]
        change (1, _) = (1, stat z _ :: (List.drop _ l).map (stat z))
        rw [List.map_drop]
        exact congrArg (Prod.mk 1) (congrArg₂ List.cons (Prod.ext
          (or_val fun i : Fin t2 => (l[(i:ℕ)]'(i.2.trans_le h4.2)).eval (zb n z)) rfl) rfl)
      rw [ite_eq_right h4, dite_eq_right h4]

/-- The number of gates. -/
def gates (w : List (ℕ × ℕ)) : ℕ := w.foldr (fun t m => (if t.1 = 0 then 0 else 1) + m) 0

lemma gates_append (w w' : List (ℕ × ℕ)) : gates (w ++ w') = gates w + gates w' := by
  induction w with
  | nil => simp [gates]
  | cons t w ih =>
    change _ + gates (w ++ w') = _ + gates w + gates w'
    rw [ih, add_assoc]

lemma gates_flat {m : ℕ} (g : Fin m → List (ℕ × ℕ)) : gates (List.ofFn g).flatten = ∑ i, gates (g i) := by
  induction m with
  | zero => simp [gates]
  | succ m ih => rw [List.ofFn_succ, List.flatten_cons, gates_append, ih, Fin.sum_univ_succ]

lemma gates_word {n : ℕ} (C : Circuit (Fin n)) : gates (word C) = C.size := by
  induction C with
  | input i => rfl
  | not c ih => change 1 + gates (word c) = _; rw [ih, Circuit.size, add_comm]
  | and m f ih =>
    change 1 + gates (List.ofFn fun i => word (f i)).flatten = _
    rw [gates_flat, Circuit.size, add_comm]; simp only [ih]
  | or m f ih =>
    change 1 + gates (List.ofFn fun i => word (f i)).flatten = _
    rw [gates_flat, Circuit.size, add_comm]; simp only [ih]

lemma pgates {α : Type} [Primcodable α] {l : α → List (ℕ × ℕ)} (h : Primrec l) : Primrec fun a => gates (l a) := by
  have h1 : Primrec fun l : List (ℕ × ℕ) => gates l := by unfold gates; prim
  exact h1.comp h
macro_rules | `(tactic| prim_step) => `(tactic| with_reducible refine pgates ?_)

/-- The word `w` belongs to a circuit of depth at most `h` and size at most `S` that accepts the
inputs `z` with `P z`. -/
def Good (n h S : ℕ) (P : ℕ → Prop) (w : List (ℕ × ℕ)) : Prop :=
  gates w ≤ S ∧ ∀ z < 2^n, (run n z w).1 = 1 ∧ (run n z w).2.length = 1 ∧ mx (run n z w).2 ≤ h ∧
    (sm (run n z w).2 = 1 ↔ P z)

lemma good_iff {n h S : ℕ} {P : ℕ → Prop} {w : List (ℕ × ℕ)} : Good n h S P w ↔
    ∃ C : Circuit (Fin n), word C = w ∧ C.depth ≤ h ∧ C.size ≤ S ∧
      ∀ z < 2^n, (C.eval (zb n z) = true ↔ P z) := by
  have hC : ∀ C : Circuit (Fin n), ∀ z, run n z (word C) = (1, [stat z C]) := by
    intro C z; rw [run_eq, parse_word']; rfl
  have hv : ∀ (C : Circuit (Fin n)) z, sm [stat z C] = 1 ↔ C.eval (zb n z) = true := by
    intro C z
    change (C.eval (zb n z)).toNat + 0 = 1 ↔ _
    cases C.eval (zb n z) <;> simp
  have hm : ∀ (C : Circuit (Fin n)) z, mx [stat z C] = C.depth := by
    intro C z; change max C.depth 0 = _; simp
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h2 0 (by positivity)
    rw [run_eq] at h3
    cases hp : parse n w with
    | none => rw [hp] at h3; simp at h3
    | some l =>
      rw [hp] at h3
      have h4 : l.length = 1 := by simpa using h3.2.1
      obtain ⟨C, rfl⟩ := List.length_eq_one_iff.mp h4
      have h5 : word C = w := by simpa using parse_flat w _ hp
      subst h5
      refine ⟨C, rfl, ?_, by rwa [← gates_word], fun z hz => ?_⟩
      · have := (h2 0 (by positivity)).2.2.1
        rwa [hC, hm] at this
      · have := (h2 z hz).2.2.2
        rwa [hC, hv] at this
  · rintro ⟨C, rfl, h1, h2, h3⟩
    refine ⟨by rwa [gates_word], fun z hz => ?_⟩
    rw [hC, hm, hv]
    exact ⟨rfl, rfl, h1, h3 z hz⟩

end CubeSearch
