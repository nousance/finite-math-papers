module

public import Review.BinaryProductProof.GrowSound

@[expose] public section

/-! # Exchanges of bits are signed coordinate permutations -/

noncomputable section
namespace SignProjection.Grow.Six

open Finset Spanning
open scoped Classical

/-- The point that an exchange brings to `w`. -/
def source (g : ℕ × ℕ × ℕ) (w : ℕ) : ℕ :=
  if g.2.1.testBit w then w + g.2.2 else if g.2.2 ≤ w ∧ g.2.1.testBit (w - g.2.2) then w - g.2.2 else w

def Fine (g : ℕ × ℕ × ℕ) : Prop := ∀ w < 32, source g w < 32 ∧
  (g.1.testBit w = true ↔ ¬ g.2.1.testBit w = true ∧ ¬ (g.2.2 ≤ w ∧ g.2.1.testBit (w - g.2.2) = true)) ∧
    ¬ (g.2.1.testBit w = true ∧ g.2.2 ≤ w ∧ g.2.1.testBit (w - g.2.2) = true)

instance (g : ℕ × ℕ × ℕ) : Decidable (Fine g) := by unfold Fine; infer_instance

theorem exchange_bit {g : ℕ × ℕ × ℕ} (hg : Fine g) (m : ℕ) {w : ℕ} (hw : w < 32) :
    (exchange g m).testBit w = m.testBit (source g w) := by
  obtain ⟨-, h1, h2⟩ := hg w hw
  have e : (exchange g m).testBit w = ((m.testBit w && g.1.testBit w) ||
      ((decide (w ≥ g.2.2) && (m.testBit (w - g.2.2) && g.2.1.testBit (w - g.2.2))) ||
        (m.testBit (g.2.2 + w) && g.2.1.testBit w))) := by
    change ((m &&& g.1) ||| (((m &&& g.2.1) <<< g.2.2) ||| ((m >>> g.2.2) &&& g.2.1))).testBit w = _
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and,
      Nat.testBit_shiftRight]
  rw [e, source]
  by_cases a : g.2.1.testBit w = true
  · have r : g.1.testBit w = false := Bool.eq_false_iff.mpr fun h => (h1.mp h).1 a
    have b : ¬ (g.2.2 ≤ w ∧ g.2.1.testBit (w - g.2.2) = true) := fun h => h2 ⟨a, h⟩
    have b' : (decide (w ≥ g.2.2) && (m.testBit (w - g.2.2) && g.2.1.testBit (w - g.2.2))) = false := by
      rw [Bool.eq_false_iff]
      intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact b ⟨h.1, h.2.2⟩
    rw [b', r, a, ite_eq_left rfl, Bool.and_false, Bool.false_or, Bool.false_or, Bool.and_true, add_comm]
  · rw [ite_eq_right a, show g.2.1.testBit w = false from Bool.eq_false_iff.mpr a, Bool.and_false, Bool.or_false]
    by_cases b : g.2.2 ≤ w ∧ g.2.1.testBit (w - g.2.2) = true
    · have r : g.1.testBit w = false := Bool.eq_false_iff.mpr fun h => (h1.mp h).2 b
      rw [ite_eq_left b, r, b.2, decide_eq_true b.1, Bool.and_false, Bool.false_or, Bool.true_and, Bool.and_true]
    · have r : g.1.testBit w = true := h1.mpr ⟨a, b⟩
      have b' : (decide (w ≥ g.2.2) && (m.testBit (w - g.2.2) && g.2.1.testBit (w - g.2.2))) = false := by
        rw [Bool.eq_false_iff]
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact b ⟨h.1, h.2.2⟩
      rw [ite_eq_right b, r, b', Bool.and_true, Bool.or_false]

def path : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], w => w
  | g::l, w => source g (path l w)

theorem exchanges_bit {l : List (ℕ × ℕ × ℕ)} (hl : ∀ g ∈ l, Fine g) (m : ℕ) {w : ℕ} (hw : w < 32) :
    path l w < 32 ∧ (exchanges l m).testBit w = m.testBit (path l w) := by
  induction l generalizing m with
  | nil => exact ⟨hw, rfl⟩
  | cons g l ih =>
    obtain ⟨h1, -⟩ := ih (fun g' h => hl g' (List.mem_cons_of_mem _ h)) m
    obtain ⟨-, h2⟩ := ih (fun g' h => hl g' (List.mem_cons_of_mem _ h)) (exchange g m)
    have hg := hl g List.mem_cons_self
    refine ⟨(hg _ h1).1, ?_⟩
    change (exchanges l (exchange g m)).testBit w = _
    rw [h2, exchange_bit hg m h1]; rfl

/-! ## The generators -/

/-- The coordinate permutation and the signs of each generator. -/
def meaning : List (Equiv.Perm (Fin 6) × (Fin 6 → ℤ)) :=
  [(Equiv.swap 0 1, 1), (Equiv.swap 0 2, 1), (Equiv.swap 0 3, 1), (Equiv.swap 0 4, 1), (Equiv.swap 1 2, 1),
    (Equiv.swap 1 3, 1), (Equiv.swap 1 4, 1), (Equiv.swap 2 3, 1), (Equiv.swap 2 4, 1), (Equiv.swap 3 4, 1),
    (1, ![-1, 1, 1, 1, 1, 1]), (1, ![1, -1, 1, 1, 1, 1]), (1, ![1, 1, -1, 1, 1, 1]), (1, ![1, 1, 1, -1, 1, 1]),
    (1, ![1, 1, 1, 1, -1, 1]), (Equiv.swap 0 5, 1), (Equiv.swap 1 5, 1), (Equiv.swap 2 5, 1), (Equiv.swap 3 5, 1),
    (Equiv.swap 4 5, 1)]

def ptI (z : ℕ) (i : Fin 6) : ℤ := if i.val = 5 then 1 else if z.testBit i.val then -1 else 1

theorem pt_int (z : ℕ) (i : Fin 6) : pt z i = (ptI z i : ℝ) := by
  have t : ∀ j, (((if z.testBit j then -1 else 1 : ℤ)) : ℝ) = sg z j := fun j => by
    unfold sg; split_ifs <;> simp
  fin_cases i
  · exact (t 0).symm
  · exact (t 1).symm
  · exact (t 2).symm
  · exact (t 3).symm
  · exact (t 4).symm
  · simp [pt, ptI]

def Meant (l : List (ℕ × ℕ × ℕ)) (q : Equiv.Perm (Fin 6) × (Fin 6 → ℤ)) : Prop :=
  (∀ g ∈ l, Fine g) ∧ (∀ i, q.2 i = 1 ∨ q.2 i = -1) ∧ ∀ w < 32, path l (path l w) = w ∧
    ((∀ i, ptI w i = q.2 i * ptI (path l w) (q.1 i)) ∨ ∀ i, ptI w i = -(q.2 i * ptI (path l w) (q.1 i)))

instance (l : List (ℕ × ℕ × ℕ)) (q : Equiv.Perm (Fin 6) × (Fin 6 → ℤ)) : Decidable (Meant l q) := by
  unfold Meant; infer_instance

theorem meant : ∀ i < 20, Meant (generators.getD i []) (meaning.getD i (1, 1)) := by decide +kernel

theorem long (i : ℕ) (hi : 20 ≤ i) : generators.getD i [] = [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show generators.length ≤ i from hi)]; rfl

theorem exchanges_orbit (m i : ℕ) : SameOrbit (pts m) (pts (exchanges (generators.getD i []) m)) := by
  by_cases hi : i < 20
  · obtain ⟨h1, h2, h3⟩ := meant i hi
    set l := generators.getD i []
    set q := meaning.getD i (1, 1)
    have real : ∀ w < 32, pt w = move q.1 (fun i => (q.2 i : ℝ)) (pt (path l w)) ∨
        pt w = -move q.1 (fun i => (q.2 i : ℝ)) (pt (path l w)) := by
      intro w hw
      rcases (h3 w hw).2 with h | h
      · refine Or.inl (funext fun i => ?_)
        rw [move, pt_int, pt_int, h i]; push_cast; rfl
      · refine Or.inr (funext fun i => ?_)
        rw [Pi.neg_apply, move, pt_int, pt_int, h i]; push_cast; rfl
    refine ⟨q.1, fun i => (q.2 i : ℝ), fun i => ?_, fun y => ?_⟩
    · rcases h2 i with h | h
      · exact Or.inl (by change ((q.2 i : ℤ) : ℝ) = 1; rw [h]; norm_num)
      · exact Or.inr (by change ((q.2 i : ℤ) : ℝ) = -1; rw [h]; norm_num)
    · have mem : ∀ {w}, w < 32 → (pt w ∈ pts (exchanges l m) ↔ pt (path l w) ∈ pts m) := fun {w} hw => by
        obtain ⟨a, b⟩ := exchanges_bit h1 m hw
        rw [pt_mem hw, pt_mem a, b]
      have lt : ∀ {w}, w < 32 → path l w < 32 := fun hw => (exchanges_bit h1 m hw).1
      constructor
      · rintro (hy | hy)
        · obtain ⟨w, hw, -, rfl⟩ := mem_pts.mp hy
          exact ⟨_, (mem hw).mp hy, real w hw⟩
        · obtain ⟨w, hw, -, e⟩ := mem_pts.mp hy
          refine ⟨_, (mem hw).mp (e ▸ hy), ?_⟩
          rcases real w hw with h | h
          · exact Or.inr (by rw [← h, e, neg_neg])
          · exact Or.inl (by rw [← neg_neg (move _ _ _), ← h, e, neg_neg])
      · rintro ⟨x, hx, hy⟩
        obtain ⟨z, hz, -, rfl⟩ := mem_pts.mp hx
        have back := (h3 z hz).1
        have m' : pt (path l z) ∈ pts (exchanges l m) := (mem (lt hz)).mpr (by rw [back]; exact hx)
        have r := real _ (lt hz)
        rw [back] at r
        rcases hy with rfl | rfl <;> rcases r with r | r
        · exact Or.inl (r ▸ m')
        · exact Or.inr (r ▸ m')
        · exact Or.inr (by rw [neg_neg]; exact r ▸ m')
        · exact Or.inl (r ▸ m')
  · rw [long i (not_lt.mp hi)]
    exact SameOrbit.refl _

theorem word_orbit (n w m : ℕ) : SameOrbit (pts m) (pts (word n w m)) := by
  induction n generalizing w m with
  | zero => exact SameOrbit.refl _
  | succ n ih =>
    rw [word]
    cases Nat.beq w 0
    · exact (exchanges_orbit m _).trans (ih _ _)
    · exact SameOrbit.refl _

end SignProjection.Grow.Six
