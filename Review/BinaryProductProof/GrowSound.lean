module

public import Review.BinaryProductProof.GrowPoints

@[expose] public section

/-! # The certificate gives the next completion -/

noncomputable section
namespace SignProjection.Grow.Six

open Finset Spanning
open scoped Classical

/-! ## Points outside the span -/

theorem zero_level {e z : ℕ} : (level 64 512 512 (dual e)).testBit z = true ↔ z < 32 ∧ vec 64 (dual e) ⬝ᵥ pt z = 0 := by
  rw [level_bit, or_self]
  refine and_congr_right fun _ => ?_
  have h := value_eq 64 (dual e) z
  push_cast at h
  constructor
  · intro a
    rw [a] at h; push_cast at h; linarith
  · intro a
    rw [a] at h
    exact_mod_cast (show (value 64 (dual e) z : ℝ) = 512 by linarith)

theorem lor_bit (a b z : ℕ) : (Nat.lor a b).testBit z = (a.testBit z || b.testBit z) := Nat.testBit_or a b z

theorem land_bit (a b z : ℕ) : (Nat.land a b).testBit z = (a.testBit z && b.testBit z) := Nat.testBit_and a b z

theorem zeros_below {l : List (ℕ × ℕ)} {z : ℕ} (h : (zeros l).testBit z = true) : z < 32 := by
  induction l with
  | nil => rwa [zeros, full_bit, decide_eq_true_eq] at h
  | cons e l ih => rw [zeros, land_bit, Bool.and_eq_true] at h; exact ih h.2

theorem extrasOk_cons {P : ℕ} {e : ℕ × ℕ} {l : List (ℕ × ℕ)} : extrasOk P (e::l) = true ↔
    (∀ z, P.testBit z = true → (level 64 512 512 (dual e.2)).testBit z = true) ∧
      (level 64 512 512 (dual e.2)).testBit e.1 = false ∧ e.1 < 32 ∧ extrasOk (Nat.lor P (dot e.1)) l = true := by
  rw [extrasOk, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, inside_iff, has_eq, Bool.not_eq_true', Nat.blt_eq]

theorem zeros_mem {l : List (ℕ × ℕ)} {P z : ℕ} (ok : extrasOk P l = true) (hz : z < 32) (h : P.testBit z = true) :
    (zeros l).testBit z = true := by
  induction l generalizing P with
  | nil => rw [zeros, full_bit, decide_eq_true_eq]; exact hz
  | cons e l ih =>
    obtain ⟨h1, -, -, h4⟩ := extrasOk_cons.mp ok
    rw [zeros, land_bit, h1 z h, ih h4 (by rw [lor_bit, h]; rfl)]; rfl

/-- A form can be changed outside the span so that it has the value one at the extra points. -/
theorem extras_lift {l : List (ℕ × ℕ)} {P : ℕ} (ok : extrasOk P l = true) (f : Space 6) :
    ∃ g : Space 6, (∀ z, (zeros l).testBit z = true → g ⬝ᵥ pt z = f ⬝ᵥ pt z) ∧
      ∀ z < 32, (spanning P l).testBit z = true → P.testBit z = true ∨ g ⬝ᵥ pt z = 1 := by
  induction l generalizing P f with
  | nil => exact ⟨f, fun _ _ => rfl, fun z _ h => Or.inl h⟩
  | cons e l ih =>
    obtain ⟨h1, h2, h3, h4⟩ := extrasOk_cons.mp ok
    have ne : vec 64 (dual e.2) ⬝ᵥ pt e.1 ≠ 0 := fun h => by
      rw [zero_level.mpr ⟨h3, h⟩] at h2; exact absurd h2 (by decide)
    set n := vec 64 (dual e.2) with hn
    let f' := f + ((1 - f ⬝ᵥ pt e.1) / (n ⬝ᵥ pt e.1)) • n
    obtain ⟨g, g1, g2⟩ := ih h4 f'
    have new : (Nat.lor P (dot e.1)).testBit e.1 = true := by rw [lor_bit, dot_bit]; simp
    refine ⟨g, fun z hz => ?_, fun z hz h => ?_⟩
    · rw [zeros, land_bit, Bool.and_eq_true, zero_level] at hz
      rw [g1 z hz.2, add_dotProduct, smul_dotProduct, hz.1.2, smul_zero, add_zero]
    · rcases g2 z hz h with h | h
      · rw [lor_bit, Bool.or_eq_true, dot_bit, decide_eq_true_eq] at h
        rcases h with h | h
        · exact Or.inl h
        · refine Or.inr ?_
          rw [← h, g1 _ (zeros_mem h4 h3 new), add_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ ne]; ring
      · exact Or.inr h

theorem spanning_sub {l : List (ℕ × ℕ)} {P z : ℕ} (h : P.testBit z = true) : (spanning P l).testBit z = true := by
  induction l generalizing P with
  | nil => exact h
  | cons e l ih => exact ih (by rw [lor_bit, h]; rfl)

theorem extras_out {l : List (ℕ × ℕ)} {P x : ℕ} (ok : extrasOk P l = true) (hx : x < 32)
    (h : (zeros l).testBit x = false) :
    ∃ n : Space 6, (∀ z, P.testBit z = true → n ⬝ᵥ pt z = 0) ∧ n ⬝ᵥ pt x ≠ 0 := by
  induction l generalizing P with
  | nil => rw [zeros, full_bit, decide_eq_false_iff_not] at h; exact (h hx).elim
  | cons e l ih =>
    obtain ⟨h1, -, -, h4⟩ := extrasOk_cons.mp ok
    by_cases hz : (level 64 512 512 (dual e.2)).testBit x = true
    · rw [zeros, land_bit, hz, Bool.true_and] at h
      obtain ⟨n, n1, n2⟩ := ih h4 h
      exact ⟨n, fun z hz => n1 z (by rw [lor_bit, hz]; rfl), n2⟩
    · exact ⟨_, fun z hz => (zero_level.mp (h1 z hz)).2, fun h' => hz (zero_level.mpr ⟨hx, h'⟩)⟩

theorem zeros_dot {l : List (ℕ × ℕ)} {z : ℕ} : (zeros l).testBit z = true ↔
    z < 32 ∧ ∀ e ∈ l, vec 64 (dual e.2) ⬝ᵥ pt z = 0 := by
  induction l with
  | nil => rw [zeros, full_bit, decide_eq_true_eq]; simp
  | cons e l ih =>
    rw [zeros, land_bit, Bool.and_eq_true, ih, zero_level, List.forall_mem_cons]
    tauto

/-! ## The dual basis -/

/-- Six points of `P` with their dual forms. -/
structure Dual (h P : ℕ) (B : List (ℕ × ℕ)) (b k : Fin 6 → ℕ) : Prop where
  list : B = [(b 0, k 0), (b 1, k 1), (b 2, k 2), (b 3, k 3), (b 4, k 4), (b 5, k 5)]
  tiny : ∀ i, small (dual (k i)) = true
  mem : ∀ i, P.testBit (b i) = true
  below : ∀ i, b i < 32
  pair : ∀ i j, value 64 (dual (k i)) (b j) = if i = j then 512+h else 512

theorem dualRow_get {h i : ℕ} {f : Form} {l : List (ℕ × ℕ)} {j : ℕ} (ok : dualRow h i f j l = true) (n : ℕ)
    (hn : n < l.length) : value 64 f l[n].1 = if i = j+n then 512+h else 512 := by
  induction l generalizing j n with
  | nil => exact absurd hn (by simp)
  | cons b l ih =>
    rw [dualRow, Bool.and_eq_true, Nat.beq_eq] at ok
    cases n with
    | zero =>
      rw [List.getElem_cons_zero, ok.1, add_zero]
      by_cases e : i = j
      · rw [ite_eq_left e, show Nat.beq i j = true from Nat.beq_eq ▸ e]; rfl
      · rw [ite_eq_right e, show Nat.beq i j = false from Bool.eq_false_iff.mpr fun h => e (Nat.beq_eq ▸ h)]; rfl
    | succ n =>
      rw [List.getElem_cons_succ, ih ok.2 n (by simpa using hn), show j.succ+n = j+(n+1) by omega]

theorem dualOk_get {h P : ℕ} {B l : List (ℕ × ℕ)} {i : ℕ} (ok : dualOk h P B i l = true) (n : ℕ) (hn : n < l.length) :
    small (dual l[n].2) = true ∧ P.testBit l[n].1 = true ∧ l[n].1 < 32 ∧ dualRow h (i+n) (dual l[n].2) 0 B = true := by
  induction l generalizing i n with
  | nil => exact absurd hn (by simp)
  | cons b l ih =>
    simp only [dualOk, Bool.and_eq_true, has_eq, Nat.blt_eq] at ok
    cases n with
    | zero => exact ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1⟩
    | succ n =>
      have := ih ok.2.2.2.2 n (by simpa using hn)
      rwa [show i.succ+n = i+(n+1) by omega] at this

theorem dual_of_ok {h P : ℕ} {B : List (ℕ × ℕ)} (ok : dualOk h P B 0 B = true) : ∃ b k, Dual h P B b k := by
  have len : ∀ (l : List (ℕ × ℕ)) i, dualOk h P B i l = true → i + l.length = 6 := by
    intro l
    induction l with
    | nil => intro i hi; exact Nat.beq_eq ▸ hi
    | cons b l ih =>
      intro i hi
      simp only [dualOk, Bool.and_eq_true] at hi
      have := ih _ hi.2.2.2.2
      rw [List.length_cons]; omega
  have l6 := len B 0 ok
  rw [zero_add] at l6
  have get := dualOk_get ok
  refine ⟨fun i => (B[i.val]'(by rw [l6]; exact i.isLt)).1, fun i => (B[i.val]'(by rw [l6]; exact i.isLt)).2, ?_, fun i => (get i _).1,
    fun i => (get i _).2.1, fun i => (get i _).2.2.1, fun i j => ?_⟩
  · match B, l6 with
    | [p0, p1, p2, p3, p4, p5], _ => rfl
  · rw [dualRow_get (get i (by rw [l6]; exact i.isLt)).2.2.2 j (by rw [l6]; exact j.isLt), zero_add, zero_add]
    simp only [Fin.ext_iff]

/-! ## Sign patterns -/

def sign (y : ℕ) (i : Fin 6) : ℝ := if y.testBit (5-i.val) = true then -1 else 1

theorem sign_sign (y : ℕ) (i : Fin 6) : IsSign (sign y i) := by
  unfold sign; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem sign_zero {y : ℕ} (hy : y < 32) : sign y 0 = 1 := by
  rw [sign, Nat.testBit_lt_two_pow (show y < 2^(5-(0 : Fin 6).val) from hy)]; rfl

variable {h P : ℕ} {B : List (ℕ × ℕ)} {b k : Fin 6 → ℕ}

theorem comb_vec (D : Dual h P B b k) (y : ℕ) :
    vec 384 (comb y B) = ∑ i, sign y i • vec 64 (dual (k i)) := by
  have step : ∀ {f g : Form} (_ : small f = true) (o n : ℕ), vec (64+o) (add (cond (has y n) (neg f) f) g) =
      (if y.testBit n = true then (-1 : ℝ) else 1) • vec 64 f + vec o g := by
    intro f g hf o n
    rw [vec_add, has_eq]
    cases y.testBit n
    · simp
    · simp [vec_neg hf]
  have zero : vec 0 ⟨0, 0, 0, 0, 0, 0⟩ = 0 := by
    funext i; fin_cases i <;> simp [vec]
  rw [D.list]
  change vec (64+(64+(64+(64+(64+(64+0)))))) (add (cond (has y 5) (neg (dual (k 0))) (dual (k 0)))
    (add (cond (has y 4) (neg (dual (k 1))) (dual (k 1))) (add (cond (has y 3) (neg (dual (k 2))) (dual (k 2)))
    (add (cond (has y 2) (neg (dual (k 3))) (dual (k 3))) (add (cond (has y 1) (neg (dual (k 4))) (dual (k 4)))
    (add (cond (has y 0) (neg (dual (k 5))) (dual (k 5))) ⟨0, 0, 0, 0, 0, 0⟩)))))) = _
  rw [step (D.tiny 0), step (D.tiny 1), step (D.tiny 2), step (D.tiny 3), step (D.tiny 4), step (D.tiny 5), zero,
    Fin.sum_univ_six]
  simp only [sign, add_zero, add_assoc]
  rfl

theorem accept_bit (D : Dual h P B b k) (y z : ℕ) : (accept h z B).testBit y = true ↔
    y < 32 ∧ (value 384 (comb y B) z = 3072-h ∨ value 384 (comb y B) z = 3072+h) := by
  have step : ∀ {f g : Form} (_ : small f = true) (o n : ℕ), value (64+o) (add (cond (has y n) (neg f) f) g) z =
      (if y.testBit n = true then 1024 - value 64 f z else value 64 f z) + value o g z := by
    intro f g hf o n
    rw [value_add, has_eq]
    cases y.testBit n
    · simp
    · simp [(neg_value hf z).1]
  have zero : value 0 ⟨0, 0, 0, 0, 0, 0⟩ z = 0 := by
    have : ∀ i, cond (has z i) 0 0 = 0 := fun i => by cases has z i <;> rfl
    have e : value 0 ⟨0, 0, 0, 0, 0, 0⟩ z = 0 + cond (has z 0) 0 0 + cond (has z 1) 0 0 + cond (has z 2) 0 0 +
      cond (has z 3) 0 0 + cond (has z 4) 0 0 := rfl
    rw [e, this, this, this, this, this]
  rw [D.list]
  change (t5 (3072-h) (3072+h) (value 64 (dual (k 5)) z) (1024 - value 64 (dual (k 5)) z) (value 64 (dual (k 4)) z)
    (1024 - value 64 (dual (k 4)) z) (value 64 (dual (k 3)) z) (1024 - value 64 (dual (k 3)) z) (value 64 (dual (k 2)) z)
    (1024 - value 64 (dual (k 2)) z) (value 64 (dual (k 1)) z) (1024 - value 64 (dual (k 1)) z)
    (value 64 (dual (k 0)) z)).testBit y = true ↔ _
  rw [t5_bit, forall_eq]
  refine and_congr_right fun hy => ?_
  have e : value 384 (comb y [(b 0, k 0), (b 1, k 1), (b 2, k 2), (b 3, k 3), (b 4, k 4), (b 5, k 5)]) z =
      value 64 (dual (k 0)) z +
        (if y.testBit 0 = true then 1024 - value 64 (dual (k 5)) z else value 64 (dual (k 5)) z) +
        (if y.testBit 1 = true then 1024 - value 64 (dual (k 4)) z else value 64 (dual (k 4)) z) +
        (if y.testBit 2 = true then 1024 - value 64 (dual (k 3)) z else value 64 (dual (k 3)) z) +
        (if y.testBit 3 = true then 1024 - value 64 (dual (k 2)) z else value 64 (dual (k 2)) z) +
        (if y.testBit 4 = true then 1024 - value 64 (dual (k 1)) z else value 64 (dual (k 1)) z) := by
    change value (64+(64+(64+(64+(64+(64+0)))))) (add (cond (has y 5) (neg (dual (k 0))) (dual (k 0)))
      (add (cond (has y 4) (neg (dual (k 1))) (dual (k 1))) (add (cond (has y 3) (neg (dual (k 2))) (dual (k 2)))
      (add (cond (has y 2) (neg (dual (k 3))) (dual (k 3))) (add (cond (has y 1) (neg (dual (k 4))) (dual (k 4)))
      (add (cond (has y 0) (neg (dual (k 5))) (dual (k 5))) ⟨0, 0, 0, 0, 0, 0⟩)))))) z = _
    rw [step (D.tiny 0), step (D.tiny 1), step (D.tiny 2), step (D.tiny 3), step (D.tiny 4), step (D.tiny 5), zero,
      Nat.testBit_lt_two_pow (show y < 2^5 from hy), ite_eq_right (by simp)]
    ring
  rw [e]

/-- The form with the signs of `y` at the six points. -/
def form (h : ℕ) (B : List (ℕ × ℕ)) (y : ℕ) : Space 6 := (1/(h : ℝ)) • vec 384 (comb y B)

theorem expand (D : Dual h P B b k) (h0 : 0 < h) (f : Space 6) :
    f = ∑ j, (f ⬝ᵥ pt (b j)) • ((1/(h : ℝ)) • vec 64 (dual (k j))) := by
  have h' : (h : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  let M : Matrix (Fin 6) (Fin 6) ℝ := fun i => (1/(h : ℝ)) • vec 64 (dual (k i))
  let N : Matrix (Fin 6) (Fin 6) ℝ := fun i j => pt (b j) i
  have one : M * N = 1 := by
    ext i j
    have e : (M * N) i j = ((1/(h : ℝ)) • vec 64 (dual (k i))) ⬝ᵥ pt (b j) := rfl
    have v := value_eq 64 (dual (k i)) (b j)
    rw [D.pair, apply_ite (Nat.cast : ℕ → ℝ)] at v
    push_cast at v
    rw [e, smul_dotProduct, Matrix.one_apply, smul_eq_mul]
    split_ifs at v ⊢ with c
    · rw [show vec 64 (dual (k i)) ⬝ᵥ pt (b j) = h by linarith]; field_simp
    · rw [show vec 64 (dual (k i)) ⬝ᵥ pt (b j) = 0 by linarith, mul_zero]
  have e : f = Matrix.vecMul (Matrix.vecMul f N) M := by
    rw [Matrix.vecMul_vecMul, mul_eq_one_comm.mp one, Matrix.vecMul_one]
  conv_lhs => rw [e, Matrix.vecMul_eq_sum]
  rfl

theorem form_eq (D : Dual h P B b k) (y : ℕ) : form h B y = ∑ j, sign y j • ((1/(h : ℝ)) • vec 64 (dual (k j))) := by
  rw [form, comb_vec D, smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

theorem form_dot (D : Dual h P B b k) (h0 : 0 < h) (y : ℕ) (j : Fin 6) : form h B y ⬝ᵥ pt (b j) = sign y j := by
  have h' : (h : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [form_eq D, sum_dotProduct, sum_eq_single j]
  · have v := value_eq 64 (dual (k j)) (b j)
    rw [D.pair, ite_eq_left rfl] at v
    push_cast at v
    rw [smul_dotProduct, smul_dotProduct, show vec 64 (dual (k j)) ⬝ᵥ pt (b j) = h by linarith, smul_eq_mul, smul_eq_mul]
    field_simp
  · intro i _ ne
    have v := value_eq 64 (dual (k i)) (b j)
    rw [D.pair, ite_eq_right ne] at v
    push_cast at v
    rw [smul_dotProduct, smul_dotProduct, show vec 64 (dual (k i)) ⬝ᵥ pt (b j) = 0 by linarith, smul_zero, smul_zero]
  · exact fun h => (h (mem_univ j)).elim

theorem form_sign (h0 : 0 < h) (h1 : h ≤ 512) (y z : ℕ) : IsSign (form h B y ⬝ᵥ pt z) ↔
    value 384 (comb y B) z = 3072-h ∨ value 384 (comb y B) z = 3072+h := by
  have h' : (0 : ℝ) < h := by exact_mod_cast h0
  have v := value_eq 384 (comb y B) z
  push_cast at v
  have a : value 384 (comb y B) z = 3072-h ↔ (value 384 (comb y B) z : ℝ) = 3072 - h := by
    rw [← Nat.cast_inj (R := ℝ), Nat.cast_sub (by omega)]; push_cast; rfl
  have b : value 384 (comb y B) z = 3072+h ↔ (value 384 (comb y B) z : ℝ) = 3072 + h := by
    rw [← Nat.cast_inj (R := ℝ)]; push_cast; rfl
  rw [a, b, v, form, smul_dotProduct, smul_eq_mul, IsSign, one_div, inv_mul_eq_iff_eq_mul₀ h'.ne', inv_mul_eq_iff_eq_mul₀ h'.ne']
  constructor <;> rintro (e | e)
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

theorem exists_pattern (D : Dual h P B b k) (h0 : 0 < h) {f : Space 6} (hf : ∀ j, IsSign (f ⬝ᵥ pt (b j))) :
    ∃ y < 32, f = form h B y ∨ f = -form h B y := by
  have pos : ∀ f : Space 6, (∀ j, IsSign (f ⬝ᵥ pt (b j))) → f ⬝ᵥ pt (b 0) = 1 → ∃ y < 32, f = form h B y := by
    intro f hf f0
    have pick : ∀ j, ∃ c : Bool, f ⬝ᵥ pt (b j) = if c = true then -1 else 1 := fun j => by
      rcases hf j with e | e
      · exact ⟨false, by simpa using e⟩
      · exact ⟨true, by simpa using e⟩
    choose c hc using pick
    obtain ⟨y, hy, e5, e4, e3, e2, e1⟩ := all_bits (c 5) (c 4) (c 3) (c 2) (c 1)
    refine ⟨y, hy, ?_⟩
    rw [expand D h0 f, form_eq D]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    fin_cases j
    · exact f0.trans (sign_zero hy).symm
    · exact (hc 1).trans (by rw [sign, ← e1]; rfl)
    · exact (hc 2).trans (by rw [sign, ← e2]; rfl)
    · exact (hc 3).trans (by rw [sign, ← e3]; rfl)
    · exact (hc 4).trans (by rw [sign, ← e4]; rfl)
    · exact (hc 5).trans (by rw [sign, ← e5]; rfl)
  rcases hf 0 with e | e
  · obtain ⟨y, hy, e⟩ := pos f hf e
    exact ⟨y, hy, Or.inl e⟩
  · obtain ⟨y, hy, e⟩ := pos (-f) (fun j => by rw [neg_dotProduct]; exact isSign_neg.mpr (hf j))
      (by rw [neg_dotProduct, e, neg_neg])
    exact ⟨y, hy, Or.inr (by rw [← e, neg_neg])⟩

theorem form_inj (D : Dual h P B b k) (h0 : 0 < h) {y w : ℕ} (hy : y < 32) (hw : w < 32)
    (e : form h B y = form h B w ∨ form h B y = -form h B w) : y = w := by
  have same : form h B y = form h B w := by
    rcases e with e | e
    · exact e
    · have := form_dot D h0 y 0
      rw [e, neg_dotProduct, form_dot D h0, sign_zero hy, sign_zero hw] at this
      norm_num at this
  have bits : ∀ j : Fin 6, sign y j = sign w j := fun j => by rw [← form_dot D h0, same, form_dot D h0]
  have eq : ∀ j : Fin 6, y.testBit (5-j.val) = w.testBit (5-j.val) := fun j => by
    have := bits j
    unfold sign at this
    cases a : y.testBit (5-j.val) <;> cases b : w.testBit (5-j.val) <;> simp [a, b] at this ⊢ <;> norm_num at this
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 6
  · have := eq ⟨5-i, by omega⟩
    rwa [show 5-(5-i) = i by omega] at this
  · have big : 32 ≤ 2^i := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 5 ≤ i by omega))
    rw [Nat.testBit_lt_two_pow (hy.trans_le big), Nat.testBit_lt_two_pow (hw.trans_le big)]

/-! ## All forms with sign values -/

theorem patterns_bit (l : List ℕ) (y : ℕ) : (patterns h B l).testBit y = true ↔
    y < 32 ∧ ∀ z ∈ l, (accept h z B).testBit y = true := by
  induction l with
  | nil => rw [patterns, full_bit, decide_eq_true_eq]; simp
  | cons z l ih => rw [patterns, land_bit, Bool.and_eq_true, ih, List.forall_mem_cons]; tauto

def chosen (T n : ℕ) : List ℕ := (List.range n).filter fun y => T.testBit y

theorem mem_chosen {T n y : ℕ} : y ∈ chosen T n ↔ y < n ∧ T.testBit y = true := by
  rw [chosen, List.mem_filter, List.mem_range]

theorem formsOf_eq (B : List (ℕ × ℕ)) (T n : ℕ) : formsOf B T n = (chosen T n).reverse.map fun y => comb y B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : formsOf B T (n+1) = cond (has T n) (comb n B :: formsOf B T n) (formsOf B T n) := rfl
    rw [e, ih, has_eq, chosen, chosen, List.range_succ, List.filter_append]
    cases c : T.testBit n <;> simp [c]

theorem points_iff {P : ℕ} {l : List ℕ} : points P l = true ↔ ∀ z ∈ l, P.testBit z = true := by
  induction l with
  | nil => simp [points]
  | cons z l ih => rw [points, Bool.and_eq_true, ih, has_eq, List.forall_mem_cons]

theorem allInside_iff {P : ℕ} {l : List ℕ} : allInside P l = true ↔ ∀ d ∈ l, inside P d = true := by
  induction l with
  | nil => simp [allInside]
  | cons d l ih =>
    have e : allInside P (d::l) = (inside P d && allInside P l) := rfl
    rw [e, Bool.and_eq_true, ih, List.forall_mem_cons]

theorem mem_thin {l : List ℕ} {d : ℕ} : d ∈ thin l ↔ d ∈ l ∧ d ≠ full := by
  induction l with
  | nil => simp [thin]
  | cons a l ih =>
    have e : thin (a::l) = cond (Nat.beq a full) (thin l) (a :: thin l) := rfl
    rw [e]
    cases c : Nat.beq a full
    · have c' := Nat.ne_of_beq_eq_false c
      rw [Bool.cond_false, List.mem_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, c'⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h'⟩
    · have c' := Nat.eq_of_beq_eq_true c
      rw [Bool.cond_true, ih, List.mem_cons]
      constructor
      · exact fun h => ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h'⟩
        · exact (h' c').elim
        · exact ⟨h, h'⟩

theorem domains_eq (h : ℕ) (l : List Form) : domains h l = l.map fun f => level 384 (3072-h) (3072+h) f := by
  induction l with
  | nil => rfl
  | cons f l ih => rw [List.map_cons, ← ih]; rfl

theorem close_bit (p : ℕ) (l : List ℕ) (r z : ℕ) : (close p l r).testBit z = true ↔
    r.testBit z = true ∧ ∀ d ∈ l, inside p d = true → d.testBit z = true := by
  induction l generalizing r with
  | nil => exact ⟨fun h => ⟨h, by simp⟩, fun h => h.1⟩
  | cons d l ih =>
    have e : close p (d::l) r = close p l (cond (inside p d) (Nat.land r d) r) := rfl
    rw [e, ih, List.forall_mem_cons]
    cases inside p d
    · simp
    · rw [Bool.cond_true, land_bit, Bool.and_eq_true]; simp only [true_implies, and_assoc]

end SignProjection.Grow.Six
