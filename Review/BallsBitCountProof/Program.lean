module

public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # A search program with a count of bit operations -/

namespace BallsBits
open Finset

/-- A value together with the number of bit operations spent on it. -/
def Run (α : Type) : Type := α × ℕ
def Run.val {α : Type} (x : Run α) : α := Prod.fst x
def Run.cost {α : Type} (x : Run α) : ℕ := Prod.snd x

/-- Doing nothing is free, and the costs of consecutive steps add up. -/
instance : Monad Run where
  pure a := (a, 0)
  bind x f := ((f x.val).val, x.cost + (f x.val).cost)

/-- The operations on two natural numbers. -/
def Op : Type := ℕ → ℕ → ℕ
def Op.add : Op := fun a b => a + b
def Op.sub : Op := fun a b => a - b
def Op.mul : Op := fun a b => a * b
def Op.div : Op := fun a b => a / b
def Op.mod : Op := fun a b => a % b
/-- Comparisons give 1 for true and 0 for false. -/
def Op.eq : Op := fun a b => if a = b then 1 else 0
def Op.le : Op := fun a b => if a ≤ b then 1 else 0
/-- Bit number b of a. -/
def Op.bit : Op := fun a b => (a.testBit b).toNat

/-- One operation costs the square of the total bit length plus one, as the schoolbook methods do up to a constant. -/
def op (o : Op) (a b : ℕ) : Run ℕ := (o a b, (a.size + b.size + 1) ^ 2)

def sum : ℕ → (ℕ → Run ℕ) → Run ℕ
  | 0, _ => pure 0
  | k + 1, f => do
    let s ← sum k f
    let x ← f k
    let _ ← op .add k 1
    op .add s x

def pow2 : ℕ → Run ℕ
  | 0 => pure 1
  | k + 1 => do
    let p ← pow2 k
    let _ ← op .add k 1
    op .mul p 2

def size (m A : ℕ) : Run ℕ := sum m fun i => op .bit A i

def cell (m y i j : ℕ) : Run ℕ := do
  let a ← op .mul m i
  let k ← op .add a j
  op .bit y k

def regular (m y d : ℕ) : Run ℕ := do
  let r ← sum m fun i => do
    let s ← sum m fun j => cell m y i j
    op .eq s d
  let c ← sum m fun j => do
    let s ← sum m fun i => cell m y i j
    op .eq s d
  let s ← op .add r c
  let t ← op .add m m
  op .eq s t

/-- Selected cells with the wrong bit. -/
def wrong (m y A B C D : ℕ) : Run ℕ := sum m fun i => sum m fun j => do
  let a ← op .bit A i
  let b ← op .bit B i
  let c ← op .bit C j
  let e ← op .bit D j
  let x ← cell m y i j
  let ac ← op .mul a c
  let be ← op .mul b e
  let p ← op .add ac be
  let ae ← op .mul a e
  let bc ← op .mul b c
  let q ← op .add ae bc
  let x' ← op .sub 1 x
  let u ← op .mul p x'
  let v ← op .mul q x
  op .add u v

def isMove (m y A B C D : ℕ) : Run ℕ := do
  let a ← size m A
  let b ← size m B
  let c ← size m C
  let e ← size m D
  let u ← op .eq a b
  let v ← op .eq c e
  let s ← op .le 1 a
  let t ← op .le 1 c
  let w ← wrong m y A B C D
  let z ← op .eq w 0
  let uv ← op .mul u v
  let st ← op .mul s t
  let p ← op .mul uv st
  op .mul p z

def moves (m y : ℕ) : Run ℕ := do
  let N ← pow2 m
  let s ← sum N fun A => sum N fun B => sum N fun C => sum N fun D => isMove m y A B C D
  op .div s 2

def choose (d k : ℕ) : Run ℕ := do
  let N ← pow2 d
  sum N fun A => do
    let a ← size d A
    op .eq a k

def rectangle (m y d I J : ℕ) : Run ℕ := do
  let a ← size m I
  let b ← size m J
  let s ← op .le 1 a
  let t ← op .le 1 b
  let w ← wrong m y I 0 J 0
  let z ← op .eq w 0
  let f ← choose d a
  let g ← choose d b
  let st ← op .mul s t
  let p ← op .mul st z
  let fg ← op .mul f g
  op .mul p fg

def rectangles (m y d : ℕ) : Run ℕ := do
  let N ← pow2 m
  sum N fun I => sum N fun J => rectangle m y d I J

def value (n d m y : ℕ) : Run ℕ := do
  let r ← op .sub n m
  let t ← op .div r d
  let t' ← op .sub t 1
  let tt ← op .mul t t'
  let pairs ← op .div tt 2
  let e ← op .add d d
  let c ← choose e d
  let h ← op .sub c 1
  let hh ← op .mul h h
  let x ← op .mul pairs hh
  let f ← rectangles m y d
  let tf ← op .mul t f
  let v ← moves m y
  let s ← op .add x tf
  let s' ← op .add s v
  op .add s' 1

def scan : ℕ → (ℕ → Run (ℕ × ℕ × ℕ)) → Run (ℕ × ℕ × ℕ)
  | 0, _ => pure (0, 0, 0)
  | k + 1, f => do
    let b ← scan k f
    let x ← f k
    let _ ← op .add k 1
    let c ← op .le b.1 x.1
    pure (if c = 1 then x else b)

def search (n d : ℕ) : Run (ℕ × ℕ × ℕ) := do
  let N ← op .mul 100 d
  scan N fun m => do
    let a ← op .le m n
    let r ← op .sub n m
    let q ← op .mod r d
    let z ← op .eq q 0
    let g ← op .mul a z
    if g = 1 then do
      let mm ← op .mul m m
      let K ← pow2 mm
      scan K fun y => do
        let reg ← regular m y d
        if reg = 1 then do
          let v ← value n d m y
          pure (v, m, y)
        else pure (0, 0, 0)
    else pure (0, 0, 0)

/-! Costs. -/

@[simp] lemma pure_val {α} (a : α) : (pure a : Run α).val = a := rfl
@[simp] lemma pure_cost {α} (a : α) : (pure a : Run α).cost = 0 := rfl
@[simp] lemma bind_val {α β} (x : Run α) (f : α → Run β) : (x >>= f).val = (f x.val).val := rfl
@[simp] lemma bind_cost {α β} (x : Run α) (f : α → Run β) : (x >>= f).cost = x.cost + (f x.val).cost := rfl
@[simp] lemma op_val (o : Op) (a b : ℕ) : (op o a b).val = o a b := rfl

@[simp] lemma sum_val (N : ℕ) (f : ℕ → Run ℕ) : (sum N f).val = ∑ i ∈ range N, (f i).val := by
  induction N with
  | zero => rfl
  | succ k ih => rw [sum_range_succ, ← ih]; rfl

@[simp] lemma pow2_val (m : ℕ) : (pow2 m).val = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ k ih => rw [pow_succ, ← ih]; rfl

/-- What the cost estimate needs of an operation. -/
class Fine (o : Op) : Prop where
  le : ∀ a b, o a b ≤ 1 + a + b + a * b

instance : Fine .add := ⟨fun a b => by unfold Op.add; omega⟩
instance : Fine .sub := ⟨fun a b => by unfold Op.sub; omega⟩
instance : Fine .mul := ⟨fun a b => by unfold Op.mul; omega⟩
instance : Fine .div := ⟨fun a b => by unfold Op.div; have := Nat.div_le_self a b; omega⟩
instance : Fine .mod := ⟨fun a b => by unfold Op.mod; have := Nat.mod_le a b; omega⟩
instance : Fine .eq := ⟨fun a b => by unfold Op.eq; split_ifs <;> omega⟩
instance : Fine .le := ⟨fun a b => by unfold Op.le; split_ifs <;> omega⟩
instance : Fine .bit := ⟨fun a b => by unfold Op.bit; have := Bool.toNat_le (a.testBit b); omega⟩

/-- Values below 2^(kDL), cost below 2^(kD) L². -/
def Sb (k D L : ℕ) (x : Run ℕ) : Prop := x.val ≤ 2 ^ (k * (D * L)) ∧ x.cost ≤ 2 ^ (k * D) * L ^ 2

variable {k k₁ k₂ D L a b N : ℕ} (hD : 1 ≤ D) (hL : 1 ≤ L)

lemma up {k l D : ℕ} (h : k ≤ l) : 2 ^ (k * D) ≤ 2 ^ (l * D) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ h)

include hD hL in
lemma cost_le (ha : a ≤ 2 ^ (k * (D * L))) (hb : b ≤ 2 ^ (k * (D * L))) :
    (a.size + b.size + 1) ^ 2 ≤ 2 ^ ((4 * k + 4) * D) * L ^ 2 := by
  have sz {a : ℕ} (h : a ≤ 2 ^ (k * (D * L))) : a.size ≤ k * (D * L) + 1 :=
    Nat.size_le.mpr (h.trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))
  have h1 := sz ha; have h2 := sz hb
  have h3 : 2 * (k * D) + 3 ≤ 2 ^ ((2 * k + 2) * D) := by
    have : (2 * k + 2) * D < 2 ^ ((2 * k + 2) * D) := Nat.lt_two_pow_self
    nlinarith
  have h4 : a.size + b.size + 1 ≤ (2 * (k * D) + 3) * L := by nlinarith
  calc _ ≤ ((2 ^ ((2 * k + 2) * D)) * L) ^ 2 := Nat.pow_le_pow_left (h4.trans (Nat.mul_le_mul_right _ h3)) 2
    _ = _ := by rw [mul_pow, ← pow_mul]; congr 2; ring

include hD hL in
lemma op_sb (o : Op) [Fine o] (ha : a ≤ 2 ^ (k₁ * (D * L))) (hb : b ≤ 2 ^ (k₂ * (D * L))) :
    Sb (4 * max k₁ k₂ + 4) D L (op o a b) := by
  have ha := ha.trans (up (le_max_left k₁ k₂)); have hb := hb.trans (up (le_max_right k₁ k₂))
  set k := max k₁ k₂
  refine ⟨?_, cost_le hD hL ha hb⟩
  have DL : 1 ≤ D * L := Nat.mul_pos hD hL
  have pos : 1 ≤ 2 ^ (k * (D * L)) := Nat.one_le_two_pow
  have e : 2 ^ ((4 * k + 4) * (D * L)) = (2 ^ (k * (D * L)) * 2 ^ (D * L)) ^ 4 := by rw [← pow_add, ← pow_mul]; congr 1; ring
  have two : 2 ≤ 2 ^ (D * L) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) DL
  refine (Fine.le a b).trans ?_
  rw [e]
  set z := 2 ^ (k * (D * L))
  have h1 : a * b ≤ z * z := Nat.mul_le_mul ha hb
  have h2 : 1 + a + b + a * b ≤ (2 * z) ^ 2 := by nlinarith
  have h3 : (2 * z) ^ 2 ≤ (z * 2 ^ (D * L)) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
  exact (h2.trans h3).trans (Nat.pow_le_pow_right (by nlinarith) (by norm_num))

include hD hL in
lemma add_cost {c c' : ℕ} (h : c ≤ 2 ^ (k₁ * D) * L ^ 2) (h' : c' ≤ 2 ^ (k₂ * D) * L ^ 2) :
    c + c' ≤ 2 ^ ((max k₁ k₂ + 1) * D) * L ^ 2 := by
  have h := h.trans (Nat.mul_le_mul_right _ (up (le_max_left k₁ k₂)))
  have h' := h'.trans (Nat.mul_le_mul_right _ (up (le_max_right k₁ k₂)))
  have : 2 * 2 ^ (max k₁ k₂ * D) ≤ 2 ^ ((max k₁ k₂ + 1) * D) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  calc _ ≤ 2 * 2 ^ (max k₁ k₂ * D) * L ^ 2 := by linarith
    _ ≤ _ := Nat.mul_le_mul_right _ this

include hD hL in
lemma bind_at {x : Run ℕ} {f : ℕ → Run ℕ} (hx : Sb k₁ D L x) (hf : Sb k₂ D L (f x.val)) :
    Sb (max k₁ k₂ + 1) D L (x >>= f) :=
  ⟨hf.1.trans (up ((le_max_right k₁ k₂).trans (Nat.le_succ _))), add_cost hD hL hx.2 hf.2⟩

include hD hL in
lemma bind_sb {x : Run ℕ} {f : ℕ → Run ℕ} (hx : Sb k₁ D L x) (hf : ∀ v, v ≤ 2 ^ (k₁ * (D * L)) → Sb k₂ D L (f v)) :
    Sb (max k₁ k₂ + 1) D L (x >>= f) := bind_at hD hL hx (hf _ hx.1)

include hD hL in
lemma sum_sb {f : ℕ → Run ℕ} (hN : N ≤ 2 ^ (k₁ * D)) (hf : ∀ i, i ≤ 2 ^ (k₁ * (D * L)) → Sb k₂ D L (f i)) :
    Sb (9 * max k₁ k₂ + 6) D L (sum N f) := by
  set k := max k₁ k₂
  have hN' : N ≤ 2 ^ (k * D) := hN.trans (up (le_max_left _ _))
  have DDL : D ≤ D * L := Nat.le_mul_of_pos_right _ hL
  have ND : N ≤ 2 ^ (k₁ * (D * L)) := hN.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ DDL))
  have ND' : N ≤ 2 ^ (k * (D * L)) := ND.trans (up (le_max_left _ _))
  have ff : ∀ i, i ≤ N → Sb k D L (f i) := fun i hi =>
    ⟨(hf i (hi.trans ND)).1.trans (up (le_max_right _ _)), (hf i (hi.trans ND)).2.trans (Nat.mul_le_mul_right _ (up (le_max_right _ _)))⟩
  have key : ∀ j, j ≤ N → (sum j f).val ≤ j * 2 ^ (k * (D * L)) ∧ (sum j f).cost ≤ j * (2 ^ ((8 * k + 6) * D) * L ^ 2) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨by simp, by simp [sum]⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have g := ff j (by omega)
      have two : (sum j f).val ≤ 2 ^ (2 * k * (D * L)) := by
        refine h1.trans ((Nat.mul_le_mul_right _ ((by omega : j ≤ N).trans ND')).trans (le_of_eq ?_))
        rw [← pow_add]; congr 1; ring
      have wk {z : ℕ} (h : z ≤ 2 ^ (k * (D * L))) : z ≤ 2 ^ (2 * k * (D * L)) := h.trans (up (by omega))
      have c1 := cost_le hD hL (wk ((by omega : j ≤ N).trans ND')) (Nat.one_le_two_pow : 1 ≤ 2 ^ (2 * k * (D * L)))
      have c2 := cost_le hD hL two (wk g.1)
      have c3 := g.2.trans (Nat.mul_le_mul_right (L ^ 2) (up (by omega : k ≤ 4 * (2 * k) + 4) (D := D)))
      have c4 : 3 * 2 ^ ((4 * (2 * k) + 4) * D) ≤ 2 ^ ((8 * k + 6) * D) := by
        calc _ ≤ 2 ^ 2 * 2 ^ ((4 * (2 * k) + 4) * D) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 2 ^ (2 + (4 * (2 * k) + 4) * D) := by rw [pow_add]
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      have c5 := Nat.mul_le_mul_right (L ^ 2) c4
      constructor
      · rw [add_mul, one_mul]; exact Nat.add_le_add h1 g.1
      · change (sum j f).cost + ((f j).cost + ((j.size + (1 : ℕ).size + 1) ^ 2 + ((sum j f).val.size + (f j).val.size + 1) ^ 2)) ≤ _
        rw [add_mul, one_mul]; nlinarith
  obtain ⟨h1, h2⟩ := key N le_rfl
  constructor
  · refine h1.trans ((Nat.mul_le_mul_right _ ND').trans ?_)
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  · refine h2.trans ((Nat.mul_le_mul_right _ hN').trans ?_)
    rw [← mul_assoc, ← pow_add]
    refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by nlinarith))

include hD hL in
lemma pow2_sb {m : ℕ} (hm : m ≤ k * D) : Sb (6 * k + 10) D L (pow2 m) := by
  have key : ∀ j, j ≤ m → (pow2 j).cost ≤ j * (2 ^ ((4 * (k + 1) + 5) * D) * L ^ 2) := by
    intro j
    induction j with
    | zero => intro _; simp [pow2]
    | succ j ih =>
      intro hj
      have DDL : D ≤ D * L := Nat.le_mul_of_pos_right _ hL
      have e1 : 2 ^ j ≤ 2 ^ ((k + 1) * (D * L)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      have e2 : j ≤ 2 ^ ((k + 1) * (D * L)) := (Nat.lt_two_pow_self).le.trans e1
      have e3 : 2 ≤ 2 ^ ((k + 1) * (D * L)) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      have c1 := cost_le hD hL e2 (Nat.one_le_two_pow : 1 ≤ 2 ^ ((k + 1) * (D * L)))
      have c2 := cost_le hD hL e1 e3
      have c4 : 2 * 2 ^ ((4 * (k + 1) + 4) * D) ≤ 2 ^ ((4 * (k + 1) + 5) * D) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      have c5 := Nat.mul_le_mul_right (L ^ 2) c4
      have := ih (by omega)
      change (pow2 j).cost + ((j.size + (1 : ℕ).size + 1) ^ 2 + ((pow2 j).val.size + (2 : ℕ).size + 1) ^ 2) ≤ _
      rw [pow2_val, add_mul, one_mul]; nlinarith
  constructor
  · rw [pow2_val]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.le_mul_of_pos_right D hL])
  · refine (key m le_rfl).trans ?_
    rw [← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    calc _ ≤ 2 ^ (k * D) * 2 ^ ((4 * (k + 1) + 5) * D) := Nat.mul_le_mul_right _ (hm.trans (Nat.lt_two_pow_self).le)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end BallsBits
