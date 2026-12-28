module

public import Review.BinaryProductProof.Fibre
public import Review.BinaryProductProof.Interpolation

@[expose] public section

/-!
# Consequences of exceeding the target at the first projection

The product of the projected sizes is bounded at two levels by
induction. The main point is to show that the projected column count
is too small for the stronger level to apply.
-/

noncomputable section
namespace SignProjection.Hierarchy

variable {D : Cut} {s k : ℕ}

structure Counter (D : Cut) (s k : ℕ) : Prop extends Valid s k where
  ordered : D.S.b ≤ D.S.a
  large : half s k < D.S.b
  previous : D.S.a*D.S.b ≤ prior s k
  violates : target s k < D.S.a*D.S.b
  gain : 2*D.a₀*D.c + s*2^k < D.S.a*D.S.b
  small_pairs : 4*(2*D.x*D.a₁) ≤ 3*(H s*2^k)
  down : s*2^k < 2*D.a₀ → s*2^k < 2*D.c → 2*D.a₀*D.c ≤ stricter s k

namespace Counter

variable (h : Counter D s k)
include h

lemma above : s*2^k < 2*D.S.b := by
  have le := h.large
  have e := half_eq s h.pos
  unfold threshold at e
  nlinarith only [le,e,Nat.zero_le (2^k)]

lemma benefit : D.a₀*D.y + s*2^k < D.a₁*D.S.b := by
  have g := h.gain
  rw [D.a_eq,D.b_eq,D.c_eq] at g
  rw [D.b_eq]
  nlinarith only [g]

lemma balance : D.y*D.S.a + s*2^k < 2*D.c*D.a₁ := by
  have g := h.gain
  rw [D.a_eq,D.b_eq,D.c_eq] at g
  rw [D.a_eq,D.c_eq]
  nlinarith only [g]

lemma many : 2 ≤ D.x := by
  by_contra! no
  have pos : 0 < D.x := D.pairs.a_pos
  have one : D.x = 1 := by omega
  have bc : D.S.b = D.c + 1 := by rw [D.b_eq, D.c_eq, one]; omega
  have a : s*2^k < 2*D.a₀ := by
    have be := h.benefit
    rw [D.b_eq,one] at be
    nlinarith only [be,D.a_le,Nat.mul_le_mul_right D.y D.a_le]
  have c : half s k ≤ D.c := by have := h.large; omega
  have greater : s*2^k < 2*D.c := by
    have e := half_eq s h.pos
    unfold threshold at e
    nlinarith only [e,c,show 0 < 2^k by positivity]
  have less : D.S.a*D.c ≤ stricter s k := by
    have le : D.S.a ≤ 2*D.a₀ := by rw [D.a_eq]; have := D.a_le; omega
    nlinarith only [h.down a greater,Nat.mul_le_mul_right D.c le]
  have q : stricter s k ≤ target s k := by
    by_contra! no
    nlinarith only [h.toValid.one_pair,no,Nat.mul_le_mul_left (half s k) no.le]
  have ub : D.S.b*stricter s k ≤ D.c*target s k := by
    obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le c
    rw [bc,eq]
    nlinarith only [h.toValid.one_pair,Nat.mul_le_mul_left t q]
  have cp : 0 < D.c := D.agree.b_pos
  nlinarith only [ub,Nat.mul_le_mul_left D.S.b less,Nat.mul_lt_mul_of_pos_left h.violates cp]

theorem ratio (F : D.Frame) : s*D.a₁ < D.a₀ := by
  by_contra! hi
  have pos : 0 < D.a₁ := D.change.a_pos
  have q := interval_first h.toValid pos (F.ratio h.many) hi
  have v := h.violates
  have g := h.gain
  have e : D.S.b = D.c+D.x := by rw [D.b_eq,D.c_eq]; omega
  rw [D.a_eq,e] at v g
  have fit : D.a₁*(D.a₀*target s k+(D.a₀+D.a₁)*s*2^k) <
      (D.a₀+D.a₁)*D.a₀*(2*D.x*D.a₁) + D.a₁^2*target s k := by
    obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le D.a_le
    have pay := Nat.mul_lt_mul_of_pos_left g (show 0 < D.a₁*(D.a₀+D.a₁) by positivity)
    have prior := Nat.mul_le_mul_left (D.a₁*t) v.le
    rw [eq] at pay prior ⊢
    nlinarith only [pay,prior]
  nlinarith only [q,fit,Nat.mul_le_mul_left ((D.a₀+D.a₁)*D.a₀) h.small_pairs]

lemma row_size (F : D.Frame) : s*2^k < 2*D.a₀ := by
  have m : (s+1)*D.a₀ > s*D.S.a := by
    rw [D.a_eq]
    nlinarith only [h.ratio F]
  have l : threshold s k < 2*D.S.a := by
    rw [half_eq s h.pos]
    have := h.large
    have := h.ordered
    omega
  unfold threshold at l
  apply Nat.lt_of_mul_lt_mul_left (a:=s+1)
  nlinarith only [m,Nat.mul_le_mul_left s l.le]

lemma few_singles (F : D.Frame) : s*D.y < D.S.b := by
  apply Nat.lt_of_mul_lt_mul_left (a:=D.a₁)
  nlinarith only [h.benefit,Nat.zero_le (s*2^k),Nat.mul_le_mul_right D.y (h.ratio F).le]

lemma prior_gap (F : D.Frame) :
    s*D.y*prior s k + D.S.b*(s+1)*(s*2^k) < D.S.b*prior s k := by
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le (h.few_singles F).le
  have small : s*2^k < d*D.a₁ := by
    have key := h.benefit
    rw [eq] at key
    nlinarith only [key,Nat.mul_le_mul_right D.y (h.ratio F).le]
  have m : (s+1)*D.a₁ ≤ D.S.a := by rw [D.a_eq]; nlinarith only [h.ratio F]
  have pay : D.S.b*(s+1)*(s*2^k) < d*prior s k := by
    have l := Nat.mul_lt_mul_of_pos_left small (show 0 < D.S.b*(s+1) by
      have := D.S.b_pos
      positivity)
    nlinarith only [l,Nat.mul_le_mul_left (d*D.S.b) m,Nat.mul_le_mul_left d h.previous]
  nlinarith only [pay,congrArg (· * prior s k) eq]

theorem col_size (F : D.Frame) : 2*D.c ≤ s*2^k := by
  by_contra! no
  have ub := h.down (h.row_size F) no
  have use_pairs : D.S.a*D.S.b ≤ stricter s k + 2*D.x*D.a₁ := by
    rw [D.a_eq, D.b_eq]
    rw [D.c_eq] at ub
    nlinarith only [ub,Nat.mul_le_mul_right D.y D.a_le]
  rcases h.toValid.table with le | ⟨cap,comparison⟩
  · nlinarith only [le,use_pairs,h.small_pairs,h.violates]
  have bs : D.S.b ≤ tableSize s k := by
    by_contra! no
    nlinarith only [h.previous,cap,Nat.mul_le_mul (show tableSize s k+1 ≤ D.S.b by omega)
      (show tableSize s k+1 ≤ D.S.a by have := h.ordered; omega)]
  have c : s*2^k+2 ≤ D.S.b+D.y := by
    rw [D.b_eq]
    rw [D.c_eq,pow_step h.pos] at no
    rw [pow_step h.pos]
    nlinarith only [show s*2^(k-1)+1 ≤ D.x+D.y by nlinarith only [no]]
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le bs
  rw [eq] at comparison
  have small : s*2^k ≤ prior s k := by
    have := h.gain
    have := h.previous
    omega
  nlinarith only [comparison,h.prior_gap F,Nat.mul_le_mul_left (s*prior s k) c,
    Nat.mul_le_mul_left ((s+1)*t) small]

lemma changed (F : D.Frame) : 2 ≤ D.a₁ := by
  by_contra! no
  have h1 : D.a₁ ≤ 1 := by omega
  have := h.balance
  have f := Nat.mul_le_mul_left (2*D.c) h1
  nlinarith only [this,f,h.col_size F]

end Counter
end SignProjection.Hierarchy
