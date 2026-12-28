module

public import Review.CliqueCountProof.CliqueScales
public import Mathlib.Tactic.GCongr

@[expose] public section
/-!
# An explicit allowance for the decoder at one scale

R = 2^s, s ≥ 1. At a scale q = R^12 · 2^m, allow m medium vertices
and q/(16s) sparse incidences. Even after paying for a carry and a
choice among R scales, the description saves D bits.
-/
namespace CliqueCounts
open Finset

def cost (R s D m F : ℕ) : ℕ :=
  R*(3*D) + 3*D + (3*D)*(3*D) + (R+R)*2^m + 5*s*F

private lemma price_cost {n s D m F : ℕ} (hs : 0 < s) (hn : n < 2^(2^s))
    (hD : D ≤ (2^s)^2) (hf : F ≤ n) :
    price n (3*D) m F ≤ 2^cost (2^s) s D m F := by
  let R := 2^s
  have hr : 2 ≤ R := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ s from hs))
  have letters : 3*D*2+1 ≤ 2^(5*s) := by
    rw [mul_comm 5,pow_mul]
    have ht : 8 ≤ R^3 := (Nat.pow_le_pow_left hr 3)
    have : 8 * R^2 ≤ R^5 := by
      apply le_trans (Nat.mul_le_mul_right (R^2) ht)
      rw [← pow_add]
    change D ≤ R^2 at hD
    change _ ≤ R^5
    have low : 4 ≤ R^2 := Nat.pow_le_pow_left hr 2
    omega
  have hn' : n+1 ≤ 2^R := hn
  have hsizes : (F+1)*(n+1) ≤ 2^(R+R) := by
    rw [pow_add]
    exact Nat.mul_le_mul ((Nat.add_le_add_right hf 1).trans hn') hn'
  unfold price
  calc
    _ ≤ (2^R)^(3*D) * (2^(3*D) * (2^(3*D*(3*D)) *
      ((2^(R+R))^(2^m) * (2^(5*s))^F))) := by
        exact Nat.mul_le_mul (Nat.pow_le_pow_left hn' _)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul (Nat.pow_le_pow_left hsizes _) (Nat.pow_le_pow_left letters _))))
    _ = _ := by
      unfold cost
      dsimp only [R]
      simp only [← pow_mul,←pow_add]
      congr 1
      ring

private lemma fixed_cost {R s D m : ℕ} (hr : 2 ≤ R) (hs : s ≤ R) (hd : D ≤ R^2) :
    2 * (R*(3*D) + 3*D + (3*D)*(3*D) + (R+R)*2^m + s + D + 1) ≤ R^12 * 2^m := by
  have h2 : R^2 ≤ R^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : R^3 ≤ R^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1 : R ≤ R^4 := by simpa using (Nat.pow_le_pow_right (by omega : 0 < R) (show 1 ≤ 4 by decide))
  have hm : R^4 ≤ R^4*2^m := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have h0 : R*(3*D) ≤ 3 * R^4 := calc
    _ ≤ R*(3*R^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
    _ = 3 * R^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h3
  have h4 : 3*D*(3*D) ≤ 9 * R^4 := calc
    _ ≤ 3*R^2*(3*R^2) := by gcongr
    _ = _ := by ring
  have h5 := Nat.mul_le_mul_right (2^m) h1
  have h6 : 256 * (R^4*2^m) ≤ R^12 * 2^m := by
    calc
      _ ≤ R^8 * (R^4*2^m) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr 8)
      _ = _ := by ring
  rw [add_mul R]
  omega

private lemma cost_saves {s D m q : ℕ} (hs : 0 < s) (hd : D ≤ (2^s)^2)
    (hq : q = (2^s)^12 * 2^m) :
    cost (2^s) s D m (q/(16*s)) + s + D + 1 ≤ q := by
  have hr : 2 ≤ 2^s := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ s from hs))
  have h := fixed_cost (m := m) hr Nat.lt_two_pow_self.le hd
  rw [← hq] at h
  have hleft := Nat.mul_div_le q (16*s)
  rw [mul_assoc 16] at hleft
  unfold cost
  rw [mul_assoc 5]
  omega

theorem one_scale {n s D m q : ℕ} (hs : 0 < s) (hn : n < 2^(2^s))
    (hd : D ≤ (2^s)^2) (hq : q = (2^s)^12 * 2^m) (hqn : q ≤ n) :
    #(prefixValues (Fin n) (3*D) m (q/(16*s)) q) * 2^s ≤ 2^(n-D) := by
  have bound := card_prefixValues (Fin n) (3*D) m (q/(16*s)) q
  rw [Fintype.card_fin] at bound
  have pp := price_cost (m := m) hs hn hd ((Nat.div_le_self q (16*s)).trans hqn)
  refine (Nat.mul_le_mul_right _ (bound.trans (Nat.mul_le_mul_right _ pp))).trans ?_
  rw [← pow_succ',← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := cost_saves hs hd hq; omega)

end CliqueCounts
