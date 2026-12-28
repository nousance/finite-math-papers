module

public import Review.CorankFastProof.Graphs
public import Mathlib.Tactic.Zify

@[expose] public section

/-! # The overlap estimate with its constants

`e = log₂ |P|` and `D = n - e`. A quiet graph exceeds the row threshold with probability at most
`2^(-5(k+u)D)`. -/

noncomputable section
namespace CorankFast
open Finset GraphLaw
open scoped BigOperators Classical DyadicDual

variable {J n k a m u e D : ℕ}

/-- Pieces of `p` consecutive positions. -/
def piece (h p : ℕ) (i : Fin h) : Fin (h/p+1) :=
  ⟨i.val/p, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩

lemma piece_card (h p : ℕ) (hp : 0 < p) (j : Fin (h/p+1)) :
    h ≤ Fintype.card {i // off (piece h p) j i} + p := by
  have h1 := Fintype.card_subtype_compl (fun i : Fin h => piece h p i = j)
  have h2 : Fintype.card {i : Fin h // piece h p i = j} ≤ p := by
    let f (i : {i : Fin h // piece h p i = j}) : Fin p := ⟨i.val.val % p, Nat.mod_lt _ hp⟩
    have hf : Function.Injective f := by
      intro x y hxy
      have hm : x.val.val % p = y.val.val % p := congrArg Fin.val hxy
      have hx : x.val.val / p = j.val := congrArg Fin.val x.property
      have hy : y.val.val / p = j.val := congrArg Fin.val y.property
      apply Subtype.ext
      apply Fin.ext
      rw [← Nat.div_add_mod x.val.val p, ← Nat.div_add_mod y.val.val p, hm, hx, hy]
    simpa using Fintype.card_le_of_injective f hf
  have h3 : Fintype.card {i // off (piece h p) j i} = Fintype.card {i : Fin h // ¬ piece h p i = j} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
  rw [Fintype.card_fin] at h1
  omega

/-- Sizes used below. -/
structure Sizes (n k u m a e D : ℕ) : Prop where
  hu : 16 ≤ u
  hk : 1 ≤ k
  h64 : 2^64*u^2 ≤ n
  h55 : 2^55*u*k ≤ n
  hm : m = n/(8*u)
  hn : n = k + (a + 2*m)
  hD : e + D = n
  hDu : n ≤ u*D

namespace Sizes
variable (s : Sizes n k u m a e D)
include s

lemma small : 2^53*(u*(k+u)) ≤ n := by
  have h1 := s.h64
  have h2 := s.h55
  have e1 : 2^64*u^2 = 2^64*(u*u) := by ring
  have e2 : 2^55*u*k = 2^55*(u*k) := by ring
  rw [mul_add]
  omega

lemma block : 8*(u*m) ≤ n ∧ n < 8*(u*m) + 8*u := by
  have h0 : 0 < 8*u := by have := s.hu; omega
  have h1 := Nat.mul_div_le n (8*u)
  have h2 := Nat.lt_mul_div_succ n h0
  rw [← s.hm] at h1 h2
  have e1 : 8*u*m = 8*(u*m) := by ring
  have e2 : 8*u*(m+1) = 8*(u*m) + 8*u := by ring
  omega

lemma m_large : 2^50*(k+u) + 1 ≤ m := by
  rw [s.hm, Nat.le_div_iff_mul_le (by have := s.hu; omega)]
  have h := s.small
  have h1 : u ≤ u*(k+u) := Nat.le_mul_of_pos_right u (by have := s.hu; omega)
  have e1 : (2^50*(k+u)+1)*(8*u) = 2^53*(u*(k+u)) - 0 + 8*u - 0 := by
    simp only [Nat.sub_zero]; ring
  have h2 : 2^54*(u*(k+u)) ≤ n := by
    have h1 := s.h64
    have h2 := s.h55
    have e1 : 2^64*u^2 = 2^64*(u*u) := by ring
    have e2 : 2^55*u*k = 2^55*(u*k) := by ring
    rw [mul_add]
    omega
  omega

lemma m_le : 8*m ≤ D := by
  have h1 : u*(8*m) ≤ u*D := by
    have := s.block.1
    have := s.hDu
    have e1 : u*(8*m) = 8*(u*m) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left h1 (by have := s.hu; omega)

lemma D_large : 2^53*(k+u) ≤ D := by have := s.m_le; have := s.m_large; omega

end Sizes

/-- The exponents of the first exceptional event. -/
lemma first_exponent (s : Sizes n k u m a e D) :
    n + e + D/2 + 5*((k+u)*D) + 1 ≤ 128*(k+u)*(D/2) := by
  have h1 := s.D_large
  have h2 : 0 < k + u := by have := s.hk; omega
  have h3 : n ≤ (k+u)*D := s.hDu.trans (Nat.mul_le_mul_right D (by omega))
  have h4 : D ≤ (k+u)*D := Nat.le_mul_of_pos_left D h2
  have h5 : (k+u)*D ≤ 2*((k+u)*(D/2)) + (k+u) := by
    have h6 : D ≤ 2*(D/2)+1 := by omega
    calc (k+u)*D ≤ (k+u)*(2*(D/2)+1) := Nat.mul_le_mul_left _ h6
      _ = _ := by ring
  have h7 := s.hD
  have e1 : 128*(k+u)*(D/2) = 128*((k+u)*(D/2)) := by ring
  rw [e1]
  omega

/-- The number of pieces. -/
lemma pieces_bound (s : Sizes n k u m a e D) :
    ((a+m)/(D/4)+1)*D ≤ 6*n ∧ (a+m)/(D/4)+1 ≤ 6*u := by
  have h1 := s.D_large
  have h0 := s.hu
  have hp : D ≤ 5*(D/4) := by omega
  have hq := Nat.div_mul_le_self (a+m) (D/4)
  have hn := s.hn
  have hD := s.hD
  set q := (a+m)/(D/4)
  have h2 : q*D ≤ 5*(q*(D/4)) := by
    calc q*D ≤ q*(5*(D/4)) := Nat.mul_le_mul_left _ hp
      _ = _ := by ring
  have h3 : (q+1)*D ≤ 6*n := by rw [add_mul]; omega
  refine ⟨h3, ?_⟩
  have h4 : (q+1)*D ≤ 6*u*D := by
    refine h3.trans ?_
    have := s.hDu
    have e1 : 6*u*D = 6*(u*D) := by ring
    omega
  exact Nat.le_of_mul_le_mul_right h4 (by omega)

/-- The exponents of the second exceptional event, with `t = 2^(-θ)`. -/
lemma second_exponent (s : Sizes n k u m a e D) {M θ : ℕ} (hM : M*D ≤ 6*n) (hM' : M ≤ 6*u)
    (hM0 : 0 < M) (hθ : θ = 4096*u*(k+u)/M) :
    262*(k+u) ≤ θ ∧ e + 5*((k+u)*D) + 1 ≤ θ*(m/2) := by
  have h0 := s.hu
  have hR : 0 < k + u := by omega
  have hr : 4096*(u*(k+u)) < θ*M + M := by
    have := Nat.lt_mul_div_succ (4096*u*(k+u)) hM0
    rw [← hθ] at this
    calc 4096*(u*(k+u)) = 4096*u*(k+u) := by ring
      _ < _ := this
      _ = _ := by ring
  have huR : u ≤ u*(k+u) := Nat.le_mul_of_pos_right u hR
  have h1 : 4090*(u*(k+u)) ≤ θ*M := by omega
  constructor
  · by_contra! h
    have h2 : θ*M ≤ (262*(k+u))*(6*u) := Nat.mul_le_mul h.le hM'
    have e1 : (262*(k+u))*(6*u) = 1572*(u*(k+u)) := by ring
    have : 0 < u*(k+u) := Nat.mul_pos (by omega) hR
    omega
  · have hb := s.block
    have hml := s.m_large
    set σ := m/2 with hσ
    have h3 : n ≤ 17*(u*σ) := by
      have h4 : m ≤ 2*σ+1 := by omega
      have h5 : u*m ≤ 2*(u*σ) + u := by
        calc u*m ≤ u*(2*σ+1) := Nat.mul_le_mul_left _ h4
          _ = _ := by ring
      have h6 : 16*u ≤ u*σ := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hn0 : 0 < u*n := Nat.mul_pos (by omega) (by have := s.hn; omega)
    have h7 : 40*((k+u)*D) ≤ θ*σ := by
      apply Nat.le_of_mul_le_mul_right _ hn0
      have h8 : 4090*(u*(k+u))*(D*n) ≤ (θ*M)*(D*(17*(u*σ))) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h3)
      have h9 : (θ*M)*(D*(17*(u*σ))) ≤ 102*(θ*σ*(u*n)) := by
        calc (θ*M)*(D*(17*(u*σ))) = (M*D)*(17*(θ*σ*u)) := by ring
          _ ≤ (6*n)*(17*(θ*σ*u)) := Nat.mul_le_mul_right _ hM
          _ = _ := by ring
      have e1 : 4090*(u*(k+u))*(D*n) = 4090*((k+u)*D*(u*n)) := by ring
      have e2 : 40*((k+u)*D)*(u*n) = 40*((k+u)*D*(u*n)) := by ring
      omega
    have h10 : n ≤ (k+u)*D := s.hDu.trans (Nat.mul_le_mul_right D (by omega))
    have := s.hD
    have := s.hn
    omega

/-- The base of the second bound is at most `2^(-θ)`. -/
lemma base_le {R M θ : ℕ} (hu : 16 ≤ u) (hR : u ≤ R) (hM : M ≤ 6*u) (hθ : 262*R ≤ θ) :
    2 * ((1/2^θ)^2*(M*2^(128*R))) * 2^(129*R) / (1/(8*(u:ℝ)))^3 ≤ 1/2^θ := by
  have huR : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have h1 : 2*M*(8*u)^3 ≤ 2^(5*R) := by
    have h2 : u ≤ 2^R := hR.trans Nat.lt_two_pow_self.le
    have h13 : 2^13 ≤ 2^R := Nat.pow_le_pow_right (by decide) (by omega)
    calc 2*M*(8*u)^3 ≤ 2*(6*u)*(8*u)^3 := by gcongr
      _ = 6144*(u*u*u*u) := by ring
      _ ≤ 2^13*(u*u*u*u) := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 2^R*(2^R*2^R*2^R*2^R) := by gcongr
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  have h1' : 2*(M:ℝ)*(8*u)^3 ≤ 2^(5*R) := by exact_mod_cast h1
  have h3 : (2:ℝ)^(5*R)*2^(128*R)*2^(129*R) ≤ 2^θ := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have e1 : 2 * ((1/2^θ)^2*(M*2^(128*R))) * 2^(129*R) / (1/(8*(u:ℝ)))^3 =
      (2*M*(8*u)^3*2^(128*R)*2^(129*R)) / (2^θ*2^θ) := by field_simp
  rw [e1, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine le_trans ?_ h3
  gcongr

theorem rare (s : Sizes n k u m a e D) (hJ : 16 ≤ J) (E : Order n k a m)
    (P : AddSubgroup (Ambient J k)) (hP : Nat.card P = 2^e) :
    Smooth.pr (fun v : Graph P a m => still E P u (4096*u*(k+u)) v ∧
      1 + 1/(2*(u:ℝ)) < Nat.card P * π (output E P v)) ≤ 1/2^(5*((k+u)*D)) := by
  have hu := s.hu
  have huR : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hDl := s.D_large
  have hml := s.m_large
  have hmD := s.m_le
  have hn := s.hn
  have heD := s.hD
  set R := k + u with hR
  set p := D/4 with hp
  have hp0 : 0 < p := by omega
  obtain ⟨hM1, hM2⟩ := pieces_bound s
  rw [← hp] at hM1 hM2
  set M := (a+m)/p+1 with hM
  have hM0 : 0 < M := Nat.succ_pos _
  set θ := 4096*u*R/M with hθ
  obtain ⟨hθ1, hθ2⟩ := second_exponent s hM1 hM2 hM0 hθ
  have hG : Fintype.card (DyadicDual.Dual P (2^J)) = 2^e := by rw [dual_card, hP]
  have hGR : (Fintype.card (DyadicDual.Dual P (2^J)) : ℝ) = 2^e := by rw [hG]; push_cast; rfl
  have hq : 1/(2:ℝ)^(4096*u*R) ≤ (1/2^θ)^M := by
    rw [div_pow, one_pow, ← pow_mul]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self _ _)
  have hV : 1 + (2:ℝ)^(128*R) + #(highChars (DyadicDual.Dual P (2^J)) 16)ᶜ ≤ 2^(129*R) := by
    have h1 : (#(highChars (DyadicDual.Dual P (2^J)) 16)ᶜ : ℝ) ≤ 2^(16*k) := by
      exact_mod_cast low_chars_card P hJ
    have h2 : (2:ℝ)^(16*k) ≤ 2^(128*R) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (1:ℝ) ≤ 2^(128*R) := one_le_pow₀ (by norm_num)
    have h4 : 4*(2:ℝ)^(128*R) ≤ 2^(129*R) := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hlast : 2^(m/2+1) ≤ (2:ℝ)^m * ((1/(8*(u:ℝ)))/2^(129*R)) := by
    have h1 : 8*(u:ℝ) ≤ 2^(u+3) := by
      have : 8*u ≤ 2^(u+3) := by
        rw [pow_add]
        have := (Nat.lt_two_pow_self (n := u)).le
        omega
      exact_mod_cast this
    rw [div_div, mul_one_div, le_div_iff₀ (by positivity)]
    calc 2^(m/2+1)*(8*(u:ℝ)*2^(129*R)) ≤ 2^(m/2+1)*(2^(u+3)*2^(129*R)) := by gcongr
      _ = (2:ℝ)^(m/2+1+(u+3+129*R)) := by rw [pow_add _ (m/2+1), pow_add _ (u+3)]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hfirst : ∀ j, 2^(D/2+1) ≤ (2:ℝ)^(Fintype.card {i // off (piece (a+m) p) j i}) *
      (2^(128*R)/Fintype.card (DyadicDual.Dual P (2^J))) := by
    intro j
    have h1 := piece_card (a+m) p hp0 j
    rw [hGR, ← mul_div_assoc, le_div_iff₀ (by positivity), ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have key := overlap_pair (s := 1/(4*(u:ℝ))) (ε := 1/(8*(u:ℝ))) (t := 1/2^θ) (V := 2^(129*R))
    (fun g : DyadicDual.Dual P (2^J) => DyadicDual.killed g) (piece (a+m) p) hM0 (by positivity)
    (by positivity) (by positivity) hV hlast hfirst (pivot P)
  rw [← pr_pair fun x y => calm 16 (1/(4*(u:ℝ))) ((1/2^θ)^M) (pivot P) x y ∧
    exceeds (1 + 1/(4*(u:ℝ)) + 2*(1/(8*(u:ℝ)))) (pivot P) x y] at key
  refine (Smooth.pr_mono ?_).trans (key.trans ?_)
  · rintro v ⟨h1, h2⟩
    refine ⟨calm_of_still E P hq h1, exceeds_of_mean E P ?_⟩
    refine lt_of_le_of_lt (le_of_eq ?_) h2
    field_simp
    ring
  · have h1 : (M:ℝ)*(Fintype.card (DyadicDual.Dual P (2^J))*(2/2^(128*R))^(D/2)) ≤
        1/2^(5*(R*D)+1) := by
      have hMn : (M:ℝ) ≤ 2^n := by
        have : M ≤ 2^n := by
          have h3 : (a+m)/p ≤ a+m := Nat.div_le_self _ _
          exact (show M ≤ n by omega).trans Nat.lt_two_pow_self.le
        exact_mod_cast this
      have h2 := first_exponent s
      rw [hGR, div_pow, ← pow_mul, ← mul_div_assoc, ← mul_div_assoc,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc (M:ℝ)*(2^e*2^(D/2))*2^(5*(R*D)+1) ≤ 2^n*(2^e*2^(D/2))*2^(5*(R*D)+1) := by gcongr
        _ = (2:ℝ)^(n+(e+D/2)+(5*(R*D)+1)) := by
          rw [pow_add _ (n+(e+D/2)), pow_add _ n, pow_add _ e]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by rw [← hR] at h2; omega)
    have h2 : (Fintype.card (DyadicDual.Dual P (2^J)) : ℝ) *
        (2 * ((1/2^θ)^2*(M*2^(128*R))) * 2^(129*R) / (1/(8*(u:ℝ)))^3)^(m/2) ≤ 1/2^(5*(R*D)+1) := by
      have h3 := pow_le_pow_left₀ (by positivity)
        (base_le hu (show u ≤ R by omega) hM2 hθ1) (m/2)
      rw [hGR]
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
      rw [div_pow, one_pow, ← pow_mul, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity),
        one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    rw [pow_succ]
    field_simp
    norm_num

end CorankFast
