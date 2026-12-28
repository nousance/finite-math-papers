module

public import Review.CorankFastProof.Rare
public import FiniteMath.Corank.Heavy
public import FiniteMath.Corank.Light
public import Review.CorankExtraProof.SmallCorank

@[expose] public section

/-! # The two cases for a fixed order of the coordinates

A graph passing both tests either exceeds the row threshold, or it has simultaneous witnesses for
its deficient directions. -/

noncomputable section
namespace CorankFast
open Finset GraphLaw
open DyadicSubgroups hiding Ambient
open scoped BigOperators Classical DyadicDual

variable {J n k a m u : ℕ}

/-- The parameters of the argument. -/
structure Param (n k u m a J : ℕ) : Prop where
  hu : 16 ≤ u
  hk : 1 ≤ k
  h64 : 2^64*u^2 ≤ n
  h55 : 2^55*u*k ≤ n
  hm : m = n/(8*u)
  hn : n = k + (a + 2*m)
  hJ : J = ((u-1)*n)/(u*k)

namespace Param
variable (p : Param n k u m a J)
include p

lemma room : u*(J*k) + n ≤ u*n ∧ u*n ≤ u*(J*k) + 2*n := by
  have hu := p.hu
  have huk : 0 < u*k := Nat.mul_pos (by omega) p.hk
  have h1 : J*(u*k) ≤ (u-1)*n := by rw [p.hJ]; exact Nat.div_mul_le_self _ _
  have h2 : (u-1)*n < J*(u*k) + u*k := by
    have := Nat.lt_mul_div_succ ((u-1)*n) huk
    rwa [← p.hJ, mul_comm (u*k), add_mul, one_mul] at this
  have h3 : (u-1)*n + n = u*n := by
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ u by omega)
    rw [Nat.add_sub_cancel]; ring
  have e : J*(u*k) = u*(J*k) := by ring
  have h4 := p.h55
  have e2 : 2^55*u*k = 2^55*(u*k) := by ring
  omega

lemma J_le : J*k ≤ n := by
  have := p.room.1
  exact Nat.le_of_mul_le_mul_left (show u*(J*k) ≤ u*n by omega) (by have := p.hu; omega)

lemma J_large : 16 ≤ J := by
  have hu := p.hu
  rw [p.hJ, Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) p.hk)]
  have h4 := p.h55
  have e2 : 2^55*u*k = 2^55*(u*k) := by ring
  exact (show 16*(u*k) ≤ n by omega).trans (Nat.le_mul_of_pos_left n (by omega))

lemma sizes {e : ℕ} (he : e ≤ J*k) : Sizes n k u m a e (n-e) where
  hu := p.hu
  hk := p.hk
  h64 := p.h64
  h55 := p.h55
  hm := p.hm
  hn := p.hn
  hD := Nat.add_sub_cancel' (he.trans p.J_le)
  hDu := by
    have h1 := p.room.1
    have h2 := Nat.mul_le_mul_left u he
    rw [Nat.mul_sub]
    omega

/-- The prefix is long enough for the grid count. -/
lemma grid : 10*n + 4*(4096*u*(k+u))*(32*16*4^16) ≤ (16-1)*(a+m) := by
  have hu := p.hu
  have s := p.sizes (Nat.zero_le _)
  have h1 := s.block.1
  have h2 : 16*m ≤ u*m := Nat.mul_le_mul_right m hu
  have h3 := p.hn
  have h4 := p.h64
  have h5 := p.h55
  have h6 : k ≤ u*k := Nat.le_mul_of_pos_left k (by omega)
  have e1 : 2^64*u^2 = 2^64*(u*u) := by ring
  have e2 : 2^55*u*k = 2^55*(u*k) := by ring
  have e3 : 4*(4096*u*(k+u))*(32*16*4^16) = 2^55*(u*k) + 2^55*(u*u) := by ring
  rw [e3]
  omega

end Param

variable (E : Order n k a m) (u J)

abbrev order (u k : ℕ) : ℕ := 4096*u*(k+u)

def heavy (W : SignRank.Square n) : Prop :=
  ∃ (P : AddSubgroup (Ambient J k)) (v : Graph P a m), still E P u (order u k) v ∧
    1 + 1/(2*(u:ℝ)) < Nat.card P * π (output E P v) ∧ annihilates (output E P v) W

def crossing (W : SignRank.Square n) (P : AddSubgroup (Ambient J k)) : Prop :=
  ∃ v : Graph P a m, (still E P u (order u k) v ∧
    1 + 1/(2*(u:ℝ)) < Nat.card P * π (output E P v)) ∧
    Nat.card P * π (output E P v) ≤ 2*(1 + 1/(2*(u:ℝ))) ∧ annihilates (output E P v) W

def witnessed (b : ℕ) (P : AddSubgroup (Ambient J k)) (v : Graph P a m) : Prop :=
  ∃ z : Fin b → P, Witness.Prescribes (ZMod (2^16)) z ∧
    GridCount.compatible Grid.u z (order u k) (pre v)

def lightAt (b : ℕ) (P : AddSubgroup (Ambient J k)) (W : SignRank.Square n) : Prop :=
  ∃ v : Graph P a m, witnessed J u b P v ∧
    Nat.card P * π (output E P v) ≤ 1 + 1/(2*(u:ℝ)) ∧ annihilates (output E P v) W

def light (W : SignRank.Square n) : Prop :=
  ∃ b : ℕ, b ≤ k ∧ ∃ P : AddSubgroup (Ambient J k), HasDeficiency b P ∧ lightAt J u E b P W

def cost (n k u J : ℕ) : ℝ := (k+1 : ℝ) * (J+1 : ℝ)^k * (1 + 1/(2*(u:ℝ)))^n / 2^(J*k*k)

variable {u J}

theorem heavy_crossing (W : SignRank.Square n) (hw : heavy J u E W) : ∃ P, crossing J u E W P := by
  obtain ⟨P, v, hq, hp, ha⟩ := hw
  have incl (H : AddSubgroup P) : H.map P.subtype ≤ P := AddSubgroup.map_subtype_le H
  let row (H : AddSubgroup P) := π (output E (H.map P.subtype) (restrict (incl H) v))
  have anti : Antitone row := by
    intro H K h
    exact π_restrict E (AddSubgroup.map_mono (f := P.subtype) h) (restrict (incl K) v)
  have start : row ⊥ ≤ 1 + 1/(2*(u:ℝ)) :=
    (π_le_one _).trans (le_add_of_nonneg_right (by positivity))
  have finish : 1 + 1/(2*(u:ℝ)) < (Nat.card (⊤ : AddSubgroup P) : ℝ) * row ⊤ := by
    rw [AddSubgroup.card_top]
    exact hp.trans_le (mul_le_mul_of_nonneg_left (π_restrict E (incl ⊤) v) (Nat.cast_nonneg _))
  obtain ⟨H, lo, hi⟩ := Witness.first_crossing
    (fun x : P => ⟨J, DyadicDual.subgroup_killed P x⟩) row anti _ start finish
  refine ⟨H.map P.subtype, restrict (incl H) v,
    ⟨still_restrict E (incl H) hq, ?_⟩, ?_, ?_⟩
  · rw [AddSubgroup.card_map_of_injective P.subtype_injective]
    exact lo
  · rw [AddSubgroup.card_map_of_injective P.subtype_injective]
    exact hi
  · rw [output_restrict]
    exact fun i => legal_map (DyadicDual.restrict (incl H)) (ha i)

section
variable (p : Param n k u m a J)
include p

lemma crossing_prob {e : ℕ} (he : e ≤ J*k) (P : AddSubgroup (Ambient J k))
    (hP : Nat.card P = 2^e) :
    Smooth.pr (fun W => crossing J u E W P) ≤
      1/2^(5*((k+u)*(n-e))) * (2*(1 + 1/(2*(u:ℝ))))^n / (2^e)^k := by
  have h := rare (p.sizes he) p.J_large E P hP
  rw [← prob_eq_pr]
  refine (fixed_union E P _ h (B := 2*(1 + 1/(2*(u:ℝ)))) (by positivity)).trans (le_of_eq ?_)
  rw [hP]
  push_cast
  rfl

lemma mean_le_two : 2*(1 + 1/(2*(u:ℝ))) ≤ 4 := by
  have huR : (16:ℝ) ≤ u := by exact_mod_cast p.hu
  have : 1/(2*(u:ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

lemma crossing_class {e : ℕ} (he : e ≤ J*k) :
    Smooth.pr (fun W => ∃ P : AddSubgroup (Ambient J k), Nat.card P = 2^e ∧ crossing J u E W P) ≤
      (J+1 : ℝ)^k / 2^(n*k+n) := by
  let _ : Finite (AddSubgroup (Ambient J k)) := finite_subgroups J k
  let S := {P : AddSubgroup (Ambient J k) // Nat.card P = 2^e}
  let _ : Fintype S := Fintype.ofFinite S
  have hcard : (Fintype.card S : ℝ) ≤ (J+1 : ℝ)^k * 2^(k*(J*k-e)) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast count_bounded (J := J) (k := k) (J*k-e) (fun P => Nat.card P = 2^e) (by
      intro P hP
      have h := P.index_mul_card
      rw [card_ambient, hP, ← Nat.sub_add_cancel he, pow_add] at h
      exact (Nat.eq_of_mul_eq_mul_right (by positivity) h).le)
  have h := Smooth.pr_union (fun W (P : S) => crossing J u E W P.val)
    (fun P => crossing_prob E p he P.val P.property)
  refine (Smooth.pr_mono ?_).trans (h.trans ?_)
  · rintro W ⟨P, hP, hW⟩
    exact ⟨⟨P, hP⟩, hW⟩
  have h4 : (2*(1 + 1/(2*(u:ℝ))))^n ≤ (2:ℝ)^(2*n) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) ((mean_le_two p).trans (by norm_num)) n
  have hexp : k*(J*k-e) + 2*n + (n*k+n) ≤ 5*((k+u)*(n-e)) + e*k := by
    have h1 := p.J_le
    have s := (p.sizes he).hDu
    have h2 : k*(J*k-e) ≤ k*(n-e) := Nat.mul_le_mul_left k (by omega)
    have h3 : n*k = k*(n-e) + e*k := by
      rw [mul_comm e k, ← mul_add, Nat.sub_add_cancel (he.trans h1), mul_comm]
    have h5 : (k+u)*(n-e) = k*(n-e) + u*(n-e) := by ring
    omega
  calc (Fintype.card S : ℝ) * (1/2^(5*((k+u)*(n-e))) * (2*(1 + 1/(2*(u:ℝ))))^n / (2^e)^k) ≤
      ((J+1 : ℝ)^k * 2^(k*(J*k-e))) * (1/2^(5*((k+u)*(n-e))) * 2^(2*n) / (2^e)^k) := by gcongr
    _ = (J+1 : ℝ)^k * (2^(k*(J*k-e) + 2*n) / 2^(5*((k+u)*(n-e)) + e*k)) := by
        rw [pow_add, pow_add, ← pow_mul]; field_simp
    _ ≤ (J+1 : ℝ)^k * (1/2^(n*k+n)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) hexp
    _ = _ := by rw [mul_one_div]

theorem heavy_le : Smooth.pr (heavy J u E) ≤ cost n k u J := by
  have h := Smooth.pr_union (fun W (e : Fin (J*k+1)) =>
    ∃ P : AddSubgroup (Ambient J k), Nat.card P = 2^e.val ∧ crossing J u E W P)
    (fun e => crossing_class E p (Nat.le_of_lt_succ e.isLt))
  refine (Smooth.pr_mono ?_).trans (h.trans ?_)
  · intro W hW
    obtain ⟨P, hP⟩ := heavy_crossing E W hW
    have hd : Nat.card P ∣ 2^(J*k) := by
      rw [← card_ambient, ← P.index_mul_card]; exact dvd_mul_left _ _
    obtain ⟨e, he, hPe⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact ⟨⟨e, Nat.lt_succ_of_le he⟩, P, hPe, hP⟩
  rw [Fintype.card_fin, cost]
  have h1 : ((J*k+1 : ℕ):ℝ) ≤ 2^n := by
    have := p.J_le
    exact_mod_cast (show J*k+1 ≤ n+1 by omega).trans Nat.lt_two_pow_self
  have h2 : (2:ℝ)^(J*k*k) ≤ 2^(n*k) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right k p.J_le)
  have h3 : (1:ℝ) ≤ (1 + 1/(2*(u:ℝ)))^n := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  calc ((J*k+1 : ℕ):ℝ) * ((J+1 : ℝ)^k / 2^(n*k+n)) ≤ 2^n * ((J+1 : ℝ)^k / 2^(n*k+n)) := by gcongr
    _ = (J+1 : ℝ)^k / 2^(n*k) := by rw [pow_add]; field_simp
    _ ≤ (J+1 : ℝ)^k / 2^(J*k*k) := by gcongr
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h4 : (1:ℝ) ≤ k+1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
      nlinarith [mul_le_mul h4 h3 (by norm_num) (by positivity), pow_pos (show (0:ℝ) < J+1 by positivity) k]

lemma witnessed_le (b : ℕ) (P : AddSubgroup (Ambient J k)) :
    Smooth.pr (witnessed (a := a) (m := m) J u b P) ≤ (Nat.card P : ℝ)^b / 2^(10*n*b) := by
  unfold witnessed
  rw [pr_pre fun x => ∃ z : Fin b → P, Witness.Prescribes (ZMod (2^16)) z ∧
    GridCount.compatible Grid.u z (order u k) x]
  have hT := (CorankExtra.SmallCorank.grid_powers (L := 16) (by norm_num)).1
  have hz (z : Fin b → P) : Smooth.pr (fun x : Fin (a+m) → DyadicDual.Dual P (2^J) =>
      Witness.Prescribes (ZMod (2^16)) z ∧ GridCount.compatible Grid.u z (order u k) x) ≤
      1/2^(10*n*b) := by
    by_cases hp : Witness.Prescribes (ZMod (2^16)) z
    · have h := GridCount.tail (n := n) (r := order u k) hp (gridMap p.J_large) Grid.u_nonneg
        (fun y => (Grid.sum_le _ (gridMap_injective p.J_large) y (32*16*4^16)).trans (by linarith))
        p.grid
      rw [Fintype.card_fin] at h
      exact (Smooth.pr_mono fun _ h => h.2).trans h
    · simp only [hp, false_and, Smooth.pr, Smooth.flag, ite_false, expect_const_zero]
      positivity
  refine (Smooth.pr_union _ hz).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.cast_pow,
    ← mul_div_assoc, mul_one]

omit p in
lemma charge {J b : ℕ} {g B : ℝ} (hg : 0 < g) (hB : 0 ≤ B)
    (hl : 2 ^ (J * k) ≤ 2 ^ (b * J) * g) (hu : g ≤ 2 ^ (J * k)) (hj : J * k ≤ n) :
    g ^ b / 2 ^ (10 * n * b) * B ^ n / g ^ k ≤
      B ^ n / (2 ^ (k * b * J) * 2 ^ (J * k * k + 7 * n * b)) := by
  have hlow := pow_le_pow_left₀ (by positivity) hl k
  have hupp := pow_le_pow_left₀ hg.le hu b
  rw [mul_pow, ← pow_mul, ← pow_mul] at hlow
  rw [← pow_mul] at hupp
  rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm (g ^ b), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB _)
  calc
    _ = g ^ b * 2 ^ (k * b * J + 7 * n * b) * 2 ^ (J * k * k) := by
      rw [pow_add, pow_add]
      ring
    _ ≤ (2 : ℝ) ^ (J * k * b) * 2 ^ (k * b * J + 7 * n * b) *
        (2 ^ (b * J * k) * g ^ k) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hupp (by positivity)) hlow
        (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (3 * (J * k * b) + 7 * (n * b)) * g ^ k := by
      rw [← mul_assoc, ← pow_add, ← pow_add]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hg.le _)
      apply pow_le_pow_right₀ (by norm_num)
      have hb := Nat.mul_le_mul_right b hj
      rw [mul_assoc 10]
      omega

lemma lightAt_le {b : ℕ} {P : AddSubgroup (Ambient J k)} (hb : HasDeficiency b P) :
    Smooth.pr (lightAt J u E b P) ≤
      (1 + 1/(2*(u:ℝ)))^n / (2^(k*b*J) * 2^(J*k*k + 7*n*b)) := by
  have hB : 0 ≤ 1 + 1/(2*(u:ℝ)) := by positivity
  rw [← prob_eq_pr]
  refine (fixed_union E P _ (witnessed_le p b P) hB).trans
    (charge (Nat.cast_pos.mpr Nat.card_pos) hB ?_ ?_ p.J_le)
  · exact_mod_cast hb.card_bound
  · have hg : Nat.card P ≤ 2^(J*k) := by
      rw [← card_ambient]
      exact Nat.card_le_card_of_injective (fun x : P => x.val) Subtype.val_injective
    exact_mod_cast hg

theorem light_class_le (b : ℕ) :
    Smooth.pr (fun W => ∃ P : AddSubgroup (Ambient J k), HasDeficiency b P ∧ lightAt J u E b P W) ≤
      (J+1 : ℝ)^k * (1 + 1/(2*(u:ℝ)))^n / 2^(J*k*k + 7*n*b) := by
  let _ : Finite (AddSubgroup (Ambient J k)) := finite_subgroups J k
  let D := {P : AddSubgroup (Ambient J k) // HasDeficiency b P}
  let _ : Fintype D := Fintype.ofFinite D
  have hcard : (Fintype.card D : ℝ) ≤ (J+1 : ℝ)^k * 2^(k*b*J) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast count_deficient J k b
  refine le_trans ?_ ((Smooth.pr_union (fun W (P : D) => lightAt J u E b P.val W)
    (fun P => lightAt_le E p P.property)).trans ?_)
  · apply Smooth.pr_mono
    rintro W ⟨P, hb, hW⟩
    exact ⟨⟨P, hb⟩, hW⟩
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  field_simp

theorem light_le : Smooth.pr (light J u E) ≤ cost n k u J := by
  have h (b : Fin (k+1)) : Smooth.pr (fun W => ∃ P : AddSubgroup (Ambient J k),
      HasDeficiency b.val P ∧ lightAt J u E b.val P W) ≤
      (J+1 : ℝ)^k * (1 + 1/(2*(u:ℝ)))^n / 2^(J*k*k) := by
    apply (light_class_le E p b.val).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  refine le_trans ?_ ((Smooth.pr_union _ h).trans_eq ?_)
  · apply Smooth.pr_mono
    rintro W ⟨b, hb, P, hp, hW⟩
    exact ⟨⟨b, Nat.lt_succ_of_le hb⟩, P, hp, hW⟩
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, cost]
  ring

end

end CorankFast
