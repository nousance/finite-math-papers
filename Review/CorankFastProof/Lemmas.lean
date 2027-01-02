module

public import Review.CorankFastProof.Final
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

/-! # The two lemmas in the notation of the paper

The three blocks and the order of the positions are replaced by one list of homomorphisms after
the pivots. -/

noncomputable section
namespace CorankFast.Paper
open Matrix

/-- The precision `J`. -/
def level (N k u : ℕ) : ℕ := ⌊(1 - 1 / (u : ℝ)) * N / k⌋₊

/-- The parameters. -/
abbrev Host (J k : ℕ) := Fin k → ZMod (2^J)

/-- The modulus of the Fourier coefficient of one fair bit. -/
def b {J : ℕ} (w : ZMod (2^J)) : ℝ :=
  ‖(1 + Complex.exp (2 * Real.pi * Complex.I * w.val / (2^J : ℕ))) / 2‖

section Lift
variable {N k J : ℕ}

/-- `V` parametrizes kernel vectors of `W` modulo `2^J`, and the parameters are the entries at the
pivots `e`. -/
def IsLift (W : Matrix (Fin N) (Fin N) ℤ) (e : Fin k ↪ Fin N)
    (V : Host J k →+ (Fin N → ZMod (2^J))) : Prop :=
  (∀ z i, V z (e i) = z i) ∧ ∀ z, W.map (Int.cast : ℤ → ZMod (2^J)) *ᵥ V z = 0

/-- The total contribution of the nonzero parameters killed by `2^16`. -/
def lowSum (V : Host J k →+ (Fin N → ZMod (2^J))) : ℝ :=
  ∑ᶠ z : {z : Host J k // z ≠ 0 ∧ (2^16 : ℕ) • z = 0}, ∏ i, b (V z.val i)

end Lift

section Bridge
variable {J N k u m a l : ℕ}

lemma b_eq (w : ZMod (2^J)) : b w = Grid.b w := by
  unfold b Grid.b
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma lowSum_eq (V : Host J k →+ (Fin N → ZMod (2^J))) : lowSum V = CorankFast.lowSum V := by
  classical
  unfold lowSum CorankFast.lowSum lowPart
  rw [finsum_eq_sum_of_fintype]
  simp only [b_eq]
  exact (Finset.sum_subtype _ (fun z => by simp) fun z => ∏ i, Grid.b (V z i)).symm

lemma nat_range (hu : 16 ≤ u) (hkN : (k : ℝ) ≤ N / (2^55 * u)) : 2^55*u*k ≤ N := by
  have huR : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  rw [le_div_iff₀ (by positivity)] at hkN
  have : 2^55*(u:ℝ)*k ≤ N := by linarith
  exact_mod_cast this

lemma level_eq (hu : 16 ≤ u) : level N k u = ((u-1)*N)/(u*k) := by
  have huR : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  unfold level
  rw [← Nat.floor_div_eq_div (K := ℝ) ((u-1)*N) (u*k)]
  congr 1
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ u by omega), Nat.cast_one]
  field_simp

lemma param (hu : 16 ≤ u) (hk : 1 ≤ k) (hN : 2^64 * u^2 * Nat.clog 2 u ≤ N)
    (hkN : 2^55*u*k ≤ N) :
    Param N k u (N/(8*u)) (N - k - 2*(N/(8*u))) (((u-1)*N)/(u*k)) := by
  have h4 := (clog_facts hu).1
  have hsize : k + 2*(N/(8*u)) ≤ N := by
    have h1 : N/(8*u) ≤ N/128 := Nat.div_le_div_left (by omega) (by norm_num)
    have h2 : 16*k ≤ u*k := Nat.mul_le_mul_right k hu
    have e : 2^55*u*k = 2^55*(u*k) := by ring
    omega
  exact ⟨hu, hk, (Nat.le_mul_of_pos_right _ (by omega)).trans hN, hkN, rfl, by omega, rfl⟩

end Bridge

/-- A large contribution of the low orders puts an independent list into the binary kernel, from a
collection chosen in advance. -/
theorem cheap {N k u : ℕ} (hu : 16 ≤ u) (hN : 2^64 * u^2 * Nat.clog 2 u ≤ N) (hk : 1 ≤ k)
    (hkN : (k : ℝ) ≤ N / (2^55 * u)) :
    ∃ C : (d : ℕ) → Finset (Fin d → Fin N → ZMod 2),
      (∀ d, 1 ≤ d → d ≤ k → ((C d).card : ℝ) ≤ 2 ^ ((N : ℝ) * d / u)) ∧
      (∀ d, ∀ w ∈ C d, LinearIndependent (ZMod 2) w) ∧
      ∀ (W : Matrix (Fin N) (Fin N) ℤ) (e : Fin k ↪ Fin N)
        (V : Host (level N k u) k →+ (Fin N → ZMod (2 ^ level N k u))),
        (∀ i j, W i j = 0 ∨ W i j = 1) → IsLift W e V → 1 / (4 * (u : ℝ)) < lowSum V →
        ∃ d, 1 ≤ d ∧ d ≤ k ∧ ∃ w ∈ C d, ∀ j, W.map (Int.cast : ℤ → ZMod 2) *ᵥ w j = 0 := by
  classical
  obtain ⟨h4, h2, h1⟩ := clog_facts hu
  have hkN' := nat_range hu hkN
  have hJ : 1 ≤ level N k u := by
    rw [level_eq hu]
    exact (by norm_num : 1 ≤ 16).trans (Param.J_large (param hu hk hN hkN'))
  refine ⟨fun d => lists N k u (Nat.clog 2 u) d, fun d h1 hd => lists_card hu h2 h4 h1 hd hkN',
    fun d w hw => (Finset.mem_filter.mp hw).2.1, ?_⟩
  intro W e V hbits hV hS
  let W' : SignRank.Square N := fun i j => decide (W i j = 1)
  have hW (R : Type) [CommRing R] : Lift.bits R W' = W.map (Int.cast : ℤ → R) := by
    ext i j
    rcases hbits i j with h | h <;> simp [Lift.bits, W', h]
  have hS' : 1/(4*(u:ℝ)) < CorankFast.lowSum V := by rwa [← lowSum_eq]
  obtain ⟨d, hd1, hd, w, hw, hk⟩ := CorankFast.cheap hu h4 h1 hN hk hJ W' V e hV.1
    (fun z => by rw [hW]; exact hV.2 z) hS'
  refine ⟨d, hd1, hd, w, hw, fun j => ?_⟩
  rw [← hW]
  exact hk j

section Graph
variable {J k l : ℕ} {P : AddSubgroup (Host J k)}

/-- A graph over `P` keeps the `k` pivots and has any `l` homomorphisms at the other positions. -/
abbrev Graph (P : AddSubgroup (Host J k)) (l : ℕ) := Fin l → (P →+ ZMod (2^J))

/-- The low orders are tested by their sum over all positions, the other orders separately on the
first `h` positions after the pivots. -/
def Quiet (u h : ℕ) (v : Graph P l) : Prop :=
  (∑ᶠ z : {z : P // z ≠ 0 ∧ (2^16 : ℕ) • z = 0},
    (∏ i, b (z.val.val i)) * ∏ i, b (v i z.val)) ≤ 1 / (4 * (u : ℝ)) ∧
  ∀ z : P, (2^16 : ℕ) • z ≠ 0 → ∏ i with i.val < h, b (v i z) ≤ 1 / 2 ^ (4096 * u * (k + u))

/-- The probability that a row of fair bits is orthogonal to the whole graph. -/
def annihilation (v : Graph P l) : ℝ :=
  ({x : (Fin k → Bool) × (Fin l → Bool) | ∀ z : P,
    (∑ i, if x.1 i then z.val i else 0) + (∑ i, if x.2 i then v i z else 0) = 0}.ncard : ℝ) /
      2 ^ (k + l)

end Graph

section Transfer
open Finset GraphLaw
open scoped Classical DyadicDual
variable {J N k u m a : ℕ} {P : AddSubgroup (Host J k)}

/-- The three blocks as one list. -/
def flat (v : GraphLaw.Graph P a m) : Graph P (a+m+m) := Fin.append (pre v) v.2.2

lemma flat_product (v : GraphLaw.Graph P a m) (z : P) :
    ∏ i, b (flat v i z) = (∏ i, Grid.b (pre v i z)) * ∏ i, Grid.b (v.2.2 i z) := by
  rw [Fin.prod_univ_add]
  simp only [flat, Fin.append_left, Fin.append_right, b_eq]

lemma flat_prefix (v : GraphLaw.Graph P a m) (z : P) :
    ∏ i : Fin (a+m+m) with i.val < a+m, b (flat v i z) = ∏ i, Grid.b (pre v i z) := by
  rw [prod_filter, Fin.prod_univ_add]
  simp only [flat, Fin.append_left, Fin.append_right, b_eq, Fin.val_castAdd, Fin.is_lt, ite_true,
    Fin.val_natAdd, add_lt_iff_neg_left, not_lt_zero, ite_false, prod_const_one, mul_one]

lemma quiet_flat (E : Order N k a m) (v : GraphLaw.Graph P a m) (h : Quiet u (a+m) (flat v)) :
    still E P u (4096*u*(k+u)) v := by
  constructor
  · refine le_trans (le_of_eq ?_) h.1
    rw [finsum_eq_sum_of_fintype, lowTotal]
    rw [Finset.sum_subtype _ (p := fun z : P => z ≠ 0 ∧ (2^16 : ℕ) • z = 0) (fun z => by simp)]
    refine Fintype.sum_congr _ _ fun z => ?_
    rw [output_product, flat_product]
    have h : ∏ i, Grid.b (pivot P i z.val) = ∏ i, b (z.val.val i) := by
      refine prod_congr rfl fun i _ => ?_
      rw [b_eq]
      rfl
    rw [h]
    ring
  · intro z hz
    rw [← flat_prefix]
    exact h.2 z hz

lemma ncard_pr {X : Type*} [Fintype X] (p : X → Prop) :
    ({x | p x}.ncard : ℝ) / Nat.card X = Smooth.pr p := by
  rw [pr_eq_proportion, SignRank.proportion, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  rfl

lemma annihilation_flat (E : Order N k a m) (v : GraphLaw.Graph P a m) :
    annihilation (flat v) = π (output E P v) := by
  have hG : (Fintype.card (DyadicDual.Dual P (2^J)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hG
  rw [output, density_identity, fullDensity_eq, Smooth.smear_density, Smooth.smear_density,
    Smooth.density]
  congr 1
  have hc : (2:ℝ)^(k+(a+m+m)) = Nat.card ((Fin k → Bool) × (Fin (a+m+m) → Bool)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, pow_add]
    push_cast
    rfl
  rw [annihilation, hc, ncard_pr]
  let σ : (Smooth.Cube (Fin (a+m)) × Smooth.Cube (Fin m)) × Smooth.Cube (Fin k) ≃
      (Fin k → Bool) × (Fin (a+m+m) → Bool) :=
    (Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) Sparse.bit.symm)
      ((Fin.appendEquiv _ _).trans (Equiv.arrowCongr (Equiv.refl _) Sparse.bit.symm)))
  rw [← pr_equiv σ]
  congr 1
  funext x
  have hbit {n : ℕ} (c : Smooth.Cube (Fin n)) (g : Fin n → DyadicDual.Dual P (2^J)) :
      ∑ i, (if Sparse.bit.symm (c i) then g i else 0) = Smooth.binarySum g c := by
    unfold Smooth.binarySum
    refine sum_congr rfl fun i _ => ?_
    rw [← bit_smul, Equiv.apply_symm_apply]
  rw [← binarySum_append, add_comm (Smooth.binarySum (Fin.append (pre v) v.2.2) _), ← hbit, ← hbit]
  apply propext
  rw [DFunLike.ext_iff]
  refine forall_congr' fun z => ?_
  rw [AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply]
  have e1 (i : Fin k) : (if (σ x).1 i then z.val i else 0) =
      (if Sparse.bit.symm (x.2 i) then pivot P i else 0) z := by
    change (if Sparse.bit.symm (x.2 i) then z.val i else 0) = _
    split_ifs <;> rfl
  have e2 (i : Fin (a+m+m)) : (if (σ x).2 i then flat v i z else 0) =
      (if Sparse.bit.symm (Fin.append x.1.1 x.1.2 i) then Fin.append (pre v) v.2.2 i else 0) z := by
    change (if Sparse.bit.symm (Fin.append x.1.1 x.1.2 i) then flat v i z else 0) = _
    split_ifs <;> rfl
  simp only [e1, e2]
  rfl

theorem overlap_param (p : Param N k u (N/(8*u)) a J) (l : ℕ) (hl : l = a + N/(8*u) + N/(8*u))
    (P : AddSubgroup (Host J k)) :
    ({v : Graph P l | Quiet u (l - N / (8 * u)) v ∧
        1 + 1 / (2 * (u : ℝ)) < Nat.card P * annihilation v}.ncard : ℝ) /
        (Nat.card P : ℝ) ^ l ≤
      2 ^ (-(5 * ((k : ℝ) + u) * (N - Real.logb 2 (Nat.card P)))) := by
  generalize N/(8*u) = m at *
  subst hl
  obtain ⟨E⟩ : Nonempty (Order N k a m) := ⟨Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_fin]; have := p.hn; omega)⟩
  have hd : Nat.card P ∣ 2^(J*k) := by
    rw [← DyadicSubgroups.card_ambient, ← P.index_mul_card]; exact dvd_mul_left _ _
  obtain ⟨e, he, hPe⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hrare := rare (p.sizes he) p.J_large E P hPe
  have hcard : (Nat.card P : ℝ)^(a+m+m) = Nat.card (Graph P (a+m+m)) := by
    rw [Nat.card_fun, Nat.card_fin, DyadicDual.card (DyadicDual.subgroup_killed P), Nat.cast_pow]
  rw [hcard, ncard_pr]
  let τ : GraphLaw.Graph P a m ≃ Graph P (a+m+m) :=
    (pairEquiv _ a m).trans (Fin.appendEquiv _ _)
  rw [← pr_equiv τ]
  refine (Smooth.pr_mono ?_).trans (hrare.trans (le_of_eq ?_))
  · intro v hv
    have e1 : τ v = flat v := rfl
    rw [e1, annihilation_flat E, Nat.add_sub_cancel] at hv
    exact ⟨quiet_flat E v hv.1, hv.2⟩
  · have hen : e ≤ N := he.trans p.J_le
    rw [hPe, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one, Real.rpow_neg (by norm_num), one_div, ← Real.rpow_natCast]
    congr 2
    push_cast [Nat.cast_sub hen]
    ring

end Transfer

/-- Among the `g^(N-k)` graphs over `P`, where `g = |P|`, at most a fraction `2^(-5(k+u)D)` are
quiet with annihilation probability above `(1 + 1/(2u)) / g`. Here `D = N - log₂ g`. -/
theorem overlap {N k u : ℕ} (hu : 16 ≤ u) (hN : 2^64 * u^2 * Nat.clog 2 u ≤ N) (hk : 1 ≤ k)
    (hkN : (k : ℝ) ≤ N / (2^55 * u)) (P : AddSubgroup (Host (level N k u) k)) :
    ({v : Graph P (N - k) | Quiet u (N - k - N / (8 * u)) v ∧
        1 + 1 / (2 * (u : ℝ)) < Nat.card P * annihilation v}.ncard : ℝ) /
        (Nat.card P : ℝ) ^ (N - k) ≤
      2 ^ (-(5 * ((k : ℝ) + u) * (N - Real.logb 2 (Nat.card P)))) := by
  classical
  have hkN' := nat_range hu hkN
  have p := param hu hk hN hkN'
  rw [← level_eq hu (k := k) (N := N)] at p
  exact overlap_param p (N-k) (by have := p.hn; omega) P

end CorankFast.Paper
