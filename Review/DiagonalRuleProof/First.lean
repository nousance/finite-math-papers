module

public import Review.DiagonalFormalProof.Rule

@[expose] public section

/-! # The rule for j = 1 -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalRule
open Finset MvPolynomial DiagonalExpansion DiagonalFormal
open scoped Nat Classical

variable {V : Type*} [Fintype V] (Q : Matrix V V ℝ) (hQ : ∀ i j, Q i j = Q j i)

/-- Differentiation in the direction of a row of Q. -/
def dr (a : V) : Derivation ℝ (MvPolynomial V ℝ) (MvPolynomial V ℝ) := ∑ j, Q a j • pderiv j

theorem dr_apply (a : V) (p : MvPolynomial V ℝ) : dr Q a p = ∑ j, Q a j • pderiv j p := by
  rw [dr]
  have : ∀ s : Finset V, (∑ j ∈ s, Q a j • pderiv j : Derivation ℝ (MvPolynomial V ℝ) (MvPolynomial V ℝ)) p = ∑ j ∈ s, Q a j • pderiv j p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih => rw [sum_insert hb, sum_insert hb, Derivation.add_apply, ih]; rfl
  exact this univ

theorem dr_X (a b : V) : dr Q a (X b) = C (Q a b) := by
  rw [dr_apply, sum_eq_single b (fun j _ hj => by rw [pderiv_X_of_ne hj.symm, smul_zero]) (by simp), pderiv_X_self, MvPolynomial.smul_eq_C_mul, mul_one]

theorem eps_X (a : V) (p : MvPolynomial V ℝ) : epsL Q hQ (X a * p) = epsL Q hQ (dr Q a p) := by
  rw [dr_apply, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact eps_stein Q hQ a p

/-- Wick's formula for ε. -/
theorem eps_wick {ι : Type*} [Fintype ι] [LinearOrder ι] (i : ι → V) (N : ℕ) : ∀ s : Finset ι, #s = N →
    epsL Q hQ (∏ u ∈ s, X (i u)) = Hf (fun u v => Q (i u) (i v)) s := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [prod_empty, Hf_empty]
      change eps Q 1 = 1
      rw [eps, tsum_eq_single 0 (fun k hk => ?_)]
      · simp
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [coeff_L, Nat.succ_eq_add_one, pow_succ, Module.End.mul_apply, lap_apply]; simp
    have hsp : 0 < #s := card_pos.mpr ⟨a, ha⟩
    have hd : ∀ t : Finset ι, dr Q (i a) (∏ u ∈ t, X (i u)) = ∑ c ∈ t, Q (i a) (i c) • ∏ u ∈ t.erase c, X (i u) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        rw [prod_insert hb, Derivation.leibniz, iht, dr_X, sum_insert hb, erase_insert hb, smul_eq_mul, smul_eq_mul, mul_sum, add_comm, mul_comm, C_mul']
        congr 1
        refine sum_congr rfl fun c hc => ?_
        have hbc : b ≠ c := fun h => hb (h ▸ hc)
        rw [erase_insert_of_ne hbc, prod_insert (fun h => hb (mem_of_mem_erase h)), mul_smul_comm]
    rw [← mul_prod_erase s _ ha, eps_X, hd, map_sum, Hf_rec _ (fun u v => hQ _ _) s a ha]
    refine sum_congr rfl fun c hc => ?_
    rw [map_smul, smul_eq_mul, ih (#((s.erase a).erase c)) (by rw [card_erase_of_mem hc, card_erase_of_mem ha]; omega) _ rfl]

theorem part_eps (p h : ℕ) : part Q p h = (-1) ^ h * ∑ m ∈ (Ms 1 (2 * p)).filter (fun m => m.card = h ∧ ∀ a ∈ m, 3 ≤ a),
    cf m * epsL Q hQ ((m.map (pw (fun v => (X v : MvPolynomial V ℝ)))).prod) := by
  have h1 := sum_perms (A := MvPolynomial V ℝ) (2 * p) (fun m => if m.card = h ∧ ∀ a ∈ m, 3 ≤ a then (m.map (pw (fun v => (X v : MvPolynomial V ℝ)))).prod else 0)
  have h2 := congrArg (epsL Q hQ) h1
  rw [map_smul, map_sum, map_sum] at h2
  have h3 : ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin (2 * p)) => π.partition.parts.card = h ∧ ∀ a ∈ π.partition.parts, 3 ≤ a),
      ∑ i ∈ univ.filter (fun i : Fin (2 * p) → V => ∀ u, i (π u) = i u), Hf (fun u v => Q (i u) (i v)) univ =
      ∑ π : Equiv.Perm (Fin (2 * p)), epsL Q hQ (if π.partition.parts.card = h ∧ ∀ a ∈ π.partition.parts, 3 ≤ a then
        (π.partition.parts.map (pw (fun v => (X v : MvPolynomial V ℝ)))).prod else 0) := by
    rw [sum_filter]
    refine sum_congr rfl fun π _ => ?_
    split_ifs
    · rw [← sum_cyc, map_sum]
      exact sum_congr (by ext; simp) fun i _ => (eps_wick Q hQ i _ univ rfl).symm
    · rw [map_zero]
  have h0 := part_eq (fun i j => Q i j) p h
  rw [h3] at h0
  refine h0.trans ?_
  rw [h2, smul_smul, div_mul_cancel₀ _ (by positivity), smul_eq_mul, sum_filter]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [map_smul, smul_eq_mul]
  split_ifs <;> simp

theorem eps_C (c : ℝ) (p : MvPolynomial V ℝ) : epsL Q hQ (C c * p) = c * epsL Q hQ p := by
  rw [C_mul', map_smul, smul_eq_mul]

theorem eps_one : epsL Q hQ 1 = 1 := by
  have := eps_wick Q hQ (ι := Fin 0) Fin.elim0 0 ∅ rfl
  rwa [prod_empty, Hf_empty] at this

theorem eps2 (a b : V) : epsL Q hQ (X a * X b) = Q a b := by
  rw [eps_X, dr_X, ← mul_one (C _), eps_C, eps_one, mul_one]

theorem dr_pow (a b : V) (k : ℕ) : dr Q a (X b ^ (k + 1)) = C ((k + 1) * Q a b) * X b ^ k := by
  rw [Derivation.leibniz_pow, dr_X, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, map_mul]
  have : (C ((k : ℝ) + 1) : MvPolynomial V ℝ) = ((k + 1 : ℕ) : MvPolynomial V ℝ) := by rw [← map_natCast (C : ℝ →+* MvPolynomial V ℝ)]; push_cast; rfl
  rw [this]; ring

theorem eps4 (a : V) : epsL Q hQ (X a ^ 4) = 3 * Q a a ^ 2 := by
  rw [show (X a : MvPolynomial V ℝ) ^ 4 = X a * X a ^ (2 + 1) by ring, eps_X, dr_pow, eps_C, pow_two, eps2]; push_cast; ring

theorem eps33 (a b : V) : epsL Q hQ (X a ^ 3 * X b ^ 3) = 6 * Q a b ^ 3 + 9 * (Q a a * Q a b * Q b b) := by
  have e1 : epsL Q hQ (X a * X b ^ 3) = 3 * Q a b * Q b b := by
    rw [show (X b : MvPolynomial V ℝ) ^ 3 = X b ^ (2 + 1) by rfl, eps_X, dr_pow, eps_C, pow_two, eps2]; push_cast; ring
  have e2 : epsL Q hQ (X a ^ 2 * X b ^ 2) = Q a a * Q b b + 2 * Q a b ^ 2 := by
    rw [show (X a : MvPolynomial V ℝ) ^ 2 * X b ^ 2 = X a * (X a * X b ^ (1 + 1)) by ring, eps_X, Derivation.leibniz, dr_pow, dr_X, smul_eq_mul, smul_eq_mul,
      show X a * (C (((1 : ℕ) + 1 : ℝ) * Q a b) * X b ^ 1) + X b ^ (1 + 1) * C (Q a a) = C (((1 : ℕ) + 1 : ℝ) * Q a b) * (X a * X b) + C (Q a a) * (X b * X b) by ring,
      map_add, eps_C, eps_C, eps2, eps2]
    push_cast; ring
  rw [show (X a : MvPolynomial V ℝ) ^ 3 * X b ^ 3 = X a * (X a ^ (1 + 1) * X b ^ (2 + 1)) by ring, eps_X, Derivation.leibniz, dr_pow, dr_pow, smul_eq_mul, smul_eq_mul,
    show X a ^ (1 + 1) * (C (((2 : ℕ) + 1 : ℝ) * Q a b) * X b ^ 2) + X b ^ (2 + 1) * (C (((1 : ℕ) + 1 : ℝ) * Q a a) * X a ^ 1) =
      C (((2 : ℕ) + 1 : ℝ) * Q a b) * (X a ^ 2 * X b ^ 2) + C (((1 : ℕ) + 1 : ℝ) * Q a a) * (X a * X b ^ 3) by ring,
    map_add, eps_C, eps_C, e1, e2]
  push_cast; ring

include hQ in
/-- The first term of the rule. -/
theorem first : Rj Q 1 = -(3 / 4) * ∑ a, Q a a ^ 2 + 1 / 3 * ∑ a, ∑ b, Q a b ^ 3 + 1 / 2 * ∑ a, ∑ b, Q a a * Q a b * Q b b := by
  have m1 : (Ms 1 (2 * 2)).filter (fun m => m.card = 1 ∧ ∀ a ∈ m, 3 ≤ a) = {{4}} := by
    ext m
    rw [mem_filter, mem_Ms le_rfl, mem_singleton]
    constructor
    · rintro ⟨⟨h1, _⟩, h2, _⟩
      obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp h2
      simp at h1; rw [h1]
    · rintro rfl; simp
  have m2 : (Ms 1 (2 * 3)).filter (fun m => m.card = 2 ∧ ∀ a ∈ m, 3 ≤ a) = {{3, 3}} := by
    ext m
    rw [mem_filter, mem_Ms le_rfl, mem_singleton]
    constructor
    · rintro ⟨⟨h1, _⟩, h2, h3⟩
      obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp h2
      have ha := h3 a (by simp); have hb := h3 b (by simp)
      simp at h1
      rw [show a = 3 by omega, show b = 3 by omega]
    · rintro rfl; simp
  have c1 : cf {4} = 1 / 4 := by simp [cf]
  have c2 : cf {3, 3} = 1 / 18 := by
    have : ({3, 3} : Multiset ℕ).toFinset = {3} := by simp
    rw [cf, this, prod_singleton]
    have : ({3, 3} : Multiset ℕ).count 3 = 2 := by decide
    rw [this]; norm_num
  have p1 : part Q (1 + 1) 1 = -(3 / 4) * ∑ a, Q a a ^ 2 := by
    rw [part_eps Q hQ, show 1 + 1 = 2 by rfl, m1, sum_singleton, c1, Multiset.map_singleton, Multiset.prod_singleton, pw, map_sum]
    simp only [eps4, ← mul_sum]; ring
  have p2 : part Q (2 + 1) 2 = 1 / 3 * ∑ a, ∑ b, Q a b ^ 3 + 1 / 2 * ∑ a, ∑ b, Q a a * Q a b * Q b b := by
    rw [part_eps Q hQ, show 2 + 1 = 3 by rfl, m2, sum_singleton, c2]
    have : (Multiset.map (pw fun v => (X v : MvPolynomial V ℝ)) {3, 3}).prod = ∑ a, ∑ b, X a ^ 3 * X b ^ 3 := by
      rw [show Multiset.map (pw fun v => (X v : MvPolynomial V ℝ)) {3, 3} = {pw (fun v => (X v : MvPolynomial V ℝ)) 3, pw (fun v => (X v : MvPolynomial V ℝ)) 3} from rfl,
        Multiset.prod_pair, pw, sum_mul_sum]
    rw [this, map_sum]
    have e : ∀ a ∈ univ, epsL Q hQ (∑ b, X a ^ 3 * X b ^ 3) = 6 * ∑ b, Q a b ^ 3 + 9 * ∑ b, Q a a * Q a b * Q b b := by
      intro a _
      rw [map_sum, sum_congr rfl fun b _ => eps33 Q hQ a b, sum_add_distrib, ← mul_sum, ← mul_sum]
    rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ← mul_sum]; ring
  change (if 1 = 0 then (1 : ℝ) else ∑ h ∈ Icc 1 (2 * 1), part Q (h + 1) h) = _
  rw [if_neg one_ne_zero, show Icc 1 (2 * 1) = {1, 2} by rfl, sum_pair (by norm_num), p1, p2]; ring

end DiagonalRule
