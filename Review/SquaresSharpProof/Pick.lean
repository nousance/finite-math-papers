module

public import Review.SquaresAtomsProof.Size
public import Review.SquaresRouteProof.Ratio
public import Review.SquaresRouteProof.Negl
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Nat.Factorization.Defs

@[expose] public section

/-! # The modulus formed from the smaller primes -/

noncomputable section
namespace SquaresSh
open Finset SquaresAt SquaresRt
open scoped Classical

/-- Prime powers above V whose logarithms sum to at least V: some of them, reduced, sum to a value between V and 2A. -/
theorem pick {V A : ℝ} (V1 : 1 < V) (VA : V ≤ A) (V2 : 2 * Real.log V ≤ A) (E : ℕ → ℕ) (S : Finset ℕ) :
    (∀ P ∈ S, P.Prime ∧ V ≤ (P : ℝ) ^ E P ∧ (P : ℝ) ≤ Real.exp A) → V ≤ ∑ P ∈ S, E P * Real.log P →
    ∃ S' ⊆ S, ∃ e : ℕ → ℕ, (∀ P ∈ S', e P ≤ E P ∧ V ≤ (P : ℝ) ^ e P) ∧ V ≤ ∑ P ∈ S', e P * Real.log P ∧ ∑ P ∈ S', e P * Real.log P ≤ 2 * A := by
  induction S using Finset.induction_on with
  | empty => intro _ h; rw [sum_empty] at h; linarith
  | insert P S hP ih =>
    intro hS h
    by_cases h0 : V ≤ ∑ P ∈ S, E P * Real.log P
    · obtain ⟨S', h1, e, h2⟩ := ih (fun P hP => hS P (mem_insert_of_mem hP)) h0
      exact ⟨S', h1.trans (subset_insert _ _), e, h2⟩
    push Not at h0
    rw [sum_insert hP] at h
    obtain ⟨pP, vP, bP⟩ := hS P (mem_insert_self _ _)
    obtain ⟨R, hR⟩ : ∃ R, R = ∑ P ∈ S, E P * Real.log P := ⟨_, rfl⟩
    rw [← hR] at h h0
    have P2 : (2 : ℝ) ≤ P := by exact_mod_cast pP.two_le
    have P0 : (0 : ℝ) < P := by linarith
    have l0 : 0 < Real.log P := Real.log_pos (by linarith)
    have lA : Real.log P ≤ A := (Real.log_le_iff_le_exp P0).2 bP
    have ex : ∃ f : ℕ, V ≤ (P : ℝ) ^ f ∧ V ≤ f * Real.log P + R := ⟨E P, vP, h⟩
    obtain ⟨f1, f2⟩ := Nat.find_spec ex
    obtain ⟨f, hf⟩ : ∃ f, f = Nat.find ex := ⟨_, rfl⟩
    rw [← hf] at f1 f2
    have fE : f ≤ E P := hf ▸ Nat.find_min' ex ⟨vP, h⟩
    have up : f * Real.log P + R ≤ 2 * A := by
      have f0 : f ≠ 0 := by rintro rfl; rw [pow_zero] at f1; linarith
      obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero f0
      have := Nat.find_min ex (m := g) (by omega)
      rw [not_and_or, not_le, not_le] at this
      push_cast
      rcases this with h3 | h3
      · have h4 : (g : ℝ) * Real.log P < Real.log V := by
          rw [← Real.log_pow]; exact Real.log_lt_log (by positivity) h3
        by_cases g0 : g = 0
        · subst g0; push_cast; linarith
        · have : (1 : ℝ) ≤ g := by exact_mod_cast Nat.one_le_iff_ne_zero.2 g0
          have : Real.log P ≤ g * Real.log P := le_mul_of_one_le_left l0.le this
          linarith
      · linarith
    have ne : ∀ Q ∈ S, Q ≠ P := fun Q hQ h => hP (h ▸ hQ)
    have es : ∑ Q ∈ insert P S, ((if Q = P then f else E Q : ℕ) : ℝ) * Real.log Q = f * Real.log P + R := by
      rw [sum_insert hP, ite_eq_left rfl, hR]
      congr 1
      exact sum_congr rfl fun Q hQ => by rw [ite_eq_right (ne Q hQ)]
    refine ⟨insert P S, Subset.rfl, fun Q => if Q = P then f else E Q, fun Q hQ => ?_, by rw [es]; exact f2, by rw [es]; exact up⟩
    dsimp only
    split_ifs with h5
    · subst h5; exact ⟨fE, f1⟩
    · exact ⟨le_rfl, (hS Q hQ).2.1⟩

/-- Words with a repeated letter. -/
lemma repeated {n r : ℕ} {Z : Type} [Fintype Z] (rn : r ≤ n) :
    #{x : Fin n → Z | ∃ c, r ≤ #{i | x i = c}} ≤ n.choose r * Fintype.card Z ^ (n - r + 1) := by
  calc _ ≤ #((powersetCard r (univ : Finset (Fin n))).biUnion fun R => (univ : Finset Z).biUnion fun c => Fintype.piFinset fun i => if i ∈ R then {c} else univ) := by
        refine card_le_card fun x hx => ?_
        obtain ⟨c, hc⟩ := (mem_filter.1 hx).2
        obtain ⟨R, h1, h2⟩ := exists_subset_card_eq hc
        refine mem_biUnion.2 ⟨R, mem_powersetCard.2 ⟨subset_univ _, h2⟩, mem_biUnion.2 ⟨c, mem_univ _, Fintype.mem_piFinset.2 fun i => ?_⟩⟩
        split_ifs with h
        · exact mem_singleton.2 (mem_filter.1 (h1 h)).2
        · exact mem_univ _
    _ ≤ ∑ R ∈ powersetCard r (univ : Finset (Fin n)), ∑ _c : Z, Fintype.card Z ^ (n - r) := by
        refine card_biUnion_le.trans (sum_le_sum fun R hR => card_biUnion_le.trans (sum_le_sum fun c _ => le_of_eq ?_))
        rw [Fintype.card_piFinset]
        have : ∀ i, #(if i ∈ R then ({c} : Finset Z) else univ) = if i ∈ R then 1 else Fintype.card Z := fun i => by split_ifs <;> simp
        simp only [this]
        rw [prod_ite, prod_const_one, one_mul, prod_const]
        congr 1
        rw [filter_not, card_sdiff_of_subset (filter_subset _ _), filter_mem_eq_inter, univ_inter, (mem_powersetCard.1 hR).2, card_univ, Fintype.card_fin]
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, sum_const, card_univ, smul_eq_mul, pow_succ, mul_comm (Fintype.card Z)]

/-- For every prime factor of q some class modulo its full power has r positions. -/
def Many {n q : ℕ} (r : ℕ) (v : Fin n → ZMod q) : Prop :=
  ∀ P ∈ q.primeFactors, ∃ c : ZMod (P ^ q.factorization P), r ≤ #{i | (((v i).val : ℕ) : ZMod (P ^ q.factorization P)) = c}

lemma many_gen {n q r : ℕ} [NeZero q] (rn : r ≤ n) {ι : Type} [Fintype ι] (d : ι → ℕ) [∀ i, NeZero (d i)] (cop : ∀ i j, i ≠ j → (d i).Coprime (d j)) (hq : ∏ i, d i = q) :
    #{v : Fin n → ZMod q | ∀ i, ∃ c : ZMod (d i), r ≤ #{k | (((v k).val : ℕ) : ZMod (d i)) = c}} ≤ n.choose r ^ Fintype.card ι * q ^ (n - r + 1) := by
  let X : ∀ i, Finset (Fin n → ZMod (d i)) := fun i => univ.filter fun x => ∃ c, r ≤ #{k | x k = c}
  calc _ ≤ #(Fintype.piFinset X) := by
        refine card_le_card_of_injOn (fun v i k => (((v k).val : ℕ) : ZMod (d i))) (fun v hv => ?_) fun v _ w _ h => ?_
        · exact mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_fl.2 ⟨mem_univ _, (mem_fl.1 (mem_coe.1 hv)).2 i⟩)
        · funext k
          have h1 : ∀ i ∈ (univ : Finset ι), ((d i : ℕ) : ℤ) ∣ ((v k).val : ℤ) - (w k).val := by
            intro i _
            have h2 := congrFun (congrFun h i) k
            dsimp only at h2
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast at h2 ⊢; rw [h2, sub_self]
          have h3 : (q : ℤ) ∣ ((v k).val : ℤ) - (w k).val := by
            have := Finset.prod_dvd_of_coprime (t := (univ : Finset ι)) (s := fun i => ((d i : ℕ) : ℤ)) (fun i _ j _ ne => Nat.isCoprime_iff_coprime.2 (cop i j ne)) h1
            rwa [← Nat.cast_prod, hq] at this
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
          push_cast at h3
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h3
          exact sub_eq_zero.1 h3
    _ = ∏ i, #(X i) := Fintype.card_piFinset _
    _ ≤ ∏ i, (n.choose r * d i ^ (n - r + 1)) := by
        refine prod_le_prod' fun i _ => ?_
        have h2 := repeated (n := n) (r := r) (Z := ZMod (d i)) rn
        rw [ZMod.card] at h2
        have h3 : X i ⊆ univ.filter fun x : Fin n → ZMod (d i) => ∃ c, r ≤ #{k | x k = c} := by
          intro x hx
          have hx := (mem_filter.1 hx).2
          exact mem_filter.2 ⟨mem_univ _, hx⟩
        exact le_trans (card_le_card h3) (le_trans (le_of_eq (by congr!)) h2)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, prod_pow, hq]

theorem many_card {n q r : ℕ} [NeZero q] (rn : r ≤ n) : #{v : Fin n → ZMod q | Many r v} ≤ n.choose r ^ #q.primeFactors * q ^ (n - r + 1) := by
  have q0 : q ≠ 0 := NeZero.ne q
  have qe : ∏ P ∈ q.primeFactors, P ^ q.factorization P = q := by
    have := Nat.prod_factorization_pow_eq_self q0
    rwa [Finsupp.prod, Nat.support_factorization] at this
  obtain ⟨d, hd⟩ : ∃ d : {P // P ∈ q.primeFactors} → ℕ, d = fun P => P.1 ^ q.factorization P.1 := ⟨_, rfl⟩
  have hd' : ∀ P, d P = P.1 ^ q.factorization P.1 := fun P => by rw [hd]
  haveI : ∀ P, NeZero (d P) := fun P => ⟨by rw [hd']; exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors P.2).ne_zero⟩
  have g := many_gen (n := n) (q := q) rn d (fun P Q ne => by
    rw [hd', hd']
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors P.2) (Nat.prime_of_mem_primeFactors Q.2)).2 fun h => ne (Subtype.ext h)).pow _ _) (by
    rw [hd]; exact (prod_coe_sort q.primeFactors fun P => P ^ q.factorization P).trans qe)
  rw [Fintype.card_coe] at g
  refine (card_le_card fun v hv => mem_fl.2 ⟨mem_univ _, fun P => ?_⟩).trans g
  have := (mem_fl.1 hv).2 P.1 P.2
  rw [hd' P]; exact this

/-- The columns satisfy a relation from a list W with small atoms. -/
theorem list_pay {n q d : ℕ} [NeZero q] (n0 : 0 < n) {η p β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (β0 : 0 ≤ β)
    (W : Finset (Fin n → ZMod q)) (hW : ∀ w ∈ W, T (η / 8) w ≤ β) :
    pay (n := n) p d (fun c => ∃ w ∈ W, ∃ t, ∀ k, ∑ i, (if c k i then w i else 0) = t) ≤ #W * (q * β ^ n) := by
  have p0 : 0 ≤ p := by linarith
  have p3 : p ≤ 1 := by linarith
  let g : (Fin n → ZMod q) → ZMod q → (Fin n → Bool) → ℝ := fun w t y => if ∑ i, (if y i then w i else 0) = t then wt p y else 0
  have g0 : ∀ w t y, 0 ≤ g w t y := fun w t y => by simp only [g]; split_ifs; exacts [wt_nonneg p0 p3 _, le_rfl]
  have gs : ∀ w t, ∑ y, g w t y = atom p w t := fun w t => rfl
  have pw : ∀ w t, ∑ c : Fin n → Fin n → Bool, ∏ k, g w t (c k) = (atom p w t) ^ n := by
    intro w t
    have := sum_pow' (univ : Finset (Fin n → Bool)) (g w t) n
    rw [← gs]
    refine Eq.trans ?_ this.symm
    exact sum_congr (by ext; simp) fun _ _ => rfl
  have pn : ∀ (c : Fin n → Fin n → Bool) w t, 0 ≤ ∏ k, g w t (c k) := fun c w t => prod_nonneg fun k _ => g0 _ _ _
  calc _ ≤ ∑ c : Fin n → Fin n → Bool, ∑ w ∈ W, ∑ t, ∏ k, g w t (c k) := by
        unfold pay
        refine sum_le_sum fun c _ => ?_
        split_ifs with h
        · obtain ⟨-, -, w, r1, t, ht⟩ := h
          have e : ∏ k, wt p (c k) = ∏ k, g w t (c k) := prod_congr rfl fun k _ => (ite_eq_left (ht k)).symm
          rw [e]
          refine le_trans (single_le_sum (f := fun t => ∏ k, g w t (c k)) (fun t _ => pn c w t) (mem_univ t)) ?_
          exact single_le_sum (f := fun w => ∑ t, ∏ k, g w t (c k)) (fun w _ => sum_nonneg fun t _ => pn c w t) r1
        · exact sum_nonneg fun w _ => sum_nonneg fun t _ => pn c w t
    _ = ∑ w ∈ W, ∑ t, (atom p w t) ^ n := by
        rw [sum_comm]
        refine sum_congr rfl fun w _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun t _ => pw w t
    _ ≤ ∑ _w ∈ W, ∑ _t : ZMod q, β ^ n := by
        refine sum_le_sum fun w hw => sum_le_sum fun t _ => ?_
        exact pow_le_pow_left₀ (by rw [← gs]; exact sum_nonneg fun y _ => g0 _ _ _) ((atom_le n0 hη hη1 p1 p2 w t).trans (hW w hw)) n
    _ = _ := by simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]

end SquaresSh
