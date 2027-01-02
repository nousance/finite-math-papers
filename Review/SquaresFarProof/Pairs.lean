module

public import Review.SquaresFarProof.Groups
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-! # Choosing the triples -/

noncomputable section
namespace SquaresFar
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresRt
open SquaresSh (hh sizes Narrow Few)
open scoped Classical Real

/-- Row k disagrees with row i more often than usual. -/
def Far {n : ℕ} (p z : ℝ) (X : Table n n) (i k : Fin n) : Prop := farLo n p z ≤ ham (X k) (X i) ∧ (ham (X k) (X i) : ℝ) ≤ farLo n p (z + 2)

/-- The coefficient difference of i and j is a large part of the diameter. -/
def Wide {n : ℕ} (u : Fin n → ℤ) (i j : Fin n) : Prop := ∀ l m, |u l - u m| ≤ (2 * n ^ 5 : ℕ) * |u i - u j|

/-- A set of 2h positions far from the opposite half. -/
lemma sides {n : ℕ} {u : Fin n → ℤ} (n0 : 0 < n) (h4 : 4 * hh n + 1 ≤ n) (nar : ¬ Narrow u) :
    ∃ P O : Finset (Fin n), 2 * hh n ≤ #P ∧ n ≤ 2 * #O ∧ ∀ x ∈ P, ∀ y ∈ O, Wide u x y := by
  let σ := Tuple.sort u
  have mono : Monotone (u ∘ σ) := Tuple.monotone_sort u
  have mr : ∀ x y : Fin n, (x : ℕ) ≤ y → u (σ x) ≤ u (σ y) := fun x y h => mono (show x ≤ y from h)
  let mn : Fin n := σ ⟨0, n0⟩
  let mx : Fin n := σ ⟨n - 1, by omega⟩
  have dia : ∀ l m, |u l - u m| ≤ u mx - u mn := by
    intro l m
    have a1 : ∀ l, u mn ≤ u l ∧ u l ≤ u mx := fun l => by
      have h1 := mr ⟨0, n0⟩ (σ.symm l) (Nat.zero_le _)
      have h2 := mr (σ.symm l) ⟨n - 1, by omega⟩ (by have := (σ.symm l).2; show _ ≤ n - 1; omega)
      rw [σ.apply_symm_apply] at h1 h2
      exact ⟨h1, h2⟩
    rw [abs_le]; have := a1 l; have := a1 m; constructor <;> linarith
  let S : Finset (Fin n) := (univ.filter fun x : Fin n => (x : ℕ) < 2 * hh n ∨ n ≤ (x : ℕ) + 2 * hh n).map σ.toEmbedding
  have cS : #S ≤ 4 * hh n := by
    rw [card_map]
    calc _ ≤ #(((range (2 * hh n)) ∪ Ico (n - 2 * hh n) n) : Finset ℕ) := by
          refine card_le_card_of_injOn (fun x : Fin n => (x : ℕ)) (fun x hx => ?_) fun x _ y _ h => Fin.ext h
          have hx := (mem_filter.1 (mem_coe.1 hx)).2
          rw [mem_coe, mem_union, mem_range, mem_Ico]; dsimp only; omega
      _ ≤ 2 * hh n + (n - (n - 2 * hh n)) := (card_union_le _ _).trans (by rw [card_range, Nat.card_Ico])
      _ ≤ _ := by omega
  let lo : Fin n := ⟨2 * hh n, by omega⟩
  let hi : Fin n := ⟨n - 1 - 2 * hh n, by omega⟩
  let me : Fin n := ⟨n / 2, by omega⟩
  have out : ∀ x ∉ S, u (σ lo) ≤ u x ∧ u x ≤ u (σ hi) := by
    intro x hx
    have h : ¬ ((σ.symm x : ℕ) < 2 * hh n ∨ n ≤ (σ.symm x : ℕ) + 2 * hh n) := fun h => hx (mem_map.2 ⟨σ.symm x, mem_filter.2 ⟨mem_univ _, h⟩, σ.apply_symm_apply x⟩)
    have a1 := mr lo (σ.symm x) (by show 2 * hh n ≤ _; omega)
    have a2 := mr (σ.symm x) hi (by show _ ≤ n - 1 - 2 * hh n; omega)
    rw [σ.apply_symm_apply] at a1 a2
    exact ⟨a1, a2⟩
  have mid : u mx - u mn ≤ (n ^ 5 : ℕ) * (u (σ hi) - u (σ lo)) := by
    have lh : u (σ lo) ≤ u (σ hi) := mr _ _ (by show 2 * hh n ≤ n - 1 - 2 * hh n; omega)
    by_cases e : u mx = u mn
    · rw [e, sub_self]; exact mul_nonneg (by positivity) (by linarith)
    by_contra hc
    push Not at hc
    apply nar
    refine ⟨S, cS, mx, mn, e, fun i hi' j hj' => ?_⟩
    have b1 := out i hi'
    have b2 := out j hj'
    have b3 : |u i - u j| ≤ u (σ hi) - u (σ lo) := by rw [abs_le]; constructor <;> linarith
    have b4 : ((n ^ 5 : ℕ) : ℤ) * |u i - u j| ≤ |u mx - u mn| := (mul_le_mul_of_nonneg_left b3 (by positivity)).trans (hc.le.trans (le_abs_self _))
    have := (Int.cast_le (R := ℝ)).2 b4
    push_cast at this
    exact this
  have N0 : (0 : ℤ) ≤ (n ^ 5 : ℕ) := by positivity
  by_cases c : u (σ hi) - u (σ lo) ≤ 2 * (u (σ me) - u (σ lo))
  · refine ⟨(univ.filter fun x : Fin n => (x : ℕ) < 2 * hh n).map σ.toEmbedding, (univ.filter fun x : Fin n => n / 2 ≤ (x : ℕ)).map σ.toEmbedding, ?_, ?_, ?_⟩
    · rw [card_map, Fin.card_filter_val_lt]; omega
    · rw [card_map]
      have : #(univ.filter fun x : Fin n => n / 2 ≤ (x : ℕ)) + #(univ.filter fun x : Fin n => (x : ℕ) < n / 2) = n := by
        have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun x => n / 2 ≤ (x : ℕ))
        simp only [not_le, card_univ, Fintype.card_fin] at this
        exact this
      rw [Fin.card_filter_val_lt] at this
      omega
    · intro x hx y hy l m
      obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
      obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
      have a1 := mr x' lo (by have := (mem_filter.1 hx').2; show _ ≤ 2 * hh n; omega)
      have a2 := mr me y' (mem_filter.1 hy').2
      have a3 : u (σ me) - u (σ lo) ≤ |u (σ x') - u (σ y')| := by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
      refine (dia l m).trans (mid.trans ?_)
      push_cast at N0 ⊢
      calc _ ≤ (n : ℤ) ^ 5 * (2 * |u (σ x') - u (σ y')|) := mul_le_mul_of_nonneg_left (by linarith) N0
        _ = _ := by simp; ring
  · refine ⟨(univ.filter fun x : Fin n => n ≤ (x : ℕ) + 2 * hh n).map σ.toEmbedding, (univ.filter fun x : Fin n => (x : ℕ) < n / 2 + 1).map σ.toEmbedding, ?_, ?_, ?_⟩
    · rw [card_map]
      have : #(univ.filter fun x : Fin n => n ≤ (x : ℕ) + 2 * hh n) + #(univ.filter fun x : Fin n => (x : ℕ) < n - 2 * hh n) = n := by
        have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun x => n ≤ (x : ℕ) + 2 * hh n)
        rw [card_univ, Fintype.card_fin] at this
        refine Eq.trans ?_ this
        congr 2; ext x; simp only [mem_filter, mem_univ, true_and]; omega
      rw [Fin.card_filter_val_lt] at this
      omega
    · rw [card_map, Fin.card_filter_val_lt]; omega
    · intro x hx y hy l m
      obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
      obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
      have a1 := mr hi x' (by have := (mem_filter.1 hx').2; show n - 1 - 2 * hh n ≤ _; omega)
      have a2 := mr y' me (by have := (mem_filter.1 hy').2; show _ ≤ n / 2; omega)
      have a3 : u (σ hi) - u (σ me) ≤ |u (σ x') - u (σ y')| := le_trans (by linarith) (le_abs_self _)
      refine (dia l m).trans (mid.trans ?_)
      push_cast at N0 ⊢
      calc _ ≤ (n : ℤ) ^ 5 * (2 * |u (σ x') - u (σ y')|) := mul_le_mul_of_nonneg_left (by linarith) N0
        _ = _ := by simp; ring

/-- Disjoint far pairs, chosen one after the other. -/
lemma pairs {n : ℕ} {p z q : ℝ} {X : Table n n} (h0 : 0 < hh n) (h4 : 8 * hh n ≤ n) (nM : ¬ Missing 1 p z q X) {P O : Finset (Fin n)} (cP : 2 * hh n ≤ #P) (cO : n ≤ 2 * #O)
    (dis : ∀ x ∈ P, x ∉ O) : ∀ t ≤ hh n, ∃ T : Finset (Fin n × Fin n), #T = t ∧ (∀ e ∈ T, e.1 ∈ P ∧ e.2 ∈ O ∧ Far p z X e.1 e.2) ∧
      (∀ e ∈ T, ∀ e' ∈ T, e.1 = e'.1 → e = e') ∧ ∀ e ∈ T, ∀ e' ∈ T, e.2 = e'.2 → e = e' := by
  intro t
  induction t with
  | zero => exact fun _ => ⟨∅, rfl, by simp, by simp, by simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨T, cT, h1, h2, h3⟩ := ih (by omega)
    have cP' : hh n ≤ #(P \ T.image Prod.fst) := by
      have a := le_card_sdiff (T.image Prod.fst) P
      have b : #(T.image Prod.fst) ≤ t := cT ▸ card_image_le
      omega
    obtain ⟨P', s1, s2⟩ := exists_subset_card_eq cP'
    let ψ : Fin (hh n) ≃ P' := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, s2])).symm
    unfold Missing at nM
    push Not at nM
    have m := nM (fun g _ => (ψ g).1) (fun a b e => by
      have : a.1 = b.1 := ψ.injective (Subtype.ext e)
      exact Prod.ext this (Subsingleton.elim _ _)) (fun g i i' ne => absurd (Subsingleton.elim i i') ne)
    have cO' : n ≤ 4 * #(O \ T.image Prod.snd) := by
      have a := le_card_sdiff (T.image Prod.snd) O
      have b : #(T.image Prod.snd) ≤ t := cT ▸ card_image_le
      omega
    obtain ⟨k, k1, k2⟩ : ∃ k ∈ O \ T.image Prod.snd, k ∉ univ.filter (fun k => (∀ g : Fin (hh n), ∀ _i : Fin 1, (ψ g).1 ≠ k) ∧ (hits p z (fun (g : Fin (hh n)) (_ : Fin 1) => X (ψ g).1) (X k) : ℝ) < hh n / (2 * Real.exp (q * Real.log n))) := by
      by_contra hc
      push Not at hc
      have c := card_le_card (show O \ T.image Prod.snd ⊆ _ from hc)
      have c' : (n : ℝ) ≤ 4 * #(O \ T.image Prod.snd) := by exact_mod_cast cO'
      have c2 : (#(O \ T.image Prod.snd) : ℝ) ≤ _ := Nat.cast_le.2 c
      linarith
    obtain ⟨kO, kT⟩ := mem_sdiff.1 k1
    have k3 : ∀ g : Fin (hh n), ∀ _i : Fin 1, (ψ g).1 ≠ k := fun g _ e => dis _ (mem_sdiff.1 (s1 (ψ g).2)).1 (e ▸ kO)
    have k4 : (hh n : ℝ) / (2 * Real.exp (q * Real.log n)) ≤ hits p z (fun (g : Fin (hh n)) (_ : Fin 1) => X (ψ g).1) (X k) := by
      by_contra hc
      exact k2 (mem_filter.2 ⟨mem_univ _, k3, not_le.1 hc⟩)
    have k5 : 0 < hits p z (fun (g : Fin (hh n)) (_ : Fin 1) => X (ψ g).1) (X k) := by
      have : (0 : ℝ) < hh n / (2 * Real.exp (q * Real.log n)) := by
        have : (0 : ℝ) < hh n := by exact_mod_cast h0
        positivity
      exact_mod_cast this.trans_le k4
    obtain ⟨g, hg⟩ := card_pos.1 k5
    have hg := (mem_filter.1 hg).2 0
    obtain ⟨gP, gT⟩ := mem_sdiff.1 (s1 (ψ g).2)
    have new : ((ψ g).1, k) ∉ T := fun h => gT (mem_image.2 ⟨_, h, rfl⟩)
    refine ⟨insert ((ψ g).1, k) T, by rw [card_insert_of_notMem new, cT], fun e he => ?_, fun e he e' he' ee => ?_, fun e he e' he' ee => ?_⟩
    · rcases mem_insert.1 he with rfl | he
      · exact ⟨gP, kO, hg⟩
      · exact h1 e he
    · rcases mem_insert.1 he with rfl | he <;> rcases mem_insert.1 he' with rfl | he'
      · rfl
      · exact absurd (mem_image.2 ⟨_, he', ee.symm⟩) gT
      · exact absurd (mem_image.2 ⟨_, he, ee⟩) gT
      · exact h2 e he e' he' ee
    · rcases mem_insert.1 he with rfl | he <;> rcases mem_insert.1 he' with rfl | he'
      · rfl
      · exact absurd (mem_image.2 ⟨_, he', ee.symm⟩) kT
      · exact absurd (mem_image.2 ⟨_, he, ee⟩) kT
      · exact h3 e he e' he' ee

/-- The triple of Section A.2. -/
theorem triple {n a : ℕ} {p z v q q' : ℝ} {X : Table n n} {u : Fin n → ℤ} (reg : Reg a a X) (ha : (a : ℝ) = p * n) (h0 : 0 < hh n) (h8 : 16 * hh n ≤ n) (z0 : 0 ≤ z) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (dia : ∃ l m, u l ≠ u m) (nar : ¬ Narrow u) (few : Few u) (M1 : ¬ Missing 1 p z q X) (M2 : ¬ Missing 2 p v q' X)
    (cr : (z + 2) * (p * (1 - p)) * Real.sqrt (n * Real.log n) ≤ rho n p) (big : 10 * (Real.sqrt n * Real.log n ^ 21) * (2 * Real.exp (q' * Real.log n)) < n) :
    ∃ i j k, i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ Wide u i j ∧ Real.log (Int.gcd (u i - u j) (u i - u k)) ≤ Real.sqrt n ∧ Far p z X i j ∧ Far p v X i k ∧ Far p v X j k := by
  have n0 : 0 < n := by omega
  obtain ⟨P, O, cP, cO, wd⟩ := sides n0 (by omega) nar
  have ne : ∀ i j, Wide u i j → i ≠ j := by
    rintro i j w rfl
    obtain ⟨l, m, hlm⟩ := dia
    have := w l m
    rw [sub_self, abs_zero, mul_zero] at this
    exact hlm (sub_eq_zero.1 (abs_nonpos_iff.1 this))
  have dis : ∀ x ∈ P, x ∉ O := fun x h1 h2 => ne x x (wd x h1 x h2) rfl
  obtain ⟨T, cT, t1, t2, t3⟩ := pairs h0 (by omega) M1 cP cO dis (hh n) le_rfl
  let e : Fin (hh n) ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, cT])).symm
  let φ : Fin (hh n) → Fin 2 → Fin n := fun g => ![(e g).1.1, (e g).1.2]
  have row : ∀ j, (ones (X j) : ℝ) = p * n := fun j => by
    have := reg.1 j
    rw [← ha]; unfold ones; exact_mod_cast (by rw [← this, MarginCost.Answer.ones] : #{l | X j l = true} = a)
  have corr : ∀ i k, Far p z X i k → |inn p (X i) (X k)| ≤ rho n p := by
    intro i k ⟨f1, f2⟩
    have hq := ham_eq p (X k) (X i)
    rw [sum_xi, sum_xi, row, row, sub_self, add_zero, mul_zero, add_zero] at hq
    have sy : inn p (X k) (X i) = inn p (X i) (X k) := sum_congr rfl fun j _ => mul_comm _ _
    unfold farLo at f1 f2
    have s0 : 0 ≤ z * (p * (1 - p)) * Real.sqrt (n * Real.log n) := by
      have : 0 ≤ p * (1 - p) := mul_nonneg p0 (by linarith)
      positivity
    rw [← sy, abs_le]
    constructor <;> linarith
  unfold Missing at M2
  push Not at M2
  have inj : Function.Injective fun t : Fin (hh n) × Fin 2 => φ t.1 t.2 := by
    rintro ⟨g, i⟩ ⟨g', i'⟩ h
    have pg := t1 _ (e g).2
    have pg' := t1 _ (e g').2
    have eqv : (e g).1 = (e g').1 → g = g' := fun h => e.injective (Subtype.ext h)
    fin_cases i <;> fin_cases i' <;> simp [φ] at h ⊢
    · exact eqv (t2 _ (e g).2 _ (e g').2 h)
    · exact absurd (h ▸ pg'.2.1) (dis _ pg.1)
    · exact absurd (h ▸ pg.2.1) (dis _ pg'.1)
    · exact eqv (t3 _ (e g).2 _ (e g').2 h)
  have m := M2 φ inj (fun g i i' hi => by
    have pg := t1 _ (e g).2
    have c := corr _ _ pg.2.2
    have c' : |inn p (X (e g).1.2) (X (e g).1.1)| ≤ rho n p := by
      have sy : inn p (X (e g).1.2) (X (e g).1.1) = inn p (X (e g).1.1) (X (e g).1.2) := sum_congr rfl fun j _ => mul_comm _ _
      rw [sy]; exact c
    fin_cases i <;> fin_cases i' <;> first | exact absurd rfl hi | exact c | exact c')
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (hh n : ℝ) / (2 * Real.exp (q' * Real.log n)) := ⟨_, rfl⟩
  rw [← hτ] at m
  have hr : (0 : ℝ) < hh n := by exact_mod_cast h0
  have τ0 : 0 < τ := by rw [hτ]; positivity
  let B : Finset (Fin n) := univ.filter fun k => (∀ g i, φ g i ≠ k) ∧ τ ≤ hits p v (fun g i => X (φ g i)) (X k)
  have cB : (n : ℝ) / 2 ≤ #B := by
    have cov : (univ : Finset (Fin n)) ⊆ (univ.image fun t : Fin (hh n) × Fin 2 => φ t.1 t.2) ∪ (univ.filter (fun k => (∀ g i, φ g i ≠ k) ∧ (hits p v (fun g i => X (φ g i)) (X k) : ℝ) < τ) ∪ B) := by
      intro k _
      by_cases h : ∃ g i, φ g i = k
      · obtain ⟨g, i, h⟩ := h
        exact mem_union_left _ (mem_image.2 ⟨(g, i), mem_univ _, h⟩)
      · push Not at h
        refine mem_union_right _ ?_
        rcases lt_or_ge (hits p v (fun g i => X (φ g i)) (X k) : ℝ) τ with h' | h'
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h, h'⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h, h'⟩)
    have c := (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have c1 : #(univ.image fun t : Fin (hh n) × Fin 2 => φ t.1 t.2) ≤ 2 * hh n := card_image_le.trans (by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm])
    rw [card_univ, Fintype.card_fin] at c
    have c' := (Nat.cast_le (α := ℝ)).2 c
    have c1' := (Nat.cast_le (α := ℝ)).2 c1
    have h8' : (16 * hh n : ℝ) ≤ n := by exact_mod_cast h8
    push_cast at c' c1'
    linarith
  by_contra hno
  push Not at hno
  -- every hit is a bad third row
  have key : ∑ k ∈ B, τ ≤ ∑ g : Fin (hh n), 5 * (Real.sqrt n * Real.log n ^ 21) := by
    calc _ ≤ ∑ k ∈ B, (#{g : Fin (hh n) | ∀ i, Far p v X (φ g i) k} : ℝ) := sum_le_sum fun k hk => (mem_filter.1 hk).2.2.trans (Nat.cast_le.2 (card_le_card fun g hg => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hg).2⟩))
      _ = ∑ g : Fin (hh n), (#{k ∈ B | ∀ i, Far p v X (φ g i) k} : ℝ) := by
          simp only [card_filter]; push_cast; exact sum_comm
      _ ≤ _ := by
          refine sum_le_sum fun g _ => ?_
          have pg := t1 _ (e g).2
          refine le_trans (Nat.cast_le.2 (card_le_card fun k hk => ?_)) (few (e g).1.1 (e g).1.2 (ne _ _ (wd _ pg.1 _ pg.2.1)))
          obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
          have hk1 := (mem_filter.1 hk1).2.1 g
          have n1 : k ≠ (e g).1.1 := (hk1 0).symm
          have n2 : k ≠ (e g).1.2 := (hk1 1).symm
          refine mem_filter.2 ⟨mem_univ _, n1, n2, ?_⟩
          by_contra hc
          exact hno _ _ k (ne _ _ (wd _ pg.1 _ pg.2.1)) n1 n2 (wd _ pg.1 _ pg.2.1) (not_lt.1 hc) pg.2.2 (hk2 0) (hk2 1)
  rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at key
  have E0 : 0 < 2 * Real.exp (q' * Real.log n) := by positivity
  have a1 : (n : ℝ) / 2 * τ ≤ hh n * (5 * (Real.sqrt n * Real.log n ^ 21)) := le_trans (by gcongr) key
  rw [hτ, ← mul_div_assoc, div_le_iff₀ E0] at a1
  have : (hh n : ℝ) * (10 * (Real.sqrt n * Real.log n ^ 21) * (2 * Real.exp (q' * Real.log n))) < hh n * n := mul_lt_mul_of_pos_left big hr
  linarith

end SquaresFar
