module

public import Review.SquaresRouteProof.Spread
public import Review.SquaresSumsProof.Sums

@[expose] public section

/-! # Large primes: a description by a short list gives a small determinant -/

noncomputable section
namespace SquaresRt
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresCt
open scoped Classical

lemma hit_step {n q : ℕ} [NeZero q] {I : Finset (Fin n)} {i : Fin n} (hi : i ∉ I) (v : Fin n → ZMod q) (t : ZMod q) :
    hit (insert i I) v t = 5 / 8 * hit I v t + 3 / 16 * (hit I v (t + v i) + hit I v (t - v i)) := by
  unfold hit
  simp only [prod_insert hi]
  have e : ∀ z : ZMod q, (ch (z * t)).re * (ph (z * v i) * ∏ i ∈ I, ph (z * v i)) = 5 / 8 * ((ch (z * t)).re * ∏ i ∈ I, ph (z * v i)) +
      3 / 16 * ((ch (z * (t + v i))).re * ∏ i ∈ I, ph (z * v i) + (ch (z * (t - v i))).re * ∏ i ∈ I, ph (z * v i)) := by
    intro z
    have m := re_mul (z * t) (z * v i)
    rw [← mul_add, ← mul_sub] at m
    have : ph (z * v i) = 5 / 8 + 3 / 8 * (ch (z * v i)).re := rfl
    rw [this]
    linear_combination (3 / 8 * ∏ i ∈ I, ph (z * v i)) * m
  simp only [e, sum_add_distrib, ← mul_sum]; ring

/-- A value that is hit is a signed sum. -/
lemma hit_support {n q : ℕ} [NeZero q] (I : Finset (Fin n)) (v : Fin n → ZMod q) :
    ∀ t, hit I v t ≠ 0 → ∃ ε : Fin n → ℤ, (∀ i, |ε i| ≤ 1) ∧ ∑ i ∈ I, (ε i : ZMod q) * v i = t := by
  induction I using Finset.induction_on with
  | empty =>
    intro t ht
    refine ⟨fun _ => 0, by simp, ?_⟩
    rw [sum_empty]
    by_contra h
    apply ht
    unfold hit
    simp only [prod_empty, mul_one, re_sum_zero]
    rw [ite_eq_right (fun e => h e.symm), mul_zero]
  | insert i I hi ih =>
    intro t ht
    have ext : ∀ (s : ℤ) (t' : ZMod q), |s| ≤ 1 → t' + s * v i = t → hit I v t' ≠ 0 →
        ∃ ε : Fin n → ℤ, (∀ i, |ε i| ≤ 1) ∧ ∑ j ∈ insert i I, (ε j : ZMod q) * v j = t := by
      intro s t' hs e h
      obtain ⟨ε, h1, h2⟩ := ih t' h
      refine ⟨fun j => if j = i then s else ε j, fun j => by dsimp only; split_ifs; exacts [hs, h1 j], ?_⟩
      rw [sum_insert hi]
      dsimp only
      rw [ite_eq_left rfl, ← e, ← h2, add_comm]
      congr 1
      exact sum_congr rfl fun j hj => by rw [ite_eq_right (fun h' : j = i => hi (h' ▸ hj))]
    by_cases a1 : hit I v t = 0
    · by_cases a2 : hit I v (t + v i) = 0
      · refine ext 1 (t - v i) (by norm_num) (by push_cast; ring) fun a3 => ht ?_
        rw [hit_step hi, a1, a2, a3]; ring
      · exact ext (-1) _ (by norm_num) (by push_cast; ring) a2
    · exact ext 0 _ (by norm_num) (by push_cast; ring) a1

/-- The vector u - u_b is F times its entries on J, modulo P. -/
theorem describe {n a P k : ℕ} (hP : P.Prime) {p : ℝ} (hn : 2 ≤ n) (ha : (a : ℝ) = p * n) {X : Table n n} (reg : MarginLowRank.Answer.Regular a a X) (hX : Core p X)
    {u : Fin n → ℤ} (hu : SquaresLn.Rel X u) (kn : k ≤ n) (cl : ¬ Clash k u) (J : Finset (Fin n)) (F : Fin n → Fin n → ℤ) (F1 : ∀ i j, |F i j| ≤ 1) (b : Fin n)
    (Fb : ∀ j ∈ J, F b j = 0) (FJ : ∀ i ∈ J, ∀ j ∈ J, F i j = if i = j then 1 else 0)
    (hF : ∀ i, ((u i - u b : ℤ) : ZMod P) = ∑ j ∈ J, (F i j : ZMod P) * ((u j - u b : ℤ) : ZMod P)) (ne : ∃ i, ((u i - u b : ℤ) : ZMod P) ≠ 0)
    (many : (k + 1) * (2 * n + 1) ^ #J < 2 ^ k) : P ≤ (#J).factorial * n ^ #J := by
  let e : Fin #J ≃ {i // i ∈ J} := J.equivFin.symm
  let ρ : Fin #J → Fin n := fun l => e l
  have ρJ : ∀ l, ρ l ∈ J := fun l => (e l).2
  have sJ : ∀ {A : Type} [AddCommMonoid A] (f : Fin n → A), ∑ j ∈ J, f j = ∑ l, f (ρ l) := by
    intro A _ f
    rw [← sum_coe_sort J]
    exact (e.sum_comp fun i : {i // i ∈ J} => f i).symm
  let k₀ : Fin n := ⟨0, by omega⟩
  let G : Matrix (Fin #J) (Fin n) ℤ := fun l m => ∑ i, F i (ρ l) * (SquaresLn.bi (X i m) - SquaresLn.bi (X i k₀))
  let K : Finset (Fin n) := univ.map (Fin.castLEEmb kn)
  have cK : #K = k := by simp only [K]; rw [card_map, card_univ, Fintype.card_fin]
  have Kk : ∀ i ∈ K, (i : ℕ) < k := by
    intro i hi
    obtain ⟨j, -, rfl⟩ := mem_map.1 hi
    exact j.2
  obtain ⟨S, hS, S', hS', SS, eS⟩ : ∃ S ∈ K.powerset, ∃ S' ∈ K.powerset, S ≠ S' ∧
      ((#S, fun l => ∑ i ∈ S, F i (ρ l)) : ℕ × (Fin #J → ℤ)) = (#S', fun l => ∑ i ∈ S', F i (ρ l)) := by
    apply exists_ne_map_eq_of_card_lt_of_maps_to (t := range (k + 1) ×ˢ Fintype.piFinset fun _ : Fin #J => Icc (-(n : ℤ)) n)
    · rw [card_product, card_range, card_powerset, cK, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
      convert many using 3
      omega
    · intro S hS
      have hS := mem_powerset.1 (mem_coe.1 hS)
      refine mem_coe.2 (mem_product.2 ⟨mem_range.2 (by have := card_le_card hS; dsimp only; omega), Fintype.mem_piFinset.2 fun l => ?_⟩)
      have : |∑ i ∈ S, F i (ρ l)| ≤ n := by
        calc _ ≤ ∑ i ∈ S, |F i (ρ l)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ S, 1 := sum_le_sum fun i _ => F1 _ _
          _ = (#S : ℤ) := by simp
          _ ≤ _ := by exact_mod_cast (card_le_univ S).trans (by simp)
      exact mem_Icc.2 (abs_le.1 this)
  obtain ⟨eS1, eS2⟩ := Prod.mk.inj eS
  have li : LinearIndependent ℚ fun l m => (G l m : ℚ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    obtain ⟨y, hy⟩ : ∃ y : Fin n → ℝ, y = fun i => ∑ l, (g l : ℝ) * F i (ρ l) := ⟨_, rfl⟩
    have h1 : ∀ m, ∑ i, y i * SquaresLn.real X i m = ∑ i, y i * SquaresLn.real X i k₀ := by
      intro m
      have h := congrArg (Rat.cast : ℚ → ℝ) (congrFun hg m)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, G] at h
      push_cast at h
      simp only [mul_sum] at h
      rw [sum_comm] at h
      rw [← sub_eq_zero, ← sum_sub_distrib, ← h]
      refine sum_congr rfl fun i _ => ?_
      rw [hy, ← mul_sub, sum_mul]
      refine sum_congr rfl fun l _ => ?_
      rw [← SquaresLn.bi_real, ← SquaresLn.bi_real]; ring
    obtain ⟨s, t, hst⟩ := (SquaresLn.ker_span hn reg (core_good (by omega) ha hX) hu y).1 (SquaresLn.ker_const (by omega) reg h1)
    have yb : y b = 0 := by rw [hy]; exact sum_eq_zero fun l _ => by rw [Fb _ (ρJ l)]; simp
    have t0 : t = 0 := by
      by_contra t0
      apply cl
      refine ⟨S, S', fun i hi => Kk i (mem_powerset.1 hS hi), fun i hi => Kk i (mem_powerset.1 hS' hi), eS1, SS, ?_⟩
      have sy : ∀ A : Finset (Fin n), ∑ i ∈ A, y i = ∑ l, (g l : ℝ) * ((∑ i ∈ A, F i (ρ l) : ℤ) : ℝ) := by
        intro A
        rw [hy, sum_comm]; push_cast
        exact sum_congr rfl fun l _ => by rw [mul_sum]
      have su : ∀ A : Finset (Fin n), ∑ i ∈ A, y i = #A * s + t * ((∑ i ∈ A, u i : ℤ) : ℝ) := by
        intro A
        simp only [hst, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; push_cast; ring
      have h2 := su S
      have h3 := su S'
      rw [sy] at h2 h3
      have h4 : ∀ l, ∑ i ∈ S, F i (ρ l) = ∑ i ∈ S', F i (ρ l) := fun l => congrFun eS2 l
      simp only [h4] at h2
      rw [h2, eS1] at h3
      have := mul_left_cancel₀ t0 (add_left_cancel h3)
      exact_mod_cast this
    have s0 : s = 0 := by have := hst b; rw [yb, t0] at this; linarith
    intro l
    have h2 := hst (ρ l)
    rw [s0, t0, hy] at h2
    dsimp only at h2
    rw [sum_eq_single l (fun m _ hm => by
      rw [FJ _ (ρJ l) _ (ρJ m), ite_eq_right (fun h => hm (e.injective (Subtype.ext h)).symm)]; simp) (by simp), FJ _ (ρJ l) _ (ρJ l), ite_eq_left rfl] at h2
    have : (g l : ℝ) = 0 := by linarith [show ((1 : ℤ) : ℝ) = 1 by norm_num, mul_one (g l : ℝ), show (g l : ℝ) * ((1 : ℤ) : ℝ) = 0 + 0 * (u (ρ l) : ℝ) from h2, show (g l : ℝ) * ((1 : ℤ) : ℝ) = g l by simp]
    exact_mod_cast this
  obtain ⟨f, -, hf⟩ := minor G li
  obtain ⟨t, ht⟩ : ∃ t : ZMod P, ∀ m, ∑ i, ((u i - u b : ℤ) : ZMod P) * ((SquaresLn.bi (X i m) : ℤ) : ZMod P) = t := by
    obtain ⟨⟨c₀, h⟩, -⟩ := hu
    refine ⟨((c₀ - u b * a : ℤ) : ZMod P), fun m => ?_⟩
    have e : ∑ i, (u i - u b) * SquaresLn.bi (X i m) = c₀ - u b * a := by
      simp only [sub_mul, sum_sub_distrib, h m, ← mul_sum]
      rw [SquaresLn.col_int (d := a) reg m]
    rw [← e]; push_cast; rfl
  have GE : ∀ i j, G.submatrix id f i j = ∑ m, F m (ρ i) * (SquaresLn.bi (X m (f j)) - SquaresLn.bi (X m k₀)) := fun _ _ => rfl
  have dv := prime_dvd hP (G.submatrix id f) (w := fun l => ((u (ρ l) - u b : ℤ) : ZMod P)) (by
      intro h0
      obtain ⟨i, hi⟩ := ne
      apply hi
      rw [hF, sJ]
      exact sum_eq_zero fun l _ => by rw [show ((u (ρ l) - u b : ℤ) : ZMod P) = 0 from congrFun h0 l, mul_zero]) (by
      intro m
      simp only [GE]
      push_cast
      simp only [mul_sum]
      rw [sum_comm]
      have e2 : ∀ i, ∑ l, ((u (ρ l) : ZMod P) - (u b : ZMod P)) * ((F i (ρ l) : ZMod P) * (((SquaresLn.bi (X i (f m)) : ℤ) : ZMod P) - ((SquaresLn.bi (X i k₀) : ℤ) : ZMod P))) =
          ((u i - u b : ℤ) : ZMod P) * ((SquaresLn.bi (X i (f m)) : ℤ) : ZMod P) - ((u i - u b : ℤ) : ZMod P) * ((SquaresLn.bi (X i k₀) : ℤ) : ZMod P) := by
        intro i
        rw [hF i, sJ, ← mul_sub, sum_mul]
        exact sum_congr rfl fun l _ => by push_cast; ring
      simp only [e2]
      rw [sum_sub_distrib, ht, ht, sub_self])
  have bd := det_small (B := n) (G.submatrix id f) (by
    intro i j
    rw [GE]
    calc _ ≤ ∑ m, |F m (ρ i) * (SquaresLn.bi (X m (f j)) - SquaresLn.bi (X m k₀))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin n, 1 := by
          refine sum_le_sum fun m _ => ?_
          rw [abs_mul]
          have : |SquaresLn.bi (X m (f j)) - SquaresLn.bi (X m k₀)| ≤ 1 := by unfold SquaresLn.bi; split_ifs <;> simp
          exact mul_le_one₀ (F1 _ _) (abs_nonneg _) this
      _ = _ := by simp)
  have := Int.le_of_dvd (abs_pos.2 hf) ((dvd_abs _ _).2 dv)
  have h3 : (P : ℤ) ≤ (((#J).factorial * n ^ #J : ℕ) : ℤ) := by push_cast; exact this.trans bd
  exact_mod_cast h3

end SquaresRt
