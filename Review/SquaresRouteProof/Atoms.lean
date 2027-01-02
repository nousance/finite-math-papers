module

public import Review.SquaresRouteProof.Big

@[expose] public section

/-! # The atoms of the left vector modulo small moduli and all primes -/

noncomputable section
namespace SquaresRt
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresCt
open scoped Classical

/-- The residues of u modulo q have a large atom. -/
def Heavy {n : ℕ} (κ : ℝ) (u : Fin n → ℤ) (q : ℕ) : Prop :=
  ∃ _ : NeZero q, 2 / q < T κ (fun i => (u i : ZMod q)) ∧ Real.exp (-ell n) < T κ (fun i => (u i : ZMod q))

lemma dvd_val {q P : ℕ} [NeZero q] (h : P ∣ q) (x : ℤ) : P ∣ (x : ZMod q).val ↔ (P : ℤ) ∣ x := by
  rw [← Int.natCast_dvd_natCast, ZMod.val_intCast]
  have h' : (P : ℤ) ∣ q := Int.natCast_dvd_natCast.2 h
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod_of_dvd x h']

lemma spread_mod {n q : ℕ} [NeZero q] {u : Fin n → ℤ} (h : SpreadZ u) : Spread fun i => (u i : ZMod q) := by
  intro P hP hq c
  refine (h P hP c.val).trans (le_of_eq ?_)
  congr 2
  ext i
  simp only [mem_filter, mem_univ, true_and]
  rw [not_iff_not, ← dvd_val hq]
  push_cast
  rw [ZMod.natCast_zmod_val]

lemma rela_mod {n q : ℕ} {X : Table n n} {u : Fin n → ℤ} (hu : SquaresLn.Rel X u) : Rela (fun i => (u i : ZMod q)) (SquaresLn.tr X) := by
  obtain ⟨⟨c, h⟩, -⟩ := hu
  refine ⟨(c : ZMod q), fun k => ?_⟩
  rw [← h k]; push_cast
  refine sum_congr rfl fun i _ => ?_
  show (if X i k then _ else _) = _
  unfold SquaresLn.bi; split_ifs <;> simp

/-- A large prime with a large atom is impossible for spread vectors with distinct subset sums. -/
lemma big_prime {n a P k : ℕ} [NeZero P] (hP : P.Prime) {p η : ℝ} (hη : 0 < η) (hn : 2 ≤ n) (ha : (a : ℝ) = p * n) {X : Table n n}
    (reg : MarginLowRank.Answer.Regular a a X) (hX : Core p X) {u : Fin n → ℤ} (hu : SquaresLn.Rel X u) (kn : k ≤ n) (cl : ¬ Clash k u) (sp : SpreadZ u)
    (l1 : 15 / ell n ^ 4 ≤ η / 8 / 2) (l2 : 10 * ell n ≤ Real.exp (η / 8 * ell n / 2)) (l3 : 100 ≤ ell n)
    {m : ℕ} (hm : 11 * ell n + 11 * ell n ^ 6 ≤ m) (many : (k + 1) * (2 * n + 1) ^ m < 2 ^ k)
    (t1 : 2 / P < T (η / 8) (fun i => (u i : ZMod P))) (t2 : Real.exp (-ell n) < T (η / 8) (fun i => (u i : ZMod P))) : (P : ℝ) ≤ (m * n) ^ m := by
  have L0 : 0 < ell n := by linarith
  have ce : ((⌈20 * (ell n / 2)⌉₊ : ℕ) : ℝ) ≤ 11 * ell n := by
    have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 20 * (ell n / 2) by positivity)).le
    linarith
  obtain ⟨b, I, i1, i2⟩ := greedy_T (κ := η / 8) (L := ell n) (D := ell n ^ 5) (A := ell n / 2) (B := 11 * ell n ^ 6) (by positivity) l1 l2 l3
    (by nlinarith [pow_pos L0 3, pow_pos L0 4, mul_le_mul l3 l3 (by norm_num) L0.le]) (by omega) (spread_mod sp) t1 (by positivity) (by rwa [show -(2 * (ell n / 2)) = -ell n by ring]) (by positivity)
    (by calc _ ≤ 11 * ell n * ell n ^ 5 := by gcongr
          _ = _ := by ring)
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ZMod P, w = fun i => (u i : ZMod P) - (u b : ZMod P) := ⟨_, rfl⟩
  rw [← hw] at i1 i2
  have wu : ∀ i, w i = ((u i - u b : ℤ) : ZMod P) := by intro i; rw [hw]; push_cast; rfl
  have wb : w b = 0 := by rw [hw]; simp
  have r0 : 0 < ret I w := lt_of_lt_of_le (mul_pos (by positivity) ((Real.exp_pos _).trans t2)) i2
  let J := (I ∪ badpos I w).erase b
  have cJ : #J ≤ m := by
    have h1 : #J ≤ #(I ∪ badpos I w) := card_erase_le
    have h2 : (#(I ∪ badpos I w) : ℝ) ≤ m := by linarith
    exact h1.trans (by exact_mod_cast h2)
  have ex : ∀ i, ∃ ε : Fin n → ℤ, (∀ j, |ε j| ≤ 1) ∧ (i ∉ J → i ≠ b → ∑ j ∈ I, (ε j : ZMod P) * w j = w i) := by
    intro i
    by_cases hi : i ∉ J ∧ i ≠ b
    · have hi' : i ∉ I ∪ badpos I w := fun h => hi.1 (mem_erase.2 ⟨hi.2, h⟩)
      rw [mem_union, not_or] at hi'
      have := good_hit hi'.1 hi'.2
      obtain ⟨ε, e1, e2⟩ := hit_support I w (w i) (by linarith : (0 : ℝ) < hit I w (w i)).ne'
      exact ⟨ε, e1, fun _ _ => e2⟩
    · exact ⟨fun _ => 0, by simp, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose ε e1 e2 using ex
  let F : Fin n → Fin n → ℤ := fun i j => if i ∈ J then (if i = j then 1 else 0) else if i = b then 0 else if j ∈ I then ε i j else 0
  have many' : (k + 1) * (2 * n + 1) ^ #J < 2 ^ k := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) cJ)) many
  have ne : ∃ i, ((u i - u b : ℤ) : ZMod P) ≠ 0 := by
    obtain ⟨i, hi⟩ := exc_nonempty hP hu (u b)
    exact ⟨i, fun h => (mem_fl.1 hi).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ P).1 h)⟩
  have bJ : b ∉ J := notMem_erase _ _
  have := describe hP hn ha reg hX hu kn cl J F (by
      intro i j; simp only [F]; split_ifs <;> first | exact e1 i j | simp) b (by
      intro j _; simp only [F]; rw [ite_eq_right bJ]; simp) (by
      intro i hi j _; simp only [F]; rw [ite_eq_left hi]) (by
      intro i
      simp only [← wu]
      by_cases hi : i ∈ J
      · simp only [F, ite_eq_left hi]
        rw [sum_eq_single i (fun j _ hj => by rw [ite_eq_right (Ne.symm hj)]; simp) (fun h => absurd hi h)]; simp
      by_cases ib : i = b
      · simp only [F, ite_eq_right hi, ite_eq_left ib]; rw [ib, wb]; simp
      simp only [F, ite_eq_right hi, ite_eq_right ib]
      rw [← e2 i hi ib]
      have : ∀ j ∈ I, j ≠ b → j ∈ J := fun j hj h => mem_erase.2 ⟨h, mem_union_left _ hj⟩
      calc _ = ∑ j, if j ∈ I then (ε i j : ZMod P) * w j else 0 := by rw [sum_ite_mem, univ_inter]
        _ = ∑ j ∈ J, if j ∈ I then (ε i j : ZMod P) * w j else 0 := by
            refine (sum_subset (subset_univ J) fun j _ hj => ?_).symm
            split_ifs with h
            · by_cases jb : j = b
              · rw [jb, wb, mul_zero]
              · exact absurd (this j h jb) hj
            · rfl
        _ = _ := sum_congr rfl fun j _ => by split_ifs <;> simp) ne many'
  have n1 : 1 ≤ n := by omega
  have m1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by have : 0 ≤ ell n ^ 6 := by positivity
                             linarith
    exact_mod_cast this
  have h3 : P ≤ (m * n) ^ m := by
    calc P ≤ (#J).factorial * n ^ #J := this
      _ ≤ m ^ m * n ^ m := Nat.mul_le_mul (((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left cJ _)).trans (Nat.pow_le_pow_right m1 cJ)) (Nat.pow_le_pow_right n1 cJ)
      _ = _ := (mul_pow _ _ _).symm
  exact_mod_cast h3

lemma list_numbers {n k m : ℕ} {L α : ℝ} (n0 : 0 < n) (hα : 0 < α) (L0 : 2000 ≤ L) (La : 2000 / α ≤ L) (PW : L ^ 20 = n) (LN : Real.log n = 20 * Real.log L)
    (hk : k = ⌊α * n⌋₊) (kn : k ≤ n) (hm : (m : ℝ) ≤ 11 * L + 11 * L ^ 6 + 1) :
    (k + 1) * (2 * n + 1) ^ m < 2 ^ k ∧ ((m * n) ^ m : ℝ) ≤ Real.exp (L ^ 10) := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have o1 : (1 : ℝ) ≤ L := by linarith
  have l1 : Real.log n ≤ 20 * L := by rw [LN]; linarith [Real.log_le_sub_one_of_pos (show 0 < L by linarith)]
  have nexp : (n : ℝ) ≤ Real.exp (20 * L) := by rw [← Real.log_le_iff_le_exp nr]; exact l1
  have a1 : L ≤ L ^ 6 := le_self_pow₀ o1 (by norm_num)
  have a2 : 1 ≤ L ^ 6 := one_le_pow₀ o1
  have m1 : (m : ℝ) ≤ 23 * L ^ 6 := by linarith
  have a3 : L ^ 7 * L ≤ n := by rw [← PW, ← pow_succ]; exact pow_le_pow_right₀ o1 (by norm_num)
  constructor
  · have h : ((k : ℝ) + 1) * (2 * n + 1) ^ m < 2 ^ k := by
      have e2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have c1 : (2 * n + 1 : ℝ) ≤ Real.exp (21 * L) := by
        calc (2 * n + 1 : ℝ) ≤ 3 * n := by linarith
          _ ≤ Real.exp 2 * Real.exp (20 * L) := by gcongr
          _ = Real.exp (2 + 20 * L) := (Real.exp_add _ _).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      have c2 : (k + 1 : ℝ) ≤ Real.exp (21 * L) := by
        have : (k : ℝ) ≤ n := by exact_mod_cast kn
        linarith
      have c3 : α * n - 1 < k := by rw [hk]; linarith [Nat.lt_floor_add_one (α * n)]
      calc _ ≤ Real.exp (21 * L) * Real.exp (21 * L) ^ m := by gcongr
        _ = Real.exp (21 * L + m * (21 * L)) := by rw [Real.exp_add, Real.exp_nat_mul]
        _ < Real.exp (k * Real.log 2) := by
            apply Real.exp_lt_exp.2
            have d1 : (m : ℝ) * (21 * L) ≤ 23 * L ^ 6 * (21 * L) := by gcongr
            have d2 : (23 : ℝ) * L ^ 6 * (21 * L) = 483 * L ^ 7 := by ring
            have d3 : L ≤ L ^ 7 := le_self_pow₀ o1 (by norm_num)
            have d4 : 2000 * L ^ 7 ≤ α * n := by
              rw [div_le_iff₀ hα] at La
              calc 2000 * L ^ 7 ≤ L * α * L ^ 7 := by gcongr
                _ = α * (L ^ 7 * L) := by ring
                _ ≤ _ := by gcongr
            have d5 := Real.log_two_gt_d9
            have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
            nlinarith
        _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    exact_mod_cast h
  · have mn : (m : ℝ) ≤ n := by
      calc (m : ℝ) ≤ 23 * L ^ 6 := m1
        _ ≤ L * L ^ 6 := by gcongr; linarith
        _ = L ^ 7 := by ring
        _ ≤ _ := by rw [← PW]; exact pow_le_pow_right₀ o1 (by norm_num)
    calc ((m * n) ^ m : ℝ) ≤ (Real.exp (20 * L) * Real.exp (20 * L)) ^ m := by gcongr; exact mn.trans nexp
      _ = Real.exp (m * (40 * L)) := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          calc (m : ℝ) * (40 * L) ≤ 23 * L ^ 6 * (40 * L) := by gcongr
            _ = 920 * L ^ 7 := by ring
            _ ≤ L ^ 3 * L ^ 7 := by
                gcongr
                calc (920 : ℝ) ≤ L := by linarith
                  _ ≤ _ := le_self_pow₀ o1 (by norm_num)
            _ = _ := by ring

theorem heavy_rare {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : Negl η fun n _ _ X => ∃ u, SquaresLn.Rel X u ∧ ∃ q : ℕ, 2 ≤ q ∧
    ((q : ℝ) ≤ Real.exp (Real.sqrt n) ∨ q.Prime) ∧ Heavy (η / 8) u q := by
  obtain ⟨α, hα⟩ : ∃ α, α = Real.binEntropy η / 2 := ⟨_, rfl⟩
  have H0 : 0 < Real.binEntropy η := Real.binEntropy_pos hη (by linarith)
  have α0 : 0 < α := by rw [hα]; positivity
  have α1 : α ≤ 1 := by rw [hα]; linarith [entropy_two η]
  have l3 : Real.log 3 < 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num), Real.log_two_lt_d9, (by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num : Real.log 3 = Real.log 2 + Real.log (3 / 2))]
  have sums : Negl η fun n _ _ X => ∃ u, SquaresLn.Rel X u ∧ Clash ⌊α * n⌋₊ u := sums_rare hη hη1 α0 (by rw [hα]; nlinarith)
  obtain ⟨n₁, H1⟩ := conc_rare hη hη1
  have conc : Negl η fun n _ _ X => ∃ q : ℕ, 2 ≤ q ∧ (q : ℝ) ≤ Real.exp (Real.sqrt n) ∧ Conc (η / 8) (SquaresLn.tr X) q :=
    negl_count _ n₁ fun n hn p p1 p2 a ha => (H1 n hn p p1 p2 a ha).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])) (Nat.cast_nonneg _))
  obtain ⟨n₂, H2⟩ := scales hη
  obtain ⟨n₃, H3⟩ := ell_large (max 2000 (2000 / α))
  refine negl_mono (negl_or (spread_rare hη hη1) (negl_or sums conc)) (max n₂ (max n₃ 2)) fun n hn p p1 p2 a ha X reg core hE => ?_
  obtain ⟨u, hu, q, q2, hq, hq0, t1, t2⟩ := hE
  by_cases sp : SpreadZ u
  swap
  · exact Or.inl ⟨u, hu, sp⟩
  by_cases cl : Clash ⌊α * n⌋₊ u
  · exact Or.inr (Or.inl ⟨u, hu, cl⟩)
  by_cases small : (q : ℝ) ≤ Real.exp (Real.sqrt n)
  · exact Or.inr (Or.inr ⟨q, q2, small, hq0, fun i => (u i : ZMod q), rela_mod hu, spread_mod sp, t1, t2⟩)
  exfalso
  have hP := hq.resolve_left small
  obtain ⟨l1, l2, l3'⟩ := H2 n (by omega)
  have L0 := H3 n (by omega)
  have kn : ⌊α * n⌋₊ ≤ n := by
    have : (⌊α * n⌋₊ : ℝ) ≤ n := (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) α1)
    exact_mod_cast this
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈11 * ell n + 11 * ell n ^ 6⌉₊ := ⟨_, rfl⟩
  have nn := ell_nonneg n
  have k1 : 11 * ell n + 11 * ell n ^ 6 ≤ m := hm ▸ Nat.le_ceil _
  have k2 : (m : ℝ) ≤ 11 * ell n + 11 * ell n ^ 6 + 1 := hm ▸ (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨many, le⟩ := list_numbers (by omega) α0 ((le_max_left _ _).trans L0) ((le_max_right _ _).trans L0) (ell_pow n) (ell_log (by omega)) rfl kn k2
  apply small
  rw [ell_sqrt]
  exact (big_prime hP hη (by omega) ha reg core hu kn cl sp l1 l2 l3' k1 many t1 t2).trans le

end SquaresRt
