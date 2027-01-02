module

public import Review.SquaresRouteProof.Mid

@[expose] public section

/-! # Every residue modulo every prime misses many positions -/

noncomputable section
namespace SquaresRt
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresCt
open scoped Classical

def SpreadZ {n : ℕ} (u : Fin n → ℤ) : Prop := ∀ P : ℕ, P.Prime → ∀ c : ℤ, ell n ^ 5 ≤ #{i | ¬ (P : ℤ) ∣ u i - c}

/-- The set of exceptions. -/
def exc {n : ℕ} (u : Fin n → ℤ) (P : ℕ) (c : ℤ) : Finset (Fin n) := univ.filter fun i => ¬ (P : ℤ) ∣ u i - c

lemma ell_five (n : ℕ) : (n : ℝ) ^ (1 / 4 : ℝ) = ell n ^ 5 := by
  unfold ell
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

lemma exc_nonempty {n P : ℕ} (hP : P.Prime) {X : Table n n} {u : Fin n → ℤ} (hu : SquaresLn.Rel X u) (c : ℤ) : (exc u P c).Nonempty := by
  by_contra hc
  rw [not_nonempty_iff_eq_empty] at hc
  have all : ∀ i, (P : ℤ) ∣ u i - c := by
    intro i
    by_contra h
    have : i ∈ exc u P c := mem_fl.2 ⟨mem_univ _, h⟩
    rw [hc] at this; simp at this
  have := hu.2 P fun l l' => by
    have := dvd_sub (all l) (all l')
    rwa [sub_sub_sub_cancel_right] at this
  have h1 : (P : ℤ) ∣ ((1 : ℕ) : ℤ) := by exact_mod_cast this
  exact hP.one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h1))

/-- The relation modulo P on the exceptions. -/
lemma exc_rel {n a P : ℕ} {X : Table n n} (reg : MarginLowRank.Answer.Regular a a X) {u : Fin n → ℤ} (hu : SquaresLn.Rel X u) (c : ℤ) :
    ∃ t : ZMod P, ∀ k, ∑ i ∈ exc u P c, (if X i k then ((u i - c : ℤ) : ZMod P) else 0) = t := by
  obtain ⟨⟨c₀, h⟩, -⟩ := hu
  refine ⟨((c₀ - c * a : ℤ) : ZMod P), fun k => ?_⟩
  have e : ∑ i, (u i - c) * SquaresLn.bi (X i k) = c₀ - c * a := by
    simp only [sub_mul, sum_sub_distrib, h k, ← mul_sum]
    rw [SquaresLn.col_int (d := a) reg k]
  rw [← e]; push_cast
  rw [← sum_subset (subset_univ (exc u P c))]
  · refine sum_congr rfl fun i _ => ?_
    unfold SquaresLn.bi; split_ifs <;> simp
  · intro i _ hi
    have : (P : ℤ) ∣ u i - c := by
      by_contra h'; exact hi (mem_fl.2 ⟨mem_univ _, h'⟩)
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).2 this
    push_cast at this; rw [this, zero_mul]

/-- The prime two. -/
lemma two_spread {n a : ℕ} {p : ℝ} (hn : 2 ≤ n) (ha : (a : ℝ) = p * n) {X : Table n n} (reg : MarginLowRank.Answer.Regular a a X) (hX : Core p X)
    (long : LongRel 1 (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ + 1) X) {u : Fin n → ℤ} (hu : SquaresLn.Rel X u) (c : ℤ) : ell n ^ 5 ≤ #(exc u 2 c) := by
  obtain ⟨i₀, ι, V, -, V1, V2, V3⟩ := long
  obtain ⟨v, hv⟩ : ∃ v : Fin n → OddQ, v = fun i => V i 0 := ⟨_, rfl⟩
  have v0 : v i₀ = 0 := by rw [hv]; exact (V1 0).1
  have v1 : v (ι 0) = 1 := by
    have := (V1 0).2 0
    rw [ite_eq_left rfl] at this; rw [hv]; exact this
  obtain ⟨q, hq⟩ := V2 0
  have k : SquaresLn.Ker a X fun i => (((v i : OddQ) : ℚ) : ℝ) := by
    refine SquaresLn.ker_const (by omega) reg (c := ((q : ℚ) : ℝ)) fun k => ?_
    rw [← hq k]; push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [hv]; unfold SquaresLn.real; simp only [Matrix.of_apply]; split_ifs <;> simp
  obtain ⟨x, y, hxy⟩ := (SquaresLn.ker_span hn reg (core_good (by omega) ha hX) hu _).1 k
  have key : ∀ i, ((u i - u i₀ : ℤ) : OddQ) = v i * ((u (ι 0) - u i₀ : ℤ) : OddQ) := by
    intro i
    apply Subtype.ext
    have e : ((u i - u i₀ : ℤ) : ℝ) = (((v i : OddQ) : ℚ) : ℝ) * ((u (ι 0) - u i₀ : ℤ) : ℝ) := by
      have h0 := hxy i₀
      have h1 := hxy (ι 0)
      have hi := hxy i
      rw [v0] at h0; rw [v1] at h1
      push_cast at h0 h1 ⊢
      have y1 : y * ((u (ι 0) : ℝ) - u i₀) = 1 := by linarith
      rw [hi]
      have : x = -(y * u i₀) := by linarith
      rw [this]
      linear_combination -((u i : ℝ) - u i₀) * y1
    have e' : ((u i - u i₀ : ℤ) : ℚ) = (v i : ℚ) * ((u (ι 0) - u i₀ : ℤ) : ℚ) := by exact_mod_cast e
    simpa using e'
  have pk : ∀ i, ((u i - u i₀ : ℤ) : ZMod 2) = par (v i) * ((u (ι 0) - u i₀ : ℤ) : ZMod 2) := by
    intro i
    have := congrArg par (key i)
    rwa [map_mul, map_intCast, map_intCast] at this
  have D1 : ((u (ι 0) - u i₀ : ℤ) : ZMod 2) = 1 := by
    have two : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    apply two
    intro D0
    have all : ∀ i, (2 : ℤ) ∣ u i - u i₀ := fun i => by
      have := pk i
      rw [D0, mul_zero] at this
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this
    have := hu.2 2 fun l l' => by
      have := dvd_sub (all l) (all l')
      rwa [sub_sub_sub_cancel_right] at this
    omega
  have big := V3 (fun _ => 1) (fun h => absurd (congrFun h 0) (by decide)) (((c - u i₀ : ℤ) : ZMod 2) + 1)
  have sub : #{i | ∑ l : Fin 1, par (V i l) * 1 = ((c - u i₀ : ℤ) : ZMod 2) + 1} ≤ #(exc u 2 c) := by
    refine card_le_card fun i hi => mem_fl.2 ⟨mem_univ _, fun h => ?_⟩
    have h1 := (mem_fl.1 hi).2
    rw [Fin.sum_univ_one, mul_one] at h1
    have h2 := pk i
    rw [D1, mul_one, hv] at h2
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (u i - c) 2).2 (by exact_mod_cast h)
    dsimp only at h2
    rw [h1] at h2
    push_cast at h2 h3
    have : (1 : ZMod 2) = 0 := by linear_combination -h2 + h3
    exact absurd this (by decide)
  have fl := (Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 4 : ℝ))).le
  rw [ell_five] at fl big
  refine fl.trans ?_
  exact_mod_cast (by omega : ⌊ell n ^ 5⌋₊ + 1 ≤ #(exc u 2 c))

/-- Few exceptions are impossible when all short patterns occur. -/
lemma few_exc {n a P : ℕ} (hP : P.Prime) {γ p η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (p1 : η ≤ p) (p2 : p ≤ 1 - η) {X : Table n n} (reg : MarginLowRank.Answer.Regular a a X)
    {u : Fin n → ℤ} (hu : SquaresLn.Rel X u) (c : ℤ) {h₀ : ℕ} (hγ : γ < η ^ h₀) (hh : #(exc u P c) < h₀) (pat : ¬ BadRows #(exc u P c) γ p X) : False := by
  obtain ⟨t, ht⟩ := exc_rel (P := P) reg hu c
  obtain ⟨i₀, hi₀⟩ := exc_nonempty hP hu c
  obtain ⟨U, hU⟩ : ∃ U, U = exc u P c := ⟨_, rfl⟩
  rw [← hU] at pat ht hi₀ hh
  let e : Fin #U ≃ {i // i ∈ U} := U.equivFin.symm
  let ρ : Fin #U ↪ Fin n := ⟨fun l => e l, fun l l' h => e.injective (Subtype.ext h)⟩
  have ex : ∀ T : Fin #U → Bool, ∃ k, ∀ l, X (ρ l) k = T l := by
    intro T
    by_contra hc
    push Not at hc
    apply pat
    refine ⟨ρ, T, ?_⟩
    have z : #{k | ∀ l, X (ρ l) k = T l} = 0 := by
      refine card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun k hk => ?_)
      obtain ⟨l, hl⟩ := hc k
      exact hl ((mem_fl.1 hk).2 l)
    rw [z, Nat.cast_zero, zero_div, zero_sub, abs_neg]
    refine lt_of_lt_of_le hγ (le_trans ?_ (le_abs_self _))
    calc η ^ h₀ ≤ η ^ #U := pow_le_pow_of_le_one hη.le hη1 hh.le
      _ = ∏ _l : Fin #U, η := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => hη.le) fun l _ => by split_ifs <;> linarith
  have tr : ∀ k, ∑ l, (if X (ρ l) k then ((u (ρ l) - c : ℤ) : ZMod P) else 0) = t := by
    intro k
    rw [← ht k, ← sum_coe_sort U]
    exact e.sum_comp fun i : {i // i ∈ U} => if X i k then ((u i - c : ℤ) : ZMod P) else 0
  obtain ⟨k₀, h0⟩ := ex fun _ => false
  have t0 : t = 0 := by rw [← tr k₀]; exact sum_eq_zero fun l _ => by rw [h0 l]; simp
  let l₀ := e.symm ⟨i₀, hi₀⟩
  obtain ⟨k₁, h1⟩ := ex fun l => decide (l = l₀)
  have := tr k₁
  rw [sum_eq_single l₀ (fun l _ hl => by rw [h1 l]; simp [hl]) (by simp), h1 l₀, t0] at this
  simp only [decide_true, ite_true] at this
  have hρ : ρ l₀ = i₀ := congrArg Subtype.val (e.apply_symm_apply ⟨i₀, hi₀⟩)
  rw [hρ] at this
  rw [hU] at hi₀
  exact (mem_fl.1 hi₀).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ P).1 this)

/-- A prime with few exceptions is small. -/
lemma prime_small {n a P : ℕ} (hP : P.Prime) {p : ℝ} (n0 : 0 < n) (ha : (a : ℝ) = p * n) {X : Table n n} (reg : MarginLowRank.Answer.Regular a a X) (hX : Core p X)
    {u : Fin n → ℤ} (hu : SquaresLn.Rel X u) (c : ℤ) (hh : #(exc u P c) + 2 ≤ n) : P ≤ (#(exc u P c)).factorial := by
  obtain ⟨t, ht⟩ := exc_rel (P := P) reg hu c
  obtain ⟨i₀, hi₀⟩ := exc_nonempty hP hu c
  have hm : ∀ i ∈ exc u P c, ((u i - c : ℤ) : ZMod P) ≠ 0 := fun i hi h => (mem_fl.1 hi).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ P).1 h)
  obtain ⟨U, hU⟩ : ∃ U, U = exc u P c := ⟨_, rfl⟩
  rw [← hU] at ht hi₀ hh hm ⊢
  let e : Fin #U ≃ {i // i ∈ U} := U.equivFin.symm
  let ρ : Fin #U ↪ Fin n := ⟨fun l => e l, fun l l' h => e.injective (Subtype.ext h)⟩
  have ind := rows_indep hh ha hX ρ
  let k₀ : Fin n := ⟨0, n0⟩
  let A : Matrix (Fin #U) (Fin n) ℤ := fun l k => SquaresLn.bi (X (ρ l) k) - SquaresLn.bi (X (ρ l) k₀)
  have nq : (n : ℚ) ≠ 0 := by positivity
  have li : LinearIndependent ℚ fun l k => (A l k : ℚ) := by
    rw [Fintype.linearIndependent_iff] at ind ⊢
    intro g hg
    apply ind g
    have h1 : ∀ k, ∑ l, g l * ((SquaresLn.bi (X (ρ l) k) : ℤ) : ℚ) = ∑ l, g l * ((SquaresLn.bi (X (ρ l) k₀) : ℤ) : ℚ) := by
      intro k
      have := congrFun hg k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, A] at this
      push_cast at this
      simp only [mul_sub, sum_sub_distrib] at this
      linarith
    have cb : ∀ l k, cenq a (fun l => X (ρ l)) l k = ((SquaresLn.bi (X (ρ l) k) : ℤ) : ℚ) - (a : ℚ) / n := by
      intro l k; unfold cenq SquaresLn.bi; split_ifs <;> simp
    have h2 : ∀ k, ∑ l, g l * cenq a (fun l => X (ρ l)) l k = ∑ l, g l * cenq a (fun l => X (ρ l)) l k₀ := by
      intro k
      simp only [cb, mul_sub, sum_sub_distrib, h1 k]
    have h3 : ∑ k, ∑ l, g l * cenq a (fun l => X (ρ l)) l k = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun l _ => ?_
      rw [← mul_sum, cenq_sum n0 (fun l => reg.1 (ρ l)), mul_zero]
    simp only [h2] at h3
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_left nq
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [h2 k, h4]
  obtain ⟨f, -, hf⟩ := minor A li
  have AE : ∀ i j, A.submatrix id f i j = SquaresLn.bi (X (ρ i) (f j)) - SquaresLn.bi (X (ρ i) k₀) := fun _ _ => rfl
  have tr : ∀ k, ∑ l, (if X (ρ l) k then ((u (ρ l) - c : ℤ) : ZMod P) else 0) = t := by
    intro k
    rw [← ht k, ← sum_coe_sort U]
    exact e.sum_comp fun i : {i // i ∈ U} => if X i k then ((u i - c : ℤ) : ZMod P) else 0
  have dv := prime_dvd hP (A.submatrix id f) (w := fun l => ((u (ρ l) - c : ℤ) : ZMod P)) (by
      intro h
      have := congrFun h (e.symm ⟨i₀, hi₀⟩)
      refine hm i₀ hi₀ ?_
      have hρ : ρ (e.symm ⟨i₀, hi₀⟩) = i₀ := congrArg Subtype.val (e.apply_symm_apply ⟨i₀, hi₀⟩)
      rw [← hρ]; exact this) (by
      intro k
      have h1 := tr (f k)
      have h2 := tr k₀
      have : ∀ (k : Fin n), ∑ l, ((u (ρ l) - c : ℤ) : ZMod P) * ((SquaresLn.bi (X (ρ l) k) : ℤ) : ZMod P) = t := by
        intro k
        rw [← tr k]; refine sum_congr rfl fun l _ => ?_
        unfold SquaresLn.bi; split_ifs <;> simp
      calc _ = ∑ l, (((u (ρ l) - c : ℤ) : ZMod P) * ((SquaresLn.bi (X (ρ l) (f k)) : ℤ) : ZMod P) - ((u (ρ l) - c : ℤ) : ZMod P) * ((SquaresLn.bi (X (ρ l) k₀) : ℤ) : ZMod P)) :=
            sum_congr rfl fun l _ => by rw [AE]; push_cast; ring
        _ = 0 := by rw [sum_sub_distrib, this, this, sub_self])
  have b := det_small (B := 1) (A.submatrix id f) (by
    intro i j
    rw [AE]
    unfold SquaresLn.bi; split_ifs <;> simp)
  have := Int.le_of_dvd (abs_pos.2 hf) ((dvd_abs _ _).2 dv)
  have h3 : (P : ℤ) ≤ ((#U).factorial : ℤ) := by simpa using this.trans b
  exact_mod_cast h3

theorem spread_rare {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : Negl η fun _ _ _ X => ∃ u, SquaresLn.Rel X u ∧ ¬ SpreadZ u := by
  obtain ⟨h₀, h1, mid⟩ := negl_mid hη hη1
  obtain ⟨n₁, HL⟩ := ell_large 100
  have pats := negl_fin (fun h => fun _ p _ X => BadRows h (η ^ h₀ / 2) p X) (fun h => negl_patterns hη hη1 (by positivity) h) h₀
  refine negl_mono (negl_or (negl_long hη hη1) (negl_or pats mid)) (max n₁ 2) fun n hn p p1 p2 a ha X reg core hE => ?_
  obtain ⟨u, hu, hs⟩ := hE
  by_contra hc
  push Not at hc
  obtain ⟨c1, c2, c3⟩ := hc
  unfold SpreadZ at hs
  push Not at hs
  obtain ⟨P, hP, c, hlt⟩ := hs
  have L0 := HL n (by omega)
  have PW := ell_pow n
  have hlt : (#(exc u P c) : ℝ) < ell n ^ 5 := lt_of_le_of_lt (le_of_eq (by unfold exc; congr!)) hlt
  have P3 : 3 ≤ P := by
    by_contra h
    have : P = 2 := by have := hP.two_le; omega
    rw [this] at hlt
    exact absurd (two_spread (by omega) ha reg core c1 hu c) (not_le.2 hlt)
  have H0 : h₀ ≤ #(exc u P c) := by
    by_contra h
    have h := not_le.1 h
    exact few_exc hP hη (by linarith) p1 p2 reg hu c (h₀ := h₀) (by have : 0 < η ^ h₀ := by positivity
                                                                    linarith) h (c2 _ h)
  obtain ⟨L, hL⟩ : ∃ L, L = ell n := ⟨_, rfl⟩
  rw [← hL] at L0 PW hlt
  obtain ⟨h, hh⟩ : ∃ h, h = #(exc u P c) := ⟨_, rfl⟩
  have big : h + 2 ≤ n := by
    have : ((h + 2 : ℕ) : ℝ) ≤ n := by
      rw [← hh] at hlt
      push_cast
      have : (2 : ℝ) ≤ L ^ 5 := by linarith [le_self_pow₀ (show 1 ≤ L by linarith) (show 5 ≠ 0 by norm_num)]
      calc (h : ℝ) + 2 ≤ 2 * L ^ 5 := by linarith
        _ ≤ L * L ^ 5 := by gcongr; linarith
        _ = L ^ 6 := by ring
        _ ≤ _ := by rw [← PW]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    exact_mod_cast this
  have sm := prime_small hP (by omega) ha reg core hu c (hh ▸ big)
  refine c3 ⟨exc u P c, P, hP, P3, ?_, H0, by rw [← hL]; exact hlt.le, fun i => ((u i - c : ℤ) : ZMod P),
    fun i hi h => (mem_fl.1 hi).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ P).1 h), exc_rel reg hu c⟩
  rw [← hL]
  rw [← hh] at sm hlt H0
  have hr : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have lh : Real.log h ≤ 5 * L := by
    calc Real.log h ≤ Real.log (L ^ 5) := Real.log_le_log hr hlt.le
      _ = 5 * Real.log L := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show 0 < L by linarith)]
  calc (P : ℝ) ≤ (h : ℝ) ^ h := by exact_mod_cast sm.trans (Nat.factorial_le_pow h)
    _ = Real.exp (h * Real.log h) := by rw [Real.exp_nat_mul, Real.exp_log hr]
    _ ≤ Real.exp (L ^ 5 * (5 * L)) := by
        apply Real.exp_le_exp.2
        have : 0 ≤ Real.log h := Real.log_natCast_nonneg h
        gcongr
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        have : 0 ≤ L ^ 6 := by positivity
        nlinarith

end SquaresRt
