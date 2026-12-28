module

public import Review.SymmFirstProof.TwoSets
public import Review.SymmFirstProof.Field
public import Review.SymmFirstProof.Reduce
public import Review.SymmCountEncodingProof.Encode

@[expose] public section

/-! # The bound `t n / 2` for the exponent -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmFirst
open FiniteMath.SymmCount Finset
open scoped Classical

theorem symmetric_card (s : ℕ) :
    ((univ : Finset (Board s)).filter fun U => ∀ i j, U i j = U j i).card ≤ 2^(s*(s+1)/2) := by
  have := block_card (s := s) (univ : Finset (Fin s))
  rw [card_univ, Fintype.card_fin] at this
  rw [← this, ← card_univ]
  refine card_le_card_of_injOn (fun U => block U univ) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  intro U hU V hV h
  funext i j
  exact block_eq (mem_filter.1 (mem_coe.1 hU)).2 (mem_filter.1 (mem_coe.1 hV)).2 univ h i
    (mem_univ _) j (mem_univ _)

variable {q : ℕ} [Fact q.Prime]

theorem over_rank_le {n : ℕ} (X : Board n) : (over (ZMod q) X).rank ≤ (over ℚ X).rank := by
  have e : ∀ (F : Type) [Field F], over F X =
      (Matrix.of fun i j => if X i j then (1:ℤ) else 0).map (Int.cast : ℤ → F) := by
    intro F _
    ext i j; simp only [over, Matrix.of_apply, Matrix.map_apply]; split_ifs <;> simp
  rw [e, e]; exact rank_reduce _

/-- The number of compatible lists modulo `q`. -/
theorem lists_le {η γ C₀ : ℝ} (h2 : TwoSets q η γ C₀) (γ0 : 0 ≤ γ) (L : ℕ) (hL : 1 ≤ L) (hη : η = 2⁻¹^L)
    {s : ℕ} (U : Board s) (hU : IsUnit (over (ZMod q) U)) (R : ℕ) :
    (listsK (ZMod q) U R : ℝ) ≤
      2^R * (Real.sqrt (C₀ * (2:ℝ)^((1+γ)*s)))^R * (2^s)^(s/L+1) := by
  have hc : Fintype.card (Cube s) = 2 ^ s := by simp
  set Z := C₀ * (2:ℝ)^((1+γ)*s) with hZ
  have Z1 : 1 ≤ Z := by
    have h3 : (1:ℝ) ≤ (2:ℝ)^((1+γ)*s) := Real.one_le_rpow one_le_two (by positivity)
    have := h2.1
    nlinarith
  set h : ℕ := ⌊Real.sqrt Z⌋₊ with hh
  have h1 : 1 ≤ h := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_sqrt.2 Z1)
  have hdet : IsUnit (over (ZMod q) U)⁻¹.det := by
    rw [Matrix.isUnit_nonsing_inv_det_iff]; exact (Matrix.isUnit_iff_isUnit_det _).1 hU
  have η0 : 0 < η := by rw [hη]; positivity
  have H := chains_card_le (Compat (ZMod q) U) η η0 (2^s) h Nat.one_le_two_pow h1 R (fun _ => univ)
    (fun _ => by rw [card_univ, hc]) (fun _ X => by
      set Y := (X ∩ univ).filter fun a => η * X.card < ((X.filter (Compat (ZMod q) U a)).card : ℝ) with hY
      suffices hcard : Y.card ≤ h by convert hcard
      rcases Y.eq_empty_or_nonempty with h0 | hne
      · rw [h0]; simp
      have YX : Y ⊆ X := (filter_subset _ _).trans inter_subset_left
      refine Nat.le_floor (Real.le_sqrt_of_sq_le ?_)
      have key := h2.2 s (over (ZMod q) U)⁻¹ hdet X Y (hne.mono YX) hne (by
        have e : ((X ×ˢ Y).filter fun t => word q t.2 ⬝ᵥ (over (ZMod q) U)⁻¹.mulVec (word q t.1) = 0 ∨
            word q t.2 ⬝ᵥ (over (ZMod q) U)⁻¹.mulVec (word q t.1) = 1).card =
            ∑ a ∈ Y, (X.filter (Compat (ZMod q) U a)).card := by
          rw [← card_sigma]
          refine card_bij (fun t _ => ⟨t.2, t.1⟩) ?_ ?_ ?_
          · intro t ht
            obtain ⟨ht, h⟩ := mem_filter.1 ht
            exact mem_sigma.2 ⟨(mem_product.1 ht).2, mem_filter.2 ⟨(mem_product.1 ht).1, h⟩⟩
          · intro t _ t' _ h
            simp only [Sigma.mk.injEq, heq_eq_eq] at h
            exact Prod.ext h.2 h.1
          · rintro ⟨a, b⟩ ht
            obtain ⟨h1, h2⟩ := mem_sigma.1 ht
            exact ⟨(b, a), mem_filter.2 ⟨mem_product.2 ⟨(mem_filter.1 h2).1, h1⟩, (mem_filter.1 h2).2⟩, rfl⟩
        rw [e]; push_cast
        calc η * (X.card * Y.card) = ∑ _a ∈ Y, η * (X.card : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
          _ < _ := sum_lt_sum_of_nonempty hne fun a ha => (mem_filter.1 ha).2)
      refine le_trans ?_ key
      have : (Y.card : ℝ) ≤ X.card := by exact_mod_cast card_le_card YX
      rw [sq]; gcongr) univ (s / L + 1) (by
      rw [card_univ, hc, hη, ← pow_mul, inv_pow]
      push_cast
      rw [mul_inv_lt_iff₀ (by positivity), one_mul]
      refine pow_lt_pow_right₀ (by norm_num) ?_
      have := Nat.lt_div_mul_add (a := s) (b := L) (by omega)
      rw [Nat.mul_add, Nat.mul_comm L (s/L)]; omega)
  have e : listsK (ZMod q) U R = (chains (Compat (ZMod q) U) R (fun _ => univ) univ).card := by
    rw [listsK, Fintype.card_subtype]
    congr 1
    ext z; simp [chains]
  rw [e]
  calc ((chains (Compat (ZMod q) U) R (fun _ => univ) univ).card : ℝ)
      ≤ 2 ^ R * (h : ℝ) ^ R * (2 ^ s) ^ (s / L + 1) := by exact_mod_cast H
    _ ≤ _ := by
      have : (h:ℝ) ≤ Real.sqrt Z := Nat.floor_le (Real.sqrt_nonneg _)
      gcongr

/-- One rank modulo `q`. -/
theorem rank_term {η γ C₀ : ℝ} (h2 : TwoSets q η γ C₀) (γ0 : 0 ≤ γ) (L : ℕ) (hL : 1 ≤ L)
    (hη : η = 2⁻¹^L) (n s : ℕ) (hs : s ≤ n) :
    ((famK (ZMod q) n s).card : ℝ) ≤
      (2:ℝ)^((n:ℝ)*s/2 + (γ/8 + 1/L)*(n:ℝ)^2 + (4 + Real.logb 2 C₀/2)*n) := by
  have C0 : 0 < C₀ := lt_of_lt_of_le one_pos h2.1
  have l0 : 0 ≤ Real.logb 2 C₀ := Real.logb_nonneg one_lt_two h2.1
  have L0 : (0:ℝ) < L := by exact_mod_cast hL
  set R := n - s with hR
  have hRn : (R:ℝ) = n - s := by rw [hR, Nat.cast_sub hs]
  have hsn : (s:ℝ) ≤ n := by exact_mod_cast hs
  have a1 : (n.choose s : ℝ) ≤ (2:ℝ)^(n:ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.choose_le_two_pow n s
  have a2 : ((pivK (ZMod q) s).card : ℝ) ≤ (2:ℝ)^((s:ℝ)*(s+1)/2) := by
    have h3 : (pivK (ZMod q) s).card ≤ 2^(s*(s+1)/2) := by
      refine le_trans (card_le_card fun U hU => ?_) (symmetric_card s)
      exact mem_filter.2 ⟨mem_univ _, (mem_pivK.1 hU).1⟩
    have h4 : ((s*(s+1)/2 : ℕ) : ℝ) = (s:ℝ)*(s+1)/2 := by
      rw [Nat.cast_div (Nat.even_mul_succ_self s).two_dvd (by norm_num)]; push_cast; ring
    rw [← h4, Real.rpow_natCast]; exact_mod_cast h3
  have a3 : (2:ℝ)^R * (Real.sqrt (C₀ * (2:ℝ)^((1+γ)*s)))^R * (2^s)^(s/L+1) ≤
      (2:ℝ)^((R:ℝ) + R/2*(Real.logb 2 C₀ + (1+γ)*s) + s*((s:ℝ)/L+1)) := by
    have e1 : C₀ * (2:ℝ)^((1+γ)*s) = (2:ℝ)^(Real.logb 2 C₀ + (1+γ)*s) := by
      rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) C0]
    have e2 : ((2:ℝ)^s)^(s/L+1) = (2:ℝ)^((s:ℝ)*(((s/L:ℕ):ℝ)+1)) := by
      rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
    rw [e1, Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le, e2, ← Real.rpow_natCast ((2:ℝ)^_) R,
      ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast 2 R, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : ((s/L:ℕ):ℝ) ≤ (s:ℝ)/L := Nat.cast_div_le
    have h5 : (s:ℝ)*(((s/L:ℕ):ℝ)+1) ≤ s*((s:ℝ)/L+1) := by gcongr
    linarith
  calc ((famK (ZMod q) n s).card : ℝ) ≤
        n.choose s * ∑ U ∈ pivK (ZMod q) s, (listsK (ZMod q) U (n-s) : ℝ) := by
        exact_mod_cast pivot_sum (K := ZMod q) n s
    _ ≤ (2:ℝ)^(n:ℝ) * ∑ _U ∈ pivK (ZMod q) s,
        (2:ℝ)^((R:ℝ) + R/2*(Real.logb 2 C₀ + (1+γ)*s) + s*((s:ℝ)/L+1)) := by
        gcongr with U hU
        exact (lists_le h2 γ0 L hL hη U (mem_pivK.1 hU).2 _).trans a3
    _ ≤ (2:ℝ)^(n:ℝ) * ((2:ℝ)^((s:ℝ)*(s+1)/2) *
        (2:ℝ)^((R:ℝ) + R/2*(Real.logb 2 C₀ + (1+γ)*s) + s*((s:ℝ)/L+1))) := by
        rw [sum_const, nsmul_eq_mul]; gcongr
    _ ≤ _ := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
        have h6 : (s:ℝ)*(s/L) ≤ 1/L*(n:ℝ)^2 := by
          calc (s:ℝ)*(s/L) = 1/L*(s:ℝ)^2 := by ring
            _ ≤ _ := by gcongr
        have h7 : ((n:ℝ)-s)*s*γ/2 ≤ γ/8*(n:ℝ)^2 := by
          nlinarith [mul_nonneg γ0 (sq_nonneg ((n:ℝ)-2*s))]
        have h8 : ((n:ℝ)-s)/2*Real.logb 2 C₀ ≤ Real.logb 2 C₀/2*n := by
          nlinarith [mul_nonneg s0 l0]
        rw [hRn]
        nlinarith

theorem first_bound (hFR : ∀ p : ℕ, p.Prime → ∃ C, FreimanRuzsa p C) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n t : ℕ, n₀ ≤ n → t ≤ n →
      Real.logb 2 (((univ : Finset (Board n)).filter fun X =>
        (∀ i j, X i j = X j i) ∧ (over ℚ X).rank ≤ t).card : ℝ) ≤ t*n/2 + ε*(n:ℝ)^2 := by
  set γ : ℝ := min ε (1/2) with hγ
  have γ0 : 0 < γ := lt_min ε0 (by norm_num)
  have γ1 : γ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have γε : γ ≤ ε := min_le_left _ _
  set L : ℕ := ⌈4/ε⌉₊ + 1 with hL
  have L1 : 1 ≤ L := by omega
  have L0 : (0:ℝ) < L := by exact_mod_cast L1
  have Lε : 1/(L:ℝ) ≤ ε/4 := by
    have : 4/ε ≤ L := (Nat.le_ceil _).trans (by rw [hL]; push_cast; linarith)
    rw [div_le_iff₀ ε0] at this
    rw [div_le_iff₀ L0]; linarith
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (2^(L+1)+1)
  have : Fact q.Prime := ⟨hp⟩
  obtain ⟨C, hC⟩ := hFR q hp
  have q0 : (0:ℝ) < q := by exact_mod_cast hp.pos
  obtain ⟨C₀, h2⟩ := two_sets C hC ((2:ℝ)⁻¹^L) γ γ0 γ1 (by
    rw [div_lt_iff₀ q0, inv_pow, inv_mul_eq_div, lt_div_iff₀ (by positivity), ← pow_succ']
    exact_mod_cast (by omega : 2^(L+1) < q)) (pow_le_one₀ (by norm_num) (by norm_num))
  set A := 5 + Real.logb 2 C₀/2 with hA
  refine ⟨⌈A/(ε/2)⌉₊, fun n t hn ht => ?_⟩
  have hn' : A ≤ ε/2*n := by
    have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 hn)
    rw [div_le_iff₀ (by positivity)] at this; linarith
  set S := (univ : Finset (Board n)).filter fun X =>
        (∀ i j, X i j = X j i) ∧ (over ℚ X).rank ≤ t with hS
  have tn : (t:ℝ) ≤ n := by exact_mod_cast ht
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (S.card : ℝ) ≤ (2:ℝ)^((t:ℝ)*n/2 + ε*(n:ℝ)^2) := by
    have sub : S ⊆ (range (t+1)).biUnion fun s => famK (ZMod q) n s := by
      intro X hX
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hX
      refine mem_biUnion.2 ⟨(over (ZMod q) X).rank, ?_, mem_filter.2 ⟨mem_univ _, h1, rfl⟩⟩
      exact mem_range.2 (Nat.lt_succ_of_le ((over_rank_le X).trans h2))
    set M := (t:ℝ)*n/2 + (γ/8 + 1/L)*(n:ℝ)^2 + (4 + Real.logb 2 C₀/2)*n with hM
    calc (S.card : ℝ) ≤ ∑ s ∈ range (t+1), ((famK (ZMod q) n s).card : ℝ) := by
          exact_mod_cast (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _s ∈ range (t+1), (2:ℝ)^M := by
          refine sum_le_sum fun s hs => ?_
          have hst : s ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hs)
          refine (rank_term h2 γ0.le L L1 rfl n s (hst.trans ht)).trans
            (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
          have : (s:ℝ) ≤ t := by exact_mod_cast hst
          have : (n:ℝ)*s ≤ t*n := by rw [mul_comm]; gcongr
          rw [hM]; linarith
      _ = ((t+1 : ℕ):ℝ) * (2:ℝ)^M := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (2:ℝ)^(n:ℝ) * (2:ℝ)^M := by
          gcongr
          rw [Real.rpow_natCast]
          exact_mod_cast (Nat.succ_le_succ ht).trans (Nat.lt_two_pow_self)
      _ ≤ _ := by
          rw [← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have h3 : (γ/8 + 1/L)*(n:ℝ)^2 ≤ (ε/8+ε/4)*(n:ℝ)^2 := by gcongr
          have h4 : A*n ≤ ε/2*n*n := by gcongr
          rw [hM]; nlinarith [sq_nonneg (n:ℝ)]
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · rw [h0]; simp; positivity
  · rw [Real.logb_le_iff_le_rpow one_lt_two (by exact_mod_cast h0)]; exact h1

end FiniteMath.SymmFirst
