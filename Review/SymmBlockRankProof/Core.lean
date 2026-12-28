module

public import Review.SymmBlockRankProof.Pivot

@[expose] public section

/-! # The block theorem at one exact rank -/

noncomputable section
namespace FiniteMath.SymmBlockRank
open Finset Module Matrix FiniteMath.SymmCount
open scoped Classical

theorem root_bound {v g α β : ℝ} (v0 : 0 ≤ v) (g0 : 0 ≤ g) (a0 : 0 ≤ α) (b0 : 0 ≤ β) (h : v^2 ≤ α*(v*g) + β*g^2) :
    v ≤ (α+β+1)*g := by
  by_contra hcon
  push Not at hcon
  have gv : g ≤ v := by nlinarith [mul_nonneg a0 g0, mul_nonneg b0 g0]
  have h1 : (α+β+1)*g*v ≤ v*v := mul_le_mul_of_nonneg_right hcon.le v0
  have h2 : β*(g*g) ≤ β*(g*v) := by gcongr
  rcases eq_or_lt_of_le g0 with h0 | h0
  · rw [← h0] at h hcon; nlinarith
  · have : 0 < g*v := mul_pos h0 (lt_of_lt_of_le h0 gv)
    nlinarith

set_option maxHeartbeats 2000000 in
theorem core {β B K A Γ κ H : ℝ} (hB : 0 ≤ B) (A0 : 0 ≤ A) (G0 : 0 ≤ Γ) (κ0 : 0 < κ) (H0 : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n s L : ℕ) (hollow : Bool) (u : ℝ), s ≤ n → Params β B K s L → 0 < u → u ≤ 1 →
      K*(s*omega s) ≤ A*(u*s) → (s:ℝ)/4 + κ*s ≤ (n:ℝ)-s → (n:ℝ)-s ≤ Γ*s → s + L < L*(n-s) →
      ∀ 𝓑 ⊆ family n s hollow true, (2:ℝ)^((n:ℝ)*s/2 - (s:ℝ)^2/8 - H*(u*(s:ℝ)^2)) ≤ 𝓑.card →
      ∃ X ∈ 𝓑, ∃ T : Finset (Fin n), (n:ℝ) - s/2 - C*(Real.sqrt u*s) ≤ T.card ∧
        ((dg T * rational X * dg T).rank : ℝ) ≤ C*(Real.sqrt u*s) := by
  have Γ1 : κ ≤ κ + Γ := by linarith
  set δ := κ/(κ+Γ) with hδ
  have G1 : 0 < κ + Γ := by linarith
  have δ0 : 0 < δ := by positivity
  set H' := H + (1+Γ)*A with hH'
  have H'0 : 0 ≤ H' := by positivity
  set C₁ := ((8+2*Γ)*A + H' + 2*A)/δ with hC₁
  have C10 : 0 ≤ C₁ := by positivity
  have δC : δ*C₁ = (8+2*Γ)*A + H' + 2*A := by rw [hC₁]; field_simp
  set C₂ := 2*((15+2*Γ)*A + H' + 2*A) with hC₂
  have C20 : 0 ≤ C₂ := by positivity
  set C₃ := C₁ + 3*(Γ*A) + A with hC₃
  have C30 : 0 ≤ C₃ := by positivity
  set C₄ := 4*C₃ + A + C₂ with hC₄
  have C40 : 0 ≤ C₄ := by positivity
  set C₅ := C₃ + 1300000*(Γ*(C₄+A) + C₃) with hC₅
  have C50 : 0 ≤ C₅ := by positivity
  set C₇ := 977280*C₄ + 4096*(C₅ + Γ*C₄) + 1 with hC₇
  have C70 : 0 ≤ C₇ := by positivity
  set C₈ := 0 + (5*C₂ + 763305*C₄) + 1 with hC₈
  have C80 : 0 ≤ C₈ := by positivity
  refine ⟨15268*C₄ + 4*C₈ + 8*C₇ + 4*A, by positivity, ?_⟩
  intro n s L hollow u hsn hp u0 u1 hK hR1 hR2 hRL 𝓑 h𝓑 hcard
  have hs := hp.one
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have s0 : (0:ℝ) < s := by linarith
  set y := u*(s:ℝ) with hy
  have y0 : 0 < y := by positivity
  set R := n - s with hRd
  have Rr : (R:ℝ) = n - s := by rw [hRd, Nat.cast_sub hsn]
  rw [← Rr] at hR1 hR2
  have κs : 0 < κ*s := by positivity
  have Rq : (s:ℝ)/4 ≤ R := by linarith
  have R0 : (0:ℝ) < R := by linarith
  have hR0 : 1 ≤ R := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rintro h; rw [h] at R0; simp at R0)
  have L0 : (0:ℝ) < L := by exact_mod_cast hp.L1
  set a := B*(s:ℝ)^(1-β) with ha
  have a0 : 0 ≤ a := by positivity
  set T := scaleT s with hT
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have b1 : 1 ≤ A*y := hp.unit.trans hK
  have b2 : (s:ℝ)/L ≤ A*y := hp.seed.trans hK
  have b3 : a ≤ A*y := hp.loss.trans hK
  have b4 : T ≤ A*y := hp.log.trans hK
  have Ay : 0 ≤ A*y := by positivity
  obtain ⟨M, e, a', Q, μ, hQ, hC, a'0, hM, n1, n2, n3, n4⟩ := hp.names
  have n1' := n1.trans hK
  have n2' := n2.trans hK
  have n3' : Q ≤ A*y*s := n3.trans (by gcongr)
  have n4' : μ ≤ A*y*s := n4.trans (by gcongr)
  -- products with s and R
  have p1 : (s:ℝ) ≤ A*y*s := by
    calc (s:ℝ) = 1*s := (one_mul _).symm
      _ ≤ _ := by gcongr
  have p2 : (s:ℝ)*((s:ℝ)/L) ≤ A*y*s := by
    calc (s:ℝ)*((s:ℝ)/L) ≤ s*(A*y) := by gcongr
      _ = _ := by ring
  have pR : ∀ q : ℝ, 0 ≤ q → q ≤ A*y → (R:ℝ)*q ≤ Γ*A*(y*s) := by
    intro q q0 hq
    calc (R:ℝ)*q ≤ (Γ*s)*(A*y) := by gcongr
      _ = _ := by ring
  have pR1 := pR 1 zero_le_one b1
  have pRa := pR a a0 b3
  have pRT := pR T (by linarith) b4
  rw [mul_one] at pR1
  have D0 : 0 < y*s := by positivity
  have usq : u*(s:ℝ)^2 = y*s := by rw [hy]; ring
  rw [usq] at hcard
  have ne : 𝓑.Nonempty := by
    have : (0:ℝ) < 𝓑.card := lt_of_lt_of_le (by positivity) hcard
    exact card_pos.1 (by exact_mod_cast this)
  obtain ⟨f, c, fi, ci, hfc, cover, 𝓑', sub, hAt, hcard'⟩ := positions hsn hollow 𝓑 ne h𝓑
  set N₀ := 3*(s:ℝ)^2/8 + (R:ℝ)*(s/2) with hN₀
  have lead_eq : (n:ℝ)*s/2 - (s:ℝ)^2/8 = N₀ := by rw [hN₀, Rr]; ring
  rw [lead_eq] at hcard
  have low : (2:ℝ)^(N₀ - H'*(y*s)) ≤ 𝓑'.card := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (peel hcard hcard')
    have : (n:ℝ) = s + R := by rw [Rr]; ring
    rw [hH', this]; linarith
  -- multiplicities
  let m : Board s → ℝ := fun U => ((𝓑'.filter fun X => blockAt f X = U).card : ℝ)
  have m0 : ∀ U, 0 ≤ m U := fun U => Nat.cast_nonneg _
  have m1 : ∀ U, m U ≤ lists U R := fun U => Nat.cast_le.2 (fibre_lists f c cover 𝓑' hAt U)
  have msum : (𝓑'.card : ℝ) = ∑ U ∈ pivots s, m U := by
    rw [card_eq_sum_card_fiberwise (f := blockAt f) (t := pivots s) fun X hX => mem_coe.2 (hAt X hX).pivot]
    push_cast; rfl
  set q := (R:ℝ)*(s/2) - C₁*(y*s) with hq
  set w := C₂*(y*s) with hw
  have w0 : 0 ≤ w := by positivity
  have half : (2:ℝ)^(N₀ - H'*(y*s) - 2*A*(y*s)) < (2:ℝ)^(N₀ - H'*(y*s))/2 := by
    have : (2:ℝ)^(N₀ - H'*(y*s))/2 = (2:ℝ)^(N₀ - H'*(y*s) - 1) := by
      rw [Real.rpow_sub two_pos _ 1, Real.rpow_one]
    rw [this]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  obtain ⟨U, hU, hn1, hn2⟩ := good_pivot (P := pivots s) m (fun U => m U ≤ (2:ℝ)^q) (fun U => Fails w U)
    (N := (2:ℝ)^(N₀ - H'*(y*s))) (by
      refine lt_of_le_of_lt (level_sum hs hR0 Rq hp.rect hB a'0 L hp.L1 hp.heavy hQ hC hM _ (filter_subset _ _) m m0 m1 q
        fun U hU => (mem_filter.1 hU).2) (lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) half)
      set l := (s:ℝ)/(4*R) with hl
      have lR : l*R = s/4 := by rw [hl]; field_simp
      have lδ : δ ≤ 1 - l := by
        rw [hδ, div_le_iff₀ G1]
        have h1 : κ*s ≤ (1-l)*R := by rw [sub_mul, lR]; linarith
        have l1 : 0 ≤ 1 - l := by
          by_contra h; push Not at h
          have := mul_neg_of_neg_of_pos h R0
          linarith
        have h2 : (1-l)*R ≤ (1-l)*((κ+Γ)*s) := by
          apply mul_le_mul_of_nonneg_left _ l1
          linarith
        have h3 : κ*s ≤ ((1-l)*(κ+Γ))*s := by linarith
        exact le_of_mul_le_mul_right h3 s0
      have g1 : (1-l)*((R:ℝ)*(s/2)) = R*(s/2) - (s:ℝ)^2/8 := by
        have : (1-l)*((R:ℝ)*(s/2)) = R*(s/2) - (l*R)*(s/2) := by ring
        rw [this, lR]; ring
      have g2 : ((8+2*Γ)*A + H' + 2*A)*(y*s) ≤ (1-l)*(C₁*(y*s)) := by
        rw [← δC]
        have : 0 ≤ C₁*(y*s) := by positivity
        linarith [mul_le_mul_of_nonneg_right lδ this]
      have g3 : (a + a' + 1)*s/4 ≤ A*(y*s) := by
        have : a + a' + 1 ≤ 3*(A*y) := by linarith
        linarith [mul_le_mul_of_nonneg_right this s0.le]
      have g4 : (e:ℝ)*s ≤ A*(y*s) := by linarith [mul_le_mul_of_nonneg_right n2' s0.le]
      rw [hq, mul_sub, g1, hN₀]
      linarith) (by
      have each : ∀ U ∈ (pivots s).filter fun U => Fails w U, m U ≤
          (2:ℝ)^((R:ℝ)*(s/2) + (R + s*((s:ℝ)/L+1) + R*a)) := fun U hU =>
        (m1 U).trans (lists_le hs R hp.rect L hp.L1 hp.heavy (mem_filter.1 hU).1)
      refine lt_of_le_of_lt ((sum_le_sum each).trans ?_) half
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (fails_card hs w) (by positivity)).trans ?_
      rw [← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have g1 : (s:ℝ)*T ≤ A*(y*s) := by linarith [mul_le_mul_of_nonneg_left b4 s0.le]
      rw [hw, hC₂, hN₀]
      linarith) m0 (by rw [← msum]; exact low)
  have hr : Restricted w U := not_not.1 hn2
  push Not at hn1
  -- the parameters of the block
  set e₂ := C₁*(y*s) + R + s*((s:ℝ)/L) + R*(a + T) with he₂
  set z₀ := e₂/R + a + w/s with hz₀
  have E2 : e₂ ≤ C₃*(y*s) := by rw [he₂, hC₃]; linarith
  have e20 : 0 ≤ e₂ := by rw [he₂]; positivity
  have Z0 : z₀ ≤ C₄*y := by
    have h1 : e₂/R ≤ 4*C₃*y := by
      rw [div_le_iff₀ R0]
      have : C₃*(y*s) ≤ C₃*y*(4*R) := by
        calc C₃*(y*s) ≤ C₃*(y*(4*R)) := by gcongr; linarith
          _ = _ := by ring
      linarith
    have h2 : w/s = C₂*y := by rw [hw]; field_simp
    rw [hz₀, h2, hC₄]; linarith
  have z00 : 0 ≤ z₀ := by rw [hz₀]; positivity
  obtain ⟨X, hX, S, v, k, c1, c2, c3, c4⟩ := use_pivot hp hB hRL f c fi ci hfc cover w0 hr
    (𝓑'.filter fun X => blockAt f X = U) (fun X hX => ⟨hAt X (mem_filter.1 hX).1, (mem_filter.1 hX).2⟩)
    (e₁ := C₁*(y*s)) (by positivity) hn1.le ha he₂ hz₀
  set g := Real.sqrt u*(s:ℝ) with hg
  have g0 : 0 ≤ g := by positivity
  have gg : g^2 = y*s := by rw [hg, mul_pow, Real.sq_sqrt u0.le, ← usq]
  have yg : y ≤ g := by
    rw [hy, hg]
    gcongr
    exact Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_left u0.le u1)
  have zg : z₀ ≤ C₄*g := Z0.trans (by gcongr)
  have v0 : (0:ℝ) ≤ v := Nat.cast_nonneg v
  have hv : (v:ℝ) ≤ C₇*g := by
    rw [hC₇]
    refine root_bound (α := 977280*C₄) (β := 4096*(C₅ + Γ*C₄)) v0 g0 (by positivity) (by positivity) (c2.trans ?_)
    rw [gg]
    have h1 : (v:ℝ)*z₀ ≤ v*(C₄*g) := by gcongr
    have h2 : (R:ℝ)*z₀ ≤ Γ*C₄*(y*s) := by
      calc (R:ℝ)*z₀ ≤ (Γ*s)*(C₄*y) := by gcongr
        _ = _ := by ring
    have h3 : (R:ℝ)*(z₀+a) ≤ Γ*(C₄+A)*(y*s) := by linarith
    have h4 : e₂ + 1300000*(R*(z₀+a) + e₂) ≤ C₅*(y*s) := by rw [hC₅]; linarith
    linarith
  have hk : (k:ℝ) ≤ C₈*g := by
    rw [hC₈]
    refine root_bound (α := 0) (β := 5*C₂ + 763305*C₄) (Nat.cast_nonneg k) g0 le_rfl (by positivity) (c3.trans ?_)
    rw [gg, hw]
    have : (s:ℝ)*z₀ ≤ C₄*(y*s) := by linarith [mul_le_mul_of_nonneg_left Z0 s0.le]
    linarith
  have hA : 1 ≤ A*g := b1.trans (by gcongr)
  refine ⟨X, sub (mem_filter.1 hX).1, S, ?_, ?_⟩
  · refine le_trans ?_ c1
    rw [Rr]
    have : 0 ≤ C₈*g := by positivity
    have : 0 ≤ C₇*g := by positivity
    have : 0 ≤ C₄*g := by positivity
    have : 0 ≤ A*g := by positivity
    linarith
  · refine c4.trans ?_
    linarith

end FiniteMath.SymmBlockRank
