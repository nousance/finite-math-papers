module

public import Review.SymmLawsGroupProof.Groups

@[expose] public section

/-! # The hollow alphabet without zero: third estimate of the cost of grouping -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open scoped Classical

variable {κ : Type} [Fintype κ]

/-- One choice of the group size. -/
theorem hollow_exact {p : κ → ℝ} {δ : ℝ} (δ0 : 0 < δ) (hδ : ∀ a, δ ≤ p a) (δ1 : δ ≤ 1) (h1 : ∑ a, p a = 1)
    (val : κ → ℂ) (hv : Function.Injective val) (h2 : 2 ≤ Fintype.card κ) (hz : ∀ a, val a ≠ 0) (c : κ)
    {b : ℕ} (hb : 0 < b) (g : Fin b × Fin b → κ) {n t H : ℕ} (hH : (n/b+1)*((matrixOf val .hollow g).rank+1) + 1 ≤ H)
    (hHt : H + 4 ≤ t) (htn : t ≤ n) :
    0 < rankPr p val .hollow n t true ∧ -lg (rankPr p val .hollow n t true) ≤
      ((n:ℝ)*(n-1)/2 - lead n t) * lg (1/p c) + ((n:ℝ)*(H+7) + (n*b+16 : ℕ)) * lg (1/δ) := by
  haveI : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨d, hd⟩ := exists_ne c
  have hcd : val d ≠ val c := fun h => hd (hv h)
  have p1 : p c ≤ 1 := by rw [← h1]; exact single_le_sum (fun b _ => δ0.le.trans (hδ b)) (mem_univ c)
  have pc : 0 < p c := δ0.trans_le (hδ c)
  have q0 : 0 ≤ lg (1/p c) := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ pc]; linarith)
  have qδ : lg (1/p c) ≤ lg (1/δ) := lg_mono (by positivity) (one_div_le_one_div_of_le δ0 (hδ c))
  have ntr : (t:ℝ) ≤ n := by exact_mod_cast htn
  set f : ℕ → ℕ := fun m => visible (matrixOf val .hollow (groups hb g c m)) (val c) with hf
  have fm : Monotone f := fun m m' h => groups_mono val hb g c h
  have fH : ∀ m ≤ n, f m ≤ H := fun m hm => (groups_visible val hb g c m).trans
    (le_trans (by gcongr) hH)
  have f0 : f 0 = 0 := visible_none val _ _
  have eq : rankPr p val .hollow n t true = pr p fun ω : Fin n × Fin n → κ => (matrixOf val .hollow ω).rank = t := by simp [rankPr]
  have last : ∀ h D : ℕ, h ≤ H + 4 → D ≤ n*b+16 → -lg (rankPr p val .hollow n t true) ≤
      ((n:ℝ)*(n-1)/2 - lead n t) * lg (1/p c) + ((n:ℝ)*(h+3) + D) * lg (1/δ) → -lg (rankPr p val .hollow n t true) ≤
      ((n:ℝ)*(n-1)/2 - lead n t) * lg (1/p c) + ((n:ℝ)*(H+7) + (n*b+16 : ℕ)) * lg (1/δ) := by
    intro h D hh hD hP
    refine hP.trans ?_
    have a1 : (h:ℝ) ≤ H + 4 := by exact_mod_cast hh
    have a2 : (D:ℝ) ≤ (n*b+16 : ℕ) := by exact_mod_cast hD
    have a3 : (n:ℝ)*(h+3) + D ≤ (n:ℝ)*(H+7) + (n*b+16 : ℕ) := by
      have : (n:ℝ)*(h+3) ≤ n*(H+7) := by gcongr ?_ * ?_; linarith
      linarith
    have := mul_le_mul_of_nonneg_right a3 (q0.trans qδ)
    linarith
  rcases le_total ((n:ℝ)*t/2 - (t:ℝ)^2/8) ((t:ℝ)^2/2) with hr | hr
  · obtain ⟨m, hm, hmt⟩ := pick_block f fm htn (by have := fH n le_rfl; omega) f0
    have hfm := fH m hm
    obtain ⟨u, rfl⟩ : ∃ u, n = u + m := ⟨n - m, by omega⟩
    obtain rfl : t = u + f m := by omega
    have key := free_branch' δ0 hδ δ1 h1 val hv h2 hz (a := u) (h := f m) (D := m*b) c (by omega) (groups hb g c m) rfl (groups_dev hb g c m)
    rw [eq] at last ⊢
    refine ⟨key.1, last (f m) (m*b) (by omega) (by nlinarith) ?_⟩
    exact close (block_lead rfl rfl htn hr) q0 qδ (by positivity) ntr key.2
  · obtain ⟨a, ha, u, u3, u4, hu⟩ := pick_hubs f fm (n := n) (t := t) (by have := fH n le_rfl; omega) (by omega)
    have hfm := fH (n-a) (Nat.sub_le _ _)
    obtain ⟨m, hm⟩ : ∃ m, m = n - a := ⟨_, rfl⟩
    rw [← hm] at hu hfm
    obtain ⟨A, hA⟩ := completed val hv h2 hz c u3 (groups hb g c m)
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + u := ⟨a - u, by omega⟩
    obtain rfl : n = a' + (u + m) := by omega
    obtain rfl : t = 2*a' + (f m + u) := by omega
    have dv := place_dev c A (groups hb g c m) (groups_dev hb g c m)
    have key := hub_branch' δ0 hδ δ1 h1 val (a := a') (r := f m + u) c d hcd _ hA (by omega) dv
    rw [eq] at last ⊢
    refine ⟨key.1, last (f m + u) (u*u + m*b) (by omega) (by nlinarith) ?_⟩
    exact close (hub_lead rfl rfl (by omega) hr) q0 qδ (by positivity) ntr key.2

/-- Choice of the group size and the resulting error, in real numbers. -/
theorem size_choice {e S : ℝ} (e0 : 0 < e) (e1 : e ≤ 1/2) (S0 : 0 ≤ S) : ∃ CL K : ℝ, 0 < CL ∧ 0 ≤ K ∧
    ∀ n t : ℕ, 1 ≤ n → CL*(n:ℝ)^(1-e) ≤ t → t ≤ n → ∃ b : ℕ, 0 < b ∧ ∀ s : ℕ, (s:ℝ) ≤ S*Real.sqrt b →
      (n/b+1)*(s+1) + 1 + 4 ≤ t ∧
      (n:ℝ)*(((n/b+1)*(s+1)+1 : ℕ)+7) + (n*b+16 : ℕ) ≤ K*((n:ℝ)^((2+e)/(1+e)) + n*((n:ℝ)/t)^(1/e)) := by
  set C := 2*(S+1)+1 with hC
  have C3 : 3 ≤ C := by rw [hC]; linarith
  set W := (8*C)^(1/e) with hW
  have W0 : 0 ≤ W := by positivity
  refine ⟨8*C, C+25+2*W, by positivity, by positivity, ?_⟩
  intro n t hn hCt htn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  have ntr : (t:ℝ) ≤ n := by exact_mod_cast htn
  have t24 : (24:ℝ) ≤ t := by
    have : (1:ℝ) ≤ (n:ℝ)^(1-e) := Real.one_le_rpow n1 (by linarith)
    nlinarith
  have t0 : (0:ℝ) < t := by linarith
  set x := max ((n:ℝ)^(1/(1+e))) ((8*C*(n/t))^(1/e)) with hx
  have x1 : 1 ≤ x := (Real.one_le_rpow n1 (by positivity)).trans (le_max_left _ _)
  have xn : x ≤ n := by
    refine max_le ?_ ?_
    · calc (n:ℝ)^(1/(1+e)) ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le n1 (by rw [div_le_iff₀ (by linarith)]; linarith)
        _ = n := Real.rpow_one _
    · have : 8*C*(n/t) ≤ (n:ℝ)^e := by
        rw [← mul_div_assoc, div_le_iff₀ t0]
        calc 8*C*n = (n:ℝ)^e*(8*C*(n:ℝ)^(1-e)) := by
              have : (n:ℝ)^e*(n:ℝ)^(1-e) = n := by rw [← Real.rpow_add n0]; simp
              linear_combination (-8*C)*this
          _ ≤ _ := by gcongr
      calc _ ≤ ((n:ℝ)^e)^(1/e) := Real.rpow_le_rpow (by positivity) this (by positivity)
        _ = n := by rw [← Real.rpow_mul n0.le, mul_one_div_cancel e0.ne', Real.rpow_one]
  set b := ⌈x⌉₊ with hb
  have b0 : 0 < b := Nat.ceil_pos.2 (by linarith)
  have xb : x ≤ b := Nat.le_ceil x
  have bx : (b:ℝ) ≤ 2*x := by have := Nat.ceil_lt_add_one (show 0 ≤ x by linarith); linarith
  have bn : (b:ℝ) ≤ n := by exact_mod_cast Nat.ceil_le.2 xn
  have br : (1:ℝ) ≤ b := x1.trans xb
  have br0 : (0:ℝ) < b := by linarith
  refine ⟨b, b0, fun s hs => ?_⟩
  set N := (n:ℝ)*(b:ℝ)^(-e) with hN
  have N1 : 1 ≤ N := by
    have : (b:ℝ)^e ≤ n := calc (b:ℝ)^e ≤ (b:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le br (by linarith)
      _ = b := Real.rpow_one _
      _ ≤ n := bn
    rw [hN, Real.rpow_neg br0.le, ← div_eq_mul_inv, one_le_div (by positivity)]; exact this
  have HN : (((n/b+1)*(s+1)+1 : ℕ):ℝ) ≤ C*N := by
    push_cast
    have a1 : ((n/b : ℕ):ℝ) + 1 ≤ 2*(n/b) := by
      have : ((n/b : ℕ):ℝ) ≤ n/b := Nat.cast_div_le
      have : 1 ≤ (n:ℝ)/b := (one_le_div br0).2 bn
      linarith
    have a2 : (s:ℝ)+1 ≤ (S+1)*(b:ℝ)^(1-e) := by
      have h1 : Real.sqrt b ≤ (b:ℝ)^(1-e) := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le br (by linarith)
      have h2 : (1:ℝ) ≤ (b:ℝ)^(1-e) := Real.one_le_rpow br (by linarith)
      have := mul_le_mul_of_nonneg_left h1 S0
      linarith
    have a3 : (((n/b : ℕ):ℝ) + 1)*((s:ℝ)+1) ≤ 2*(n/b)*((S+1)*(b:ℝ)^(1-e)) := by gcongr
    have a4 : 2*((n:ℝ)/b)*((S+1)*(b:ℝ)^(1-e)) = 2*(S+1)*N := by
      rw [hN, sub_eq_add_neg, Real.rpow_add br0, Real.rpow_one]; field_simp
    rw [a4] at a3
    rw [hC]; linarith
  have Nt : C*N ≤ t/8 := by
    have h1 : 8*C*(n/t) ≤ (b:ℝ)^e := by
      calc 8*C*((n:ℝ)/t) = ((8*C*(n/t))^(1/e))^e := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel e0.ne', Real.rpow_one]
        _ ≤ (b:ℝ)^e := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans xb) e0.le
    rw [hN, Real.rpow_neg br0.le, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    rw [← mul_div_assoc, div_le_iff₀ t0] at h1
    linarith
  have HT : (((n/b+1)*(s+1)+1 : ℕ):ℝ) + 4 ≤ t := by linarith
  refine ⟨by exact_mod_cast HT, ?_⟩
  set Y := (n:ℝ)^((2+e)/(1+e)) with hY
  set Z := (n:ℝ)*((n:ℝ)/t)^(1/e) with hZ
  have Z0 : 0 ≤ Z := by positivity
  have p1 : (0:ℝ) < 1+e := by linarith
  have Yn : (n:ℝ) ≤ Y := by
    calc (n:ℝ) = (n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ Y := Real.rpow_le_rpow_of_exponent_le n1 (by rw [le_div_iff₀ p1]; linarith)
  have b1 : n*N ≤ Y := by
    have h1 : (n:ℝ)^(e/(1+e)) ≤ (b:ℝ)^e := by
      calc (n:ℝ)^(e/(1+e)) = ((n:ℝ)^(1/(1+e)))^e := by rw [← Real.rpow_mul n0.le]; congr 1; ring
        _ ≤ (b:ℝ)^e := Real.rpow_le_rpow (by positivity) ((le_max_left _ _).trans xb) e0.le
    have h2 : (n:ℝ)*n = Y*(n:ℝ)^(e/(1+e)) := by
      rw [hY, ← Real.rpow_add n0, show (2+e)/(1+e) + e/(1+e) = (2:ℝ) by field_simp; ring, Real.rpow_two]; ring
    rw [hN, Real.rpow_neg br0.le, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ (by positivity), h2]
    gcongr
  have b2 : (n:ℝ)*x ≤ Y + W*Z := by
    have h1 : (n:ℝ)*(n:ℝ)^(1/(1+e)) = Y := by
      rw [hY, show (2+e)/(1+e) = 1 + 1/(1+e) by field_simp; ring, Real.rpow_add n0, Real.rpow_one]
    have h2 : (n:ℝ)*(8*C*(n/t))^(1/e) = W*Z := by
      rw [Real.mul_rpow (by positivity) (by positivity), hZ]; ring
    rw [hx, mul_max_of_nonneg _ _ n0.le, h1, h2]
    exact max_le (by nlinarith [mul_nonneg W0 Z0]) (by linarith)
  have b3 : (n:ℝ)*(((n/b+1)*(s+1)+1 : ℕ):ℝ) ≤ C*Y := by
    calc _ ≤ (n:ℝ)*(C*N) := by gcongr
      _ = C*(n*N) := by ring
      _ ≤ C*Y := by gcongr
  have b4 : (n:ℝ)*b ≤ 2*(Y + W*Z) := by
    calc (n:ℝ)*b ≤ n*(2*x) := by gcongr
      _ = 2*(n*x) := by ring
      _ ≤ _ := by gcongr
  have b5 : ((n*b+16 : ℕ):ℝ) = n*b+16 := by push_cast; ring
  rw [b5]
  have WY : 0 ≤ W*Y := by positivity
  have CZ : 0 ≤ C*Z := by positivity
  nlinarith

/-- Third sentence of Proposition 7.1. -/
theorem group_hollow (val : κ → ℂ) (hv : Function.Injective val) (h2 : 2 ≤ Fintype.card κ) (hz : ∀ a, val a ≠ 0)
    (z : κ → ℤ) (z1 : ∑ a, z a = 1) (z0 : ∑ a, (z a : ℂ) * val a = 0) {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1/2) :
    ∃ CL : ℝ, 0 < CL ∧ ∀ p : κ → ℝ, (∀ a, 0 < p a) → ∑ a, p a = 1 → ∀ c : κ, ∃ K : ℝ, ∀ (n t : ℕ) (ex : Bool),
      1 ≤ n → CL*(n:ℝ)^(1-e) ≤ t → t ≤ n → 0 < rankPr p val .hollow n t ex ∧
      -lg (rankPr p val .hollow n t ex) ≤ ((n:ℝ)*(n-1)/2 - lead n t) * lg (1/p c) +
        K*((n:ℝ)^((2+e)/(1+e)) + n*((n:ℝ)/t)^(1/e)) := by
  obtain ⟨C, hC⟩ := small_group val z hv z1 z0
  obtain ⟨CL, K, CL0, K0, hK⟩ := size_choice e0 e1 (Real.sqrt_nonneg C)
  refine ⟨CL, CL0, fun p hp h1 c => ?_⟩
  obtain ⟨a₀, ha₀⟩ := @Finite.exists_min κ ℝ _ ⟨c⟩ _ p
  set δ := p a₀
  have p1 : ∀ a, p a ≤ 1 := fun a => by rw [← h1]; exact single_le_sum (fun b _ => (hp b).le) (mem_univ a)
  have Lδ : 0 ≤ lg (1/δ) := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ (hp a₀)]; linarith [p1 a₀])
  refine ⟨K*lg (1/δ), fun n t ex hn hCt htn => ?_⟩
  obtain ⟨b, hb, hs⟩ := hK n t hn hCt htn
  obtain ⟨g, hg⟩ := hC b
  obtain ⟨s1, s2⟩ := hs (matrixOf val .hollow g).rank (by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast hg))
  obtain ⟨k1, k2⟩ := hollow_exact (hp a₀) ha₀ (p1 a₀) h1 val hv h2 hz c hb g le_rfl s1 htn
  have fin : -lg (rankPr p val .hollow n t true) ≤ ((n:ℝ)*(n-1)/2 - lead n t) * lg (1/p c) +
        K*lg (1/δ)*((n:ℝ)^((2+e)/(1+e)) + n*((n:ℝ)/t)^(1/e)) := by
    have := mul_le_mul_of_nonneg_right s2 Lδ
    linarith
  cases ex
  · have m := rankPr_mono (fun a => (hp a).le) val .hollow (n := n) (le_refl t)
    exact ⟨lt_of_lt_of_le k1 m, (neg_le_neg (lg_mono k1 m)).trans fin⟩
  · exact ⟨k1, fin⟩

end FiniteMath.SymmLaws
