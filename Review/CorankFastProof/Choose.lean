module

public import Review.CorankFastProof.Cases
public import Review.CorankFastProof.Cheap
public import Review.CorankFastProof.Unroll

@[expose] public section

/-! # From the two cases to all matrices without a list from the collection -/

noncomputable section
namespace CorankFast
open Finset GraphLaw Matrix SignRank
open scoped BigOperators Classical DyadicDual

variable {J n k a m u v : ℕ}

/-- The original position of a position of the prefix. -/
def prefixAt (E : Order n k a m) : Fin (a+m) → Fin n :=
  Fin.append (fun i => E.symm (.inr (.inl i))) (fun i => E.symm (.inr (.inr (.inl i))))

lemma pre_restricted (E : Order n k a m) (V : Lifted n k J) (P : AddSubgroup (Ambient J k))
    (i) (z : P) : pre (restricted E V P) i z = V z.val (prefixAt E i) := by
  unfold pre prefixAt
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, Fin.append_left]; rfl
  · rw [Fin.append_right, Fin.append_right]; rfl

/-- A normalized lift in the kernel with a small low-order sum. -/
def eligible (J u : ℕ) (E : Order n k a m) (W : Square n) : Prop :=
  ∃ V : Lifted n k J, (∀ z i, V z (E.symm (.inl i)) = z i) ∧
    (∀ z, bitsMod (2^J) W *ᵥ V z = 0) ∧ lowSum V ≤ 1/(4*(u:ℝ))

def forbidden (r : ℕ) (E : Order n k a m) (V : Lifted n k J) : Set (Ambient J k) :=
  {z | (2^16 : ℕ) • z ≠ 0 ∧ 1/(2:ℝ)^r < ∏ i, Grid.b (V z (prefixAt E i))}

lemma still_of_avoids {r : ℕ} (E : Order n k a m) (V : Lifted n k J)
    (hI : ∀ z i, V z (E.symm (.inl i)) = z i) (hS : lowSum V ≤ 1/(4*(u:ℝ)))
    (P : AddSubgroup (Ambient J k)) (hs : Witness.Avoids (forbidden r E V) P) :
    still E P u r (restricted E V P) := by
  constructor
  · refine le_trans ?_ hS
    unfold lowTotal lowSum
    rw [output_restricted E V P hI]
    refine sum_le_sum_of_injOn (fun z : P => z.val) Subtype.val_injective.injOn
      (fun y hy => ?_) (fun z _ => le_rfl) (fun z _ _ => prod_nonneg fun _ _ => Grid.b_nonneg _)
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    obtain ⟨-, h0, h1⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _, fun h => h0 (Subtype.ext h), congrArg Subtype.val h1⟩
  · intro z hz
    simp_rw [pre_restricted]
    refine le_of_not_gt fun h => hs z.val z.property ⟨fun he => hz (Subtype.ext he), h⟩

theorem dichotomy (hJ : 16 ≤ J) (E : Order n k a m) (W : Square n) (h : eligible J u E W) :
    heavy J u E W ∨ light J u E W := by
  obtain ⟨V, hI, hW, hsmall⟩ := h
  have safe : ∀ z, (2^16 : ℕ) • z = 0 → z ∉ forbidden (order u k) E V := fun z h0 hz => hz.1 h0
  obtain ⟨P, r, e, _, hmax, hr, _, w, z, hw, hz, _, hgrid⟩ :=
    Witness.maximal_grid (by norm_num) hJ safe
  let g := restricted E V P
  have ann : annihilates (output E P g) W :=
    (annihilates_restricted E V P hI W).mpr fun x _ => hW x
  rcases lt_or_ge (1 + 1/(2*(u:ℝ))) (Nat.card P * π (output E P g)) with hgt | hle
  · exact Or.inl ⟨P, g, still_of_avoids E V hI hsmall P hmax.1, hgt, ann⟩
  · let b := Fintype.card {i // r i < J}
    have hb : b ≤ k := by
      simpa only [Fintype.card_fin] using
        (Fintype.card_le_of_injective (fun i : {i // r i < J} => i.val) Subtype.val_injective)
    refine Or.inr ⟨b, hb, P, ⟨r, fun i => (hr i).2, rfl, ⟨e⟩⟩, g, ?_, hle, ann⟩
    let σ := Fintype.equivFin {i // r i < J}
    refine ⟨z ∘ σ.symm, ?_, ?_⟩
    · intro c
      obtain ⟨x, hx⟩ := hgrid (c ∘ σ)
      refine ⟨x, fun i => ?_⟩
      simp only [Function.comp_apply, hx, Equiv.apply_symm_apply]
    · apply GridCount.compatible_of_double _ (fun i j => V (w (σ.symm i)) (prefixAt E j))
        (fun i => (hw (σ.symm i)).2.le)
      intro i j
      rw [pre_restricted]
      change V (z (σ.symm i)).val _ = (2 : ℕ) • V (w (σ.symm i)) _
      rw [← hz, map_nsmul, Pi.smul_apply]

lemma eligible_le (p : Param n k u m a J) (E : Order n k a m) :
    Smooth.pr (eligible J u E) ≤ 2 * cost n k u J := by
  refine (Regime.union_le (P := eligible J u E) (Q := heavy J u E) (R := light J u E)
    (dichotomy p.J_large E) |> fun h => ?_)
  simp only [prob_eq_pr] at h
  linarith [heavy_le E p, light_le E p]

variable (K : Type*) [Field K] [CharZero K]

theorem spare_choose (p : Param n k u m a J) (hv0 : 4 ≤ v) (hv : v ≤ u)
    (hN : 2^64*u^2*v ≤ n) :
    spare K u v n k ≤ (n.choose k : ℝ) * (2 * cost n k u J) := by
  have hkn : k ≤ n := by have := p.hn; omega
  choose E hp _ using fun I : Corner.Positions n k => Reduction.ordering (a := a) (m := m) I
    (Equiv.refl _) (by have := p.hn; omega) (by have := p.hn; omega) hkn
  have h := Smooth.pr_union (fun W (I : Corner.Positions n k) => eligible J u (E I) W)
    (fun I => eligible_le p (E I))
  rw [Corner.card_positions] at h
  refine le_trans ?_ h
  rw [spare, prob_eq_pr]
  apply Smooth.pr_mono
  rintro W ⟨hr, hno⟩
  have hr' : (bits K W).rank ≤ n-k := by have := p.hk; omega
  obtain ⟨I, V, hI, hV⟩ := Lift.kernel_graph_sorted K W hkn hr' J
  refine ⟨I, V, fun z i => by rw [hp, hI], hV, ?_⟩
  by_contra! hS
  obtain ⟨d, h1, h2, w, hw, hk⟩ := cheap p.hu hv0 hv hN p.hk ((by norm_num : 1 ≤ 16).trans p.J_large)
    W V (Corner.pick I) hI hV hS
  exact hno d h1 h2 w hw hk

/-- Polynomial factors are absorbed. -/
lemma polynomial (hu : 16 ≤ u) (hn : 2^64*u^2 ≤ n) :
    16 * (n:ℝ)^3 ≤ ((2:ℝ)^(1/(u:ℝ)))^n := by
  have huR : (16:ℝ) ≤ u := by exact_mod_cast hu
  have hnR : 2^64*(u:ℝ)^2 ≤ n := by exact_mod_cast hn
  set X : ℝ := n/u with hX
  have e : (n:ℝ) = u*X := by rw [hX]; field_simp
  have hX1 : 2^64*(u:ℝ) ≤ X := by rw [hX, le_div_iff₀ (by linarith)]; linarith
  have hX0 : 0 < X := by linarith
  have h8 := pow_le_pow_left₀ (by positivity) (le_two_rpow (show 0 < X/16 by positivity)) 7
  rw [← Real.rpow_mul_natCast (by norm_num), div_pow] at h8
  have h9 : (2:ℝ)^(X/16*((7:ℕ):ℝ)) ≤ 2^X := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast; linarith
  have h10 : ((2:ℝ)^(1/(u:ℝ)))^n = 2^X := by
    rw [← Real.rpow_mul_natCast (by norm_num)]; congr 1; rw [hX]; ring
  rw [show ((2:ℝ)^(1/(u:ℝ)))^n = 2^X from h10]
  refine le_trans ?_ (h8.trans h9)
  rw [le_div_iff₀ (by positivity), e]
  have h11 := pow_le_pow_left₀ (by positivity) hX1 3
  have h12 : 0 ≤ X^4 := by positivity
  have h13 : 0 ≤ (u:ℝ)^3 := by positivity
  calc 16*(u*X)^3*16^7 = 2^32*(u:ℝ)^3*X^3 := by ring
    _ ≤ (2^64*(u:ℝ))^3*X^3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ h13
      norm_num
    _ ≤ X^3*X^3 := mul_le_mul_of_nonneg_right h11 (by positivity)
    _ = X^6*1 := by ring
    _ ≤ X^6*X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = X^7 := by ring

lemma total_le (p : Param n k u m a J) :
    (n.choose k : ℝ) * (2 * cost n k u J) ≤ (2:ℝ)^(-(1 - 4/(u:ℝ))*n*k) := by
  have hu := p.hu
  have huR : (16:ℝ) ≤ u := by exact_mod_cast hu
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast p.hk
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by have := p.hn; omega)
  have hn1 : (1:ℝ) ≤ n := hk1.trans hkn
  have hJn : (J:ℝ) ≤ n := by exact_mod_cast (Nat.le_mul_of_pos_right J p.hk).trans p.J_le
  have hq : (0:ℝ) ≤ 1/u := by positivity
  have hmean : 1 + 1/(2*(u:ℝ)) ≤ (2:ℝ)^(1/(u:ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hl : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have e : 1/(2*(u:ℝ)) = 1/2*(1/u) := by field_simp
    rw [e]
    linarith [mul_le_mul_of_nonneg_right hl hq, Real.add_one_le_exp (Real.log 2*(1/(u:ℝ)))]
  have hcount : (n.choose k : ℝ) * (2 * ((k+1 : ℝ) * (J+1 : ℝ)^k)) ≤ (16*(n:ℝ)^3)^k := by
    have hc : (n.choose k : ℝ) ≤ (n:ℝ)^k := by exact_mod_cast Nat.choose_le_pow n k
    have hh : 2*(k+1:ℝ) ≤ (8*(n:ℝ))^k :=
      (by linarith : 2*(k+1:ℝ) ≤ 8*(n:ℝ)).trans
        (le_self_pow₀ (by linarith) (Nat.ne_of_gt p.hk))
    calc (n.choose k : ℝ) * (2 * ((k+1 : ℝ) * (J+1 : ℝ)^k)) ≤
        (n:ℝ)^k * (2 * ((k+1 : ℝ) * (J+1 : ℝ)^k)) := by gcongr
      _ = 2*(k+1:ℝ) * (n:ℝ)^k * (J+1 : ℝ)^k := by ring
      _ ≤ (8*(n:ℝ))^k * (n:ℝ)^k * (2*(n:ℝ))^k := by
          have h : (J+1:ℝ) ≤ 2*(n:ℝ) := by linarith
          gcongr
      _ = _ := by rw [← mul_pow, ← mul_pow]; ring_nf
  have hpoly := polynomial hu p.h64
  have hroom : (u:ℝ)*n ≤ u*((J:ℝ)*k) + 2*n := by exact_mod_cast p.room.2
  have hJk : (n:ℝ) - 2*(1/u*n) ≤ J*k := by
    have e : (u:ℝ)*(1/u*n) = n := by field_simp
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < u by linarith)
    rw [mul_sub, mul_left_comm (u:ℝ) 2, e]
    linarith
  have hsplit : (n.choose k : ℝ) * (2 * cost n k u J) =
      (n.choose k : ℝ) * (2 * ((k+1 : ℝ) * (J+1 : ℝ)^k)) * (1 + 1/(2*(u:ℝ)))^n / 2^(J*k*k) := by
    unfold cost; ring
  rw [hsplit, div_le_iff₀ (by positivity)]
  calc _ ≤ (((2:ℝ)^(1/(u:ℝ)))^n)^k * ((2:ℝ)^(1/(u:ℝ)))^n :=
        mul_le_mul (hcount.trans (pow_le_pow_left₀ (by positivity) hpoly k))
          (pow_le_pow_left₀ (by positivity) hmean n) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
        ← Real.rpow_natCast (2:ℝ) (J*k*k), ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have e : 4/(u:ℝ) = 4*(1/u) := by ring
      rw [e]
      have h1 := mul_le_mul_of_nonneg_right hJk (by linarith : (0:ℝ) ≤ k)
      have h2 := mul_le_mul_of_nonneg_left hk1 (by positivity : 0 ≤ 1/(u:ℝ)*n)
      linarith

/-- Matrices without a list from the collection. -/
theorem spare_le (hu : 16 ≤ u) (hv0 : 4 ≤ v) (hv : v ≤ u) (hk : 1 ≤ k)
    (hN : 2^64*u^2*v + k ≤ n) (hkN : 2^55*u*k ≤ n) :
    spare K u v n k ≤ (2:ℝ)^(-(1 - 4/(u:ℝ))*n*k) := by
  have h64 : 2^64*u^2 ≤ n :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < v)).trans ((Nat.le_add_right _ _).trans hN)
  have hsize : k + 2*(n/(8*u)) ≤ n := by
    have h1 : n/(8*u) ≤ n/128 := Nat.div_le_div_left (by omega) (by norm_num)
    have h2 : 16*k ≤ u*k := Nat.mul_le_mul_right k hu
    have e : 2^55*u*k = 2^55*(u*k) := by ring
    omega
  let p : Param n k u (n/(8*u)) (n - k - 2*(n/(8*u))) (((u-1)*n)/(u*k)) :=
    ⟨hu, hk, h64, hkN, rfl, by omega, rfl⟩
  exact (spare_choose K p hv0 hv ((Nat.le_add_right _ _).trans hN)).trans (total_le p)

end CorankFast
