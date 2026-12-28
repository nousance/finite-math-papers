module

public import Review.SymmBlockRankProof.Self

@[expose] public section

/-! # Three simultaneous restrictions on almost every pivot -/

noncomputable section
namespace FiniteMath.SymmBlockRank
open Finset Module Matrix FiniteMath.SymmCount
open scoped Classical

variable {s : ℕ}

/-- The symmetric boards. -/
def syms (s : ℕ) : Finset (Board s) := univ.filter fun U => ∀ i j, U i j = U j i

/-- All matrices over the alphabet. -/
def tables (s : ℕ) : Finset (Matrix (Fin s) (Fin s) ℚ) :=
  (Fintype.piFinset fun _ : Fin s => Fintype.piFinset fun _ : Fin s => alphabet).image Matrix.of

theorem mem_tables {G : Matrix (Fin s) (Fin s) ℚ} : G ∈ tables s ↔ ∀ i j, G i j ∈ alphabet := by
  constructor
  · intro h i j
    obtain ⟨g, hg, rfl⟩ := mem_image.1 h
    exact Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hg i) j
  · intro h
    exact mem_image.2 ⟨fun i j => G i j, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => h i j, rfl⟩

theorem rank_tables (hs : 1 ≤ s) (r : ℕ) :
    (((tables s).filter fun G => G.rank = r).card : ℝ) ≤ (2:ℝ)^(10*s*r:ℝ) := by
  have h := few_products hs r ((tables s).filter fun G => G.rank = r) fun G hG =>
    ⟨(mem_filter.1 hG).2.le, mem_tables.1 (mem_filter.1 hG).1⟩
  have h2 : (s^r * (9^s)^r)^2 ≤ 2^(10*s*r) := by
    calc (s^r * (9^s)^r)^2 ≤ ((2^s)^r * ((2^4)^s)^r)^2 := by
          gcongr
          · exact Nat.lt_two_pow_self.le
          · norm_num
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
  have h3 : ((2:ℝ)^(10*s*r:ℝ)) = ((2^(10*s*r) : ℕ) : ℝ) := by
    rw [show (10*s*r:ℝ) = ((10*s*r:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast]; push_cast; rfl
  rw [h3]; exact_mod_cast h.trans h2

theorem weight_sum (hs : 1 ≤ s) :
    ∑ G ∈ tables s, (2:ℝ)^(-(10*s*G.rank:ℝ)) ≤ s+1 := by
  have cov : ∀ G ∈ tables s, G.rank ∈ range (s+1) := fun G _ =>
    mem_range.2 (Nat.lt_succ_of_le (by simpa using rank_le_card_width G))
  rw [← sum_fiberwise_of_maps_to cov]
  calc _ ≤ ∑ _r ∈ range (s+1), (1:ℝ) := sum_le_sum fun r _ => by
        rw [sum_congr rfl fun G hG => by rw [(mem_filter.1 hG).2], sum_const, nsmul_eq_mul]
        calc _ ≤ (2:ℝ)^(10*s*r:ℝ) * (2:ℝ)^(-(10*s*r:ℝ)) := by gcongr; exact rank_tables hs r
          _ = 1 := by rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    _ = _ := by simp

abbrev Two (s : ℕ) := Matrix (Fin s) (Fin s) ℚ × Matrix (Fin s) (Fin s) ℚ

theorem union_bound (hs : 1 ≤ s) (N : ℝ) (bad : Frame s → Frame s → Board s → Prop)
    (key : Frame s → Frame s → Board s → Two s)
    (hk : ∀ f g U, (key f g U).1 ∈ tables s ∧ (key f g U).2 ∈ tables s)
    (hc : ∀ f g U₀, bad f g U₀ → ∀ 𝒰 : Finset (Board s), (∀ U ∈ 𝒰, ∀ i j, U i j = U j i) →
      (∀ U ∈ 𝒰, key f g U = key f g U₀) →
      (𝒰.card : ℝ) ≤ (2:ℝ)^(N - 10*s*(key f g U₀).1.rank - 10*s*(key f g U₀).2.rank)) :
    (((syms s).filter fun U => ∃ f g, bad f g U).card : ℝ) ≤ ((6*s:ℕ)^s:ℝ)^2 * (s+1)^2 * (2:ℝ)^N := by
  have one : ∀ f g, (((syms s).filter fun U => bad f g U).card : ℝ) ≤ (s+1)^2 * (2:ℝ)^N := by
    intro f g
    rw [card_eq_sum_card_fiberwise (f := key f g) (t := tables s ×ˢ tables s)
      (fun U _ => mem_coe.2 (mem_product.2 (hk f g U)))]
    push_cast
    calc _ ≤ ∑ P ∈ tables s ×ˢ tables s,
            (2:ℝ)^N * ((2:ℝ)^(-(10*s*P.1.rank:ℝ)) * (2:ℝ)^(-(10*s*P.2.rank:ℝ))) := sum_le_sum fun P _ => by
          rw [filter_filter]
          have hP : (((syms s).filter fun U => bad f g U ∧ key f g U = P).card : ℝ) ≤
              (2:ℝ)^(N - 10*s*P.1.rank - 10*s*P.2.rank) := by
            rcases ((syms s).filter fun U => bad f g U ∧ key f g U = P).eq_empty_or_nonempty with h0 | ⟨U₀, h0⟩
            · rw [h0, card_empty, Nat.cast_zero]; positivity
            obtain ⟨-, hbad, rfl⟩ := mem_filter.1 h0
            exact hc f g U₀ hbad _ (fun U hU => (mem_filter.1 (mem_filter.1 hU).1).2)
              (fun U hU => (mem_filter.1 hU).2.2)
          refine hP.trans (le_of_eq ?_)
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
      _ = (2:ℝ)^N * ((∑ G ∈ tables s, (2:ℝ)^(-(10*s*G.rank:ℝ))) * ∑ G ∈ tables s, (2:ℝ)^(-(10*s*G.rank:ℝ))) := by
          rw [← mul_sum, sum_product, sum_mul_sum]
      _ ≤ (2:ℝ)^N * ((s+1)*(s+1)) := by
          have := weight_sum hs
          have p : (0:ℝ) ≤ ∑ G ∈ tables s, (2:ℝ)^(-(10*s*G.rank:ℝ)) := sum_nonneg fun _ _ => by positivity
          gcongr
      _ = _ := by ring
  have cov : ((syms s).filter fun U => ∃ f g, bad f g U) ⊆
      (univ : Finset (Frame s × Frame s)).biUnion fun q => (syms s).filter fun U => bad q.1 q.2 U := by
    intro U hU
    obtain ⟨h1, f, g, h2⟩ := mem_filter.1 hU
    exact mem_biUnion.2 ⟨(f, g), mem_univ _, mem_filter.2 ⟨h1, h2⟩⟩
  calc _ ≤ ((∑ q : Frame s × Frame s, ((syms s).filter fun U => bad q.1 q.2 U).card : ℕ) : ℝ) :=
        Nat.cast_le.2 ((card_le_card cov).trans card_biUnion_le)
    _ ≤ ∑ _q : Frame s × Frame s, ((s:ℝ)+1)^2 * (2:ℝ)^N := by
        push_cast; exact sum_le_sum fun q _ => one q.1 q.2
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_prod, frame_card, nsmul_eq_mul]; push_cast; ring

/-- The dimension of the intersection of two frames. -/
def meet (f g : Frame s) : ℕ := finrank ℚ (space f ⊓ space g : Submodule ℚ (Fin s → ℚ))

def prod (f g : Frame s) (U : Board s) : Matrix (Fin s) (Fin s) ℚ := (mat f)ᵀ * rational U * mat g

/-- The restrictions of Appendix A.3, with error `w`. -/
def Restricted (w : ℝ) (U : Board s) : Prop := ∀ f g : Frame s,
  2*((inside f).card:ℝ)*(inside g).card - (meet f g:ℝ)^2 ≤ (s:ℝ)^2/4 + w + 20*s*(prod f g U).rank ∧
  ((inside f).card:ℝ)^2 + ((inside g).card:ℝ)^2 - (meet f g:ℝ)^2 ≤
    (s:ℝ)^2/4 + w + 20*s*((prod f f U).rank + (prod g g U).rank) ∧
  ((inside f).card:ℝ)^2 + ((hubs f).card:ℝ)^2/5 ≤ (s:ℝ)^2/4 + w + 20*s*(prod f f U).rank

theorem pairing_zero {f g : Frame s} {U U' : Board s} (h : prod f g U = prod f g U') :
    ∀ a ∈ space f, ∀ b ∈ space g, a ⬝ᵥ (rational U - rational U') *ᵥ b = 0 := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have : (mat f)ᵀ * (rational U - rational U') * mat g = 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; exact sub_eq_zero.2 h
  rw [mulVecLin_apply, mulVecLin_apply, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    this, zero_mulVec, dotProduct_zero]

theorem prod_tables (f g : Frame s) (U : Board s) : prod f g U ∈ tables s :=
  mem_tables.2 fun i j => product_mem f g U i j

theorem zero_tables : (0 : Matrix (Fin s) (Fin s) ℚ) ∈ tables s :=
  mem_tables.2 fun _ _ => mem_image.2 ⟨0, by simp, by simp⟩

theorem to_rpow {c k : ℕ} {y : ℝ} (h : c ≤ 2^k) (hk : (k:ℝ) ≤ y) : (c:ℝ) ≤ (2:ℝ)^y := by
  calc (c:ℝ) ≤ (2:ℝ)^(k:ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast h
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two hk

theorem three_cover {p q r t : Board s → Prop} [DecidablePred p] [DecidablePred q] [DecidablePred r]
    [DecidablePred t] (h : ∀ U, t U → p U ∨ q U ∨ r U) {S : Finset (Board s)} {X : ℝ}
    (hp : ((S.filter p).card : ℝ) ≤ X) (hq : ((S.filter q).card : ℝ) ≤ X) (hr : ((S.filter r).card : ℝ) ≤ X) :
    ((S.filter t).card : ℝ) ≤ 3 * X := by
  have cov : S.filter t ⊆ S.filter p ∪ (S.filter q ∪ S.filter r) := by
    intro U hU
    obtain ⟨h1, h2⟩ := mem_filter.1 hU
    rw [mem_union, mem_union]
    rcases h U h2 with h | h | h
    · exact Or.inl (mem_filter.2 ⟨h1, h⟩)
    · exact Or.inr (Or.inl (mem_filter.2 ⟨h1, h⟩))
    · exact Or.inr (Or.inr (mem_filter.2 ⟨h1, h⟩))
  have c := (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have c' : ((S.filter t).card : ℝ) ≤ (S.filter p).card + ((S.filter q).card + (S.filter r).card) := by exact_mod_cast c
  linarith

/-- Room for the logarithmic count. -/
def room (s : ℕ) (w : ℝ) : ℝ := 3*(s:ℝ)^2/8 + s - w/2

def BadA (w : ℝ) (f g : Frame s) (U : Board s) : Prop := ¬ (2*((inside f).card:ℝ)*(inside g).card - (meet f g:ℝ)^2 ≤
  (s:ℝ)^2/4 + w + 20*s*(prod f g U).rank)
def BadB (w : ℝ) (f g : Frame s) (U : Board s) : Prop := ¬ (((inside f).card:ℝ)^2 + ((inside g).card:ℝ)^2 - (meet f g:ℝ)^2 ≤
  (s:ℝ)^2/4 + w + 20*s*((prod f f U).rank + (prod g g U).rank))
def BadC (w : ℝ) (f _g : Frame s) (U : Board s) : Prop := ¬ (((inside f).card:ℝ)^2 + ((hubs f).card:ℝ)^2/5 ≤
  (s:ℝ)^2/4 + w + 20*s*(prod f f U).rank)

theorem badA_card (hs : 1 ≤ s) (w : ℝ) :
    (((syms s).filter fun U => ∃ f g, BadA w f g U).card : ℝ) ≤
      ((6*s:ℕ)^s:ℝ)^2 * (s+1)^2 * (2:ℝ)^(room s w) := by
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  exact union_bound hs (room s w) (BadA w) (fun f g U => (prod f g U, 0))
    (fun f g U => ⟨prod_tables f g U, zero_tables⟩) (by
      intro f g U₀ hbad 𝒰 hsym hkey
      obtain ⟨k, k1, k2⟩ := count_cross (space f) (space g) 𝒰
        hsym (fun U hU U' hU' => pairing_zero (congrArg Prod.fst ((hkey U hU).trans (hkey U' hU').symm)))
      refine to_rpow k1 ?_
      rw [space_finrank, space_finrank] at k2
      unfold BadA at hbad; push Not at hbad
      have k3 : 2*(k:ℝ) + 2*(((inside f).card:ℝ)*(inside g).card) ≤ (s:ℝ)^2+s+(meet f g:ℝ)^2 := by exact_mod_cast k2
      simp only [rank_zero, Nat.cast_zero, room]
      linarith)

theorem badB_card (hs : 1 ≤ s) (w : ℝ) :
    (((syms s).filter fun U => ∃ f g, BadB w f g U).card : ℝ) ≤
      ((6*s:ℕ)^s:ℝ)^2 * (s+1)^2 * (2:ℝ)^(room s w) := by
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  exact union_bound hs (room s w) (BadB w) (fun f g U => (prod f f U, prod g g U))
    (fun f g U => ⟨prod_tables f f U, prod_tables g g U⟩) (by
      intro f g U₀ hbad 𝒰 hsym hkey
      obtain ⟨k, k1, k2⟩ := count_self (space f) (space g) 𝒰
        hsym (fun U hU U' hU' => by
          have := (hkey U hU).trans (hkey U' hU').symm
          exact ⟨pairing_zero (congrArg Prod.fst this), pairing_zero (congrArg Prod.snd this)⟩)
      refine to_rpow k1 ?_
      rw [space_finrank, space_finrank] at k2
      unfold BadB at hbad; push Not at hbad
      have k3 : 2*(k:ℝ) + ((inside f).card:ℝ)^2+((inside g).card:ℝ)^2 ≤ (s:ℝ)^2+s+(meet f g:ℝ)^2 := by exact_mod_cast k2
      simp only [room]
      linarith)

theorem badC_card (hs : 1 ≤ s) (w : ℝ) :
    (((syms s).filter fun U => ∃ f g, BadC w f g U).card : ℝ) ≤
      ((6*s:ℕ)^s:ℝ)^2 * (s+1)^2 * (2:ℝ)^(room s w) := by
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  exact union_bound hs (room s w) (BadC w) (fun f _ U => (prod f f U, 0))
    (fun f _ U => ⟨prod_tables f f U, zero_tables⟩) (by
      intro f g U₀ hbad 𝒰 hsym hkey
      set v := (hubs f).card/2 with hv
      obtain ⟨m, k0, k1, k2⟩ := count_hubs f (prod f f U₀) 𝒰
        hsym
        (fun U hU => congrArg Prod.fst (hkey U hU)) v (by omega)
      unfold BadC at hbad; push Not at hbad
      have k3 : 2*(m:ℝ) + ((inside f).card:ℝ)^2 ≤ (s:ℝ)^2+s := by exact_mod_cast k2
      have hle : ((hubs f).card:ℝ) ≤ s := by
        have := card_le_univ (hubs f); rw [Fintype.card_fin] at this; exact_mod_cast this
      have v1 : ((hubs f).card:ℝ) ≤ 2*v+1 := by
        have : (hubs f).card ≤ 2*v+1 := by omega
        exact_mod_cast this
      have v0 : (0:ℝ) ≤ v := Nat.cast_nonneg v
      have h0 : (0:ℝ) ≤ (hubs f).card := Nat.cast_nonneg _
      have v2 : ((hubs f).card:ℝ)^2/4 - s/2 ≤ (v:ℝ)^2 := by
        rcases le_or_gt ((hubs f).card:ℝ) 1 with h | h
        · have h1 : (1:ℝ) ≤ s := by exact_mod_cast hs
          nlinarith
        · nlinarith
      have three : (3:ℝ) ≤ (2:ℝ)^(8/5:ℝ) := by
        have : (3:ℝ)^(5:ℕ) ≤ ((2:ℝ)^(8/5:ℝ))^(5:ℕ) := by
          rw [← Real.rpow_natCast ((2:ℝ)^(8/5:ℝ)), ← Real.rpow_mul two_pos.le,
            show (8/5:ℝ)*((5:ℕ):ℝ) = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
        exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).1 this
      calc _ ≤ ((2^(m-2*v^2) * 3^(v^2) : ℕ):ℝ) := Nat.cast_le.2 k1
        _ ≤ (2:ℝ)^((m:ℝ) - 2*(v:ℝ)^2) * (2:ℝ)^((8/5:ℝ)*(v:ℝ)^2) := by
            push_cast
            refine mul_le_mul (le_of_eq ?_) ?_ (by positivity) (by positivity)
            · rw [← Real.rpow_natCast, Nat.cast_sub k0]; push_cast; rfl
            · rw [Real.rpow_mul two_pos.le]
              rw [show ((v:ℝ)^2) = ((v^2:ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast]
              gcongr
        _ ≤ _ := by
            rw [← Real.rpow_add two_pos]
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            simp only [rank_zero, Nat.cast_zero, room]
            nlinarith)

theorem bad_of_not {w : ℝ} {U : Board s} (hU : ¬ Restricted w U) :
    (∃ f g, BadA w f g U) ∨ (∃ f g, BadB w f g U) ∨ ∃ f g, BadC w f g U := by
  unfold Restricted at hU
  rw [not_forall] at hU
  obtain ⟨f, hU⟩ := hU
  rw [not_forall] at hU
  obtain ⟨g, hU⟩ := hU
  by_cases h1 : BadA w f g U
  · exact Or.inl ⟨f, g, h1⟩
  by_cases h2 : BadB w f g U
  · exact Or.inr (Or.inl ⟨f, g, h2⟩)
  refine Or.inr (Or.inr ⟨f, g, fun h3 => ?_⟩)
  unfold BadA at h1
  unfold BadB at h2
  exact hU ⟨not_not.1 h1, not_not.1 h2, h3⟩

/-- Failing one of the restrictions. -/
def Fails (w : ℝ) (U : Board s) : Prop := ¬ Restricted w U

theorem few_bad (hs : 1 ≤ s) (w : ℝ) :
    (((syms s).filter fun U => Fails w U).card : ℝ) ≤
      3 * (((6*s:ℕ)^s:ℝ)^2 * (s+1)^2 * (2:ℝ)^(room s w)) :=
  three_cover (t := fun U => Fails w U) (fun U hU => bad_of_not hU) (badA_card hs w) (badB_card hs w) (badC_card hs w)

end FiniteMath.SymmBlockRank
