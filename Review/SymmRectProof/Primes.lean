module

public import Review.SymmRectProof.Common

@[expose] public section

/-! # The common rectangle -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmRect
open FiniteMath.SymmCount FiniteMath.SymmPrime Finset Module Filter
open scoped Classical

theorem mem_filter_any {α : Type} {P : α → Prop} (inst : DecidablePred P) {s : Finset α} {a : α} :
    a ∈ @Finset.filter α P inst s ↔ a ∈ s ∧ P a := mem_filter

theorem T_pow_div (k : ℕ) : Tendsto (fun s : ℕ => (T s)^k / s) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x)^k / x) atTop (nhds 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun s : ℕ => (s:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h3 := (h1.comp h2).const_mul (3 * (1/Real.log 2)^k)
  rw [mul_zero] at h3
  refine squeeze_zero' (Eventually.of_forall fun s => ?_) ?_ h3
  · have := T_ge s; positivity
  · filter_upwards [eventually_ge_atTop 1] with s hs
    have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
    have : T s = Real.log (s+2) * (1/Real.log 2) := by unfold T Real.logb; ring
    have l0 : 0 ≤ Real.log ((s:ℝ)+2) := Real.log_nonneg (by linarith)
    have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [Function.comp]
    rw [this, mul_pow]
    rw [div_le_iff₀ (by linarith)]
    have e : 3*(1/Real.log 2)^k * (Real.log ((s:ℝ)+2)^k/(s+2)) * s =
      Real.log ((s:ℝ)+2)^k * (1/Real.log 2)^k * (3*s/(s+2)) := by ring
    rw [e]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [le_div_iff₀ (by linarith)]; linarith

theorem primeLoss_small (A₀ A : ℝ) (c : ℕ) :
    Tendsto (fun s : ℕ => primeLoss A₀ A c s / s) atTop (nhds 0) := by
  have t7 : ∀ k : ℕ, k ≠ 0 → Tendsto (fun s : ℕ => 1/(T s)^k) atTop (nhds 0) := fun k hk => by
    simp only [one_div]
    exact ((tendsto_pow_atTop hk).comp T_tendsto).inv_tendsto_atTop
  have s1 : Tendsto (fun s : ℕ => (T s)^0/(s:ℝ)) atTop (nhds 0) := T_pow_div 0
  have key := (((t7 7 (by norm_num)).const_mul (A*A₀)).add (s1.const_mul A)).add
    ((((t7 4 (by norm_num)).add ((t7 12 (by norm_num)).const_mul 2)).mul (s1.const_add 1)).add
    ((T_pow_div (8+c)).add ((T_pow_div c).const_mul 2)))
  have z : A*A₀*0 + A*0 + ((0+2*0)*(1+0) + (0+2*0)) = 0 := by ring
  rw [z] at key
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have s1 : (0:ℝ) < s := by exact_mod_cast hs
  have t0 : 0 < T s := by linarith [T_ge s]
  unfold primeLoss
  field_simp
  ring

/-- All primes of a list, one after the other. -/
theorem primes_step (δ η A₀ : ℝ) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (η0 : 0 < η) (hη : η < δ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 4/δ < p ∧ ∃ C, FiniteMath.SymmCount.FreimanRuzsa p C) :
    ∃ (W : ℕ → ℝ) (t₀ : ℝ), Tendsto (fun s : ℕ => W s / s) atTop (nhds 0) ∧
      ∀ s : ℕ, t₀ ≤ T s → ∀ (n : ℕ), n ≤ s →
      ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Fin n → ℤ) (g : Y → Fin n → ℤ)
      (U : Matrix (Fin n) (Fin n) ℤ), U.det ≠ 0 → Real.logb 2 |(U.det:ℝ)| ≤ A₀*s*T s →
      ∀ (c' : ℤ) (E : Finset (X × Y)), (∀ q ∈ E, form U (f q.1) (g q.2) = c') →
      ∀ (S : Finset X) (R : Finset Y), S.Nonempty → R.Nonempty → ∀ a : ℝ, δ/2 + P.card*η ≤ a →
      SymmCount.Dense E a S R →
      ∃ S' ⊆ S, ∃ R' ⊆ R, S'.Nonempty ∧ R'.Nonempty ∧
        (2:ℝ)^(-(W s)) * S.card ≤ S'.card ∧ (2:ℝ)^(-(W s)) * R.card ≤ R'.card ∧
        (∀ p ∈ P, ∀ x ∈ S', ∀ y ∈ R', Divisible p (form U (f x) (g y) - c')) ∧
        SymmCount.Dense E (a - P.card*η) S' R' := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, 0, by simp, ?_⟩
    intro s _ n _ X Y _ _ f g U _ _ c' E _ S R hS hR a _ hd
    exact ⟨S, subset_rfl, R, subset_rfl, hS, hR, by simp, by simp, by simp, by simpa using hd⟩
  | insert p P hp ih =>
    obtain ⟨W, t₀, hW, H⟩ := ih fun q hq => hP q (mem_insert_of_mem hq)
    obtain ⟨h1, h2, C, h3⟩ := hP p (mem_insert_self _ _)
    have : Fact p.Prime := ⟨h1⟩
    obtain ⟨A, c, t₁, A0, G⟩ := prime_step p C h3 δ η A₀ δ0 δ1 h2 η0 hη
    refine ⟨fun s => W s + primeLoss A₀ A c s, max t₀ t₁, ?_, ?_⟩
    · have := hW.add (primeLoss_small A₀ A c)
      rw [add_zero] at this
      exact this.congr fun s => (add_div _ _ _).symm
    intro s hs n hn X Y _ _ f g U hU hdet c' E hE S R hS hR a ha hd
    rw [card_insert_of_notMem hp] at ha ⊢
    push_cast at ha ⊢
    obtain ⟨S₁, hS₁, R₁, hR₁, nS, nR, a1, a2, a3, a4⟩ := H s ((le_max_left _ _).trans hs) n hn X Y f g
      U hU hdet c' E hE S R hS hR a (by linarith) hd
    obtain ⟨S₂, hS₂, R₂, hR₂, mS, mR, b1, b2, b3, b4⟩ := G s ((le_max_right _ _).trans hs) n hn X Y f g
      U hU hdet c' E hE S₁ R₁ nS nR (a - P.card*η) (by linarith) a4
    have e : (2:ℝ)^(-(W s + primeLoss A₀ A c s)) = (2:ℝ)^(-(primeLoss A₀ A c s)) * (2:ℝ)^(-(W s)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    refine ⟨S₂, hS₂.trans hS₁, R₂, hR₂.trans hR₁, mS, mR, ?_, ?_, ?_, b4.mono (by linarith)⟩
    · rw [e, mul_assoc]; exact le_trans (by gcongr) b1
    · rw [e, mul_assoc]; exact le_trans (by gcongr) b2
    · intro q hq x hx y hy
      rcases mem_insert.1 hq with rfl | hq
      · exact b3 x hx y hy
      · exact a3 q hq x (hS₂ hx) y (hR₂ hy)

theorem common (δ A₀ : ℝ) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (hA : 0 < A₀) (P : Finset ℕ) (hP0 : P.Nonempty)
    (hP : ∀ p ∈ P, p.Prime ∧ 4/δ < p ∧ ∃ C, FiniteMath.SymmCount.FreimanRuzsa p C) :
    ∃ W : ℕ → ℝ, Tendsto (fun s : ℕ => W s / s) atTop (nhds 0) ∧
      ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℤ), U.det ≠ 0 →
      Real.logb 2 |(U.det:ℝ)| ≤ A₀*n*Real.logb 2 (n+2) →
      ∀ (c : ℤ) (X Y : Finset (Fin n → ℤ)), X.Nonempty → Y.Nonempty →
      δ * (X.card * Y.card) ≤ ((X ×ˢ Y).filter fun q => form U q.1 q.2 = c).card →
      ∃ X' ⊆ X, ∃ Y' ⊆ Y, X'.Nonempty ∧ Y'.Nonempty ∧
        (2:ℝ)^(-(W n)) * X.card ≤ X'.card ∧ (2:ℝ)^(-(W n)) * Y.card ≤ Y'.card ∧
        δ/2 * (X'.card * Y'.card) ≤ ((X' ×ˢ Y').filter fun q => form U q.1 q.2 = c).card ∧
        ∀ p ∈ P, ∀ x ∈ X', ∀ y ∈ Y', Divisible p (form U x y - c) := by
  have m0 : (0:ℝ) < P.card := by exact_mod_cast hP0.card_pos
  have m1 : (1:ℝ) ≤ P.card := by exact_mod_cast hP0.card_pos
  have hη : δ/(2*P.card) < δ := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨W, t₀, hW, H⟩ := primes_step δ (δ/(2*P.card)) A₀ δ0 δ1 (by positivity) hη P hP
  obtain ⟨s₀, hs₀⟩ := (T_tendsto.eventually_ge_atTop t₀).exists
  refine ⟨fun n => W (max n s₀), hW.congr' ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop s₀] with n hn; rw [max_eq_left hn]
  intro n U hU hdet c X Y hX hY hd
  have hm : (n:ℝ) ≤ ((max n s₀ : ℕ):ℝ) := by exact_mod_cast le_max_left _ _
  have eη : (P.card:ℝ) * (δ/(2*P.card)) = δ/2 := by field_simp
  obtain ⟨S, -, R, -, hS, hR, h1, h2, h3, h4⟩ := H (max n s₀) (hs₀.trans (T_mono (le_max_right _ _))) n
    (le_max_left _ _) X Y Subtype.val Subtype.val U hU (hdet.trans (by
      have := T_mono (le_max_left n s₀)
      have h0 := T_ge n
      change A₀*n*T n ≤ _
      gcongr)) c (univ.filter fun q : X × Y => form U q.1.1 q.2.1 = c)
    (fun q hq => (mem_filter.1 hq).2) univ univ (univ_nonempty_iff.2 hX.to_subtype)
    (univ_nonempty_iff.2 hY.to_subtype) δ (by rw [eη]; linarith) (dense_univ _ _ (by
      rw [Fintype.card_coe, Fintype.card_coe]
      refine hd.trans ?_
      refine Nat.cast_le.2 (card_le_card_of_surjOn (fun q : X × Y => (q.1.1, q.2.1)) ?_)
      rintro ⟨x, y⟩ hq
      obtain ⟨hq, e⟩ := mem_filter.1 (mem_coe.1 hq)
      obtain ⟨hx, hy⟩ := mem_product.1 hq
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), mem_coe.2 (mem_filter.2 ⟨mem_univ _, e⟩), rfl⟩))
  rw [card_univ, Fintype.card_coe] at h1 h2
  refine ⟨S.map (Function.Embedding.subtype _), ?_, R.map (Function.Embedding.subtype _), ?_,
    hS.map, hR.map, by rwa [card_map], by rwa [card_map], ?_, ?_⟩
  · intro x hx; obtain ⟨x, _, rfl⟩ := mem_map.1 hx; exact x.2
  · intro x hx; obtain ⟨x, _, rfl⟩ := mem_map.1 hx; exact x.2
  · rw [card_map, card_map]
    rw [eη] at h4
    unfold SymmCount.Dense at h4
    refine le_trans (le_of_eq (by ring)) (h4.trans ?_)
    refine Nat.cast_le.2 (card_le_card_of_injOn (fun q : X × Y => (q.1.1, q.2.1)) ?_ ?_)
    · intro q hq
      obtain ⟨h5, h6, h7⟩ := (mem_filter_any _).1 (mem_coe.1 hq)
      exact mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_map.2 ⟨_, h6, rfl⟩, mem_map.2 ⟨_, h7, rfl⟩⟩,
        (mem_filter.1 h5).2⟩)
    · intro a _ b _ h
      exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
  · intro p hp x hx y hy
    obtain ⟨x, hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := mem_map.1 hy
    exact h3 p hp x hx' y hy'

end FiniteMath.SymmRect
