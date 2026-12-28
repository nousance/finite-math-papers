module

public import Review.SymmCountCharacterProof.Sample

@[expose] public section

/-! # Spread pieces

A piece of largest `log |P| - log_p |H| / K` is spread in its coset. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

variable {X V : Type} [AddCommGroup V] [Fintype V]

theorem labelLaw_sum {I G : Type} [Fintype I] (a : I → G) (P : I → ℝ) (T : Finset G) :
    ∑ y ∈ T, labelLaw a P y = ∑ i ∈ univ.filter (fun i => a i ∈ T), P i := by
  unfold labelLaw
  rw [← sum_biUnion]
  · refine sum_congr ?_ fun _ _ => rfl
    ext i; simp
  · intro x _ y _ hxy
    refine disjoint_left.2 fun i h1 h2 => hxy ?_
    exact (mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2

theorem labelLaw_mass {I G : Type} [Fintype I] (a : I → G) (w : ℝ) (T : Finset G) :
    ∃ N : Finset I, (∀ i, i ∈ N ↔ a i ∈ T) ∧ ∑ y ∈ T, labelLaw a (fun _ => w) y = N.card * w :=
  ⟨univ.filter fun i => a i ∈ T, fun i => by simp, by rw [labelLaw_sum, sum_const, nsmul_eq_mul]⟩

theorem spread_piece (p : ℕ) [Fact p.Prime] (K : ℝ) (hK : 0 < K) (f : X → V) (S : Finset X)
    (hS : S.Nonempty) :
    ∃ P ⊆ S, P.Nonempty ∧ (S.card : ℝ) * (2:ℝ)^(-(Real.logb p (Fintype.card V)) / K) ≤ P.card ∧
      ∃ (H : AddSubgroup V) (c : V) (hc : ∀ x ∈ P, f x - c ∈ H),
        SpreadMod p K (labelLaw (fun x : P => (⟨f x.1 - c, hc x.1 x.2⟩ : H))
          (fun _ => (1:ℝ) / P.card)) := by
  have p1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let Φ : Finset X × AddSubgroup V → ℝ := fun q =>
    (q.1.card : ℝ) * (2:ℝ)^(-(Real.logb p (Nat.card q.2)) / K)
  let A : Finset (Finset X × AddSubgroup V) := (S.powerset ×ˢ univ).filter fun q =>
    q.1.Nonempty ∧ ∃ c, ∀ x ∈ q.1, f x - c ∈ q.2
  have h0 : (S, ⊤) ∈ A := mem_filter.2 ⟨mem_product.2 ⟨mem_powerset_self S, mem_univ _⟩, hS, 0,
    fun _ _ => AddSubgroup.mem_top _⟩
  obtain ⟨⟨P, H⟩, hPA, hmax⟩ := exists_max_image A Φ ⟨_, h0⟩
  obtain ⟨hP, hne, c, hc⟩ := mem_filter.1 hPA
  have hPS := mem_powerset.1 (mem_product.1 hP).1
  have P0 : (0:ℝ) < P.card := by exact_mod_cast hne.card_pos
  have hH1 : (1:ℝ) ≤ Nat.card H := by exact_mod_cast Nat.card_pos
  refine ⟨P, hPS, hne, ?_, H, c, hc, ?_⟩
  · have := hmax _ h0
    simp only [Φ, AddSubgroup.card_top, Nat.card_eq_fintype_card (α := V)] at this
    refine this.trans (mul_le_of_le_one_right P0.le ?_)
    refine Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Real.logb_nonneg p1 hH1)) hK.le
  · intro H' _ z
    let P' : Finset X := P.filter fun x => ∃ h : f x - c ∈ H, (⟨f x - c, h⟩ : H) - z ∈ H'
    have e : ∑ y ∈ univ.filter (fun y => y - z ∈ H'),
        labelLaw (fun x : P => (⟨f x.1 - c, hc x.1 x.2⟩ : H)) (fun _ => (1:ℝ) / P.card) y =
        P'.card / P.card := by
      obtain ⟨N, hN, e⟩ := labelLaw_mass (fun x : P => (⟨f x.1 - c, hc x.1 x.2⟩ : H))
        ((1:ℝ) / P.card) (univ.filter (fun y => y - z ∈ H'))
      rw [e, mul_one_div]
      congr 2
      refine card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro x hx
        exact mem_filter.2 ⟨x.2, hc x.1 x.2, (mem_filter.1 ((hN x).1 hx)).2⟩
      · intro x hx
        obtain ⟨hx, h, h'⟩ := mem_filter.1 hx
        exact ⟨⟨x, hx⟩, (hN _).2 (mem_filter.2 ⟨mem_univ _, h'⟩), rfl⟩
    rw [e, div_le_iff₀ P0]
    rcases P'.eq_empty_or_nonempty with h | h
    · rw [h, card_empty, Nat.cast_zero]; positivity
    · let H₁ : AddSubgroup V := H'.map H.subtype
      have hA : (P', H₁) ∈ A := by
        refine mem_filter.2 ⟨mem_product.2 ⟨mem_powerset.2 ((filter_subset _ _).trans hPS),
          mem_univ _⟩, h, c + z, fun x hx => ?_⟩
        obtain ⟨_, h1, h2⟩ := mem_filter.1 hx
        exact ⟨_, h2, by simp [sub_sub]⟩
      have := hmax _ hA
      have c1 : Nat.card H₁ = Nat.card H' :=
        Nat.card_congr (H'.equivMapOfInjective _ Subtype.val_injective).symm.toEquiv
      have c2 : (Nat.card H' : ℝ) * H'.index = Nat.card H := by exact_mod_cast H'.card_mul_index
      have hH'1 : (0:ℝ) < Nat.card H' := by exact_mod_cast Nat.card_pos
      have hi : (0:ℝ) < H'.index := by exact_mod_cast Nat.pos_of_ne_zero H'.index_ne_zero_of_finite
      simp only [Φ, c1] at this
      rw [← c2, Real.logb_mul hH'1.ne' hi.ne', neg_add, add_div, Real.rpow_add two_pos,
        ← mul_assoc, mul_right_comm] at this
      have hh := le_of_mul_le_mul_right this (Real.rpow_pos_of_pos two_pos _)
      rw [mul_comm]; exact hh

/-- Averaging over pieces: some large good piece keeps the average up to `b`. -/
theorem pick_piece (good : Finset X → Prop) (S : Finset X) (hS : S.Nonempty) (w : X → ℝ)
    (h1 : ∀ x, w x ≤ 1) (a b : ℝ) (ha : a * S.card ≤ ∑ x ∈ S, w x) (hab : b ≤ a)
    (h : ∀ T ⊆ S, b * S.card ≤ T.card → ∃ P ⊆ T, P.Nonempty ∧ good P) :
    ∃ P ⊆ S, P.Nonempty ∧ good P ∧ (a-b) * P.card ≤ ∑ x ∈ P, w x := by
  by_contra hcon
  push Not at hcon
  let A : Finset (Finset X) := S.powerset.filter fun T =>
    ∑ x ∈ S \ T, w x ≤ (a-b) * (S \ T).card
  obtain ⟨T, hT, hmin⟩ := exists_min_image A card
    ⟨S, mem_filter.2 ⟨mem_powerset_self S, by simp⟩⟩
  obtain ⟨hTS, hT⟩ := mem_filter.1 hT
  rw [mem_powerset] at hTS
  have s0 : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  rcases lt_or_ge (T.card : ℝ) (b * S.card) with hlt | hge
  · have e1 : ∑ x ∈ S, w x = ∑ x ∈ S \ T, w x + ∑ x ∈ T, w x := (sum_sdiff hTS).symm
    have e2 : ∑ x ∈ T, w x ≤ T.card := by
      calc _ ≤ ∑ _x ∈ T, (1:ℝ) := sum_le_sum fun x _ => h1 x
        _ = _ := by simp
    have e3 : ((S \ T).card : ℝ) ≤ S.card := by exact_mod_cast card_le_card sdiff_subset
    have := mul_le_mul_of_nonneg_left e3 (sub_nonneg.2 hab)
    nlinarith
  · obtain ⟨P, hP, hne, hg⟩ := h T hTS hge
    have h2 := hcon P (hP.trans hTS) hne hg
    have e : S \ (T \ P) = (S \ T) ∪ P := by
      ext x; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h1, h2⟩; by_cases hx : x ∈ T
        · right; by_contra h3; exact h2 ⟨hx, h3⟩
        · exact Or.inl ⟨h1, hx⟩
      · rintro (⟨h1, h2⟩ | h1)
        · exact ⟨h1, fun h => h2 h.1⟩
        · exact ⟨hTS (hP h1), fun h => h.2 h1⟩
    have dj : Disjoint (S \ T) P := disjoint_left.2 fun x h1 h2 => (mem_sdiff.1 h1).2 (hP h2)
    have hA : T \ P ∈ A := by
      refine mem_filter.2 ⟨mem_powerset.2 (sdiff_subset.trans hTS), ?_⟩
      rw [e, sum_union dj, card_union_of_disjoint dj]
      push_cast; linarith
    have := hmin _ hA
    have h3 := card_lt_card (sdiff_ssubset hP hne)
    omega

end FiniteMath.SymmCount
