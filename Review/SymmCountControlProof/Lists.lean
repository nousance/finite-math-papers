module

public import Review.SymmCountControlProof.Pair
public import Review.SymmCountPivotProof.Greedy

@[expose] public section

/-! # Lists of labelled words -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

variable {Lab W : Type} [Fintype Lab] [Fintype W]

/-- Heavy choices at one label: few, because some later label sees a dense test table. -/
theorem heavy_card (r : Lab × W → Lab × W → Prop) (c : Lab) (η Z : ℝ) (h0 : 0 < η)
    (hp : ∀ (c' : Lab) (S T : Finset W), S.Nonempty → T.Nonempty →
      η/2 * (S.card * T.card) ≤ (((S ×ˢ T).filter fun q => r (c, q.1) (c', q.2)).card : ℝ) →
      (S.card : ℝ) * T.card ≤ Z) (hZ : 0 ≤ Z) (X : Finset (Lab × W)) :
    ((((X ∩ univ.filter fun a => a.1 = c).filter
      fun a => η * X.card < ((X.filter (r a)).card : ℝ)).card : ℝ))^2 ≤
      2*Fintype.card Lab/η * Z := by
  set H := (X ∩ univ.filter fun a => a.1 = c).filter
      fun a => η * X.card < ((X.filter (r a)).card : ℝ) with hH
  rcases H.eq_empty_or_nonempty with h | hne
  · rw [h]; simp; positivity
  have H1 : ∀ a ∈ H, a.1 = c := fun a ha =>
    (mem_filter.1 (mem_inter.1 (mem_filter.1 ha).1).2).2
  have H2 : ∀ a ∈ H, η * X.card < ((X.filter (r a)).card : ℝ) := fun a ha => (mem_filter.1 ha).2
  have HX : H ⊆ X := fun a ha => (mem_inter.1 (mem_filter.1 ha).1).1
  let S : Finset W := H.image Prod.snd
  have cS : S.card = H.card := card_image_of_injOn fun a ha b hb h =>
    Prod.ext ((H1 a ha).trans (H1 b hb).symm) h
  let T : Lab → Finset W := fun c' => (X.filter fun a => a.1 = c').image Prod.snd
  have cT : ∀ c', (T c').card = (X.filter fun a => a.1 = c').card := fun c' =>
    card_image_of_injOn fun a ha b hb h =>
      Prod.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) h
  have sT : ∑ c', ((T c').card : ℝ) = X.card := by
    simp only [cT]
    exact_mod_cast (card_eq_sum_card_fiberwise (f := Prod.fst) (s := X) (t := (univ : Finset Lab))
      (fun _ _ => mem_coe.2 (mem_univ _))).symm
  let N : Lab → ℕ := fun c' => ((S ×ˢ T c').filter fun q => r (c, q.1) (c', q.2)).card
  have sN : ∑ a ∈ H, ((X.filter (r a)).card : ℝ) ≤ ∑ c', (N c' : ℝ) := by
    have : ∑ a ∈ H, (X.filter (r a)).card ≤ ∑ c', N c' := by
      rw [← card_sigma, ← card_sigma]
      refine card_le_card_of_injOn (fun q => ⟨q.2.1, (q.1.2, q.2.2)⟩) ?_ ?_
      · rintro ⟨a, b⟩ hq
        obtain ⟨ha, hb⟩ := mem_sigma.1 (mem_coe.1 hq)
        obtain ⟨hb, hr⟩ := mem_filter.1 hb
        refine mem_coe.2 (mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_product.2
          ⟨mem_image_of_mem _ ha, mem_image.2 ⟨b, mem_filter.2 ⟨hb, rfl⟩, rfl⟩⟩, ?_⟩⟩)
        have : a = (c, a.2) := Prod.ext (H1 a ha) rfl
        change r (c, a.2) (b.1, b.2)
        rw [← this]; exact hr
      · rintro ⟨a, b⟩ hq ⟨a', b'⟩ hq' h
        obtain ⟨ha, hb⟩ := mem_sigma.1 (mem_coe.1 hq)
        obtain ⟨ha', hb'⟩ := mem_sigma.1 (mem_coe.1 hq')
        simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
        have e1 : a = a' := Prod.ext ((H1 a ha).trans (H1 a' ha').symm) h.2.1
        have e2 : b = b' := Prod.ext h.1 h.2.2
        subst e1; subst e2; rfl
    exact_mod_cast this
  have h1 : (0:ℝ) < H.card := by exact_mod_cast hne.card_pos
  have L0 : (0:ℝ) < Fintype.card Lab := by
    have : Nonempty Lab := ⟨c⟩
    exact_mod_cast Fintype.card_pos
  have big : η * X.card * H.card < ∑ c', (N c' : ℝ) := by
    refine lt_of_lt_of_le ?_ sN
    calc η * X.card * H.card = ∑ _a ∈ H, η * (X.card : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ < _ := sum_lt_sum_of_nonempty hne H2
  obtain ⟨c', g1, g2⟩ : ∃ c', η/2 * (H.card * (T c').card) < N c' ∧
      η * X.card * H.card / (2*Fintype.card Lab) < N c' := by
    by_contra hcon
    push Not at hcon
    have : ∑ c', (N c' : ℝ) ≤ ∑ c' : Lab, (η/2 * (H.card * (T c').card) +
        η * X.card * H.card / (2*Fintype.card Lab)) := by
      refine sum_le_sum fun c' _ => ?_
      have p1 : 0 ≤ η/2 * (H.card * (T c').card : ℝ) := by positivity
      have p2 : 0 ≤ η * X.card * H.card / (2*Fintype.card Lab) := by positivity
      by_cases h : η/2 * (H.card * (T c').card : ℝ) < N c'
      · linarith [hcon c' h]
      · linarith [not_lt.1 h]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sT, sum_const, card_univ, nsmul_eq_mul] at this
    have e : (Fintype.card Lab : ℝ) * (η * X.card * H.card / (2*Fintype.card Lab)) =
        η * X.card * H.card / 2 := by field_simp
    rw [e] at this
    linarith
  have nT : (T c').Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : N c' = 0 := by simp only [N, h, product_empty, filter_empty, card_empty]
    rw [this, Nat.cast_zero] at g1
    exact absurd g1 (not_lt.2 (by positivity))
  have key := hp c' S (T c') (hne.image _) nT (by rw [cS]; exact g1.le)
  have Nle : (N c' : ℝ) ≤ S.card * (T c').card := by
    have := card_filter_le (S ×ˢ T c') (fun q => r (c, q.1) (c', q.2))
    rw [card_product] at this; exact_mod_cast this
  have h2 : η * X.card * H.card / (2*Fintype.card Lab) ≤ Z := g2.le.trans (Nle.trans key)
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 : (H.card : ℝ) ≤ X.card := by exact_mod_cast card_le_card HX
  rw [div_mul_eq_mul_div, le_div_iff₀ h0]
  calc (H.card : ℝ)^2 * η = η * H.card * H.card := by ring
    _ ≤ η * X.card * H.card := by gcongr
    _ ≤ _ := h2
    _ = _ := by ring

theorem mem_chains {α : Type} [Fintype α] (r : α → α → Prop) (R : ℕ) (P : Fin R → Finset α)
    (X : Finset α) (z : Fin R → α) : z ∈ chains r R P X ↔
      (∀ i, z i ∈ X ∧ z i ∈ P i) ∧ ∀ i j, i < j → r (z i) (z j) := by
  simp only [chains, mem_filter, mem_univ, true_and]

/-- Families of words on ordered labels, with every earlier-to-later test required. -/
theorem family_card {s : ℕ} (hs : 1 ≤ s) (T : Finset (Fin s)) (r : Fin s × W → Fin s × W → Prop)
    (η Z : ℝ) (h0 : 0 < η) (h1 : η ≤ 1) (hZ : 1 ≤ Z)
    (hp : ∀ (c c' : Fin s) (S T : Finset W), S.Nonempty → T.Nonempty →
      η/2 * (S.card * T.card) ≤ (((S ×ˢ T).filter fun q => r (c, q.1) (c', q.2)).card : ℝ) →
      (S.card : ℝ) * T.card ≤ Z) (l : ℕ) (hl : (s:ℝ) * Fintype.card W * η^l < 1) (hW : 1 ≤ Fintype.card W) :
    (((univ : Finset (↥T → W)).filter fun x =>
      ∀ c c' : ↥T, c.1 < c'.1 → r (c.1, x c) (c'.1, x c')).card : ℝ) ≤
      2^T.card * (Real.sqrt (2*s/η*Z))^T.card * (Fintype.card W : ℝ)^l := by
  let e := T.orderIsoOfFin rfl
  let P : Fin T.card → Finset (Fin s × W) := fun i => univ.filter fun a => a.1 = (e i).1
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have q1 : 1 ≤ 2*s/η*Z := by
    have : 1 ≤ 2*s/η := by rw [le_div_iff₀ h0]; linarith
    nlinarith
  set h : ℕ := ⌊Real.sqrt (2*s/η*Z)⌋₊ with hh
  have hh1 : 1 ≤ h := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_sqrt.2 q1)
  have cP : ∀ i, (P i).card ≤ Fintype.card W := by
    intro i
    refine card_le_card_of_injOn (t := (univ : Finset W)) Prod.snd (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    intro a ha b hb hab
    exact Prod.ext ((mem_filter.1 (mem_coe.1 ha)).2.trans (mem_filter.1 (mem_coe.1 hb)).2.symm) hab
  have H := chains_card_le r η h0 (Fintype.card W) h hW hh1 T.card P cP (fun i X => by
    refine Nat.le_floor (Real.le_sqrt_of_sq_le ?_)
    have := heavy_card r (e i).1 η Z h0 (hp (e i).1) (by linarith) X
    rw [Fintype.card_fin] at this
    convert this) univ l (by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]; push_cast; exact hl)
  have inj : ((univ : Finset (↥T → W)).filter fun x =>
      ∀ c c' : ↥T, c.1 < c'.1 → r (c.1, x c) (c'.1, x c')).card ≤ (chains r T.card P univ).card := by
    refine card_le_card_of_injOn (fun x i => ((e i).1, x (e i))) ?_ ?_
    · intro x hx
      have hx := (mem_filter.1 (mem_coe.1 hx)).2
      refine mem_coe.2 ((mem_chains _ _ _ _ _).2 ⟨fun i => ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, rfl⟩⟩,
        fun i j hij => hx _ _ ?_⟩)
      exact e.strictMono hij
    · intro x _ y _ hxy
      funext c
      have := congrFun hxy (e.symm c)
      simpa using congrArg Prod.snd this
  calc _ ≤ ((2 ^ T.card * h ^ T.card * Fintype.card W ^ l : ℕ) : ℝ) := by exact_mod_cast inj.trans H
    _ ≤ _ := by
      push_cast
      have : (h:ℝ) ≤ Real.sqrt (2*s/η*Z) := Nat.floor_le (Real.sqrt_nonneg _)
      gcongr

end FiniteMath.SymmCount
