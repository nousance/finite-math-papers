module

public import Review.SymmWeightProof.Dense

@[expose] public section

/-! # Weighted greedy counts of lists of labelled words -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmWeight
open Finset FiniteMath.SymmCount
open scoped Classical

variable {α : Type} [Fintype α]

/-- The total weight of a set of lists. -/
def listMass (ω : α → ℝ) {R : ℕ} (C : Finset (Fin R → α)) : ℝ := ∑ z ∈ C, ∏ i, ω (z i)

theorem chains_free {ω : α → ℝ} (h0 : ∀ x, 0 ≤ ω x) (r : α → α → Prop) (R : ℕ)
    (P : Fin R → Finset α) (X : Finset α) (hX : mass ω X ≤ 1) :
    listMass ω (chains r R P X) ≤ 1 := by
  have h : listMass ω (chains r R P X) ≤ ∑ z ∈ Fintype.piFinset fun _ : Fin R => X, ∏ i, ω (z i) := by
    refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => Finset.prod_nonneg fun i _ => h0 _
    exact Fintype.mem_piFinset.2 fun i => ((mem_filter.1 hz).2.1 i).1
  refine h.trans ?_
  rw [← prod_univ_sum (fun _ : Fin R => X) (fun _ x => ω x)]
  exact prod_le_one₀ (fun i _ => mass_nonneg h0 X) fun i _ => hX

theorem chains_mass_succ {ω : α → ℝ} (h0 : ∀ x, 0 ≤ ω x) (r : α → α → Prop) (R : ℕ)
    (P : Fin (R+1) → Finset α) (X : Finset α) :
    listMass ω (chains r (R+1) P X) ≤
      ∑ a ∈ X ∩ P 0, ω a * listMass ω (chains r R (fun i => P i.succ) (X.filter (r a))) := by
  unfold listMass
  simp only [mul_sum]
  rw [← sum_sigma (X ∩ P 0) (fun a => chains r R (fun i => P i.succ) (X.filter (r a)))
    (fun q => ω q.1 * ∏ i, ω (q.2 i))]
  have inj : Set.InjOn (fun z : Fin (R+1) → α => (⟨z 0, fun i => z i.succ⟩ : (_ : α) × (Fin R → α)))
      (chains r (R+1) P X) := by
    intro z _ w _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    funext i
    exact Fin.cases h.1 (fun j => congrFun h.2 j) i
  calc ∑ z ∈ chains r (R+1) P X, ∏ i, ω (z i)
      = ∑ q ∈ (chains r (R+1) P X).image fun z => (⟨z 0, fun i => z i.succ⟩ : (_ : α) × (Fin R → α)),
        ω q.1 * ∏ i, ω (q.2 i) := by
          rw [sum_image inj]
          exact sum_congr rfl fun z _ => Fin.prod_univ_succ _
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ =>
        mul_nonneg (h0 _) (Finset.prod_nonneg fun i _ => h0 _)
      intro q hq
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hq
      simp only [chains, mem_filter, mem_univ, true_and] at hz
      simp only [mem_sigma, mem_inter, chains, mem_filter, mem_univ, true_and]
      exact ⟨hz.1 0, fun i => ⟨⟨(hz.1 _).1, hz.2 _ _ (Fin.succ_pos i)⟩, (hz.1 _).2⟩,
        fun i j h => hz.2 _ _ (Fin.succ_lt_succ_iff.2 h)⟩

/-- The greedy count with weights. Heavy choices at one step weigh at most `h`. Each light
choice divides the weight of the candidate set by `1/η`; the count stops at weight one. -/
theorem chains_mass_le {ω : α → ℝ} (w0 : ∀ x, 0 ≤ ω x) (r : α → α → Prop) (η : ℝ) (h0 : 0 < η)
    (N h : ℝ) (hN : 1 ≤ N) (hh : 1 ≤ h) (R : ℕ) : ∀ (P : Fin R → Finset α)
    (_ : ∀ i, mass ω (P i) ≤ N)
    (_ : ∀ i (X : Finset α), mass ω ((X ∩ P i).filter
      fun a => η * mass ω X < mass ω (X.filter (r a))) ≤ h)
    (X : Finset α) (l : ℕ), mass ω X * η ^ l ≤ 1 →
    listMass ω (chains r R P X) ≤ 2 ^ R * h ^ R * N ^ l := by
  have N0 : 0 ≤ N := by linarith
  have hh0 : 0 ≤ h := by linarith
  have big : ∀ (R l : ℕ), 1 ≤ 2 ^ R * h ^ R * N ^ l := fun R l => by
    have h1 : (1:ℝ) ≤ 2^R := one_le_pow₀ (by norm_num)
    have h2 : (1:ℝ) ≤ h^R := one_le_pow₀ hh
    have h3 : (1:ℝ) ≤ N^l := one_le_pow₀ hN
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  induction R with
  | zero =>
    intro P _ _ X l _
    refine le_trans ?_ (big 0 l)
    unfold listMass
    calc ∑ z ∈ chains r 0 P X, ∏ i, ω (z i) ≤ ∑ z : Fin 0 → α, ∏ i, ω (z i) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => Finset.prod_nonneg fun i _ => w0 _
      _ = 1 := by simp
  | succ R ih =>
    intro P hP hH X l hX
    cases l with
    | zero =>
      rw [pow_zero, mul_one] at hX
      exact (chains_free w0 r _ P X hX).trans (big _ _)
    | succ l =>
    refine (chains_mass_succ w0 r R P X).trans ?_
    rw [← sum_filter_add_sum_filter_not (X ∩ P 0) (fun a => η * mass ω X < mass ω (X.filter (r a)))]
    set Q := 2^R * h^R * N^l with hQ
    have Q0 : 0 ≤ Q := by positivity
    have A : ∑ a ∈ (X ∩ P 0).filter (fun a => η * mass ω X < mass ω (X.filter (r a))),
        ω a * listMass ω (chains r R (fun i => P i.succ) (X.filter (r a))) ≤ h * (Q*N) := by
      calc _ ≤ ∑ a ∈ (X ∩ P 0).filter (fun a => η * mass ω X < mass ω (X.filter (r a))),
            ω a * (Q*N) := by
            refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (w0 a)
            refine (ih _ (fun i => hP _) (fun i => hH _) _ (l+1) (le_trans ?_ hX)).trans (le_of_eq ?_)
            · exact mul_le_mul_of_nonneg_right (mass_mono w0 (filter_subset _ _)) (by positivity)
            · rw [hQ, pow_succ]; ring
        _ = mass ω ((X ∩ P 0).filter (fun a => η * mass ω X < mass ω (X.filter (r a)))) * (Q*N) := by
            unfold mass; rw [sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hH 0 X) (by positivity)
    have B : ∑ a ∈ (X ∩ P 0).filter (fun a => ¬ η * mass ω X < mass ω (X.filter (r a))),
        ω a * listMass ω (chains r R (fun i => P i.succ) (X.filter (r a))) ≤ h * (Q*N) := by
      calc _ ≤ ∑ a ∈ (X ∩ P 0).filter (fun a => ¬ η * mass ω X < mass ω (X.filter (r a))),
            ω a * Q := by
            refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (w0 a)
            refine ih _ (fun i => hP _) (fun i => hH _) _ l (le_trans ?_ hX)
            have := not_lt.1 (mem_filter.1 ha).2
            calc mass ω (X.filter (r a)) * η^l ≤ (η * mass ω X) * η^l := by gcongr
              _ = _ := by ring
        _ = mass ω ((X ∩ P 0).filter (fun a => ¬ η * mass ω X < mass ω (X.filter (r a)))) * Q := by
            unfold mass; rw [sum_mul]
        _ ≤ N * Q := mul_le_mul_of_nonneg_right
            ((mass_mono w0 ((filter_subset _ _).trans inter_subset_right)).trans (hP 0)) Q0
        _ = 1 * (Q*N) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
    calc _ ≤ h * (Q*N) + h * (Q*N) := add_le_add A B
      _ = _ := by rw [hQ, pow_succ, pow_succ, pow_succ]; ring

variable {Lab W : Type} [Fintype Lab] [Fintype W]

/-- Heavy choices at one label: when they weigh more than one, some later label sees a dense
test table on two sets that are not too light. -/
theorem heavy_mass {ω : Lab × W → ℝ} (w0 : ∀ x, 0 ≤ ω x) (r : Lab × W → Lab × W → Prop) (c : Lab)
    (η θ Z : ℝ) (h0 : 0 < η) (hθ : θ ≤ 1) (hθ' : θ ≤ η/(2*Fintype.card Lab))
    (hp : ∀ (c' : Lab) (S T : Finset W), θ ≤ mass (fun x => ω (c, x)) S →
      θ ≤ mass (fun x => ω (c', x)) T →
      η/2 * (mass (fun x => ω (c, x)) S * mass (fun x => ω (c', x)) T) ≤
        ∑ q ∈ S ×ˢ T, when (r (c, q.1) (c', q.2)) (ω (c, q.1) * ω (c', q.2)) →
      mass (fun x => ω (c, x)) S * mass (fun x => ω (c', x)) T ≤ Z)
    (hZ : 1 ≤ 2*Fintype.card Lab/η * Z) (X : Finset (Lab × W)) :
    (mass ω ((X ∩ univ.filter fun a => a.1 = c).filter
      fun a => η * mass ω X < mass ω (X.filter (r a))))^2 ≤ 2*Fintype.card Lab/η * Z := by
  set H := (X ∩ univ.filter fun a => a.1 = c).filter
      fun a => η * mass ω X < mass ω (X.filter (r a)) with hH
  have H0 := mass_nonneg w0 H
  by_cases hone : mass ω H ≤ 1
  · nlinarith
  push Not at hone
  have H1 : ∀ a ∈ H, a.1 = c := fun a ha =>
    (mem_filter.1 (mem_inter.1 (mem_filter.1 ha).1).2).2
  have H2 : ∀ a ∈ H, η * mass ω X < mass ω (X.filter (r a)) := fun a ha => (mem_filter.1 ha).2
  have HX : H ⊆ X := fun a ha => (mem_inter.1 (mem_filter.1 ha).1).1
  have hHX := mass_mono w0 HX
  let S : Finset W := H.image Prod.snd
  let T : Lab → Finset W := fun c' => (X.filter fun a => a.1 = c').image Prod.snd
  have eH : H = S.image fun x => (c, x) := by
    ext ⟨a1, a2⟩
    simp only [S, mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · intro h; exact ⟨a2, ⟨a1, a2, h, rfl⟩, (H1 _ h).symm, rfl⟩
    · rintro ⟨x, ⟨a, b, h, rfl⟩, rfl, rfl⟩
      have := H1 _ h
      simp only at this
      rw [← this]; exact h
  have eT : ∀ c', (X.filter fun a => a.1 = c') = (T c').image fun x => (c', x) := by
    intro c'
    ext ⟨a1, a2⟩
    simp only [T, mem_image, mem_filter, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨a2, ⟨a1, a2, ⟨h, rfl⟩, rfl⟩, rfl, rfl⟩
    · rintro ⟨x, ⟨a, b, ⟨h, rfl⟩, rfl⟩, rfl, rfl⟩; exact ⟨h, rfl⟩
  have inj : ∀ c' : Lab, Function.Injective fun x : W => (c', x) := fun c' x y h => (Prod.mk.inj h).2
  have cS : mass (fun x => ω (c, x)) S = mass ω H := by
    unfold mass
    conv_rhs => rw [eH]
    rw [sum_image fun x _ y _ h => inj c h]
  have sT : ∀ g : Lab × W → ℝ, ∑ c', ∑ x ∈ T c', g (c', x) = ∑ a ∈ X, g a := by
    intro g
    rw [← sum_fiberwise_of_maps_to (s := X) (t := (univ : Finset Lab)) (g := Prod.fst)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun c' _ => ?_
    rw [eT c', sum_image fun x _ y _ h => inj c' h]
  let N : Lab → ℝ := fun c' => ∑ q ∈ S ×ˢ T c', when (r (c, q.1) (c', q.2)) (ω (c, q.1) * ω (c', q.2))
  have sN : ∑ a ∈ H, ω a * mass ω (X.filter (r a)) = ∑ c', N c' := by
    have e1 : ∀ x, ω (c, x) * mass ω (X.filter (r (c, x))) =
        ∑ c', ∑ y ∈ T c', when (r (c, x) (c', y)) (ω (c, x) * ω (c', y)) := by
      intro x
      rw [sT fun a => when (r (c, x) a) (ω (c, x) * ω a)]
      unfold mass when
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      split <;> simp
    conv_lhs => rw [eH]
    rw [sum_image fun x _ y _ h => inj c h]
    simp only [e1, N, sum_product]
    exact sum_comm
  have L0 : (0:ℝ) < Fintype.card Lab := by
    have : Nonempty Lab := ⟨c⟩
    exact_mod_cast Fintype.card_pos
  have sT' : ∑ c', mass (fun x => ω (c', x)) (T c') = mass ω X := sT ω
  have big : η * mass ω X * mass ω H ≤ ∑ c', N c' := by
    rw [← sN]
    calc η * mass ω X * mass ω H = ∑ a ∈ H, ω a * (η * mass ω X) := by
          unfold mass; rw [← sum_mul]; ring
      _ ≤ _ := sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (H2 a ha).le (w0 a)
  have X0 : 0 < mass ω X := by linarith
  have T0 : ∀ c', 0 ≤ mass (fun x => ω (c', x)) (T c') := fun c' => mass_nonneg (fun x => w0 _) _
  obtain ⟨c', g1, g2⟩ : ∃ c', η/2 * (mass ω H * mass (fun x => ω (c', x)) (T c')) ≤ N c' ∧
      η * mass ω X * mass ω H / (2*Fintype.card Lab) ≤ N c' := by
    by_contra hcon
    push Not at hcon
    have : ∑ c', N c' < ∑ c' : Lab, (η/2 * (mass ω H * mass (fun x => ω (c', x)) (T c')) +
        η * mass ω X * mass ω H / (2*Fintype.card Lab)) := by
      refine sum_lt_sum_of_nonempty ⟨c, mem_univ _⟩ fun c' _ => ?_
      have p1 : 0 ≤ η/2 * (mass ω H * mass (fun x => ω (c', x)) (T c')) := by
        have := T0 c'; positivity
      have p2 : 0 < η * mass ω X * mass ω H / (2*Fintype.card Lab) := by positivity
      by_cases h : η/2 * (mass ω H * mass (fun x => ω (c', x)) (T c')) ≤ N c'
      · linarith [hcon c' h]
      · linarith [not_le.1 h]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sT', sum_const, card_univ, nsmul_eq_mul] at this
    have e : (Fintype.card Lab : ℝ) * (η * mass ω X * mass ω H / (2*Fintype.card Lab)) =
        η * mass ω X * mass ω H / 2 := by field_simp
    rw [e] at this
    linarith
  have Nle : N c' ≤ mass ω H * mass (fun x => ω (c', x)) (T c') := by
    rw [← cS]
    unfold mass
    rw [sum_mul_sum, ← sum_product']
    refine sum_le_sum fun q _ => ?_
    unfold when; split
    · exact le_rfl
    · exact mul_nonneg (w0 _) (w0 _)
  have g3 := g2.trans Nle
  rw [div_le_iff₀ (by positivity)] at g3
  have tb : θ ≤ mass (fun x => ω (c', x)) (T c') := by
    refine hθ'.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h1 : (η * mass ω X) * mass ω H ≤ (mass (fun x => ω (c', x)) (T c') * (2*Fintype.card Lab)) *
        mass ω H := by linarith
    have h2 := le_of_mul_le_mul_right h1 (by linarith)
    nlinarith
  have key := hp c' S (T c') (by rw [cS]; linarith) tb (by rw [cS]; exact g1)
  rw [cS] at key
  have h2 : η * mass ω X * mass ω H ≤ Z * (2*Fintype.card Lab) :=
    g3.trans (mul_le_mul_of_nonneg_right key (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ h0]
  calc (mass ω H)^2 * η = η * mass ω H * mass ω H := by ring
    _ ≤ η * mass ω X * mass ω H := by gcongr
    _ ≤ _ := h2
    _ = _ := by ring

end FiniteMath.SymmWeight
