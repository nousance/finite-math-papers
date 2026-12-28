module

public import Review.SymmPrimeProof.Spread
public import Review.SymmNamingProof.Growth

@[expose] public section

/-! # Sumsets modulo a prime and radix lifting -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmPrime
open FiniteMath.SymmCount FiniteMath.SymmNaming Finset Module
open scoped Classical

theorem image_nonempty {ι V : Type} (l : ι → V) {Y : Finset ι} (h : Y.Nonempty) : (Y.image l).Nonempty :=
  h.image l

section general
variable {V : Type} [AddCommGroup V]

theorem sums_succ {A : Finset V} {m : ℕ} {a b : V} (ha : a ∈ sums m A) (hb : b ∈ A) :
    a + b ∈ sums (m+1) A :=
  sums_add ha (mem_sums.mpr ⟨fun _ => b, fun _ => hb, by simp⟩)

theorem sums_card_mono {A : Finset V} (hA : A.Nonempty) {m n : ℕ} (h : m ≤ n) :
    (sums m A).card ≤ (sums n A).card := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    obtain ⟨a, ha⟩ := hA
    exact ih.trans (card_le_card_of_injOn (fun x => x + a) (fun x hx => sums_succ hx ha)
      (fun x _ y _ h => add_right_cancel h))

theorem sums_image [DecidableEq V] {W : Type} [AddCommGroup W] (f : W →+ V) (Y : Finset W) (m : ℕ) :
    (sums m Y).image f = sums m (Y.image f) := by
  ext v
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := mem_image.1 h
    obtain ⟨g, hg, rfl⟩ := mem_sums.mp hw
    exact mem_sums.mpr ⟨fun i => f (g i), fun i => mem_image_of_mem _ (hg i), by rw [map_sum]⟩
  · intro h
    obtain ⟨g, hg, rfl⟩ := mem_sums.mp h
    choose w hw e using fun i => mem_image.1 (hg i)
    exact mem_image.2 ⟨∑ i, w i, mem_sums.mpr ⟨w, hw, rfl⟩, by rw [map_sum]; simp [e]⟩

theorem sumLaw_sums [Fintype V] (A : Finset V) (μ : V → ℝ) (hA : ∀ x, μ x ≠ 0 → x ∈ A) (m : ℕ) :
    ∀ x, sumLaw μ m x ≠ 0 → x ∈ sums m A := by
  induction m with
  | zero =>
    intro x hx
    have : x = 0 := by by_contra h; exact hx (by simp [sumLaw, h])
    rw [this]; exact sums_zero
  | succ m ih =>
    intro z hz
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ x, μ x * sumLaw μ m (z - x) ≠ 0 from hz)
    have := sums_succ (ih _ (right_ne_zero_of_mul hx)) (hA x (left_ne_zero_of_mul hx))
    rwa [sub_add_cancel] at this

theorem sums_shift [DecidableEq V] (A : Finset V) (a : V) (m : ℕ) :
    (sums m (A.image fun x => x - a)).card ≤ (sums m A).card := by
  refine card_le_card_of_injOn (fun x => x + m • a) ?_ (fun x _ y _ h => add_right_cancel h)
  intro x hx
  obtain ⟨g, hg, rfl⟩ := mem_sums.mp (mem_coe.1 hx)
  choose w hw e using fun i => mem_image.1 (hg i)
  refine mem_coe.2 (mem_sums.mpr ⟨w, hw, ?_⟩)
  simp only [← e, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, sub_add_cancel]

end general

variable {p : ℕ} [Fact p.Prime]

theorem label_support {I X : Type} [Fintype I] (a : I → X) (P : I → ℝ) (x : X)
    (h : labelLaw a P x ≠ 0) : ∃ i, a i = x := by
  by_contra hc
  push Not at hc
  exact h (sum_eq_zero fun i hi => absurd (mem_filter.1 hi).2 (hc i))

/-- Enough sums of a set containing zero fill its span. -/
theorem sums_fill {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] (A : Finset V)
    (h0 : (0:V) ∈ A) : Nat.card (Submodule.span (ZMod p) (A : Set V)) ≤
      (sums (Nat.card (Submodule.span (ZMod p) (A : Set V))) A).card := by
  set D := Submodule.span (ZMod p) (A : Set V) with hD
  set M := Nat.card D with hM
  have mono : ∀ m, sums m A ⊆ sums (m+1) A := fun m x hx => by
    have := sums_succ hx h0; rwa [add_zero] at this
  by_contra hcon
  push Not at hcon
  have grow : ∀ m, m ≤ M → m + 1 ≤ (sums m A).card := by
    intro m
    induction m with
    | zero => intro _; exact card_pos.2 ⟨0, sums_zero⟩
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      by_cases he : sums m A = sums (m+1) A
      · exfalso
        let N : Submodule (ZMod p) V :=
          { carrier := {v | ∀ x ∈ sums m A, x + v ∈ sums m A}
            zero_mem' := fun x hx => by rwa [add_zero]
            add_mem' := fun {a b} ha hb x hx => by rw [← add_assoc]; exact hb _ (ha x hx)
            smul_mem' := fun c v hv => by
              have : ∀ k : ℕ, ∀ x ∈ sums m A, x + k • v ∈ sums m A := by
                intro k
                induction k with
                | zero => intro x hx; rwa [zero_smul, add_zero]
                | succ k ih => intro x hx; rw [succ_nsmul, ← add_assoc]; exact hv _ (ih x hx)
              intro x hx
              have e : c • v = c.val • v := by
                rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
              rw [e]; exact this _ x hx }
        have hN : D ≤ N := Submodule.span_le.2 fun a ha x hx => by
          rw [he]; exact sums_succ hx ha
        have z : (0:V) ∈ sums m A := by
          have : ∀ m, (0:V) ∈ sums m A := fun m => by
            induction m with
            | zero => exact sums_zero
            | succ m ih => exact mono m ih
          exact this m
        have h2 : M ≤ (sums m A).card := by
          have e1 : M = (univ.filter fun v => v ∈ D).card := by
            rw [hM, Nat.card_eq_fintype_card, Fintype.card_subtype]
          rw [e1]
          refine card_le_card fun v hv => ?_
          have := hN (mem_filter.1 hv).2 0 z
          rwa [zero_add] at this
        have h3 := sums_card_mono ⟨0, h0⟩ (show m ≤ M by omega)
        omega
      · have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨mono m, he⟩)
        omega
  have := grow M le_rfl
  omega

/-- Lemma 5.5 for integer labels, with an unspecified threshold `m₀`. -/
theorem residue_sums {C : ℕ} (hFR : FreimanRuzsa p C) (K θ : ℝ) (hK : 1 ≤ K) (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (t : ℕ) (Y : Finset (Fin t → ℤ)), Y.Nonempty → SpreadOn p K (red p t) Y →
      ∀ m : ℕ, m₀ ≤ m →
      (p:ℝ)^((1-θ) * (finrank (ZMod p) (direction p (red p t) Y) : ℝ)) ≤
        ((sums m Y).image (red p t)).card := by
  have p1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lp : 0 < Real.logb 2 p := logp_pos
  obtain ⟨c, hc⟩ := collision_growth p C hFR
  obtain ⟨j, -, hj⟩ := hc K (θ/2) hK (by linarith) (by linarith)
  set d₁ : ℕ := ⌈16*(2:ℝ)^j/(θ*Real.logb 2 p)⌉₊ with hd₁
  refine ⟨max (2^j) (p^d₁), le_max_of_le_left Nat.one_le_two_pow, fun t Y hY hs m hm => ?_⟩
  set D := direction p (red p t) Y with hD
  set d := finrank (ZMod p) D with hd
  have hYi : (Y.image (red p t)).Nonempty := hY.image _
  rw [sums_image]
  obtain ⟨y₀, hy₀⟩ := hY
  have pe : ∀ x : ℝ, (p:ℝ)^x = (2:ℝ)^(x*Real.logb 2 p) := fun x => by
    rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) (by linarith)]
  rcases le_total d d₁ with hle | hge
  · -- all of the span
    let A := (Y.image (red p t)).image fun x => x - red p t y₀
    have hA : Submodule.span (ZMod p) (A : Set (Fin t → ZMod p)) = D := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · intro v hv
        obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hv)
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        exact Submodule.subset_span ⟨y, hy, y₀, hy₀, rfl⟩
      · rintro v ⟨x, hx, y, hy, rfl⟩
        have m1 : ∀ x ∈ Y, red p t x - red p t y₀ ∈ Submodule.span (ZMod p) (A : Set (Fin t → ZMod p)) :=
          fun x hx => Submodule.subset_span (mem_coe.2 (mem_image_of_mem _ (mem_image_of_mem _ hx)))
        have := Submodule.sub_mem _ (m1 x hx) (m1 y hy)
        rwa [sub_sub_sub_cancel_right] at this
    have h2 := sums_fill (p := p) A (mem_image.2 ⟨_, mem_image_of_mem _ hy₀, sub_self _⟩)
    have cD : Nat.card D = p^d := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    rw [hA, cD] at h2
    have h3 : p^d ≤ m := (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hle).trans
      ((le_max_right _ _).trans hm)
    have h4 := h2.trans ((sums_shift _ _ _).trans (sums_card_mono hYi h3))
    calc (p:ℝ)^((1-θ)*(d:ℝ)) ≤ (p:ℝ)^(d:ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le p1.le ?_
          have : (0:ℝ) ≤ d := Nat.cast_nonneg d
          nlinarith
      _ ≤ _ := by rw [Real.rpow_natCast]; exact_mod_cast h4
  · -- collision growth
    have Y0 : (0:ℝ) < Y.card := by exact_mod_cast card_pos.2 ⟨y₀, hy₀⟩
    have hmem : ∀ i : Y, red p t i.1 - red p t y₀ ∈ D.toAddSubgroup :=
      fun i => Submodule.subset_span ⟨i.1, i.2, y₀, hy₀, rfl⟩
    have sM := spreadMod_of (fun _ : Y => (1:ℝ)/Y.card) (fun i => red p t i.1) K D (fun H a => by
      rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ Y0]
      refine le_trans (le_of_eq ?_) (hs H a)
      congr 1
      refine card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro x hx; exact mem_filter.2 ⟨x.2, (mem_filter.1 hx).2⟩
      · intro x hx
        exact ⟨⟨x, (mem_filter.1 hx).1⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩, rfl⟩)
      (red p t y₀) hmem
    set μ : D → ℝ := labelLaw (fun i : Y => (⟨red p t i.1 - red p t y₀, hmem i⟩ : D)) (fun _ => (1:ℝ)/Y.card)
      with hμ
    have lμ : IsLaw μ := labelLaw_isLaw _ _ (fun _ => by positivity) (by simp [Y0.ne'])
    have key := hj D μ lμ (spread_of_mod sM)
    let A : Finset D := univ.image fun i : Y => (⟨red p t i.1 - red p t y₀, hmem i⟩ : D)
    have h2 := support_ge (lμ.sumLaw (2^j)) (sums (2^j) A) (sumLaw_sums A μ (fun x hx => by
      obtain ⟨i, hi⟩ := label_support _ _ _ hx
      exact mem_image.2 ⟨i, mem_univ _, hi⟩) (2^j))
    have h3 : (sums (2^j) A).card ≤ (sums m (Y.image (red p t))).card := by
      have e1 : (sums (2^j) A).card = ((sums (2^j) A).image D.subtype.toAddMonoidHom).card :=
        (card_image_of_injective _ Subtype.val_injective).symm
      have e2 : A.image D.subtype.toAddMonoidHom = (Y.image (red p t)).image fun x => x - red p t y₀ := by
        ext v
        simp only [A, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨_, ⟨i.1, i.2, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
      rw [e1, sums_image, e2]
      exact (sums_shift _ _ _).trans (sums_card_mono hYi ((le_max_left _ _).trans hm))
    have dge : 16*(2:ℝ)^j ≤ θ*Real.logb 2 p*d := by
      have h5 : 16*(2:ℝ)^j/(θ*Real.logb 2 p) ≤ d := (Nat.le_ceil _).trans (Nat.cast_le.2 hge)
      rw [div_le_iff₀ (by positivity)] at h5; linarith
    have h5 : (1:ℝ) ≤ (sums (2^j) A).card * (2:ℝ)^(8*(2:ℝ)^j - (1-θ/2) * (d * Real.logb 2 p)) :=
      h2.trans (mul_le_mul_of_nonneg_left key (by positivity))
    have h6 : (2:ℝ)^((1-θ)*d*Real.logb 2 p) ≤ (sums (2^j) A).card := by
      have h7 : (2:ℝ)^((1-θ)*d*Real.logb 2 p) ≤
          (2:ℝ)^(-(8*(2:ℝ)^j - (1-θ/2) * (d * Real.logb 2 p))) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
      refine h7.trans ?_
      rw [Real.rpow_neg two_pos.le, inv_le_iff_one_le_mul₀ (by positivity)]
      exact h5
    rw [pe]
    exact h6.trans (by exact_mod_cast h3)

/-- Lemma D.5. -/
theorem radix {C : ℕ} (hFR : FreimanRuzsa p C) (K η : ℝ) (hK : 1 ≤ K) (h0 : 0 < η) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (t : ℕ) (Y : Finset (Fin t → ℤ)), Y.Nonempty → SpreadOn p K (red p t) Y →
      ∀ m : ℕ, M ≤ m →
      (m:ℝ)^((finrank (ZMod p) (direction p (red p t) Y) : ℝ) - η*t) ≤ (sums m Y).card := by
  have p2 := (Fact.out : p.Prime).two_le
  have p1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set θ := min (η/4) (1/2) with hθ
  have θ0 : 0 < θ := lt_min (by linarith) (by norm_num)
  have θ1 : θ ≤ 1/2 := min_le_right _ _
  have θη : θ ≤ η/4 := min_le_left _ _
  obtain ⟨m₀, hm₀, hr⟩ := residue_sums hFR K θ hK θ0 (by linarith)
  refine ⟨max m₀ ⌈((m₀:ℝ)*p)^(1/θ)⌉₊, le_max_of_le_left hm₀, fun t Y hY hs m hm => ?_⟩
  have m0R : (1:ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hm1 : m₀ ≤ m := (le_max_left _ _).trans hm
  have mR : (1:ℝ) ≤ m := m0R.trans (by exact_mod_cast hm1)
  have hm2 : ((m₀:ℝ)*p)^(1/θ) ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  set d := finrank (ZMod p) (direction p (red p t) Y) with hd
  have hdt : (d:ℝ) ≤ t := by
    have := Submodule.finrank_le (direction p (red p t) Y)
    rw [Module.finrank_fin_fun] at this; exact_mod_cast this
  have d0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  -- number of digits
  have hex : ∃ J : ℕ, m < geo p m₀ (J+1) := by
    refine ⟨m, ?_⟩
    have h2 : ∀ J, J ≤ geo p m₀ J := fun J => by
      induction J with
      | zero => exact Nat.zero_le _
      | succ J ih =>
        change J + 1 ≤ m₀ + p * geo p m₀ J
        nlinarith
    exact (Nat.lt_succ_self m).trans_le (h2 _)
  set J := Nat.find hex with hJ
  have hJ1 : m < geo p m₀ (J+1) := Nat.find_spec hex
  have hJ2 : geo p m₀ J ≤ m := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h]; exact Nat.zero_le _
    · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
      rw [hi]; exact not_lt.1 (Nat.find_min hex (by omega : i < J))
  have h3 := (digits (p := p) Y m₀ J).trans (sums_card_mono hY hJ2)
  have h4 := hr t Y hY hs m₀ le_rfl
  have h5 : ((p:ℝ)^((1-θ)*(d:ℝ)))^J ≤ (sums m Y).card :=
    (pow_le_pow_left₀ (by positivity) h4 J).trans (by exact_mod_cast h3)
  refine le_trans ?_ h5
  have h6 : (m:ℝ) ≤ m₀ * (p:ℝ)^(J+1) := by
    have := geo_le (p := p) m₀ (J+1)
    exact_mod_cast (hJ1.le.trans (Nat.le_of_add_right_le this))
  have lp : 0 < Real.log p := Real.log_pos p1
  have lm : 0 ≤ Real.log m := Real.log_nonneg mR
  have mp0 : (0:ℝ) < m₀ * p := by positivity
  have h7 : Real.log (m₀*p) ≤ θ * Real.log m := by
    have := Real.log_le_log (by positivity) hm2
    rw [Real.log_rpow mp0, one_div, inv_mul_le_iff₀ θ0] at this
    exact this
  have h8 : Real.log m ≤ Real.log (m₀*p) + J*Real.log p := by
    have := Real.log_le_log (by linarith) h6
    have e : (m₀:ℝ) * (p:ℝ)^(J+1) = (m₀*p) * (p:ℝ)^J := by rw [pow_succ]; ring
    rwa [e, Real.log_mul mp0.ne' (by positivity), Real.log_pow] at this
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow (by linarith),
    Real.log_rpow (by linarith)]
  have h9 : (1-θ)*Real.log m ≤ J*Real.log p := by linarith
  have h10 : (1-θ)*d*((1-θ)*Real.log m) ≤ (1-θ)*d*(J*Real.log p) :=
    mul_le_mul_of_nonneg_left h9 (mul_nonneg (by linarith) d0)
  have h11 : (d - η*t) * Real.log m ≤ (1-θ)*d*(1-θ) * Real.log m := by
    refine mul_le_mul_of_nonneg_right ?_ lm
    have : θ*d ≤ η/4*t := by gcongr
    nlinarith [mul_nonneg (sq_nonneg θ) d0, mul_nonneg h0.le (d0.trans hdt)]
  linarith

end FiniteMath.SymmPrime
