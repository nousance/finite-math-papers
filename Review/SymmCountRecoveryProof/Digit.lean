module

public import Review.SymmCountRectangleProof.Digit
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

/-! # One base-`p` digit of heavy homomorphisms (Lean proof of Lemma 7.5) -/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

/-- The uniform law of the labels `X j` in `L` is `K`-spread modulo `p`. -/
def UnifSpread {L J : Type} [AddCommGroup L] [Fintype J] (p : ℕ) (K : ℝ) (X : J → L) : Prop :=
  ∀ (H : AddSubgroup L), (∀ x, p • x ∈ H) → ∀ x : L,
    ((univ.filter fun j => X j - x ∈ H).card : ℝ) / Fintype.card J ≤
      (2:ℝ)^(-(Real.logb p H.index) / K)

/-- The right side of the first bound in Corollary 6.2. -/
def charCost (p c k : ℕ) (K ρ : ℝ) : ℝ :=
  4 * ((2*K)^(2*c) * ((p:ℝ)^k)^(2*c) * Real.logb 2 (1/(ρ/2)) + k * (2*K)^c)

variable {J : Type} [Fintype J] [Nonempty J] {p k r : ℕ} [Fact p.Prime]

/-- Coordinates modulo `q`. -/
def redMod (r q : ℕ) : (Fin r → ℤ) →+ (Fin r → ZMod q) :=
  AddMonoidHom.mk' (fun v i => (v i : ZMod q)) (fun a b => by ext i; simp)

theorem redMod_surjective (r q : ℕ) : Function.Surjective (redMod r q) := fun w => by
  choose v hv using fun i => ZMod.intCast_surjective (w i)
  exact ⟨v, funext hv⟩

theorem hom_dot (f : (Fin r → ℤ) →+ ℤ) (x : Fin r → ℤ) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  have e : x = ∑ i, x i • (Pi.single i 1 : Fin r → ℤ) := by
    ext j
    rw [Finset.sum_apply, sum_eq_single j]
    · simp
    · intro i _ hij; rw [Pi.smul_apply, Pi.single_eq_of_ne hij.symm, smul_zero]
    · intro h; exact absurd (mem_univ j) h
  conv_lhs => rw [e]
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [map_zsmul, smul_eq_mul, mul_comm]

/-- Homomorphisms on `ℤ^r`, pairwise distinct modulo `p`, which agree with a fixed function of the
column on many columns, are few. -/
theorem digit_count_free {c : ℕ} (hc : CharBound p c) (hk : k ≠ 0) (K : ℝ) (hK : 1 ≤ K)
    (X : J → Fin r → ℤ) (hX : UnifSpread p K X) (E : Finset ((Fin r → ℤ) →+ ℤ)) (hE : E.Nonempty)
    (b : J → ℤ) (hdist : ∀ f ∈ E, ∀ g ∈ E, (∀ x, (p:ℤ) ∣ f x - g x) → f = g)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : 2 ≤ (p:ℝ)^k * ρ)
    (hz : ∀ f ∈ E, ρ * Fintype.card J ≤ ((univ.filter fun j => f (X j) + b j = 0).card : ℝ)) :
    (E.card : ℝ) ≤ (2:ℝ)^((k:ℝ)*r/K + charCost p c k K ρ) := by
  haveI : NeZero (p^k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have K0 : 0 < K := by linarith
  let u : ((Fin r → ℤ) →+ ℤ) → Fin r → ZMod (p^k) := fun f i => (f (Pi.single i 1) : ZMod (p^k))
  let w : J → Fin r → ZMod (p^k) := fun j => redMod r (p^k) (X j)
  obtain ⟨P, hPE, hP, hcard, H, a, ha, sP⟩ := spread_piece p K K0 u E hE
  have cV : Real.logb p (Fintype.card (Fin r → ZMod (p^k))) = (k:ℝ)*r := by
    have p1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one p1]; push_cast; ring
  rw [cV] at hcard
  have p0 : (0:ℝ) < P.card := by exact_mod_cast hP.card_pos
  have q0 : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  let T : H →+ (Fin r → ZMod (p^k)) →+ ZMod (p^k) :=
    AddMonoidHom.mk' (fun h => dot r (p^k) h.1) (fun x y => by ext l; simp [map_add])
  let A : P → H := fun x => ⟨u x.1 - a, ha x.1 x.2⟩
  let z : ((Fin r → ℤ) →+ ℤ) → J → ZMod (p^k) := fun f j => dot r (p^k) (u f) (w j) + (b j : ZMod (p^k))
  have ez : ∀ (x : P) (y : J), z x.1 y = T (A x) (w y) + (dot r (p^k) a (w y) + (b y : ZMod (p^k))) := by
    intro x y
    have : T (A x) (w y) = dot r (p^k) (u x.1 - a) (w y) := rfl
    rw [this, map_sub, AddMonoidHom.sub_apply]
    simp only [z]; abel
  have zcast : ∀ f j, z f j = ((f (X j) + b j : ℤ) : ZMod (p^k)) := by
    intro f j
    simp only [z, dot_apply]
    rw [hom_dot f (X j)]
    push_cast; rfl
  -- the columns are spread
  have sJ : SpreadMod p K (labelLaw w (fun _ => (1:ℝ) / Fintype.card J)) := by
    intro H' hH' v
    obtain ⟨x, rfl⟩ := redMod_surjective r (p^k) v
    have := hX (H'.comap (redMod r (p^k))) (fun y => by
      rw [AddSubgroup.mem_comap, map_nsmul]; exact hH' _) x
    rw [H'.index_comap_of_surjective (redMod_surjective r (p^k))] at this
    rw [labelLaw_sum, sum_const, nsmul_eq_mul, mul_one_div]
    refine le_trans (le_of_eq ?_) this
    congr 3
    ext j
    simp only [mem_filter, mem_univ, true_and, AddSubgroup.mem_comap, map_sub, w]
  let M : Finset (((Fin r → ℤ) →+ ℤ) × J) := (P ×ˢ univ).filter fun t => t.1 (X t.2) + b t.2 = 0
  have hM : ρ * (P.card * (univ : Finset J).card) ≤ M.card := by
    have e1 : M.card = ∑ f ∈ P, (univ.filter fun j => f (X j) + b j = 0).card := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := P)
        (fun q hq => (mem_product.1 (mem_filter.1 hq).1).1)]
      refine sum_congr rfl fun f hf => ?_
      refine card_bij (fun q _ => q.2) ?_ ?_ ?_
      · intro q hq
        obtain ⟨h1, h2⟩ := mem_filter.1 hq
        subst h2
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h1).2⟩
      · intro q hq q' hq' h
        exact Prod.ext ((mem_filter.1 hq).2.trans (mem_filter.1 hq').2.symm) h
      · intro j hj
        exact ⟨(f, j), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hf, mem_univ _⟩,
          (mem_filter.1 hj).2⟩, rfl⟩, rfl⟩
    rw [e1, card_univ]; push_cast
    calc _ = ∑ _f ∈ P, ρ * (Fintype.card J : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun f hf => hz f (hPE hf)
  obtain ⟨ψ, hψ, hbias⟩ := fourier_bias (q := p^k) P (univ : Finset J) hP univ_nonempty z ρ
    (by push_cast; exact hρ) M.card hM (card_le_card fun q hq => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hq
      exact mem_filter.2 ⟨h1, by rw [zcast, h2, Int.cast_zero]⟩)
  have key := image_bound hc T ψ K hK P J (fun _ => (1:ℝ)/P.card) (fun _ => (1:ℝ)/Fintype.card J)
    (fun _ => by positivity) (by simp [p0.ne']) (fun _ => by positivity) (by simp [q0.ne'])
    A w sP sJ (fun _ => 1) (fun y => ψ (dot r (p^k) a (w y) + (b y : ZMod (p^k))))
    (fun _ => by simp) (fun _ => (AddChar.norm_apply _ _).le) (ρ/2) (by linarith) (by
      have e : ∑ i : P, ∑ j : J, (((1:ℝ)/P.card : ℝ) : ℂ) * (((1:ℝ)/Fintype.card J : ℝ) : ℂ) *
          (1 * ψ (dot r (p^k) a (w j) + (b j : ZMod (p^k))) * ψ (T (A i) (w j))) =
          (((1:ℝ)/P.card * ((1:ℝ)/Fintype.card J) : ℝ) : ℂ) * ∑ x ∈ P, ∑ y : J, ψ (z x y) := by
        rw [← sum_coe_sort P, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [ez, one_mul, ← AddChar.map_add_eq_mul]
        push_cast
        congr 2
        abel
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [card_univ] at hbias
      calc ρ/2 = 1/P.card * (1/Fintype.card J) * (ρ/2 * (P.card * Fintype.card J)) := by field_simp
        _ ≤ _ := by gcongr)
  have hinj : P.card ≤ Nat.card (digits p k hk T).range := by
    have e : P.card = Nat.card P := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [e]
    refine Nat.card_le_card_of_injective (fun x : P => (⟨digits p k hk T (A x), A x, rfl⟩ :
      (digits p k hk T).range)) fun x y h => ?_
    have h1 : digits p k hk T (A x) = digits p k hk T (A y) := congrArg Subtype.val h
    refine Subtype.ext (hdist _ (hPE x.2) _ (hPE y.2) fun v => ?_)
    have h2 := congrFun h1 (redMod r (p^k) v)
    have h3 : ZMod.castHom (dvd_pow_self p hk) (ZMod p) (T (A x) (redMod r (p^k) v)) =
      ZMod.castHom (dvd_pow_self p hk) (ZMod p) (T (A y) (redMod r (p^k) v)) := h2
    have h4 : T (A x) (redMod r (p^k) v) - T (A y) (redMod r (p^k) v) =
        ((x.1 v - y.1 v : ℤ) : ZMod (p^k)) := by
      have : T (A x) (redMod r (p^k) v) - T (A y) (redMod r (p^k) v) =
          dot r (p^k) (u x.1 - a) (redMod r (p^k) v) - dot r (p^k) (u y.1 - a) (redMod r (p^k) v) := rfl
      rw [this, ← AddMonoidHom.sub_apply, ← map_sub, sub_sub_sub_cancel_right, map_sub,
        AddMonoidHom.sub_apply, dot_apply, dot_apply, hom_dot x.1 v, hom_dot y.1 v]
      push_cast; rfl
    rw [← sub_eq_zero, ← map_sub, h4, map_intCast] at h3
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h3
  have h5 := (Nat.cast_le (α := ℝ)).2 (hinj.trans (digits_card k hk T ψ hψ))
  have h6 : (P.card : ℝ) ≤ (2:ℝ)^charCost p c k K ρ := by
    refine h5.trans ?_
    rw [← Real.logb_le_iff_le_rpow one_lt_two (by exact_mod_cast Nat.card_pos)]
    exact key
  rw [Real.rpow_add two_pos]
  have h7 := hcard.trans h6
  rw [neg_div, Real.rpow_neg two_pos.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h7
  rw [mul_comm]; exact h7

/-- The same for a finitely generated free group of rank `r`. -/
theorem digit_count {c : ℕ} (hc : CharBound p c) (hk : k ≠ 0) (K : ℝ) (hK : 1 ≤ K)
    {L : Type} [AddCommGroup L] (e : L ≃+ (Fin r → ℤ))
    (X : J → L) (hX : UnifSpread p K X) (E : Finset (L →+ ℤ)) (hE : E.Nonempty)
    (b : J → ℤ) (hdist : ∀ f ∈ E, ∀ g ∈ E, (∀ x, (p:ℤ) ∣ f x - g x) → f = g)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : 2 ≤ (p:ℝ)^k * ρ)
    (hz : ∀ f ∈ E, ρ * Fintype.card J ≤ ((univ.filter fun j => f (X j) + b j = 0).card : ℝ)) :
    (E.card : ℝ) ≤ (2:ℝ)^((k:ℝ)*r/K + charCost p c k K ρ) := by
  let φ : (L →+ ℤ) → ((Fin r → ℤ) →+ ℤ) := fun f => f.comp e.symm.toAddMonoidHom
  have φe : ∀ f x, φ f (e x) = f x := fun f x => by simp [φ]
  have φi : Function.Injective φ := fun f g h => by
    ext x; rw [← φe f, ← φe g, h]
  have := digit_count_free hc hk K hK (fun j => e (X j)) (fun H hH v => by
      have := hX (H.comap e.toAddMonoidHom) (fun y => by
        rw [AddSubgroup.mem_comap, map_nsmul]; exact hH _) (e.symm v)
      rw [H.index_comap_of_surjective e.surjective] at this
      refine le_trans (le_of_eq ?_) this
      congr 3
      ext j
      simp only [mem_filter, mem_univ, true_and, AddSubgroup.mem_comap, map_sub,
        AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply])
    (E.image φ) (hE.image _) b (by
      intro f' hf' g' hg' h
      obtain ⟨f, hf, rfl⟩ := mem_image.1 hf'
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hg'
      rw [hdist f hf g hg fun x => by have := h (e x); rwa [φe, φe] at this]) ρ hρ0 hρ (by
      intro f' hf'
      obtain ⟨f, hf, rfl⟩ := mem_image.1 hf'
      simp only [φe]; exact hz f hf)
  rwa [card_image_of_injective _ φi] at this

end FiniteMath.SymmCount
