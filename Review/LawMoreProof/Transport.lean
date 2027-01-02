module

public import FiniteMath.FiniteLaw.JSSShannonTuning
public import FiniteMath.FiniteLaw.JSSRateGap
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-! The objects of the smoothing lemma in the paper's words, and their relation with the library. -/

noncomputable section
namespace FiniteMath.LawSteps
open Finset Filter Matrix
open scoped Classical

def prob {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ := (#{v | P v} : ℝ) / Fintype.card Ω

variable {q : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] {n m r a b d t : ℕ}

def entropy (q : ℕ) (w : ι → ℝ) : ℝ := (-∑ s, w s * Real.log (w s)) / Real.log q

def short (δ : ℝ) (n : ℕ) : ℕ := ⌊δ * n / 16⌋₊

def long (δ : ℝ) (r n : ℕ) : ℕ := n - r - 2 * short δ n

def top (q : ℕ) (w : ι → ℝ) (δ : ℝ) (r n : ℕ) : ℕ := ⌊(1 - δ) * entropy q w * n / r⌋₊

abbrev G (q t r : ℕ) := Fin r → ZMod (q ^ t)

abbrev Layout (n r a b : ℕ) := Fin n ≃ Fin r ⊕ Fin a ⊕ Fin b ⊕ Fin b

abbrev Vectors (q t r a b : ℕ) := Fin a ⊕ Fin b ⊕ Fin b → G q t r

def graph (E : Layout n r a b) (v : Vectors q t r a b) (i : Fin n) : G q t r :=
  Sum.elim (fun p => Pi.single p 1) v (E i)

def e (y : ZMod (q ^ t)) : ℂ := Complex.exp (2 * Real.pi * Complex.I * y.val / (q : ℂ) ^ t)

def φ (w : ι → ℝ) (x : ι → ℤ_[q]) (y : ZMod (q ^ t)) : ℂ := ∑ s, (w s : ℂ) * e (PadicInt.toZModPow t (x s) * y)

def Quiet (w : ι → ℝ) (x : ι → ℤ_[q]) (A : ℝ) (v : Vectors q t r a b) : Prop :=
  ∀ z : G q t r, z ≠ 0 → ∏ i : Fin b, ‖φ w x (v (.inr (.inl i)) ⬝ᵥ z)‖ ≤ (q : ℝ) ^ (-A)

def Typical (q : ℕ) (w : ι → ℝ) (δ : ℝ) (s : Fin a → ι) : Prop :=
  ∏ i, w (s i) ≤ (q : ℝ) ^ (-((1 - δ / 4) * entropy q w * a))

def Hits (w : ι → ℝ) (x : ι → ℤ_[q]) (δ : ℝ) (E : Layout n r a b) (v : Vectors q t r a b) (u : Fin n → ℤ_[q])
    (s : Fin n → ι) : Prop :=
  Typical q w δ (fun i => s (E.symm (.inr (.inl i)))) ∧
    ∑ i, PadicInt.toZModPow t (u i + x (s i)) • graph E v i = 0

def hit (w : ι → ℝ) (x : ι → ℤ_[q]) (δ : ℝ) (E : Layout n r a b) (v : Vectors q t r a b) (u : Fin n → ℤ_[q]) : ℝ :=
  ∑ s : Fin n → ι, if Hits w x δ E v u s then ∏ i, w (s i) else 0

theorem prob_eq {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : prob P = Smooth.pr P := by
  unfold prob Smooth.pr Smooth.flag
  rw [Fintype.expect_eq_sum_div_card, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]

theorem pr_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (E : Ω ≃ Ω') (P : Ω' → Prop) :
    Smooth.pr (fun x => P (E x)) = Smooth.pr P := by
  unfold Smooth.pr
  exact Fintype.expect_equiv E _ _ fun _ => rfl

theorem smul_val (x : ZMod (q ^ t)) (v : G q t r) : x.val • v = x • v := by
  funext k
  rw [JSS.nsmul_val_G, Pi.smul_apply, smul_eq_mul]

omit [Fintype ι] in
theorem maskSum_eq (x : ι → ℤ_[q]) (v : Fin d → G q t r) (s : Fin d → ι) :
    JSS.maskSum x v s = ∑ i, PadicInt.toZModPow t (x (s i)) • v i :=
  sum_congr rfl fun _ _ => smul_val _ _

theorem hitMass_eq {X : Type*} [Fintype X] (μ : X → ℝ) (p : X → Prop) :
    JSS.hitMass μ p = ∑ x, if p x then μ x else 0 :=
  sum_congr rfl fun x _ => by by_cases h : p x <;> simp [Smooth.flag, h]

theorem char_sum {H κ : Type*} [AddCommGroup H] (χ : AddChar H ℂ) (S : Finset κ) (f : κ → H) :
    χ (∑ k ∈ S, f k) = ∏ k ∈ S, χ (f k) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih => rw [sum_insert hk, prod_insert hk, AddChar.map_add_eq_mul, ih]

/-- The characters of the group are the maps `v ↦ e (v · z)`. -/
theorem character (χ : AddChar (G q t r) ℂ) : ∃ z : G q t r, ∀ v, χ v = e (v ⬝ᵥ z) := by
  have : NeZero (q ^ t) := ⟨(pow_pos (Fact.out : q.Prime).pos t).ne'⟩
  have he (y : ZMod (q ^ t)) : e y = ZMod.stdAddChar y := by
    rw [e, ZMod.stdAddChar_apply, ZMod.toCircle_apply, Nat.cast_pow]
  have h1 (ψ : AddChar (ZMod (q ^ t)) ℂ) : ∃ z, ∀ y, ψ y = ZMod.stdAddChar (y * z) := by
    have hinj : Function.Injective fun z => AddChar.mulShift (ZMod.stdAddChar (N := q ^ t)) z :=
      AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar _)
    have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, (AddChar.card_eq).symm⟩
    obtain ⟨z, hz⟩ := hbij.2 ψ
    exact ⟨z, fun y => by rw [← hz, AddChar.mulShift_apply, mul_comm]⟩
  choose z hz using fun k : Fin r => h1 (χ.compAddMonoidHom (AddMonoidHom.single (fun _ => ZMod (q ^ t)) k))
  refine ⟨z, fun v => ?_⟩
  rw [he, dotProduct, char_sum]
  conv_lhs => rw [← univ_sum_single v, char_sum]
  exact prod_congr rfl fun k _ => hz k (v k)

theorem quiet_iff (w : ι → ℝ) (x : ι → ℤ_[q]) (A : ℝ) (V : Smooth.Blocks (G q t r) a b)
    (h : Quiet w x A (JSS.blockVectorEquiv q t r a b V)) : JSS.Quiet w x ((q : ℝ) ^ (-A)) V.2.1 := by
  intro χ hχ
  obtain ⟨z, hz⟩ := character χ
  have hz0 : z ≠ 0 := by
    rintro rfl
    refine hχ (DFunLike.ext _ _ fun v => ?_)
    rw [hz, dotProduct_zero, e, ZMod.val_zero]
    simp
  refine le_trans (le_of_eq ?_) (h z hz0)
  refine prod_congr rfl fun i _ => ?_
  unfold JSS.bias φ
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [smul_val, hz, smul_dotProduct, smul_eq_mul]
  rfl

theorem entropy_bounds [Nontrivial ι] {w : ι → ℝ} (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) {x : ι → ℤ_[q]}
    (hx : Function.Injective fun s => PadicInt.toZMod (x s)) : 0 < entropy q w ∧ entropy q w ≤ 1 := by
  have hq : 1 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hlog := Real.log_pos hq
  refine ⟨div_pos (JSS.RateGap.entropy_pos hw hs) hlog, (div_le_one hlog).2 ?_⟩
  refine (JSS.RateGap.entropy_le_log_card hw hs).trans (Real.log_le_log (by exact_mod_cast Fintype.card_pos) ?_)
  have := Fintype.card_le_of_injective _ hx
  rw [ZMod.card] at this
  exact_mod_cast this

theorem hit_nonneg {w : ι → ℝ} (hw : ∀ s, 0 < w s) (x : ι → ℤ_[q]) (δ : ℝ) (E : Layout n r a b)
    (v : Vectors q t r a b) (u : Fin n → ℤ_[q]) : 0 ≤ hit w x δ E v u :=
  sum_nonneg fun s _ => by
    split
    · exact prod_nonneg fun i _ => (hw _).le
    · exact le_rfl

theorem hit_le {w : ι → ℝ} (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (x : ι → ℤ_[q]) (δ : ℝ) (E : Layout n r a b)
    (V : Smooth.Blocks (G q t r) a b) (u : Fin n → ℤ_[q]) :
    hit w x δ E (JSS.blockVectorEquiv q t r a b V) u ≤
      JSS.peakMass w x (JSS.truncatedLaw w q δ (entropy q w)) V := by
  refine le_trans (le_of_eq ?_) (JSS.truncated_row_hits hw hs x u E V δ (entropy q w))
  rw [hitMass_eq]
  refine sum_congr rfl fun s _ => ?_
  have h : Hits w x δ E (JSS.blockVectorEquiv q t r a b V) u s ↔
      JSS.rowTypical E (JSS.firstTypical w q δ (entropy q w)) s ∧ JSS.rowHits E V (JSS.shiftedRow x u s) := by
    refine and_congr Iff.rfl ?_
    unfold JSS.rowHits
    rw [sum_congr rfl fun i _ => smul_val (q := q) (t := t) _ _]
    exact Iff.rfl
  by_cases h0 : Hits w x δ E (JSS.blockVectorEquiv q t r a b V) u s
  · rw [ite_eq_left h0, ite_eq_left (h.1 h0)]
    rfl
  · rw [ite_eq_right h0, ite_eq_right fun h1 => h0 (h.2 h1)]

theorem mask_estimate (x : ι → ℤ_[q]) (hx : Function.Injective fun s => PadicInt.toZMod (x s))
    (μ : (Fin d → ι) → ℝ) (hμ : ∀ s, 0 ≤ μ s) (hs : ∑ s, μ s ≤ 1) (M : ℝ) (hM : ∀ s, μ s ≤ M)
    (D : Finset (G q t r)) (j : ℕ) (u : ℝ) (hu : 0 < u) (hu' : 2 * (q : ℝ) ^ j * M ≤ u) :
    prob (fun v : Fin d → G q t r =>
      u ≤ ∑ s, if ∑ i, PadicInt.toZModPow t (x (s i)) • v i ∈ D then μ s else 0) ≤
      (2 * ((#D : ℝ) / Fintype.card (G q t r)) / u) ^ j := by
  have h := JSS.mask_tail_le hx hμ hM hs (fun z : G q t r => z ∈ D) hu hu'
  rw [← prob_eq, ← prob_eq] at h
  simp only [hitMass_eq, maskSum_eq] at h
  have hD : prob (fun z : G q t r => z ∈ D) = (#D : ℝ) / Fintype.card (G q t r) := by
    rw [prob]
    congr 3
    ext z
    simp
  rw [hD] at h
  convert h

end FiniteMath.LawSteps
