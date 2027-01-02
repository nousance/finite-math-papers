module

public import Review.ExpansionSecondProof.Column
public import Review.ExpansionSecondProof.Bounded
public import Review.ExpansionSecondProof.Pairs

@[expose] public section

/-! # Counting annihilators by their order -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open scoped Classical

variable {m N : ℕ}

/-- The row w annihilates all columns. -/
def KillsV {q : ℕ} (w : Fin m → ZMod q) (x : Fin N → Fin m → Fin 5) : Prop :=
  ∀ j, test w (x j) = 0

theorem KillsV.red {q q' : ℕ} {w : Fin m → ZMod q} {x : Fin N → Fin m → Fin 5} (h : KillsV w x)
    (hd : q' ∣ q) : KillsV (red hd w) x := fun j => by rw [test_red, h j, map_zero]

/-- Residues as integers in a box. -/
def box (m d : ℕ) : Finset (Fin m → ℕ) := Fintype.piFinset fun _ => range d

theorem mem_box {d : ℕ} {v : Fin m → ℕ} : v ∈ box m d ↔ ∀ i, v i < d := by simp [box]

theorem card_box (m d : ℕ) : (box m d).card = d ^ m := by simp [box]

/-- The residues of an integral vector. -/
def res (d : ℕ) (v : Fin m → ℕ) : Fin m → ZMod d := fun i => (v i : ZMod d)

theorem res_val {d : ℕ} [NeZero d] {v : Fin m → ℕ} (hv : v ∈ box m d) (i : Fin m) :
    (res d v i).val = v i := ZMod.val_cast_of_lt (mem_box.mp hv i)

/-- Every vector of residues is a scaled primitive vector at a divisor. -/
theorem exists_lift {h : ℕ} [hh₀ : NeZero h] (u : Fin m → ZMod h) :
    ∃ d ∈ h.divisors, ∃ v ∈ box m d, PrimV (res d v) ∧
      (∀ i, u i = ((h / d * v i : ℕ) : ZMod h)) ∧
      ∀ y, test u y = 0 → test (res d v) y = 0 := by
  let g := Nat.gcd h (univ.gcd fun i => (u i).val)
  have hgh : g ∣ h := Nat.gcd_dvd_left _ _
  have hgu (i : Fin m) : g ∣ (u i).val := (Nat.gcd_dvd_right _ _).trans (gcd_dvd (mem_univ i))
  have hgcd (e : ℕ) (h' : e ∣ h) (h'' : ∀ i, e ∣ (u i).val) : e ∣ g :=
    Nat.dvd_gcd h' (dvd_gcd fun i _ => h'' i)
  clear_value g
  obtain ⟨d, hd⟩ := hgh
  have hh := NeZero.ne h
  have hg₀ : g ≠ 0 := by rintro rfl; exact hh (hd.trans (zero_mul _))
  have hd₀ : d ≠ 0 := by rintro rfl; exact hh (hd.trans (mul_zero _))
  have hdiv : h / d = g := by rw [hd, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hd₀)]
  choose k hk using hgu
  have huk (i : Fin m) : u i = ((g * k i : ℕ) : ZMod h) := by rw [← hk i, ZMod.natCast_zmod_val]
  refine ⟨d, Nat.mem_divisors.mpr ⟨⟨g, by rw [hd, mul_comm]⟩, hh⟩, k, mem_box.mpr fun i => ?_,
    ?_, fun i => by rw [hdiv]; exact huk i, ?_⟩
  · have := ZMod.val_lt (u i)
    rw [hk i, hd] at this
    exact Nat.lt_of_mul_lt_mul_left this
  · intro p hp hpd h0
    have hpk (i : Fin m) : p ∣ k i := by
      have := congrFun h0 i
      unfold SecondTerm.red res at this
      rw [map_natCast] at this
      exact (ZMod.natCast_eq_zero_iff _ _).mp this
    have h₁ : g * p ∣ g := by
      refine hgcd _ ((Nat.mul_dvd_mul_left g hpd).trans (dvd_of_eq hd.symm)) fun i => ?_
      rw [hk i]
      exact Nat.mul_dvd_mul_left g (hpk i)
    have h₂ := Nat.le_of_dvd (Nat.pos_of_ne_zero hg₀) h₁
    have := hp.two_le
    nlinarith [Nat.pos_of_ne_zero hg₀]
  · intro y hy
    have h₁ : ((h : ℕ) : ℤ) ∣ g * ∑ i, (k i : ℤ) * val (y i) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hy]
      unfold test
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [huk i]
      push_cast
      ring
    rw [hd] at h₁
    push_cast at h₁
    have h₂ := Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hg₀) h₁
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h₂
    rw [← h₂]
    unfold test res
    push_cast
    rfl

/-- The primitive annihilators at the order d. -/
def prims (d : ℕ) (x : Fin N → Fin m → Fin 5) : Finset (Fin m → ℕ) :=
  (box m d).filter fun v => PrimV (res d v) ∧ KillsV (res d v) x

theorem card_ann_le {h : ℕ} [NeZero h] (x : Fin N → Fin m → Fin 5) :
    (univ.filter fun u : Fin m → ZMod h => KillsV u x).card ≤
      ∑ d ∈ h.divisors, (prims d x).card := by
  have hsub : (univ.filter fun u : Fin m → ZMod h => KillsV u x) ⊆ h.divisors.biUnion fun d =>
      (prims d x).image fun v i => ((h / d * v i : ℕ) : ZMod h) := by
    intro u hu
    have hu := (mem_filter.mp hu).2
    obtain ⟨d, hd, v, hv, hp, huv, ht⟩ := exists_lift u
    exact mem_biUnion.mpr ⟨d, hd, mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, hp, fun j => ht _ (hu j)⟩,
      (funext huv).symm⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun d _ => card_image_le))

/-- A scalar killing a primitive vector is zero. -/
theorem PrimV.cancel {q : ℕ} [NeZero q] {v : Fin m → ZMod q} (hv : PrimV v) {c : ZMod q}
    (h : ∀ i, c * v i = 0) : c = 0 := by
  by_contra hc
  have hn : addOrderOf c ≠ 1 := fun e => hc (AddMonoid.addOrderOf_eq_one_iff.mp e)
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn
  have hnq : addOrderOf c ∣ q := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  apply hv p hp (hpn.trans hnq)
  funext i
  exact (red_eq_zero_iff _ v i).mpr (hpn.trans ((freq_mul_eq_zero c (v i)).mp (h i)))

/-- One primitive annihilator gives at least as many annihilators as its order. -/
theorem order_le_card {h : ℕ} [NeZero h] {v : Fin m → ZMod h} (hv : PrimV v)
    {x : Fin N → Fin m → Fin 5} (hx : KillsV v x) :
    h ≤ (univ.filter fun u : Fin m → ZMod h => KillsV u x).card := by
  calc h = (univ : Finset (ZMod h)).card := by rw [card_univ, ZMod.card]
    _ ≤ _ := by
      refine card_le_card_of_injOn (fun a i => a * v i) (fun a _ => ?_) fun a _ b _ hab => ?_
      · refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩)
        have : test (fun i => a * v i) (x j) = a * test v (x j) := by
          unfold test; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
        rw [this, hx j, mul_zero]
      · have : a - b = 0 := hv.cancel fun i => by
          rw [sub_mul, sub_eq_zero]; exact congrFun hab i
        exact sub_eq_zero.mp this

/-- For even orders the annihilators modulo two multiply the count. -/
theorem order_mul_card_le {h : ℕ} [NeZero h] (h2 : 2 ∣ h) {v : Fin m → ZMod h} (hv : PrimV v)
    {x : Fin N → Fin m → Fin 5} (hx : KillsV v x) :
    h * (univ.filter fun w : Fin m → ZMod 2 => KillsV w x).card ≤
      2 * (univ.filter fun u : Fin m → ZMod h => KillsV u x).card := by
  obtain ⟨c, hc⟩ := h2
  have hh₀ := NeZero.pos h
  have hc₀ : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hc; omega
    · exact h0
  have hcne : (c : ZMod h) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd hc₀ hd
    omega
  have h2c : (2 : ZMod h) * c = 0 := by
    have : ((2 * c : ℕ) : ZMod h) = 0 := by rw [← hc, ZMod.natCast_self]
    push_cast at this; exact this
  let Φ (z : ZMod h × (Fin m → ZMod 2)) : Fin m → ZMod h :=
    fun i => z.1 * v i + c * ((z.2 i).val : ZMod h)
  have hΦ2 (z : ZMod h × (Fin m → ZMod 2)) (i : Fin m) : 2 * Φ z i = 2 * z.1 * v i := by
    simp only [Φ]
    linear_combination ((z.2 i).val : ZMod h) * h2c
  set T := (univ : Finset (ZMod h)) ×ˢ (univ.filter fun w : Fin m → ZMod 2 => KillsV w x)
  have hmaps : ∀ z ∈ T, Φ z ∈ univ.filter fun u : Fin m → ZMod h => KillsV u x := by
    intro z hz
    have hw := (mem_filter.mp (mem_product.mp hz).2).2
    refine mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩
    have h₁ : test (Φ z) (x j) = z.1 * test v (x j) +
        c * ((∑ i, ((z.2 i).val : ℤ) * val (x j i) : ℤ) : ZMod h) := by
      unfold test
      push_cast
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp only [Φ]; ring
    have h₂ : (2 : ℤ) ∣ ∑ i, ((z.2 i).val : ℤ) * val (x j i) := by
      have := hw j
      unfold test at this
      have h₃ : ((∑ i, ((z.2 i).val : ℤ) * val (x j i) : ℤ) : ZMod 2) = 0 := by
        rw [← this]
        push_cast
        exact sum_congr rfl fun i _ => by rw [ZMod.natCast_zmod_val]
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h₃
    obtain ⟨e, he⟩ := h₂
    rw [h₁, hx j, mul_zero, zero_add, he]
    push_cast
    linear_combination (e : ZMod h) * h2c
  have hfib : ∀ u ∈ univ.filter (fun u : Fin m → ZMod h => KillsV u x),
      (T.filter fun z => Φ z = u).card ≤ 2 := by
    intro u _
    rcases (T.filter fun z => Φ z = u).eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
    · rw [h0]; simp
    · have hz₀ := (mem_filter.mp hz₀).2
      refine le_trans (card_le_card_of_injOn (fun z => z.1 - z₀.1) ?_ ?_) (card_kernel_le 2 two_pos)
      · intro z hz
        have hz := (mem_filter.mp (mem_coe.mp hz)).2
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        rw [nsmul_eq_mul]
        push_cast
        apply hv.cancel
        intro i
        have h₁ := hΦ2 z i
        have h₂ := hΦ2 z₀ i
        rw [hz] at h₁; rw [hz₀] at h₂
        linear_combination h₂ - h₁
      · intro z hz z' hz' hzz
        have hz := (mem_filter.mp (mem_coe.mp hz)).2
        have hz' := (mem_filter.mp (mem_coe.mp hz')).2
        have h₁ : z.1 = z'.1 := sub_left_injective hzz
        refine Prod.ext h₁ (funext fun i => ?_)
        have h₂ : Φ z i = Φ z' i := by rw [hz, hz']
        simp only [Φ] at h₂
        rw [h₁] at h₂
        have h₃ : (c : ZMod h) * ((z.2 i).val : ZMod h) = c * ((z'.2 i).val : ZMod h) := by
          linear_combination h₂
        have hlt := ZMod.val_lt (z.2 i)
        have hlt' := ZMod.val_lt (z'.2 i)
        apply ZMod.val_injective 2
        have e₀ : ∀ a b : ℕ, a < 2 → b < 2 →
            (c : ZMod h) * (a : ZMod h) = c * (b : ZMod h) → a = b := by
          intro a b ha hb hab
          interval_cases a <;> interval_cases b
          · rfl
          · exact absurd (by simpa using hab.symm) hcne
          · exact absurd (by simpa using hab) hcne
          · rfl
        exact e₀ _ _ hlt hlt' h₃
  have hT : T.card = h * (univ.filter fun w : Fin m → ZMod 2 => KillsV w x).card := by
    rw [card_product, card_univ, ZMod.card]
  rw [← hT]
  exact card_le_mul_card_image_of_maps_to hmaps 2 hfib

/-- The boxes at even orders split by parity. -/
theorem card_parity_le {d : ℕ} (h2 : 2 ∣ d) (K : Finset (Fin m → ZMod 2)) :
    ((box m d).filter fun v => res 2 v ∈ K).card ≤ K.card * (d / 2) ^ m := by
  rw [← card_box m (d/2), ← card_product]
  refine card_le_card_of_injOn (fun v => (res 2 v, fun i => v i / 2)) ?_ ?_
  · intro v hv
    obtain ⟨hv, hK⟩ := mem_filter.mp (mem_coe.mp hv)
    refine mem_coe.mpr (mem_product.mpr ⟨hK, mem_box.mpr fun i => ?_⟩)
    have := mem_box.mp hv i
    change v i / 2 < d / 2
    omega
  · intro v _ v' _ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    funext i
    have e₁ : v i % 2 = v' i % 2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (congrFun h₁ i)
    have e₂ : v i / 2 = v' i / 2 := congrFun h₂ i
    omega

end FiniteMath.SecondTerm
end
