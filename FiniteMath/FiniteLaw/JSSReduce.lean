module

public import FiniteMath.FiniteLaw.JSSBase
public import FiniteMath.Corank.Pontryagin

@[expose] public section

/-!
# Compatibility of prime-power projections

The scalar, vector and alphabet projections are compatible. Every
character of a graph target is a residue-valued homomorphism followed
by the standard character.
-/

noncomputable section
namespace JSS

variable {q i j J r : ℕ}

@[simp] theorem lower_self (x : D q J) : lower le_rfl x = x := by
  rw [lower, ZMod.castHom_self]
  rfl

theorem lower_comp (h : i ≤ j) (h' : j ≤ J) (x : D q J) :
    lower h (lower h' x) = lower (h.trans h') x :=
  DFunLike.congr_fun (ZMod.castHom_comp (pow_dvd_pow q h) (pow_dvd_pow q h')) x

theorem lower_surjective (h : i ≤ J) : Function.Surjective (lower (q := q) h) :=
  ZMod.castHom_surjective _

@[simp] theorem reduce_apply (h : i ≤ J) (x : G q J r) (k : Fin r) :
    reduce h x k = lower h (x k) := rfl

@[simp] theorem reduce_self (x : G q J r) : reduce le_rfl x = x := by
  funext k
  exact lower_self _

theorem reduce_comp (h : i ≤ j) (h' : j ≤ J) (x : G q J r) :
    reduce h (reduce h' x) = reduce (h.trans h') x := by
  funext k
  exact lower_comp h h' _

theorem reduce_surjective (h : i ≤ J) :
    Function.Surjective (reduce (q := q) (r := r) h) := by
  intro x
  choose y hy using fun k => lower_surjective h (x k)
  exact ⟨y, funext hy⟩

theorem reduce_single (h : i ≤ J) (k : Fin r) (x : D q J) :
    reduce h (Pi.single k x) = Pi.single k (lower h x) := by
  funext l
  by_cases e : l = k
  · simp [e]
  · simp [Pi.single_eq_of_ne e]

theorem G_killed (x : G q J r) : (q ^ J : ℕ) • x = 0 := by
  funext k
  change (q ^ J : ℕ) • x k = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

variable [Fact q.Prime]

theorem card_G (q J r : ℕ) [Fact q.Prime] : Fintype.card (G q J r) = q ^ (J*r) := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_mul]

theorem lower_val (h : i ≤ J) (x : D q J) : (x.val : D q i) = lower h x := by
  rw [← map_natCast (lower h) x.val, ZMod.natCast_zmod_val]

theorem modQ_val (h : 0 < J) (x : D q J) : (x.val : ZMod q) = modQ h x := by
  rw [← map_natCast (modQ h) x.val, ZMod.natCast_zmod_val]

theorem nsmul_val_G (x : D q J) (v : G q J r) (k : Fin r) :
    (x.val • v) k = x * v k := by
  rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val]

@[simp] theorem lower_toZModPow (h : i ≤ J) (x : ℤ_[q]) :
    lower h (PadicInt.toZModPow J x) = PadicInt.toZModPow i x :=
  PadicInt.cast_toZModPow _ _ h x

@[simp] theorem modQ_toZModPow (h : 0 < J) (x : ℤ_[q]) :
    modQ h (PadicInt.toZModPow J x) = PadicInt.toZMod x := by
  let n := (PadicInt.toZModPow J x).val
  have hker : x - (n : ℤ_[q]) ∈ RingHom.ker (PadicInt.toZModPow J) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
  obtain ⟨y, hy⟩ := hker
  have he := congrArg PadicInt.toZMod hy
  rw [map_sub, map_natCast, map_mul, map_pow, map_natCast, ZMod.natCast_self,
    zero_pow h.ne', zero_mul, sub_eq_zero] at he
  exact (modQ_val h _).symm.trans he.symm

theorem reduce_nsmul_val (h : i ≤ J) (x : D q J) (v : G q J r) :
    reduce h (x.val • v) = (lower h x).val • reduce h v := by
  funext k
  rw [reduce_apply, nsmul_val_G, map_mul, nsmul_val_G, reduce_apply]

theorem reduce_nsmul_toZModPow (h : i ≤ J) (x : ℤ_[q]) (v : G q J r) :
    reduce h ((PadicInt.toZModPow J x).val • v) =
      (PadicInt.toZModPow i x).val • reduce h v := by
  rw [reduce_nsmul_val, lower_toZModPow]

theorem isUnit_toZModPow (h : 0 < J) {x : ℤ_[q]} (hx : PadicInt.toZMod x ≠ 0) :
    IsUnit (PadicInt.toZModPow J x) := by
  have hc : ((PadicInt.toZModPow J x).val : ZMod q) ≠ 0 := by
    rw [modQ_val h, modQ_toZModPow]
    exact hx
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : Nat.Prime q) h).mpr
    (mt (ZMod.natCast_eq_zero_iff _ _).mpr hc)
  rwa [ZMod.natCast_zmod_val] at hu

theorem char_to_dual (χ : AddChar (G q J r) ℂ) (hχ : χ ≠ 0) :
    ∃ z : G q J r →+ D q J, z ≠ 0 ∧ ∀ v, z v = 0 ↔ χ v = 1 := by
  obtain ⟨z, rfl⟩ := (DyadicDual.charEquiv (N := q ^ J) G_killed).surjective χ
  refine ⟨z, fun h => hχ (by rw [h, map_zero]), fun v => ?_⟩
  rw [DyadicDual.charEquiv_apply, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q ^ J))]
  exact ZMod.injective_stdAddChar.eq_iff.symm

end JSS
