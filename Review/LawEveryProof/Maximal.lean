module

public import Review.LawEveryProof.Few

@[expose] public section

/-!
# Small coranks: a maximal subgroup and its witnesses

Lemma "A maximal subgroup and its witnesses". Let `F` be a set of parameters with no element killed by `q^L`, and
let `P` be maximal among the subgroups that contain all elements killed by `q^L` and avoid `F`. Then `P` has `k`
cyclic factors, all of length at least `L`. For each factor `l` shorter than `J` its generator is `u_l = q y_l`
with `y_l` outside `P`, and maximality gives an element `w_l = a + t_l y_l` of `F` with `a ∈ P`; its coefficient
`t_l` is prime to `q`. The witnesses `z_l = q w_l = t_l u_l + q a` can be prescribed modulo `q^L`. This is Paper 1's
selection with the prime `q` in place of `2`; the multipliers `t_l` do not occur there.
-/

noncomputable section
namespace FiniteMath.LawEvery.Small
open Finset

variable {q : ℕ} [Fact q.Prime]

section Lifting

variable {G I A : Type*} [AddCommGroup G] [AddCommGroup A] {u z : I → G} {L : ℕ}

omit [Fact q.Prime] in
/-- Lift one digit in base `q` at a time: prescribing the current error on `u` corrects it on `z` modulo the next
power of `q`. -/
theorem prescribes_congruent (hu : Witness.Prescribes A u) (hz : ∀ i, ∃ t : G, z i = u i + q • t)
    (killed : ∀ a : A, (q ^ L : ℕ) • a = 0) : Witness.Prescribes A z := by
  intro b
  choose t ht using hz
  have lift (j : ℕ) : ∃ (v : G →+ A) (c : I → A), ∀ i, v (z i) = b i + (q ^ j : ℕ) • c i := by
    induction j with
    | zero => exact ⟨0, -b, by simp⟩
    | succ j ih =>
      obtain ⟨v, c, hv⟩ := ih
      obtain ⟨w, hw⟩ := hu c
      refine ⟨v - (q ^ j : ℕ) • w, fun i => -w (t i), ?_⟩
      intro i
      rw [AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, hv, ht i, map_add, map_nsmul, hw, nsmul_add,
        pow_succ, mul_nsmul', smul_neg, smul_neg]
      abel
  obtain ⟨v, c, hv⟩ := lift L
  exact ⟨v, fun i => by rw [hv, killed, add_zero]⟩

omit [Fact q.Prime] in
/-- Multipliers that are units do not change the prescribed values. -/
theorem prescribes_units {N : ℕ} (hu : Witness.Prescribes (ZMod N) u) (t : I → ℤ)
    (ht : ∀ i, IsUnit ((t i : ℤ) : ZMod N)) : Witness.Prescribes (ZMod N) (fun i => t i • u i) := by
  intro b
  obtain ⟨v, hv⟩ := hu (fun i => ((ht i).unit⁻¹ : (ZMod N)ˣ) * b i)
  refine ⟨v, fun i => ?_⟩
  rw [map_zsmul, hv, zsmul_eq_mul, ← mul_assoc, (ht i).mul_val_inv, one_mul]

/-- A generator of a cyclic factor is not `q` times an element of the subgroup. -/
lemma root_outside {P : AddSubgroup G} {u : I → P} (hu : Witness.Prescribes (ZMod (q ^ 1)) u) (i : I) {y : G}
    (hy : q • y = (u i).val) : y ∉ P := by
  intro hyP
  obtain ⟨v, hv⟩ := hu (fun _ => 1)
  have he : q • (⟨y, hyP⟩ : P) = u i := Subtype.ext hy
  have hzero : q • v ⟨y, hyP⟩ = 0 := by
    rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff q (q ^ 1)).mpr (by rw [pow_one]), zero_mul]
  rw [← map_nsmul, he, hv] at hzero
  have : Fact (1 < q ^ 1) := ⟨by rw [pow_one]; exact (Fact.out : q.Prime).one_lt⟩
  exact one_ne_zero hzero

end Lifting

section Select

variable {J k L : ℕ}

/-- Starting at the elements killed by `q^L` gives a maximal subgroup that avoids `F`. -/
theorem maximal_avoiding {F : Set (Host (q ^ J) k)} (safe : ∀ x ∈ low q (Host (q ^ J) k) L, x ∉ F) :
    ∃ P : AddSubgroup (Host (q ^ J) k), low q _ L ≤ P ∧ Maximal (Witness.Avoids F) P := by
  let : Finite (AddSubgroup (Host (q ^ J) k)) := finite_subgroups _ k
  obtain ⟨P, ⟨hL, ha⟩, hmax⟩ :=
    {H : AddSubgroup (Host (q ^ J) k) | low q _ L ≤ H ∧ Witness.Avoids F H}.toFinite.exists_maximal
      ⟨low q _ L, le_rfl, safe⟩
  exact ⟨P, hL, ha, fun _ hB hle => hmax ⟨hL.trans hle, hB⟩ hle⟩

/-- The first claim: `P` has `k` cyclic factors, all of length at least `L`. -/
theorem subgroup_factors (hL : 1 ≤ L) (hJ : L ≤ J) {P : AddSubgroup (Host (q ^ J) k)}
    (incl : low q _ L ≤ P) :
    ∃ r : Fin k → ℕ, (∀ i, L ≤ r i ∧ r i ≤ J) ∧ Nonempty (P ≃+ ((i : Fin k) → ZMod (q ^ r i))) := by
  classical
  have killed (x : P) : (q ^ J : ℕ) • x = 0 := Subtype.ext (funext fun i => killed_zmod J (x.val i))
  obtain ⟨I, fi, r, hr, ⟨e⟩⟩ := prime_factors killed
  have rank : Fintype.card I = Fintype.card (Fin k) := by
    have ha := card_low (L := 1) r e (fun i => (hr i).1)
    have hb := card_low (L := 1) (G := Host (q ^ J) k) (fun _ : Fin k => J) (AddEquiv.refl _)
      (fun _ => hL.trans hJ)
    have he := ha.symm.trans ((card_low_subgroup ((low_mono hL).trans incl)).trans hb)
    have h2 : 2 ≤ q ^ 1 := by rw [pow_one]; exact (Fact.out : q.Prime).two_le
    exact Nat.pow_right_injective h2 he
  let u (i : I) : P := e.symm (Pi.single i 1)
  have basis (i : I) : e (u i) = Pi.single i 1 := e.apply_symm_apply _
  have hu : Witness.Prescribes (ZMod (q ^ 1)) u :=
    diagonal_grid r e (Function.Embedding.refl I) (fun i => (hr i).1) basis
  have long (i : I) : L ≤ r i := by
    apply le_of_not_gt
    intro short
    have hx := basis_killed r e (basis i)
    obtain ⟨y, hy⟩ := ambient_root (short.trans_le hJ) (u i).val (congrArg Subtype.val hx)
    apply root_outside hu i hy
    apply incl
    apply low_mono short
    rw [mem_low, pow_succ, mul_nsmul', hy, ← AddSubgroup.coe_nsmul, hx, AddSubgroup.coe_zero]
  let σ := Fintype.equivOfCardEq rank
  refine ⟨fun i => r (σ.symm i), fun _ => ⟨long _, (hr _).2⟩, ⟨e.trans ?_⟩⟩
  exact ⟨Equiv.piCongrLeft' (fun i => ZMod (q ^ r i)) σ, fun _ _ => rfl⟩

/-- Maximality gives a forbidden element in every larger subgroup `P + ⟨y⟩`. -/
lemma forbidden_in_sup {G : Type*} [AddCommGroup G] {F : Set G} {P : AddSubgroup G}
    (hmax : Maximal (Witness.Avoids F) P) {y : G} (hy : y ∉ P) :
    ∃ (a : G) (t : ℤ), a ∈ P ∧ a + t • y ∈ F := by
  by_contra! none
  apply hy
  have hav : Witness.Avoids F (P ⊔ AddSubgroup.zmultiples y) := by
    intro x hx hxF
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨t, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
    exact none a t ha hxF
  exact hmax.2 hav le_sup_left (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples y))

/-- Lemma "A maximal subgroup and its witnesses", with the witnesses `z_l = q w_l`, `w_l ∈ F`, numbered by
`Fin b`, where `b` is the number of factors shorter than `J`. -/
theorem witnesses (hL : 1 ≤ L) (hJ : L ≤ J) {F : Set (Host (q ^ J) k)}
    (safe : ∀ x ∈ low q (Host (q ^ J) k) L, x ∉ F) :
    ∃ (P : AddSubgroup (Host (q ^ J) k)) (b : ℕ), Witness.Avoids F P ∧ HasDeficiency q b P ∧ b ≤ k ∧
      ∃ (w : Fin b → Host (q ^ J) k) (z : Fin b → P), (∀ i, w i ∈ F) ∧ (∀ i, q • w i = (z i).val) ∧
        Witness.Prescribes (ZMod (q ^ L)) z := by
  obtain ⟨P, incl, hmax⟩ := maximal_avoiding safe
  obtain ⟨r, hr, ⟨e⟩⟩ := subgroup_factors hL hJ incl
  let D := {i // r i < J}
  let idx := Function.Embedding.subtype (fun i => r i < J)
  let u (i : D) : P := e.symm (Pi.single (idx i) 1)
  have basis (i : D) : e (u i) = Pi.single (idx i) 1 := e.apply_symm_apply _
  have hu1 : Witness.Prescribes (ZMod (q ^ 1)) u :=
    diagonal_grid r e idx (fun i => hL.trans (hr _).1) basis
  have huL : Witness.Prescribes (ZMod (q ^ L)) u := diagonal_grid r e idx (fun i => (hr _).1) basis
  have root (i : D) : ∃ y, q • y = (u i).val :=
    ambient_root i.property (u i).val (congrArg Subtype.val (basis_killed r e (basis i)))
  choose y hy using root
  have bad (i : D) := forbidden_in_sup hmax (root_outside hu1 i (hy i))
  choose a t ha hF using bad
  have unit (i : D) : IsUnit ((t i : ℤ) : ZMod (q ^ L)) := by
    have hnd : ¬ (q : ℤ) ∣ t i := by
      rintro ⟨s, hs⟩
      have hmem : a i + t i • y i ∈ P := by
        rw [hs, mul_zsmul', natCast_zsmul, hy i]
        exact P.add_mem (ha i) (P.zsmul_mem (u i).property s)
      exact hmax.1 _ hmem (hF i)
    have hc : IsCoprime (((q ^ L : ℕ) : ℤ)) (t i) := by
      push_cast
      exact ((Nat.prime_iff_prime_int.mp Fact.out).coprime_iff_not_dvd.mpr hnd).pow_left
    exact (ZMod.isUnit_intCast_iff_isCoprime _ (q ^ L)).mpr hc
  have hmem (i : D) : q • (a i + t i • y i) = q • a i + t i • (u i).val := by
    rw [smul_add, smul_comm (q : ℕ) (t i) (y i), hy i]
  let zz (i : D) : P := ⟨q • (a i + t i • y i), by
    rw [hmem i]
    exact P.add_mem (P.nsmul_mem (ha i) q) (P.zsmul_mem (u i).property (t i))⟩
  have hzz (i : D) : zz i = t i • u i + q • (⟨a i, ha i⟩ : P) := by
    apply Subtype.ext
    change q • (a i + t i • y i) = (t i • u i).val + (q • (⟨a i, ha i⟩ : P)).val
    rw [hmem i, AddSubgroup.coe_zsmul, AddSubgroup.coe_nsmul, add_comm]
  have presc : Witness.Prescribes (ZMod (q ^ L)) zz :=
    prescribes_congruent (prescribes_units huL t unit) (fun i => ⟨⟨a i, ha i⟩, hzz i⟩) (killed_zmod L)
  let σ := Fintype.equivFin D
  refine ⟨P, Fintype.card D, hmax.1, ⟨r, fun i => (hr i).2, rfl, ⟨e⟩⟩,
    (Fintype.card_subtype_le _).trans (Fintype.card_fin k).le,
    fun i => a (σ.symm i) + t (σ.symm i) • y (σ.symm i), fun i => zz (σ.symm i), fun i => hF _,
    fun i => rfl, ?_⟩
  intro c
  obtain ⟨v, hv⟩ := presc (c ∘ σ)
  refine ⟨v, fun i => ?_⟩
  simp only [hv, Function.comp_apply, Equiv.apply_symm_apply]

end Select

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {c : ι → ℕ} {x₁ x₂ : ι}

/-- The witnesses `z = q y` with `y` forbidden pass the threshold for the bound `cap`: by the first claim of
Lemma "Phases" the bound at `q y` is at least the character sum at `y`. -/
theorem compatible_of_root (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (hx : x₁ ≠ x₂) {J k m b : ℕ}
    {P : AddSubgroup (Host (q ^ J) k)} (v : Fin m → DyadicDual.Dual P (q ^ J))
    (f : Fin m → Host (q ^ J) k →+ ZMod (q ^ J)) (hv : ∀ j (x : P), v j x = f j x.val) {ρ : ℝ}
    (y : Fin b → Host (q ^ J) k) (z : Fin b → P) (hyz : ∀ i, q • y i = (z i).val)
    (hy : ∀ i, ρ < ∏ j, phase w c (f j (y i))) : Compatible (cap w c x₁ x₂ q) ρ z v := by
  intro i
  refine (hy i).le.trans (prod_le_prod₀ (fun _ _ => phase_nonneg _) fun j _ => ?_)
  rw [hv, ← hyz, map_nsmul]
  exact phase_le_cap hw hs hx _

end FiniteMath.LawEvery.Small
