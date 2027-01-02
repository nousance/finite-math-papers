module

public import Review.LawEveryProof.Maximal

/-! Lemma 19.3 for an arbitrary decomposition of the subgroup. -/

@[expose] public section
noncomputable section
namespace JSS.Constants

open Finset FiniteMath.LawEvery.Small

variable {q : ℕ} [Fact q.Prime] {J k L : ℕ}

theorem maximal_convert {F : Set (Host (q^J) k)} {P : AddSubgroup (Host (q^J) k)}
    (hP : Maximal (fun P : AddSubgroup (Host (q^J) k) => (∀ z, q^L • z = 0 → z ∈ P) ∧ Disjoint (P : Set (Host (q^J) k)) F) P) :
    low q _ L ≤ P ∧ Maximal (Witness.Avoids F) P := by
  have h1 : low q _ L ≤ P := fun z hz => hP.1.1 z (mem_low.mp hz)
  refine ⟨h1,fun x hx hF => Set.disjoint_left.mp hP.1.2 hx hF,fun B hB hle => ?_⟩
  exact hP.2 ⟨fun z hz => hle (hP.1.1 z hz),Set.disjoint_left.mpr fun x hx hF => hB x hx hF⟩ hle

/-- The witness for a factor shorter than `J`. -/
theorem witness_general (hL : 1 ≤ L) {F : Set (Host (q^J) k)} {P : AddSubgroup (Host (q^J) k)}
    (hP : Maximal (fun P : AddSubgroup (Host (q^J) k) => (∀ z, q^L • z = 0 → z ∈ P) ∧ Disjoint (P : Set (Host (q^J) k)) F) P)
    (r : Fin k → ℕ) (hr : ∀ l, L ≤ r l ∧ r l ≤ J) (E : P ≃+ ((l : Fin k) → ZMod (q^r l))) (l : Fin k) (hl : r l < J) :
    ∃ c : ℤ, IsCoprime c q ∧ ∃ z y : P, z = c • E.symm (Pi.single l 1) + q • y ∧ ∃ w ∈ F, q • w = z.val := by
  obtain ⟨_,hmax⟩ := maximal_convert hP
  let u (i : Fin k) : P := E.symm (Pi.single i 1)
  have basis (i : Fin k) : E (u i) = Pi.single i 1 := E.apply_symm_apply _
  have hu1 : Witness.Prescribes (ZMod (q^1)) u :=
    diagonal_grid r E (Function.Embedding.refl _) (fun i => hL.trans (hr _).1) basis
  obtain ⟨y,hy⟩ := ambient_root hl (u l).val (congrArg Subtype.val (basis_killed r E (basis l)))
  obtain ⟨a,t,ha,hF⟩ := forbidden_in_sup hmax (root_outside hu1 l hy)
  have hnd : ¬ (q : ℤ) ∣ t := by
    rintro ⟨s,hs⟩
    have hmem : a + t • y ∈ P := by
      rw [hs,mul_zsmul',natCast_zsmul,hy]
      exact P.add_mem ha (P.zsmul_mem (u l).property s)
    exact hmax.1 _ hmem hF
  have hc : IsCoprime t (q:ℤ) := ((Nat.prime_iff_prime_int.mp Fact.out).coprime_iff_not_dvd.mpr hnd).symm
  have e : q • (a + t • y) = q • a + t • (u l).val := by
    rw [smul_add,smul_comm (q : ℕ) t y,hy]
  refine ⟨t,hc,⟨q • (a + t • y),by
    rw [e]; exact P.add_mem (P.nsmul_mem ha q) (P.zsmul_mem (u l).property t)⟩,⟨a,ha⟩,?_,_,hF,rfl⟩
  apply Subtype.ext
  change q • (a + t • y) = (t • u l).val + (q • (⟨a,ha⟩ : P)).val
  rw [e,AddSubgroup.coe_zsmul,AddSubgroup.coe_nsmul,add_comm]

/-- The witnesses can be prescribed modulo `q^L`. -/
theorem prescribes_witness {P : Type*} [AddCommGroup P] (r : Fin k → ℕ) (hr : ∀ l, L ≤ r l ∧ r l ≤ J)
    (E : P ≃+ ((l : Fin k) → ZMod (q^r l))) (z : {l // r l < J} → P)
    (hz : ∀ l, ∃ c : ℤ, IsCoprime c q ∧ ∃ y : P, z l = c • E.symm (Pi.single l.val 1) + q • y) :
    Witness.Prescribes (ZMod (q^L)) z := by
  let idx := Function.Embedding.subtype (fun i => r i < J)
  let u (i : {l // r l < J}) : P := E.symm (Pi.single (idx i) 1)
  have basis (i : {l // r l < J}) : E (u i) = Pi.single (idx i) 1 := E.apply_symm_apply _
  have huL : Witness.Prescribes (ZMod (q^L)) u := diagonal_grid r E idx (fun i => (hr _).1) basis
  choose t ht a ha using hz
  have unit (i) : IsUnit ((t i : ℤ) : ZMod (q^L)) := by
    apply (ZMod.isUnit_intCast_iff_isCoprime _ (q^L)).mpr
    push_cast
    exact (ht i).symm.pow_left
  exact prescribes_congruent (prescribes_units huL t unit) (fun i => ⟨a i,ha i⟩) (killed_zmod L)

end JSS.Constants
