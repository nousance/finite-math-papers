module

public import Review.ExpansionProof.TripodForms
public import Review.ExpansionProof.PentCount
public import Review.ExpansionProof.Hexad
public import Review.ExpansionProof.SixLabelCores

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.SignCharts

open Module Finset
open scoped Classical

/-!
# Coordinate charts of reduced sign sections

A chart reads k independent coordinates from a real subspace. Its inverse
expresses the remaining coordinates as linear forms in the k inputs.
The normal forms below are identities on all real inputs.
-/

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m k : ℕ} {V : Space m}

def IsSign (t : ℝ) : Prop := t = 1 ∨ t = -1

/-- The sign vectors span V and attain half the maximal count in its
dimension. Every label is active and no two are signed copies. -/
def IsCore (V : Space m) : Prop :=
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧ ∀ i, IsSign (x i)} = V ∧
  2 * ((univ : Finset (Fin m → Bool)).filter fun y =>
    (fun i => if y i then (1 : ℝ) else -1) ∈ V).card = 2 ^ finrank ℝ V ∧
  (∀ i, Pi.single i (1 : ℝ) ∉ V) ∧
  ∀ i j, ((∀ x ∈ V, x i = x j) ∨ (∀ x ∈ V, x i = -x j)) → i = j

/-- I lists the input labels. Reading their values gives the isomorphism R. -/
def Reads (I : Fin k ↪ Fin m) (R : V ≃ₗ[ℝ] (Fin k → ℝ)) : Prop :=
  ∀ (x : V) j, R x j = x.val (I j)

def outputs (I : Fin k ↪ Fin m) : Finset (Fin m) := (univ.image I)ᶜ

def row (R : V ≃ₗ[ℝ] (Fin k → ℝ)) (i : Fin m) (x : Fin k → ℝ) : ℝ :=
  (R.symm x).val i

def coefficient (R : V ≃ₗ[ℝ] (Fin k → ℝ)) (i : Fin m) (j : Fin k) : ℝ :=
  row R i (Pi.single j 1)

def uses (R : V ≃ₗ[ℝ] (Fin k → ℝ)) (i : Fin m) : Finset (Fin k) :=
  univ.filter fun j => coefficient R i j ≠ 0

private theorem sign_vectors (V : Space m) :
    {x : Fin m → ℝ | x ∈ V ∧ ∀ i, IsSign (x i)} =
      Core.signs '' (Core.accepted V : Set (Fin m → Bool)) := by
  ext x
  constructor
  · rintro ⟨hx,h⟩
    have he (i) : ∃ b, Core.sign b = x i := by
      rcases h i with h|h
      · exact ⟨true,h.symm⟩
      · exact ⟨false,h.symm⟩
    choose y hy using he
    have he' : Core.signs y = x := funext hy
    exact ⟨y,Core.mem_accepted.mpr (he'.symm ▸ hx),he'⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨Core.mem_accepted.mp hy,fun i => Core.sign_cases (y i)⟩

private theorem copy_iff (V : Space m) (i j : Fin m) :
    Core.CopyAt V i j ↔ (∀ x ∈ V, x i = x j) ∨ (∀ x ∈ V, x i = -x j) := by
  constructor
  · rintro ⟨b,hb⟩
    rcases Core.sign_cases b with h|h
    · exact Or.inl (fun x hx => by rw [hb x hx,h,one_mul])
    · exact Or.inr (fun x hx => by rw [hb x hx,h,neg_one_mul])
  · rintro (h|h)
    · exact ⟨true,fun x hx => (h x hx).trans (one_mul _).symm⟩
    · exact ⟨false,fun x hx => (h x hx).trans (neg_one_mul _).symm⟩

private theorem core_iff (V : Space m) :
    IsCore V ↔ Core.signSpan V = V ∧
      2 * (Core.accepted V).card = 2 ^ finrank ℝ V ∧ Core.Reduced V := by
  simp only [IsCore,sign_vectors,Core.Reduced,Expansion.mem_active,copy_iff]
  rfl

private theorem section_iff (V : Space 8) {d r : ℕ} (h : d+r = 8) :
    IsCore V ∧ finrank ℝ V = d ↔ V ∈ Expansion.Lift.cores 8 r := by
  rw [core_iff,Expansion.Lift.mem_cores]
  constructor
  · rintro ⟨⟨hs,hc,hr⟩,hd⟩
    exact ⟨hr,by omega,hs,hc⟩
  · rintro ⟨hr,hd,hs,hc⟩
    exact ⟨⟨hs,hc,hr⟩,by omega⟩

private theorem bool_signs (ε : Fin m → ℝ) (h : ∀ i, IsSign (ε i)) :
    ∃ b : Fin m → Bool, ε = fun i => Core.sign (b i) := by
  have he (i) : ∃ b, ε i = Core.sign b := by
    rcases h i with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  choose b hb using he
  exact ⟨b,funext hb⟩

/-- The possible dimensions and numbers of active labels. -/
theorem core_dimensions :
    ∀ (m : ℕ) (V : Space m), IsCore V →
      (finrank ℝ V = 4 ∧ 5 ≤ m ∧ m ≤ 8) ∨
      (finrank ℝ V = 5 ∧ m = 8) ∨ (finrank ℝ V = 6 ∧ m = 8) := by
  intro m V h
  obtain ⟨hs,hc,hr⟩ := (core_iff V).mp h
  obtain ⟨P⟩ := Core.exists_chart V
  obtain ⟨hlo,hhi⟩ := hr.free_bounds P hs hc
  rcases (show finrank ℝ V = 4 ∨ finrank ℝ V = 5 ∨ finrank ℝ V = 6 by omega) with hd|hd|hd
  · left
    have hmem : V ∈ (Expansion.Sixth.fourSpaces m).filter Core.Reduced := by
      rw [mem_filter,Expansion.Sixth.mem_fourSpaces]
      rw [hd] at hc
      exact ⟨⟨hd,eq_univ_of_forall hr.1,hs,by omega⟩,hr⟩
    obtain ⟨p,hp,-⟩ := P.exists_pivot (j := ⟨0,by omega⟩) (hr.1 _)
    have hpos := card_pos.mpr (show P.pivots.Nonempty from ⟨p,hp⟩)
    rw [P.card_pivots] at hpos
    exact ⟨hd,by omega,Expansion.Sixth.FourCube.reduced_size hmem⟩
  · have hP := Core.exists_chart V
    rw [hd] at hP hc
    exact Or.inr (Or.inl ⟨hd,(hr.five_chart hP.some hs hc).1⟩)
  · exact Or.inr (Or.inr ⟨hd,hr.six_labels hs hc hd⟩)

#print axioms core_dimensions

/-- Every chart with at least five inputs has only signed triples and
five-term sums as outputs. Different outputs have different supports
and their signs agree up to one reversal on the shared inputs. -/
theorem chart_coefficients :
    ∀ (m k : ℕ) (V : Space m) (I : Fin k ↪ Fin m) (R : V ≃ₗ[ℝ] (Fin k → ℝ)),
      IsCore V → 5 ≤ k → Reads I R →
      (∀ i j, coefficient R i j = 0 ∨ IsSign (coefficient R i j)) ∧
      (∀ i ∈ outputs I, (uses R i).card = 3 ∨ (uses R i).card = 5) ∧
      ∀ i ∈ outputs I, ∀ j ∈ outputs I, (uses R i = uses R j → i = j) ∧
        ∃ u : ℝ, IsSign u ∧ ∀ l ∈ uses R i ∩ uses R j,
          coefficient R j l = u * coefficient R i l := by
  intro m k V I R h hk hR
  obtain ⟨hs,hc,hr⟩ := (core_iff V).mp h
  let P : Core.Chart V k := ⟨I,R,hR⟩
  rw [P.dim] at hc
  have ht (Q : Core.Chart V k) := Q.ternary_of_reduced hc.ge hs hr hk
  refine ⟨ht P,fun _ h => P.three_or_five hr hs hc hk h,?_⟩
  intro i hi j _
  obtain ⟨b,hb⟩ := P.aligned hi j ht
  refine ⟨P.eq_of_support hr hs hc hk hi,Core.sign b,Core.sign_cases b,?_⟩
  intro l hl
  obtain ⟨hli,hlj⟩ := mem_inter.mp hl
  exact hb l (Core.mem_support.mp hli) (Core.mem_support.mp hlj)

#print axioms chart_coefficients

/-- In a chart consisting entirely of triples, the first two can be
written 123 and 124. The third is 135 or 3−4+5 in the same signed
input coordinates. Indices in the formulas start at zero. -/
theorem triple_forms :
    ∀ (m k : ℕ) (V : Space m) (I : Fin k ↪ Fin m) (R : V ≃ₗ[ℝ] (Fin k → ℝ)),
      IsCore V → 5 ≤ k → Reads I R → (∀ i ∈ outputs I, (uses R i).card = 3) →
      k = 5 ∧ m = 8 ∧
      ∃ (p q r : Fin m) (π : Fin 5 ≃ Fin k) (ε : Fin 5 → ℝ) (u v : ℝ),
        let z := fun (x : Fin k → ℝ) (i : Fin 5) => ε i * x (π i)
        outputs I = {p,q,r} ∧ (∀ i, IsSign (ε i)) ∧ IsSign u ∧ IsSign v ∧
        (∀ x, row R p x = z x 0 + z x 1 + z x 2) ∧
        (∀ x, u * row R q x = z x 0 + z x 1 + z x 3) ∧
        ((∀ x, v * row R r x = z x 0 + z x 2 + z x 4) ∨
         (∀ x, v * row R r x = z x 2 - z x 3 + z x 4)) := by
  intro m k V I R h hk hR ht
  obtain ⟨hs,hc,hr⟩ := (core_iff V).mp h
  let P : Core.Chart V k := ⟨I,R,hR⟩
  rw [P.dim] at hc
  obtain ⟨rfl,hm⟩ := P.triple_dimensions hr hs hc hk ht
  obtain ⟨p,q,r,π,b,u,v,hp,hq,hr',hD⟩ := P.triple_forms hr hs hc ht
  exact ⟨rfl,hm,p,q,r,π,fun i => Core.sign (b i),Core.sign u,Core.sign v,hp,
    fun i => Core.sign_cases (b i),Core.sign_cases u,Core.sign_cases v,hq,hr',hD⟩

#print axioms triple_forms

/-- Every five-dimensional core admits a chart with one full sum and
two triples. The triples meet in either one or two positions. -/
theorem five_term_forms :
    ∀ (m : ℕ) (V : Space m), IsCore V → finrank ℝ V = 5 →
      ∃ (I : Fin 5 ↪ Fin m) (R : V ≃ₗ[ℝ] (Fin 5 → ℝ)) (p q r : Fin m)
        (π : Equiv.Perm (Fin 5)) (ε : Fin 5 → ℝ) (u v w : ℝ),
        let z := fun (x : Fin 5 → ℝ) (i : Fin 5) => ε i * x (π i)
        Reads I R ∧ outputs I = {p,q,r} ∧ (∀ i, IsSign (ε i)) ∧
        IsSign u ∧ IsSign v ∧ IsSign w ∧
        (∀ x, u * row R p x = ∑ i, z x i) ∧
        (∀ x, v * row R q x = z x 0 + z x 1 + z x 2) ∧
        ((∀ x, w * row R r x = z x 2 + z x 3 + z x 4) ∨
         (∀ x, w * row R r x = z x 1 + z x 2 + z x 3)) := by
  intro m V h hd
  obtain ⟨hs,hc,hr⟩ := (core_iff V).mp h
  have hP := Core.exists_chart V
  rw [hd] at hP hc
  obtain ⟨P,⟨D⟩⟩ := hr.pentagon hP.some hs hc
  obtain ⟨π,hq,hr'⟩ := D.relabel
  let ε := fun i => Core.sign (D.a (π i))
  have he (i) (hi : i ∈ P.pivots) (x : Fin 5 → ℝ) :
      Core.sign (D.b i) * row P.read i x =
        ∑ j ∈ Core.support (P.form i), Core.sign (D.a j) * x j := by
    change Core.sign (D.b i) * P.form i x = _
    rw [D.form_apply i hi,← mul_assoc,Core.sign_mul_self,one_mul]
  refine ⟨P.idx,P.read,D.p,D.q,D.r,π,ε,Core.sign (D.b D.p),Core.sign (D.b D.q),
    Core.sign (D.b D.r),P.read_apply,D.pivots,fun _ => Core.sign_cases _,Core.sign_cases _,
    Core.sign_cases _,Core.sign_cases _,?_,?_,?_⟩
  · intro x
    rw [he D.p (by simp [D.pivots]),D.full]
    exact (Equiv.sum_comp π (fun j => Core.sign (D.a j) * x j)).symm
  · intro x
    rw [he D.q (by simp [D.pivots]),hq]
    simp [ε,add_assoc]
  · rcases hr' with h|h
    · left
      intro x
      rw [he D.r (by simp [D.pivots]),h]
      simp [ε,add_assoc]
    · right
      intro x
      rw [he D.r (by simp [D.pivots]),h]
      simp [ε,add_assoc]

#print axioms five_term_forms

/-- The four singleton positions form a balanced square. The remaining
two pairs give its first row and first column sums. -/
theorem five_input_core :
    ∀ V : Space 8, IsCore V ∧ finrank ℝ V = 5 ↔
      ∃ (π : Equiv.Perm (Fin 8)) (ε : Fin 8 → ℝ), (∀ i, IsSign (ε i)) ∧
        ∀ x : Fin 8 → ℝ, x ∈ V ↔
          let z := fun i => ε i * x (π i)
          z 0 + z 1 + z 2 + z 3 = 0 ∧
          z 4 + z 5 = z 0 + z 1 ∧ z 6 + z 7 = z 0 + z 2 := by
  intro V
  rw [section_iff V (r := 3) (by decide),Expansion.Lift.mem_cores_five]
  constructor
  · rintro ⟨⟨π,b⟩,rfl⟩
    exact ⟨π,fun i => Core.sign (b i),fun i => Core.sign_cases _,fun _ => Pent.mem_decode⟩
  · rintro ⟨π,ε,hε,h⟩
    obtain ⟨b,rfl⟩ := bool_signs ε hε
    refine ⟨(π,b),?_⟩
    ext x
    exact Pent.mem_decode.trans (h x).symm

#print axioms five_input_core

private def standard : Fin 8 → Fin 3 := ![0,0,1,1,2,2,2,2]

private theorem standard_zero : Classes.block standard 0 = {0,1} := by decide +kernel
private theorem standard_one : Classes.block standard 1 = {2,3} := by decide +kernel
private theorem standard_two : Classes.block standard 2 = {4,5,6,7} := by decide +kernel

private theorem order_blocks {f : Fin 8 → Fin 3} (b : Fin 8 → Bool)
    (h : Classes.EighthRow (Classes.block f 0).card (Classes.block f 1).card
      (Classes.block f 2).card) :
    ∃ g : Fin 8 → Fin 3, (∀ j, (Classes.block g j).card = (Classes.block standard j).card) ∧
      Classes.plane g b = Classes.plane f b := by
  obtain ⟨τ,hτ⟩ : ∃ τ : Equiv.Perm (Fin 3), (Classes.block f (τ 0)).card = 2 ∧
      (Classes.block f (τ 1)).card = 2 ∧ (Classes.block f (τ 2)).card = 4 := by
    rcases h with h|h|h
    · exact ⟨Equiv.refl _,h⟩
    · exact ⟨Equiv.swap 1 2,h.1,h.2.2,h.2.1⟩
    · exact ⟨Equiv.swap 0 2,h.2.2,h.2.1,h.1⟩
  refine ⟨τ.symm ∘ f,?_,Classes.plane_relabel f b τ.symm⟩
  intro j
  have he : Classes.block (τ.symm ∘ f) j = Classes.block f (τ j) := by
    ext i
    rw [Classes.mem_block,Classes.mem_block,Function.comp_apply,Equiv.symm_apply_eq]
  rw [he]
  fin_cases j
  · simpa [standard_zero] using hτ.1
  · simpa [standard_one] using hτ.2.1
  · simpa [standard_two] using hτ.2.2

private theorem match_blocks {f : Fin 8 → Fin 3}
    (h : ∀ j, (Classes.block f j).card = (Classes.block standard j).card) :
    ∃ π : Equiv.Perm (Fin 8), ∀ i, f (π i) = standard i := by
  let g (j : Fin 3) : {i // standard i = j} ≃ {i // f i = j} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_subtype]; exact (h j).symm)
  let π := (Equiv.sigmaFiberEquiv standard).symm.trans
    ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv f))
  exact ⟨π,fun i => (g (standard i) ⟨i,rfl⟩).property⟩

private theorem block_equations {f : Fin 8 → Fin 3} (b : Fin 8 → Bool)
    (π : Equiv.Perm (Fin 8)) (h : ∀ i, f (π i) = standard i) (x : Fin 8 → ℝ) :
    x ∈ Classes.plane f b ↔
      let z := fun i => Core.sign (b (π i)) * x (π i)
      z 0 + z 1 = z 4 + z 5 + z 6 + z 7 ∧
      z 2 + z 3 = z 4 + z 5 + z 6 + z 7 := by
  have he (j) : Classes.total f b j x =
      ∑ i ∈ Classes.block standard j, Core.sign (b (π i)) * x (π i) := by
    symm
    exact sum_equiv π (by intro i; simp [h]) (fun _ _ => rfl)
  rw [Classes.mem_plane,he 0,he 1,he 2,standard_zero,standard_one,standard_two]
  simp [add_assoc]

/-- Six free inputs correspond exactly to equal signed sums on
classes of sizes 2,2,4. -/
theorem six_input_core :
    ∀ V : Space 8, IsCore V ∧ finrank ℝ V = 6 ↔
      ∃ (π : Equiv.Perm (Fin 8)) (ε : Fin 8 → ℝ), (∀ i, IsSign (ε i)) ∧
        ∀ x : Fin 8 → ℝ, x ∈ V ↔
          let z := fun i => ε i * x (π i)
          z 0 + z 1 = z 4 + z 5 + z 6 + z 7 ∧
          z 2 + z 3 = z 4 + z 5 + z 6 + z 7 := by
  intro V
  rw [section_iff V (r := 2) (by decide),Expansion.Lift.mem_cores_eight]
  constructor
  · rintro ⟨f,b,hf,rfl⟩
    obtain ⟨g,hg,he⟩ := order_blocks b hf
    obtain ⟨π,hπ⟩ := match_blocks hg
    rw [← he]
    exact ⟨π,fun i => Core.sign (b (π i)),fun i => Core.sign_cases _,block_equations b π hπ⟩
  · rintro ⟨π,ε,hε,h⟩
    obtain ⟨b,rfl⟩ := bool_signs ε hε
    let f := standard ∘ π.symm
    let c := b ∘ π.symm
    have he (i) : f (π i) = standard i := by simp [f]
    have hc (j) : (Classes.block standard j).card = (Classes.block f j).card :=
      card_equiv π (by intro i; simp [he])
    refine ⟨f,c,Or.inl ?_,?_⟩
    · rw [← hc 0,← hc 1,← hc 2,standard_zero,standard_one,standard_two]
      decide
    · ext x
      rw [block_equations c π he,h x]
      simp [c]

#print axioms six_input_core

end FiniteMath.Boundary.Verification.SignCharts
end
