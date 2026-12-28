module

public import Review.SymmSharpProof.Graph

@[expose] public section

/-! # From local ranks to a name at the high endpoint

Take coordinates independent on V, the name, consisting of the input
coordinates for D and a few more outputs. Only those outputs, the
deleted input positions, and the positions supporting the corresponding
signed columns are needed. On this small set the local rank estimate
and the compressed residual bound force the claimed excess.
-/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Matrix Module FiniteMath.SymmCount
open scoped Classical

variable {s m K : ℕ} {I : Finset (Fin s)} {D V : Space s}

theorem rank_union (D : Space s) (S T : Finset (Fin s)) :
    lrank D (S ∪ T) = lrank D S + lrank (D ⊓ vanish ℚ S) T := by
  have e : D ⊓ vanish ℚ (S ∪ T) = D ⊓ vanish ℚ S ⊓ vanish ℚ T := by
    ext v
    simp only [Submodule.mem_inf,mem_vanish,mem_union]
    exact ⟨fun ⟨h,y⟩ => ⟨⟨h,fun i hi => y i (Or.inl hi)⟩,fun i hi => y i (Or.inr hi)⟩,
      fun ⟨⟨h,y⟩,z⟩ => ⟨h,fun i hi => hi.elim (y i) (z i)⟩⟩
  have a := lrank_add D (S ∪ T)
  rw [e] at a
  have b := lrank_add D S
  have c := lrank_add (D ⊓ vanish ℚ S) T
  omega

theorem vec_rows {d n : ℕ} (R : Matrix (Fin d) (Fin n) ℚ) (A : Finset (Fin d))
    (x : Fin d → ℚ) (zero : ∀ i ∉ A, x i = 0) :
    x ᵥ* R ∈ rows R A := by
  rw [vecMul_eq_sum, ← sum_subset (subset_univ A) (by
    intro i _ hi; rw [zero i hi,zero_smul])]
  refine Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)

theorem local_rank_bound {B J : Matrix (Fin I.card) (Fin Iᶜ.card) ℚ}
    (chart : Chart D I B) (sgn : FiniteMath.SymmBlock.IsSigned J)
    (A : Finset (Fin I.card)) (T : Finset (Fin s)) (out : T ⊆ Iᶜ) :
    ∃ S ⊆ I, S.card ≤ Aᶜ.card + T.card ∧
      lrank D (S ∪ T) ≤ S.card + finrank ℚ (rows (B-J) A) := by
  let L := T.preimage (index Iᶜ) (index_injective _).injOn
  have l : L.card ≤ T.card := by
    rw [show L = T.preimage (index Iᶜ) (index_injective _).injOn from rfl,card_preimage]
    exact card_filter_le _ _
  obtain ⟨F,f,supp⟩ := signed_support sgn L
  let S := (Aᶜ ∪ F).image (index I)
  have sub : S ⊆ I := by
    intro x hx
    obtain ⟨i,-,rfl⟩ := mem_image.1 hx
    exact index_mem _ _
  refine ⟨S,sub,card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add_left (f.trans l) _)),?_⟩
  rw [rank_union]
  refine Nat.add_le_add ((rankFn D).le_card S) ?_
  let W := D ⊓ vanish ℚ S
  let G := (B-J).vecMulLinear.comp ((project (index I)).comp W.subtype)
  have range : LinearMap.range G ≤ rows (B-J) A := by
    rintro _ ⟨x,rfl⟩
    exact vec_rows _ _ _ fun i hi => x.2.2 _ (mem_image_of_mem _ (mem_union_left _ (mem_compl.2 hi)))
  have ker : LinearMap.ker G ≤ LinearMap.ker (FiniteMath.SymmCount.restrict W T) := by
    intro x hx
    have vanish_x : ∀ i ∈ F, project (index I) x i = 0 := fun i hi =>
      x.2.2 _ (mem_image_of_mem _ (mem_union_right _ hi))
    change project (index I) x ᵥ* (B-J) = 0 at hx
    rw [vecMul_sub,sub_eq_zero,← chart _ x.2.1] at hx
    refine funext fun j => ?_
    obtain ⟨k,hk⟩ := index_surj (out j.2)
    have kL : k ∈ L := mem_preimage.2 (hk.symm ▸ j.2)
    have zero := agree_on_support (y := 0) supp vanish_x k kL
    rw [← hx,zero_vecMul] at zero
    change x.val j.val = 0
    rw [← hk]
    exact zero
  rw [lrank_eq]
  have le₁ := Submodule.finrank_mono range
  have le₂ := Submodule.finrank_mono ker
  have e₁ := LinearMap.finrank_range_add_finrank_ker G
  have e₂ := LinearMap.finrank_range_add_finrank_ker (FiniteMath.SymmCount.restrict W T)
  exact le_trans (show finrank ℚ (LinearMap.range (FiniteMath.SymmCount.restrict W T)) ≤
    finrank ℚ (LinearMap.range G) by omega) le₁

theorem extend_in_V (basis : lrank D I = I.card) (dv : D ≤ V)
    {k : ℕ} (large : I.card+k ≤ finrank ℚ V) :
    ∃ T ⊆ Iᶜ, T.card = k ∧ lrank V (I ∪ T) = (I ∪ T).card := by
  have vi : lrank V I = I.card := (free_iff V I).1 (by
    intro c
    obtain ⟨v,hv,h⟩ := (free_iff D I).2 basis c
    exact ⟨v,dv hv,h⟩)
  let r := rankFn V
  obtain ⟨U,u,cl,full,-⟩ := extend _ r I ∅ vi (by rw [r.empty]; simp)
  have u' : U ⊆ Iᶜ := fun i hi => mem_compl.2 (mem_sdiff.1 (u hi)).2
  have disj : Disjoint I U := disjoint_left.2 fun _ h₁ h₂ => mem_compl.1 (u' h₂) h₁
  have free : lrank V (I ∪ U) = (I ∪ U).card := full.trans
    (cl.symm.trans (card_union_of_disjoint disj).symm)
  rw [lrank_univ] at cl
  obtain ⟨T,tu,tc⟩ := exists_subset_card_eq (show k ≤ U.card by omega)
  exact ⟨T, tu.trans u', tc, r.indep_subset (union_subset_union_right tu) free⟩

theorem local_to_global (m1 : 1 ≤ m) (basis : lrank D I = I.card)
    (sz : I.card = finrank ℚ D) (dv : D ≤ V) (loc : Local D V (K+2) m)
    {B J : Matrix (Fin I.card) (Fin Iᶜ.card) ℚ} (chart : Chart D I B)
    (sgn : FiniteMath.SymmBlock.IsSigned J) {A : Finset (Fin I.card)}
    (deleted : Aᶜ.card ≤ K*m) (tiny : 1200 * finrank ℚ (rows (B-J) A) ≤ m) :
    (finrank ℚ V:ℝ) ≤ finrank ℚ D + m/600 := by
  by_contra! fail
  have fail' : 600*finrank ℚ D + m < 600*finrank ℚ V := by
    exact_mod_cast (show 600*(finrank ℚ D:ℝ)+m < 600*finrank ℚ V by linarith)
  obtain ⟨T,sub,tc,full⟩ := extend_in_V basis dv
    (show I.card+(m/600+1) ≤ finrank ℚ V by omega)
  obtain ⟨S,si,sc,rk⟩ := local_rank_bound chart sgn A T sub
  have disj : Disjoint S T := disjoint_left.2 fun _ h₁ h₂ => mem_compl.1 (sub h₂) (si h₁)
  have card := card_union_of_disjoint disj
  have st : S ∪ T ⊆ I ∪ T := union_subset_union_left si
  have small : (S ∪ T).card ≤ (K+2)*m := by rw [Nat.add_mul]; omega
  have local' := loc _ small ((rankFn V).indep_subset st full)
  rw [card,Nat.cast_add] at local'
  have tiny' : 1200*(finrank ℚ (rows (B-J) A):ℝ) ≤ m := by exact_mod_cast tiny
  have rk' : (lrank D (S ∪ T):ℝ) ≤ S.card + finrank ℚ (rows (B-J) A) := by exact_mod_cast rk
  have tc' : (m:ℝ) < 600*T.card := by exact_mod_cast (show m < 600*T.card by omega)
  linarith

theorem high_local {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    ∃ A : ℕ, 2 ≤ A ∧ HighLocal (unitCost p) (tilted p) A := by
  obtain ⟨K,h⟩ := compress p0 p1
  refine ⟨K+2,by omega,fun s m m1 X large V dv loc => ?_⟩
  obtain ⟨I,B,sz,basis,chart⟩ := exists_chart (diffs X)
  obtain ⟨b,T,Y,g⟩ := heavy_chart p0 large sz basis chart
  obtain ⟨J,A,sgn,deleted,tiny⟩ := h g
  exact local_to_global m1 basis sz dv loc chart sgn deleted tiny

/-- Both endpoint catalogues under the same Freiman–Ruzsa hypothesis
as in the original leading-term comparison. -/
theorem endpoints {ℓ : ℕ} [Fact ℓ.Prime] (c : ℕ) (hFR : FreimanRuzsa ℓ c)
    {p : ℝ} (p0 : 0 < p) (p1 : p < 1) : Endpoints ℓ (unitCost p) (tilted p) := by
  obtain ⟨A,a,h⟩ := high_local p0 p1
  exact endpoints_of_local c hFR (unitCost_pos p0 p1) a h

theorem fair_endpoints {ℓ : ℕ} [Fact ℓ.Prime] (c : ℕ) (hFR : FreimanRuzsa ℓ c) :
    Endpoints ℓ 1 (fun _ => 1) := by
  have h := endpoints c hFR (p := 1/2) (by norm_num) (by norm_num)
  have cost : unitCost (1/2) = 1 := by
    rw [unitCost,q]
    norm_num
  have wt : tilted (1/2) = fun _ => 1 := by
    funext x
    rw [tilted_eq]
    cases x <;> norm_num [coin,q]
  rwa [cost,wt] at h

end FiniteMath.SymmWeight.Sharp
