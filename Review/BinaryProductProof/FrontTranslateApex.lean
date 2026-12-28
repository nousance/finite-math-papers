module

public import Review.BinaryProductProof.FrontTranslateCut

@[expose] public section

/-! # Complete pairs, clique numbers and apexes

Lemmas 17, 19 and 20 and Proposition 21 of the paper, in the words of the statement file. Every
affine function gives a combination of the functions of the second set, and every combination
comes from an affine function. -/

noncomputable section
namespace SignProjection.Front.Translate

open Set Module
open scoped Classical

variable {m : ℕ} {A B : Set (Space m)}

/-! ## Affine functions -/

theorem affine_dot (φ : Space m →ᵃ[ℝ] ℝ) : ∃ (v : Space m) (c : ℝ), ∀ x, φ x = x ⬝ᵥ v + c := by
  refine ⟨fun j => φ.linear (Pi.single j 1), φ 0, fun x => ?_⟩
  have hx : x = ∑ j, x j • (Pi.single j 1 : Space m) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have : φ.linear x = x ⬝ᵥ fun j => φ.linear (Pi.single j 1) := by
    conv_lhs => rw [hx, map_sum]
    simp only [map_smul, smul_eq_mul]; rfl
  rw [← this]
  exact congrFun φ.decomp x

/-- The affine function with a given vector and a given value at the origin. -/
def affine (v : Space m) (c : ℝ) : Space m →ᵃ[ℝ] ℝ where
  toFun x := x ⬝ᵥ v + c
  linear :=
    { toFun := fun x => x ⬝ᵥ v
      map_add' := fun x y => add_dotProduct x y v
      map_smul' := fun t x => smul_dotProduct t x v }
  map_vadd' x y := by
    change (y + x) ⬝ᵥ v + c = y ⬝ᵥ v + (x ⬝ᵥ v + c)
    rw [add_dotProduct, add_assoc]

/-- The combinations of the functions are the restrictions of the affine functions. -/
theorem mem_span_ofPair (zB : 0 ∈ B) (span : Submodule.span ℝ B = ⊤) {f : A → ℝ} :
    f ∈ Submodule.span ℝ (ofPair A B) ↔ ∃ (v : Space m) (c : ℝ), ∀ x : A, f x = x.val ⬝ᵥ v + c := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem f h =>
      obtain ⟨y, -, rfl | rfl⟩ := h
      · exact ⟨y, 0, fun x => (add_zero _).symm⟩
      · exact ⟨-y, 1, fun x => by simp only [dotProduct_neg]; ring⟩
    | zero => exact ⟨0, 0, fun x => by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨v, c, hf⟩ := hf
      obtain ⟨w, d, hg⟩ := hg
      exact ⟨v + w, c + d, fun x => by rw [Pi.add_apply, hf, hg, dotProduct_add]; ring⟩
    | smul t f _ hf =>
      obtain ⟨v, c, hf⟩ := hf
      exact ⟨t • v, t * c, fun x => by
        rw [Pi.smul_apply, hf, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring⟩
  · rintro ⟨v, c, h⟩
    have one : (1 : A → ℝ) ∈ Submodule.span ℝ (ofPair A B) :=
      Submodule.subset_span ⟨0, zB, .inr (funext fun x => by simp)⟩
    have dot : (fun x : A => x.val ⬝ᵥ v) ∈ Submodule.span ℝ (ofPair A B) := by
      have hv : v ∈ Submodule.span ℝ B := span ▸ Submodule.mem_top
      induction hv using Submodule.span_induction generalizing f c with
      | mem y hy => exact Submodule.subset_span ⟨y, hy, .inl rfl⟩
      | zero =>
        simp only [dotProduct_zero]
        exact Submodule.zero_mem (Submodule.span ℝ (ofPair A B))
      | add v w _ _ hv hw =>
        simp only [dotProduct_add]
        exact Submodule.add_mem _ (hv (f := fun x => x.val ⬝ᵥ v + 0) 0 fun _ => rfl)
          (hw (f := fun x => x.val ⬝ᵥ w + 0) 0 fun _ => rfl)
      | smul t v _ hv =>
        simp only [dotProduct_smul]
        exact Submodule.smul_mem _ t (hv (f := fun x => x.val ⬝ᵥ v + 0) 0 fun _ => rfl)
    have : f = (fun x : A => x.val ⬝ᵥ v) + c • 1 := funext fun x => by simp [h]
    rw [this]
    exact Submodule.add_mem _ dot (Submodule.smul_mem _ c one)

/-- An affine function is determined by its values on a spanning set with the origin. -/
theorem affine_ext (zA : 0 ∈ A) (span : Submodule.span ℝ A = ⊤) {v w : Space m} {c d : ℝ}
    (h : ∀ x ∈ A, x ⬝ᵥ v + c = x ⬝ᵥ w + d) : v = w ∧ c = d := by
  have e : c = d := by simpa using h 0 zA
  refine ⟨dot_ext span fun x hx => ?_, e⟩
  have := h x hx
  rw [e, add_left_inj] at this
  rw [dotProduct_comm v, dotProduct_comm w, this]

/-! ## Lemma 17 -/

theorem complete (pair : BinaryPair A B) {x y : Fin m → Space m} (tri : Triangle A B x y)
    (tight : Tight A B y) :
    (∀ φ : Space m →ᵃ[ℝ] ℝ, (∀ p ∈ A, φ p = 0 ∨ φ p = 1) → ⇑φ ∈ functions B) ∧
    ∀ p : Space m, (∀ q ∈ B, p ⬝ᵥ q = 0 ∨ p ⬝ᵥ q = 1) → p ∈ A := by
  let _ : Fintype A := pair.1.fintype
  obtain ⟨f, spanA, spanB⟩ := pair_flag pair.2.2.1 tri.1 tri.2.1 tri.2.2.1 tri.2.2.2
  have c := pair_config pair.2.2.1 pair.2.2.2.1 pair.2.2.2.2 spanB
  have t := (tight_iff pair spanA y).1 tight
  constructor
  · intro φ bin
    obtain ⟨v, d, hφ⟩ := affine_dot φ
    have mem : (fun x : A => φ x.val) ∈ ofPair A B := t.complete c f
      ((mem_span_ofPair pair.2.2.2.1 spanB).2 ⟨v, d, fun x => hφ x.val⟩)
      fun x => bin x.val x.property
    obtain ⟨z, hz, e | e⟩ := mem
    · obtain ⟨rfl, rfl⟩ := affine_ext (w := z) (d := 0) pair.2.2.1 spanA fun x hx => by
        rw [← hφ, add_zero]; exact congrFun e ⟨x, hx⟩
      exact ⟨v, hz, .inl (funext fun x => by rw [hφ, add_zero])⟩
    · obtain ⟨rfl, rfl⟩ := affine_ext (w := -z) (d := 1) pair.2.2.1 spanA fun x hx => by
        have : φ x = 1 - x ⬝ᵥ z := congrFun e ⟨x, hx⟩
        rw [← hφ, this, dotProduct_neg]; ring
      exact ⟨z, hz, .inr (funext fun x => by rw [hφ, dotProduct_neg]; ring)⟩
  · intro p bin
    -- the affine functions as functions on `A`, and their values at `p`
    let T : (ℝ × Space m) →ₗ[ℝ] (A → ℝ) :=
      { toFun := fun u x => x.val ⬝ᵥ u.2 + u.1
        map_add' := fun u v => funext fun x => by
          simp only [Prod.snd_add, Prod.fst_add, dotProduct_add, Pi.add_apply]; ring
        map_smul' := fun t u => funext fun x => by
          simp only [Prod.smul_snd, Prod.smul_fst, dotProduct_smul, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
    have T_apply : ∀ u (x : A), T u x = x.val ⬝ᵥ u.2 + u.1 := fun _ _ => rfl
    have ker : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.2 fun u u' h => by
      obtain ⟨h2, h1⟩ := affine_ext pair.2.2.1 spanA fun x hx => congrFun h ⟨x, hx⟩
      exact Prod.ext h1 h2
    obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective ker
    let V : (ℝ × Space m) →ₗ[ℝ] ℝ :=
      { toFun := fun u => p ⬝ᵥ u.2 + u.1
        map_add' := fun u v => by
          simp only [Prod.snd_add, Prod.fst_add, dotProduct_add]; ring
        map_smul' := fun t u => by
          simp only [Prod.smul_snd, Prod.smul_fst, dotProduct_smul, smul_eq_mul,
            RingHom.id_apply]; ring }
    have value : ∀ (g : A → ℝ) (v : Space m) (d : ℝ), (∀ x : A, g x = x.val ⬝ᵥ v + d) →
        (V ∘ₗ S) g = p ⬝ᵥ v + d := by
      intro g v d h
      have : g = T (d, v) := funext h
      rw [this, LinearMap.comp_apply, ← LinearMap.comp_apply (f := S), hS]; rfl
    have form : ∀ z, (V ∘ₗ S) (fun x : A => x.val ⬝ᵥ z) = p ⬝ᵥ z := fun z => by
      rw [value _ z 0 fun x => (add_zero _).symm, add_zero]
    obtain ⟨a, ha⟩ := t.point c f (V ∘ₗ S)
      (by rw [value 1 0 1 fun x => by simp, dotProduct_zero, zero_add]) (by
        rintro _ ⟨z, hz, rfl | rfl⟩
        · rw [form]; exact bin z hz
        · rw [value _ (-z) 1 fun x => by rw [dotProduct_neg]; ring, dotProduct_neg]
          rcases bin z hz with h | h <;> rw [h] <;> norm_num)
    have : p = a.val := dot_ext spanB fun z hz => by
      rw [← form z]; exact ha _ ⟨z, hz, .inl rfl⟩
    rw [this]; exact a.property

/-! ## Lemma 19 -/

section Numbers
variable {V X : Type}

def cliqueNumber (G : SimpleGraph V) (k : ℕ) : ℕ := {C ∈ cliques G | C.ncard = k}.ncard

def polynomials (z : Fin m → X → ℝ) (k : ℕ) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ {f | ∃ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k ∧
    f = fun x => MvPolynomial.eval (fun i => z i x) p}

def IsolatedVertex (G : SimpleGraph V) (v : V) : Prop := ∀ w, ¬ G.Adj v w

def UniversalVertex (G : SimpleGraph V) (v : V) : Prop := ∀ w, w ≠ v → G.Adj v w

theorem cliqueNumber_eq [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    cliqueNumber G k = {K : Finset V | G.IsClique ↑K ∧ K.card = k}.ncard := by
  rw [cliqueNumber, ← ncard_image_of_injective _ (Finset.coe_injective (α := V))]
  congr 1
  ext C
  constructor
  · rintro ⟨h, rfl⟩
    have h : G.IsClique C := h
    exact ⟨C.toFinset, ⟨by simpa using h, (ncard_eq_toFinset_card' C).symm⟩, by simp⟩
  · rintro ⟨K, ⟨h, rfl⟩, rfl⟩
    exact ⟨h, ncard_coe_finset K⟩

theorem cliqueNumber_zero [Fintype V] (G : SimpleGraph V) :
    cliqueNumber G 0 = {K : Finset V | G.IsClique ↑K ∧ K.card ≤ 0}.ncard := by
  rw [cliqueNumber_eq]; simp only [Nat.le_zero]

theorem cliqueNumber_succ [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    {K : Finset V | G.IsClique ↑K ∧ K.card ≤ k+1}.ncard =
      cliqueNumber G (k+1) + {K : Finset V | G.IsClique ↑K ∧ K.card ≤ k}.ncard := by
  rw [cliqueNumber_eq, ← ncard_union_eq _ (toFinite _) (toFinite _)]
  · congr 1
    ext K
    simp only [mem_ofPred_eq, mem_union, ← and_or_left]
    exact and_congr_right fun _ => by omega
  · rw [Set.disjoint_left]
    rintro K ⟨-, h⟩ ⟨-, h'⟩
    omega

theorem clique_numbers (pair : BinaryPair A B) {x y : Fin m → Space m} (tri : Triangle A B x y)
    (tight : Tight A B y) {G : SimpleGraph (Fin m)} (hG : G = lexGraph A y ∨
      G = graph ColexLess (xi A y) ∧ (cliques G).ncard = A.ncard) :
    cliqueNumber G 0 = finrank ℝ (polynomials (xi A y) 0) ∧
    ∀ k, (cliqueNumber G (k+1) : ℤ) =
      finrank ℝ (polynomials (xi A y) (k+1)) - finrank ℝ (polynomials (xi A y) k) := by
  let _ : Fintype A := pair.1.fintype
  obtain ⟨f, spanA, spanB⟩ := pair_flag pair.2.2.1 tri.1 tri.2.1 tri.2.2.1 tri.2.2.2
  have c := pair_config pair.2.2.1 pair.2.2.2.1 pair.2.2.2.2 spanB
  have t := (tight_iff pair spanA y).1 tight
  obtain ⟨w, hw, eq, card⟩ : ∃ w, Weight w ∧ G = Front.graph w (xi A y) ∧
      Fintype.card A = cl G Finset.univ := by
    rcases hG with rfl | ⟨rfl, h⟩
    · exact ⟨_, lex_weight m, lexGraph_eq A y, by rw [lexGraph_eq]; exact t.points⟩
    · refine ⟨_, colex_weight m, graph_eq sums_colex _, ?_⟩
      rw [← cl_cliques]
      exact (Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq A)).trans h.symm
  have square : ∀ i, xi A y i * xi A y i = xi A y i := fun i => c.mul_self (f.1 i)
  have dim : ∀ k, {K : Finset (Fin m) | G.IsClique ↑K ∧ K.card ≤ k}.ncard =
      finrank ℝ (polynomials (xi A y) k) := by
    intro k
    rw [polynomials, polynomials_span square, ← count_ncard]
    subst eq
    exact clique_dim c f hw card k
  refine ⟨by rw [cliqueNumber_zero, dim], fun k => ?_⟩
  have := cliqueNumber_succ G k
  rw [dim, dim] at this
  rw [this]; push_cast; ring

theorem isolated_or_universal [Fintype V] {G : SimpleGraph V} (thr : Threshold G)
    (two : 2 ≤ Fintype.card V) :
    ((∃ v, IsolatedVertex G v) ∨ ∃ v, UniversalVertex G v) ∧
    ¬ ((∃ v, IsolatedVertex G v) ∧ ∃ v, UniversalVertex G v) ∧
    ((∃ v, IsolatedVertex G v) ↔
      ∑ k ∈ Finset.range (Fintype.card V + 1), (-1 : ℤ)^k * cliqueNumber G k < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e, U, inj, h⟩ := threshold_iff.1 thr
    have ne : (Finset.univ : Finset V).Nonempty :=
      Finset.card_pos.1 (by rw [Finset.card_univ]; omega)
    obtain ⟨v, -, max⟩ := Finset.univ.exists_max_image e ne
    have last : ∀ w, w ≠ v → (G.Adj w v ↔ v ∈ U) := fun w hw =>
      h w v (lt_of_le_of_ne (max w (Finset.mem_univ w)) (inj.ne hw))
    by_cases mem : v ∈ U
    · exact .inr ⟨v, fun w hw => ((last w hw).2 mem).symm⟩
    · exact .inl ⟨v, fun w hw => mem ((last w hw.ne').1 hw.symm)⟩
  · rintro ⟨⟨v, hv⟩, u, hu⟩
    by_cases e : v = u
    · subst e
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      obtain ⟨w, hw⟩ := exists_ne v
      exact hv w (hu w hw)
    · exact hv u (hu v e).symm
  · have sum : ∑ k ∈ Finset.range (Fintype.card V + 1), (-1 : ℤ)^k * cliqueNumber G k =
        alt G Finset.univ := by
      rw [alt, ← Finset.sum_fiberwise_of_maps_to (g := fun K : Finset V => K.card)
        (t := Finset.range (Fintype.card V + 1))
        (fun K _ => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ K)))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_congr rfl fun K hK => by rw [(Finset.mem_filter.1 hK).2], Finset.sum_const,
        nsmul_eq_mul, mul_comm, cliqueNumber_eq, ← ncard_coe_finset]
      congr 3
      ext K
      simp [mem_cliqueSets]
    rw [sum]
    exact isolated_iff_alt thr two
end Numbers

/-! ## Apexes -/

def Isolated (A B : Set (Space m)) : Prop :=
  ∃ p ∈ A, ∃ x y, Triangle (pointsAt p A) (formsAt p B) x y ∧
    ∃ v, IsolatedVertex (lexGraph (pointsAt p A) y) v

def Apex (A : Set (Space m)) (ρ : Space m) : Prop :=
  ρ ∈ A ∧ ∃ φ : Space m →ᵃ[ℝ] ℝ, φ ρ = 1 ∧ ∀ x ∈ A, x ≠ ρ → φ x = 0

theorem apex_values {X : Type} {Φ : Set (X → ℝ)} {r : X} (h : Front.Apex Φ r) :
    ∃ g ∈ Submodule.span ℝ Φ, g r = 1 ∧ ∀ x, x ≠ r → g x = 0 :=
  ⟨_, h, Pi.single_eq_same _ _, fun _ hx => Pi.single_eq_of_ne hx _⟩

/-- The points without one, as a part of the points. -/
def others (A : Set (Space m)) (r : A) : (A \ {r.val} : Set (Space m)) ≃ {x : A | x ≠ r} where
  toFun z := ⟨⟨z.val, z.property.1⟩, fun h => z.property.2 (congrArg Subtype.val h)⟩
  invFun x := ⟨x.val.val, x.val.property, fun h => x.property (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem ofPair_others (r : A) : ofPair (A \ {r.val}) B =
    pull (others A r) (trace (ofPair A B) {x | x ≠ r}) := by
  ext f
  constructor
  · rintro ⟨z, hz, rfl | rfl⟩
    · exact ⟨_, ⟨_, ⟨z, hz, .inl rfl⟩, rfl⟩, rfl⟩
    · exact ⟨_, ⟨_, ⟨z, hz, .inr rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨z, hz, rfl | rfl⟩, rfl⟩, rfl⟩
    · exact ⟨z, hz, .inl rfl⟩
    · exact ⟨z, hz, .inr rfl⟩

theorem without_apex {A B : Set (Space (m+1))} (pair : BinaryPair A B)
    (chain : ∃ S : Fin (m+2) → Set (Space (m+1)), Chain A B S) {ρ : Space (m+1)}
    (apex : Apex A ρ) :
    finrank ℝ (vectorSpan ℝ (A \ {ρ})) = m ∧
    ∃ S : Fin (m+1) → Set (Space (m+1)), Chain (A \ {ρ}) B S := by
  let _ : Fintype A := pair.1.fintype
  obtain ⟨p, hp, x, y, tri⟩ := (chain_iff pair).1 chain
  obtain ⟨f, spanA, spanB, c⟩ := triangle_at pair hp tri
  obtain ⟨hρ, φ, one, zero⟩ := apex
  constructor
  · obtain ⟨u, d, hφ⟩ := affine_dot φ
    have two : ∃ q ∈ A, q ≠ ρ := by
      obtain ⟨-, p, q, hp, -, diag⟩ := id f
      by_cases e : p.val = ρ
      · refine ⟨q 0, (q 0).property, fun e' => ?_⟩
        have := diag 0
        rw [Subtype.ext (e'.trans e.symm), hp] at this
        exact zero_ne_one this
      · exact ⟨p, p.property, e⟩
    have ne : u ≠ 0 := by
      rintro rfl
      obtain ⟨q, hq, hne⟩ := two
      have h1 := zero q hq hne
      rw [hφ, dotProduct_zero] at h1 one
      rw [h1] at one
      exact zero_ne_one one
    have less : finrank ℝ (vectorSpan ℝ (A \ {ρ})) < m+1 := by
      refine (Submodule.finrank_lt fun top => ne (dotProduct_self_eq_zero.1 ?_)).trans_eq
        (finrank_fin_fun ℝ)
      refine (vectorSpan_zero (A \ {ρ}) u).2 ⟨-d, fun r hr => ?_⟩ u (top ▸ Submodule.mem_top)
      have := zero r hr.1 hr.2
      rw [hφ] at this
      linarith
    have all : vectorSpan ℝ A = ⊤ := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ pair.2.2.1, ← spanA]
      congr 1
      simp
    have more := finrank_vectorSpan_insert_le_set ℝ (A \ {ρ}) ρ
    rw [insert_sdiff_singleton, insert_eq_of_mem hρ, all, finrank_top, finrank_fin_fun] at more
    omega
  · obtain ⟨j, g⟩ := c.remove_flag f ⟨ρ, hρ⟩
    refine (chain_flag (T := A \ {ρ}) fun φ hφ x hx => functions_bin pair φ hφ x hx.1).2
      ⟨fun i z => xiAt A p y (j.succAbove i) (others A ⟨ρ, hρ⟩ z).val, ?_⟩
    rw [ofPair_others (⟨ρ, hρ⟩ : A)]
    exact pull_flag (others A ⟨ρ, hρ⟩) g

theorem apex (pos : 1 ≤ m) (pair : BinaryPair A B) (full : FullyTight A B)
    (iso : Isolated A B) : ∃ ρ, Apex A ρ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
  let _ : Fintype A := pair.1.fintype
  obtain ⟨p, hp, x, y, tri, v, hv⟩ := iso
  obtain ⟨f, -, spanB, -⟩ := triangle_at pair hp tri
  rw [lexGraph_at] at hv
  obtain ⟨r, hr⟩ := ((fullyTight_iff pair).1 full).apex f ⟨v, hv⟩
  obtain ⟨g, hg, one, zero⟩ := apex_values hr
  obtain ⟨u, d, h⟩ := (mem_span_ofPair pair.2.2.2.1 spanB).1 hg
  exact ⟨r.val, r.property, affine u d, (h r).symm.trans one, fun z hz ne =>
    (h ⟨z, hz⟩).symm.trans (zero _ fun e => ne (congrArg Subtype.val e))⟩

end SignProjection.Front.Translate
