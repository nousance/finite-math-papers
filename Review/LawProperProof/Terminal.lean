module

public import Review.LawProperProof.Occur
public import FiniteMath.FiniteLaw.Moving.Terminal

/-! For any law with two letters, including the uniform ones, a space of
codimension `k` has less than the largest possible mass unless `k` of its
coordinates vanish or copy other coordinates. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Filter Finset Matrix JSS.Moving JSS.Extremizer JSS.Shannon.Residual JSS.Sparse
open scoped Classical Topology

variable {q : ℕ} [Fact q.Prime]

/-- Some `k` coordinates vanish or are multiples of coordinates outside this set. -/
def HasPattern {J : Type} [Fintype J] (S : Submodule (ZMod q) (J → ZMod q)) (k : ℕ) : Prop :=
  ∃ p : J → Prop, Fintype.card {j // p j} = k ∧ ∀ i : {j // p j},
    (∀ x ∈ S, x i = 0) ∨ ∃ s : {j // ¬p j}, ∃ u : (ZMod q)ˣ, ∀ x ∈ S, x i = (u : ZMod q) * x s

/-- The weak comparison of a mixed split with the two pure ones. -/
theorem mixed_le {μ : ZMod q → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1) {d m : ℕ}
    (hd : 0 < d) (hm : m ≤ d) :
    μ 0 ^ (d-m) * collision μ m ≤ max (μ 0 ^ d) (collision μ d) := by
  obtain ⟨x₀,hx₀⟩ : ∃ x, 0 < μ x := by
    by_contra! h
    exact zero_ne_one ((sum_eq_zero (s := univ) (f := μ)
      fun i _ => (h i).antisymm (hμ i)).symm.trans hs)
  let : Nonempty {x // 0 < μ x} := ⟨⟨x₀,hx₀⟩⟩
  let u : {x // 0 < μ x} → ℝ := fun x => μ x.val
  have hu : ∀ i, 0 < u i := fun i => i.property
  have hu1 : ∑ i, u i = 1 := (sum_positive_support μ hμ id rfl).trans hs
  have hc (j : ℕ) : RateGap.collision u j = collision μ j := collision_positive_support μ hμ j
  let B := RateGap.base (μ 0) u d
  have hB : 0 < B := RateGap.base_pos _ hu d
  have h1 : μ 0 ^ (d-m) ≤ B ^ (((d-m : ℕ) : ℝ)/d) := by
    rw [← RateGap.pow_rpow_ratio (hμ 0) hd (d-m)]
    exact Real.rpow_le_rpow (pow_nonneg (hμ 0) d) (le_max_left _ _) (by positivity)
  have h2 : collision μ m ≤ B ^ ((m : ℝ)/d) := by
    rw [← hc m]
    exact (RateGap.collision_interpolation hu hu1 hd hm).trans
      (Real.rpow_le_rpow (RateGap.collision_pos hu d).le (le_max_right _ _) (by positivity))
  have h3 : B = max (μ 0 ^ d) (collision μ d) := by
    change max _ _ = _
    rw [hc d]
  rw [← h3]
  refine (mul_le_mul h1 h2 (sum_nonneg fun x _ => pow_nonneg (hμ x) _)
    (Real.rpow_nonneg hB.le _)).trans_eq ?_
  rw [← Real.rpow_add hB,← add_div,← Nat.cast_add,Nat.sub_add_cancel hm,
    div_self (by exact_mod_cast hd.ne'),Real.rpow_one]

theorem pattern_gap (μ : ZMod q → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1)
    (hn : ∃ x y, μ x ≠ μ y) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hmax : ∀ x, μ x ≤ ρ)
    (d : ℕ) (hd : 0 < d) :
    ∃ η : ℝ, 0 < η ∧ ∀ (J : Type) [Fintype J] [DecidableEq J]
      (S : Submodule (ZMod q) (J → ZMod q)),
      d ≤ Module.finrank (ZMod q) ((J → ZMod q) ⧸ S) → ¬HasPattern S d →
      (∑ x : J → ZMod q, if x ∈ S then JSS.maskMass μ x else 0) ≤
        max (μ 0 ^ d) (collision μ d) - η := by
  have gaps (j : ℕ) : ∃ η : ℝ, 0 < η ∧ (0 < j → ∀ (F : Type) [Fintype F] [DecidableEq F]
      (L : (F → ZMod q) →ₗ[ZMod q] ZMod q),
      L ≠ 0 → ¬ IsCopy μ L → formMoment μ L j ≤ collision μ j - η) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨1,one_pos,fun h => (lt_irrefl _ h).elim⟩
    · obtain ⟨η,hη,h⟩ := noncopy_uniform_gap μ hμ hs hn hρ hρ1 hmax hj
      exact ⟨η,hη,fun _ => h⟩
  choose η₀ hη₀ hgap using gaps
  have hpos : 0 < collision μ d := by
    obtain ⟨x₀,hx₀⟩ : ∃ x, 0 < μ x := by
      by_contra! h
      exact zero_ne_one ((sum_eq_zero (s := univ) (f := μ)
        fun i _ => (h i).antisymm (hμ i)).symm.trans hs)
    exact sum_pos' (fun x _ => pow_nonneg (hμ x) _) ⟨x₀,mem_univ _,pow_pos hx₀ _⟩
  obtain ⟨η,hη,hfin⟩ := finite_strict_gap
    (fun m : Fin (d+1) => μ 0 ^ (d - m.val) * (collision μ m.val - η₀ m.val / m.val))
    (max (μ 0 ^ d) (collision μ d)) (fun m => m.val = 0) (by
      intro m hm
      have hm' : (0:ℝ) < m.val := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hle := mixed_le hμ hs hd (Nat.le_of_lt_succ m.isLt)
      have hfrac : 0 < η₀ m.val / m.val := div_pos (hη₀ _) hm'
      rcases (pow_nonneg (hμ 0) (d - m.val)).eq_or_lt with h0 | h0
      · rw [← h0,zero_mul]
        exact hpos.trans_le (le_max_right _ _)
      · nlinarith [mul_pos h0 hfrac])
  refine ⟨η,hη,?_⟩
  intro J _ _ S hcod hbad
  obtain ⟨p,hc,V,hV⟩ := JSS.sparse_pivots S hcod
  let L : {j // p j} → ({j // ¬p j} → ZMod q) →ₗ[ZMod q] ZMod q :=
    fun i => (LinearMap.proj i).comp V
  have hex : ∃ i, L i ≠ 0 ∧ ¬IsCopy μ (L i) := by
    by_contra! h
    apply hbad
    refine ⟨p,hc,fun i => ?_⟩
    by_cases h0 : L i = 0
    · left
      intro x hx
      calc
        x i = L i (fun j => x j) := hV x hx i
        _ = 0 := by rw [h0]; rfl
    · obtain ⟨s,u,_,hu⟩ := h i h0
      right
      exact ⟨s,u,fun x hx => (hV x hx i).trans (hu _)⟩
  obtain ⟨i₀,h0,hcopy⟩ := hex
  refine (pivot_mass_le_graph μ hμ p V (fun x => x ∈ S) hV).trans ?_
  change graphMass μ L ≤ _
  let Z := {i // L i = 0}
  let Q := {i // L i ≠ 0}
  have hQ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨⟨i₀,h0⟩⟩
  have hsum : Fintype.card Z + Fintype.card Q = d := by
    have he := Fintype.sum_subtype_add_sum_subtype (fun i => L i = 0) (fun _ => (1 : ℕ))
    simpa only [sum_const, card_univ, smul_eq_mul, mul_one, hc] using he
  have hprod : (∑ x : {j // ¬p j} → ZMod q, JSS.maskMass μ x * ∏ i : Q, μ (L i x)) ≤
      collision μ (Fintype.card Q) - η₀ (Fintype.card Q) / Fintype.card Q :=
    product_gap hQ rfl (JSS.maskMass μ) (JSS.maskMass_nonneg hμ)
      (fun i : Q => fun x => μ (L i x)) (fun i x => hμ _) ⟨i₀,h0⟩
      (fun i => nonzero_form_moment_le μ hμ hs (L i) i.property _)
      (hgap _ hQ _ (L i₀) h0 hcopy)
  have he (x : {j // ¬p j} → ZMod q) : (∏ i, μ (L i x)) =
      μ 0 ^ Fintype.card Z * ∏ i : Q, μ (L i x) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => L i = 0) (fun i => μ (L i x))]
    have hz (i : Z) : μ (L i x) = μ 0 := by rw [i.property]; rfl
    simp_rw [hz]
    simp only [prod_const, card_univ]
    rfl
  unfold graphMass
  simp_rw [he, mul_left_comm (JSS.maskMass μ _) (μ 0 ^ Fintype.card Z)]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hprod (pow_nonneg (hμ 0) _)).trans ?_
  have hf := hfin ⟨Fintype.card Q,by omega⟩ (by dsimp only; omega)
  dsimp only at hf
  rwa [show d - Fintype.card Q = Fintype.card Z by omega] at hf

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {k : ℕ} {b : ι → ZMod q}

/-- The geometric family of the patterns, for the reduction lemmas. -/
def family (k : ℕ) : ExceptionalFamily q := fun _ _ _ S => HasPattern S k

/-- Near a law with two letters every other space on boundedly many coordinates
has mass at most `τ`, which is below the leading base. -/
theorem terminal_pattern (law : Law w) (two : Two w) (hb : Function.Injective b)
    (hq : Fintype.card ι < q) (hk : 0 < k) (C : ℕ) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ < Exact.base b w k ∧
      ∀ᶠ v in near w, SpaceGap v b k C τ (family k) := by
  have hmiss : ∃ y : ZMod q, ∀ i, b i ≠ y := by
    by_contra! h
    have := Fintype.card_le_of_surjective b h
    rw [ZMod.card] at this
    omega
  obtain ⟨y₀,hy₀⟩ := hmiss
  have hzero : symbolMass w b y₀ = 0 := by
    unfold symbolMass
    exact sum_eq_zero fun i _ => ite_eq_right (hy₀ i)
  obtain ⟨i₀,j₀,_,hi₀,_⟩ := id two
  have hn : ∃ x y, symbolMass w b x ≠ symbolMass w b y :=
    ⟨b i₀,y₀,by rw [symbolMass_letter hb,hzero]; exact hi₀.ne'⟩
  let : Nonempty ι := ⟨i₀⟩
  obtain ⟨m, _, hmax⟩ := exists_max_image univ w univ_nonempty
  have hmass : ∀ x, symbolMass w b x ≤ w m := by
    intro x
    by_cases h : ∃ i, b i = x
    · obtain ⟨i,rfl⟩ := h
      rw [symbolMass_letter hb]
      exact hmax i (mem_univ _)
    · push Not at h
      have : symbolMass w b x = 0 := sum_eq_zero fun i _ => ite_eq_right (h i)
      rw [this]
      exact law.1 m
  obtain ⟨η,hη,hgap⟩ := pattern_gap (symbolMass w b) (symbolMass_nonneg law.1)
    (symbolMass_sum law.2) hn (law.1 m) (law.lt_one two m) hmass k hk
  let M := Exact.base b w k
  refine ⟨max 0 (M-η/2),le_max_left _ _,max_lt (law.base_pos b k) (sub_lt_self _ (by positivity)),?_⟩
  have margin : ∀ᶠ v in near w, (∑ i, max (w i) (v i)) ^ C < 1 + η/2 := by
    have hc : Continuous (fun u : ι → ℝ => (∑ i, max (w i) (u i)) ^ C) := by fun_prop
    apply (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
    simp only [max_self,law.2,one_pow]
    linarith
  filter_upwards [margin,eventually_positive w] with v hclose hv
  intro J _ _ size S hdim hbad
  have hcod : k ≤ Module.finrank (ZMod q) ((J → ZMod q) ⧸ S) := by
    have h := S.finrank_quotient_add_finrank
    rw [Module.finrank_pi] at h
    omega
  have h := hgap J S hcod hbad
  rw [← symbolMass_subspace_mass w b S,symbolMass_collision hb k,symbolMass_zero] at h
  rw [← residue_base b w k] at h
  change (∑ x : J → ι, if b ∘ x ∈ S then ∏ j, w (x j) else 0) ≤ M - η at h
  exact (local_change law (fun i => (hv.1 i).le) size (fun x => b ∘ x ∈ S)).trans
    (le_trans (by linarith only [h,hclose]) (le_max_right _ _))

variable {F : Type*} [Field F] {a : ι → F} {α β : Type} [LinearOrder α] [Fintype α] [Fintype β]

/-- Residue columns in an exceptional space force a pattern of the letters. -/
theorem force_pattern (ref : SameProducts a b) (X : Matrix α β ι) (R : Finset α)
    (S : Submodule (ZMod q) (R → ZMod q)) (hS : HasPattern S k)
    (hX : ∀ j, (fun i : R => b (X i.val j)) ∈ S) : Occurs a k X := by
  obtain ⟨p,hc,hp⟩ := hS
  let P : Finset α := (univ.filter p).map ⟨Subtype.val,Subtype.val_injective⟩
  have hP {i : α} : i ∈ P ↔ ∃ h : i ∈ R, p ⟨i,h⟩ := by
    simp [P]
  apply occurs_of_rows P (by rw [card_map,← hc,Fintype.card_subtype])
  intro i hi
  obtain ⟨hiR,hip⟩ := hP.mp hi
  rcases hp ⟨⟨i,hiR⟩,hip⟩ with h | ⟨s,u,h⟩
  · exact Or.inl fun j => (ref.zero _).mp (h _ (hX j))
  have hrel (j : β) : b (X i j) = (u : ZMod q) * b (X s.val.val j) := h _ (hX j)
  by_cases h0 : ∃ j, a (X s.val.val j) ≠ 0
  · obtain ⟨j₀,hj₀⟩ := h0
    right
    refine ⟨s.val.val,fun hs => ?_,a (X i j₀)/a (X s.val.val j₀),fun j => ?_⟩
    · obtain ⟨_,hs⟩ := hP.mp hs
      exact s.property hs
    · rw [div_mul_eq_mul_div,eq_div_iff hj₀,← ref.prod,hrel j,hrel j₀]
      ring
  · push Not at h0
    left
    intro j
    apply (ref.zero _).mp
    rw [hrel j,(ref.zero _).mpr (h0 j),mul_zero]

end JSS.Proper
