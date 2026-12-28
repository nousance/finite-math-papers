module

public import Review.CubeSectionLanguageProof.ExampleBridge
public import Review.CubeSectionLanguageProof.LangClauses
public import Review.CubeSectionLanguageProof.AsFormulas
public import Review.CubeSectionProof.FixedGrowth
public import Review.CubeSectionExtraProof.GraphFamily

@[expose] public section

/-! # Proposition 11.6: arity three

A relation of arity at most three that does not satisfy (CA) has a full restriction with one fixed
coordinate, and the parallel restriction has three of its four tuples. So it is a clause with three
literals. Such a clause gives, with one further variable, the counts `2^k + a` for the numbers `a` of
independent sets of graphs on `k` vertices, which are more than polynomially many. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLanguages.Lang

open Finset
open scoped Classical

/-- A relation of arity at most three that is not a clause with three literals satisfies (CA). -/
theorem ca_ternary {R : Relation} (h3 : R.arity ≤ 3)
    (h : ¬ (R.arity = 3 ∧ ∃ ξ, R.tuples = {ξ}ᶜ)) : CA {R} := by
  rintro S rfl s p hp B hB ⟨β, hβ⟩ β'
  have hs : s ≤ S.arity := by simpa using Fintype.card_le_of_surjective p hp
  rw [restrict_full] at hβ
  rw [restrict_affine]
  by_cases hB0 : B = ∅
  · subst hB0
    rw [Subsingleton.elim β' β, Set.inter_eq_right.2 hβ]
    exact closed3_cyl _ _
  have hB1 : 1 ≤ #B := card_pos.2 (ne_empty_iff_nonempty.1 hB0)
  have hs3 : s = 3 := by omega
  have hr3 : S.arity = 3 := by omega
  obtain ⟨i, rfl⟩ := card_eq_one.1 (show #B = 1 by omega)
  have hbij : Function.Bijective p :=
    (Fintype.bijective_iff_surjective_and_card p).2 ⟨hp, by simp [hs3, hr3]⟩
  by_contra hc
  unfold Closed3 at hc
  push Not at hc
  obtain ⟨x, hx, y, hy, z, hz, hξ⟩ := hc
  have hξc : x + y + z ∈ cyl {i} (ext {i} β') := closed3_cyl _ _ x hx.2 y hy.2 z hz.2
  have hξQ : x + y + z ∉ minor S p := fun hm => hξ ⟨hm, hξc⟩
  have add_self : ∀ a : Fin s → ZMod 2, a + a = 0 := fun a => by
    funext j; exact CharTwo.add_self_eq_zero (a j)
  -- the four tuples of the parallel restriction
  have hxy : x ≠ y := by
    rintro rfl
    apply hξQ
    rw [add_self, zero_add]; exact hz.1
  have hxz : x ≠ z := by
    rintro rfl
    apply hξQ
    rw [add_right_comm, add_self, zero_add]; exact hy.1
  have hyz : y ≠ z := by
    rintro rfl
    apply hξQ
    rw [add_assoc, add_self, add_zero]; exact hx.1
  have hfour : ({x, y, z, x + y + z} : Set (Fin s → ZMod 2)) = cyl {i} (ext {i} β') := by
    apply Set.eq_of_subset_of_ncard_le
    · rintro w (rfl | rfl | rfl | rfl)
      · exact hx.2
      · exact hy.2
      · exact hz.2
      · exact hξc
    · have h4 : 2^(s-1) = 4 := by rw [hs3]; norm_num
      rw [ncard_cyl, Fintype.card_fin, card_singleton, h4]
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
        Set.ncard_singleton]
      · rintro hw
        exact hξQ ((Set.mem_singleton_iff.1 hw) ▸ hz.1)
      · rintro (hw | hw)
        · exact hyz hw
        · exact hξQ ((Set.mem_singleton_iff.1 hw) ▸ hy.1)
      · rintro (hw | hw | hw)
        · exact hxy hw
        · exact hxz hw
        · exact hξQ ((Set.mem_singleton_iff.1 hw) ▸ hx.1)
    · exact Set.toFinite _
  have honly : ∀ w, w ∉ minor S p → w = x + y + z := by
    intro w hw
    have h1 : w i ≠ ext {i} β i := fun he => hw (hβ fun j hj => by rw [mem_singleton.1 hj]; exact he)
    have h2 : (x + y + z) i ≠ ext {i} β i :=
      fun he => hξQ (hβ fun j hj => by rw [mem_singleton.1 hj]; exact he)
    have h12 : w i = (x + y + z) i := by
      revert h1 h2
      generalize w i = a
      generalize (x + y + z) i = b
      generalize ext {i} β i = c
      revert a b c
      decide
    have hwc : w ∈ cyl {i} (ext {i} β') := by
      intro j hj
      rw [mem_singleton.1 hj, h12]
      exact hξc i (mem_singleton_self i)
    rw [← hfour] at hwc
    rcases hwc with rfl | rfl | rfl | hw'
    · exact absurd hx.1 hw
    · exact absurd hy.1 hw
    · exact absurd hz.1 hw
    · exact hw'
  let e := Equiv.ofBijective p hbij
  refine h ⟨hr3, (x + y + z) ∘ p, ?_⟩
  ext t
  have ht : t ∈ S.tuples ↔ t ∘ e.symm ∈ minor S p := by
    have : (t ∘ e.symm) ∘ p = t := by
      funext a
      exact congrArg t (e.symm_apply_apply a)
    show _ ↔ (t ∘ e.symm) ∘ p ∈ S.tuples
    rw [this]
  rw [ht, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro hm rfl
    refine hξQ ?_
    have : ((x + y + z) ∘ p) ∘ e.symm = x + y + z := by
      funext a
      exact congrArg (x + y + z) (e.apply_symm_apply a)
    rwa [this] at hm
  · intro hne
    by_contra hm
    apply hne
    rw [← honly _ hm]
    funext a
    exact (congrArg t (e.symm_apply_apply a)).symm

/-- With a clause with three literals, `2^k + a` is a count on `k + 1` variables for the number `a` of
independent sets of a graph on `k` vertices. -/
theorem clause_graph {L : Set Relation} {R : Relation} (hR : R ∈ L) (h3 : R.arity = 3)
    {ξ : Fin R.arity → ZMod 2} (h : R.tuples = {ξ}ᶜ) {k a : ℕ} (ha : a ∈ graphs k) :
    2^k + a ∈ counts L (k+1) := by
  obtain ⟨G, rfl⟩ := ha
  obtain ⟨r, h1, T⟩ := R
  simp only at h3 ξ h
  subst h3
  have hidx : ∀ η : Fin 3 → ZMod 2, ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ η i = η j ∧
      ∀ m, m = i ∨ m = j ∨ m = l := by decide
  obtain ⟨i, j, l, hij, hil, hjl, hσ, hall⟩ := hidx ξ
  let S : Finset (Option (Fin k) → ZMod 2) := univ.filter fun x => ∀ u v, G.Adj u v →
    ¬ (x none = ξ l ∧ x (some u) = ξ i ∧ x (some v) = ξ i)
  let ι := {q : Fin k × Fin k // G.Adj q.1 q.2}
  have hS : #S ∈ counts L (k+1) := by
    refine counts_of_mem (Ω := Option (Fin k)) (ι := ι) (by simp) (fun _ => ⟨3, h1, T⟩) (fun _ => hR)
      (fun t => fun m : Fin 3 => if m = l then none else if m = i then some t.1.1 else some t.1.2)
      S fun x => ?_
    have key : ∀ u v : Fin k, ((fun m : Fin 3 => x (if m = l then none else if m = i then some u
        else some v)) = ξ ↔ x none = ξ l ∧ x (some u) = ξ i ∧ x (some v) = ξ i) := by
      intro u v
      constructor
      · intro hx
        refine ⟨?_, ?_, ?_⟩
        · simpa using congrFun hx l
        · simpa [hil] using congrFun hx i
        · simpa [hjl, hij.symm, hσ] using congrFun hx j
      · rintro ⟨h1, h2, h3⟩
        funext m
        rcases hall m with rfl | rfl | rfl
        · simpa [hil] using h2
        · simpa [hjl, hij.symm, hσ] using h3
        · simpa using h1
    simp only [S, mem_filter, mem_univ, true_and]
    constructor
    · intro hx t
      show (fun m : Fin 3 => x (if m = l then none else if m = i then some t.1.1
        else some t.1.2)) ∈ T
      rw [h]
      exact fun hc => hx _ _ t.2 ((key _ _).1 hc)
    · intro hx u v huv hc
      have h2 : (fun m : Fin 3 => x (if m = l then none else if m = i then some u else some v)) ∈ T :=
        hx ⟨(u, v), huv⟩
      rw [h] at h2
      exact h2 ((key u v).2 hc)
  have hcard : #S = 2^k + {A : Finset (Fin k) | G.IsIndepSet (A : Set (Fin k))}.ncard := by
    let I : Finset (Finset (Fin k)) := univ.filter fun A => G.IsIndepSet (A : Set (Fin k))
    have hI : {A : Finset (Fin k) | G.IsIndepSet (A : Set (Fin k))}.ncard = #I := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext A
      simp [I]
    have ne_iff : ∀ a b : ZMod 2, a ≠ b ↔ a = b + 1 := by decide
    rw [hI, ← card_filter_add_card_filter_not (s := S) (fun x => x none ≠ ξ l)]
    congr 1
    · have h2 : #(univ : Finset (Fin k → ZMod 2)) = 2^k := by
        rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rw [← h2]
      refine card_bij' (fun x _ u => x (some u)) (fun y _ o => o.elim (ξ l + 1) y) ?_ ?_ ?_ ?_
      · exact fun _ _ => mem_univ _
      · intro y _
        simp only [S, mem_filter, mem_univ, true_and, Option.elim_none, Option.elim_some]
        have : ξ l + 1 ≠ ξ l := (ne_iff _ _).2 rfl
        exact ⟨fun u v _ hc => this hc.1, this⟩
      · intro x hx
        funext o
        cases o with
        | none => exact ((ne_iff _ _).1 (mem_filter.1 hx).2).symm
        | some u => rfl
      · exact fun _ _ => rfl
    · refine card_bij' (fun x _ => univ.filter fun u => x (some u) = ξ i)
        (fun A _ o => o.elim (ξ l) fun u => if u ∈ A then ξ i else ξ i + 1) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [S, mem_filter, mem_univ, true_and, not_not] at hx
        simp only [I, mem_filter, mem_univ, true_and]
        intro u hu v hv _ huv
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
        exact hx.1 u v huv ⟨hx.2, hu, hv⟩
      · intro A hA
        simp only [I, mem_filter, mem_univ, true_and] at hA
        simp only [S, mem_filter, mem_univ, true_and, not_not, Option.elim_none, Option.elim_some,
          and_true]
        intro u v huv hc
        have hmem : ∀ w, (if w ∈ A then ξ i else ξ i + 1) = ξ i → w ∈ A := by
          intro w hw
          by_contra hn
          rw [ite_eq_right hn] at hw
          exact (ne_iff _ _).2 rfl hw
        exact hA (mem_coe.2 (hmem u hc.1)) (mem_coe.2 (hmem v hc.2)) huv.ne huv
      · intro x hx
        simp only [S, mem_filter, mem_univ, true_and, not_not] at hx
        funext o
        cases o with
        | none => exact hx.2.symm
        | some u =>
          simp only [Option.elim_some, mem_filter, mem_univ, true_and]
          split_ifs with hu
          · exact hu.symm
          · exact ((ne_iff _ _).1 hu).symm
      · intro A _
        ext u
        refine mem_filter.trans ⟨fun hw => ?_, fun hu => ⟨mem_univ _, ?_⟩⟩
        · by_contra hn
          have h2 : (if u ∈ A then ξ i else ξ i + 1) = ξ i := hw.2
          rw [ite_eq_right hn] at h2
          exact (ne_iff _ _).2 rfl h2
        · show (if u ∈ A then ξ i else ξ i + 1) = ξ i
          rw [ite_eq_left hu]
  rwa [hcard] at hS

theorem graphs_spectrum (k : ℕ) : graphs k = (_root_.CliqueCounts.spectrum k : Set ℕ) := by
  have key (G : SimpleGraph (Fin k)) : (_root_.CubeSections.Quasi.indep G).card =
      {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext S
    simp [_root_.CubeSections.Quasi.indep]
  ext q
  constructor
  · rintro ⟨G, rfl⟩
    rw [← key]
    exact _root_.CubeSections.Quasi.indep_spectrum G (Fintype.card_fin k)
  · intro h
    obtain ⟨G, h⟩ := _root_.CubeSections.Quasi.spectrum_indep h
    exact ⟨G, h.trans (key G)⟩

/-- If `2^k + a` is a count on `k + 1` variables for every `a ∈ Γ(k)`, then no polynomial in `k` bounds
the number of counts on `k + 1` variables that are at least `2^k`. -/
theorem graph_growth {L : Set Relation} (h : ∀ k, 1 ≤ k → ∀ a ∈ graphs k, 2^k + a ∈ counts L (k+1)) :
    ¬ ∃ C e : ℕ, ∀ᶠ k in Filter.atTop, {a ∈ counts L (k+1) | 2^k ≤ a}.ncard ≤ C * (k+1)^e := by
  rintro ⟨C, e, hC⟩
  obtain ⟨K, hK0, hK⟩ := (_root_.CubeSections.fixed_growth (d := e+2) (α := 1/2^(e+2))
    (by
      rw [pow_succ (2:ℝ) (e+2), ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity)]
      norm_num) (by field_simp; norm_num)).1
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (hC.and hK)
  let k := max (max n 1) (K * C)
  have hkn : n ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  have hk1 : 1 ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have hkC : K * C ≤ k := le_max_right _ _
  obtain ⟨h1, h2, -⟩ := hn k hkn
  have h3 : (_root_.CubeSections.graphTail k (1/2^(e+2))).ncard ≤
      {a ∈ counts L (k+1) | 2^k ≤ a}.ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun a => 2^k + a) ?_ ?_
      ((counts_finite L (k+1)).subset fun _ ha => ha.1)
    · intro a ha
      refine ⟨h k hk1 a ?_, Nat.le_add_right _ _⟩
      rw [graphs_spectrum]
      exact ha.1
    · exact fun a _ b _ hab => Nat.add_left_cancel hab
  have hd : e + 1 ≤ 2^(e+2) - 1 := by
    have : e + 2 < 2^(e+2) := Nat.lt_two_pow_self
    omega
  have h4 : (k+1)^(e+1) ≤ K * C * (k+1)^e :=
    calc (k+1)^(e+1) ≤ (k+1)^(2^(e+2) - 1) := Nat.pow_le_pow_right (by omega) hd
      _ ≤ K * _ := h2
      _ ≤ K * (C * (k+1)^e) := Nat.mul_le_mul_left K (h3.trans h1)
      _ = K * C * (k+1)^e := by ring
  have h5 : k + 1 ≤ K * C := by
    rw [pow_succ'] at h4
    exact Nat.le_of_mul_le_mul_right h4 (by positivity)
  omega

end FiniteMath.Verification.CubeSectionLanguages.Lang

namespace FiniteMath.Verification.CubeSectionExamples.Bridge

open Finset Filter
open scoped Classical

/-- Proposition 11.6. -/
theorem arity_three_proof (L : Set Relation) (hL : ∀ R ∈ L, R.arity ≤ 3) :
    (L ∩ clauses3 = ∅ → CA L) ∧
    ((L ∩ clauses3).Nonempty →
      (∀ k, 1 ≤ k → ∀ a ∈ graphs k, 2^k + a ∈ counts L (k+1)) ∧
      ¬ ∃ C e : ℕ, ∀ᶠ k in atTop, {a ∈ counts L (k+1) | 2^k ≤ a}.ncard ≤ C * (k+1)^e) := by
  constructor
  · intro h
    rw [ca_iff]
    intro R hR
    have hR' : ofL R ∈ L := hR
    refine CubeSectionLanguages.Lang.ca_ternary (R := R) (hL _ hR') (fun hc => ?_) R rfl
    have : ofL R ∈ L ∩ clauses3 := ⟨hR', hc⟩
    rw [h] at this
    exact this
  · rintro ⟨R, hR, h3, ξ, hξ⟩
    have h1 : ∀ k, 1 ≤ k → ∀ a ∈ CubeSectionLanguages.graphs k,
        2^k + a ∈ CubeSectionLanguages.counts (lang L) (k+1) := fun k _ a ha =>
      CubeSectionLanguages.Lang.clause_graph (toL_mem hR) h3 (ξ := ξ) hξ ha
    simp only [counts_eq, graphs_eq]
    exact ⟨h1, CubeSectionLanguages.Lang.graph_growth h1⟩

end FiniteMath.Verification.CubeSectionExamples.Bridge
