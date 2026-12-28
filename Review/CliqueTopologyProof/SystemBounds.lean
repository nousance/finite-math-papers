module

public import Review.CliqueTopologyProof.SystemScales
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # The two bounds of the search, and why it is finite

The antichains that are missing when only the points before `s` are given have a point from `s` on. If the
sum of at most `r` powers `2^(-x)` is given, then the numbers `x` are bounded. -/

noncomputable section
namespace CliqueTopology.Steps

open Finset
open scoped Classical

lemma d_single {W K : Type} (σ : System W K) (p : W) : σ.d {p} = #(σ.N p) := by rw [System.d, singleton_biUnion]

/-! ## The two bounds -/

/-- What is missing in the sum when only the points before `s` are given. -/
def missing (k₀ n₀ δ : ℕ) {w : ℕ} (σ : System (Fin w) ℕ) (s : Fin w) : ℚ :=
  share k₀ n₀ δ w - ∑ S ∈ antichains σ.order with ∀ p ∈ S, p < s, (2:ℚ)^(-(σ.d S : ℤ))

lemma two_neg_le {a b : ℤ} (h : b ≤ a) : (2:ℚ)^(-a) ≤ 2^(-b) :=
  zpow_le_zpow_right₀ one_le_two (neg_le_neg h)

lemma two_zpow_pos (a : ℤ) : (0:ℚ) < 2^a := zpow_pos two_pos a

variable {w : ℕ}

/-- The missing antichains, by their parts from `s` on and before `s`. -/
lemma missing_pairs (σ : System (Fin w) ℕ) (few : ∀ S ∈ antichains σ.order, #S ≤ σ.d S)
    (sorted : ∀ p q : Fin w, p ≤ q → σ.d {p} ≤ σ.d {q}) (s : Fin w) :
    ∑ S ∈ antichains σ.order with ¬∀ p ∈ S, p < s, (2:ℚ)^(-(σ.d S : ℤ)) ≤
      ∑ B ∈ (Ici s).powerset.erase ∅, ∑ S ∈ antichains σ.order with ∀ p ∈ S, p < s,
        (2:ℚ)^(-(max (#S + #B) (max (σ.d S) (σ.d {s})) : ℤ)) := by
  rw [← sum_product']
  let e : Finset (Fin w) → Finset (Fin w) × Finset (Fin w) :=
    fun S => (S.filter fun p => ¬p < s, S.filter fun p => p < s)
  have inj : Function.Injective e := by
    intro S S' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    ext p
    by_cases hp : p < s
    · have := congrArg (p ∈ ·) h2
      simpa [e, hp] using this
    · have := congrArg (p ∈ ·) h1
      simpa [e, hp, not_lt.mp hp] using this
  refine le_trans (sum_le_sum (g := fun S => (2:ℚ)^(-(max (#(e S).2 + #(e S).1)
    (max (σ.d (e S).2) (σ.d {s})) : ℤ))) fun S hS => two_neg_le ?_) ?_
  · obtain ⟨h1, h2⟩ := mem_filter.mp hS
    push Not at h2
    obtain ⟨p, hp, hs⟩ := h2
    have h3 : #(e S).2 + #(e S).1 = #S := card_filter_add_card_filter_not _
    have h4 := few S h1
    have h5 : σ.d (e S).2 ≤ σ.d S := σ.d_mono (filter_subset _ _)
    have h6 : σ.d {s} ≤ σ.d S := (sorted s p hs).trans (σ.d_mono (singleton_subset_iff.mpr hp))
    exact max_le (by exact_mod_cast h3 ▸ h4) (max_le (by exact_mod_cast h5) (by exact_mod_cast h6))
  · rw [← sum_image (f := fun x : Finset (Fin w) × Finset (Fin w) =>
      (2:ℚ)^(-(max (#x.2 + #x.1) (max (σ.d x.2) (σ.d {s})) : ℤ))) fun S _ S' _ h => inj h]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => (two_zpow_pos _).le
    intro x hx
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    obtain ⟨h1, h2⟩ := mem_filter.mp hS
    push Not at h2
    obtain ⟨p, hp, hs⟩ := h2
    refine mem_product.mpr ⟨mem_erase.mpr ⟨?_, mem_powerset.mpr fun q hq => ?_⟩, mem_filter.mpr ⟨?_, fun q hq => ?_⟩⟩
    · exact ne_empty_of_mem (a := p) (mem_filter.mpr ⟨hp, not_lt.mpr hs⟩)
    · exact mem_Ici.mpr (not_lt.mp (mem_filter.mp hq).2)
    · exact sub_antichain h1 (filter_subset _ _)
    · exact (mem_filter.mp hq).2

theorem rest_bounds {k₀ n₀ δ w : ℕ} (σ : System (Fin w) ℕ)
    (scaled : Scaled k₀ n₀ δ σ) (few : FewOutside k₀ n₀ δ σ)
    (sorted : ∀ p q : Fin w, p ≤ q → σ.d {p} ≤ σ.d {q}) (s : Fin w) :
    0 < missing k₀ n₀ δ σ s ∧
    missing k₀ n₀ δ σ s ≤ (2^(w-s.val) - 1) *
      ∑ S ∈ antichains σ.order with ∀ p ∈ S, p < s, (2:ℚ)^(-(max (σ.d S) (σ.d {s}) : ℤ)) ∧
    missing k₀ n₀ δ σ s ≤ ∑ j ∈ Icc 1 (w-s.val), (w-s.val).choose j *
      ∑ S ∈ antichains σ.order with ∀ p ∈ S, p < s,
        (2:ℚ)^(-(max (#S + j) (max (σ.d S) (σ.d {s})) : ℤ)) := by
  have e : missing k₀ n₀ δ σ s = ∑ S ∈ antichains σ.order with ¬∀ p ∈ S, p < s, (2:ℚ)^(-(σ.d S : ℤ)) := by
    rw [missing, ← scaled, ← sum_filter_add_sum_filter_not (antichains σ.order) fun S => ∀ p ∈ S, p < s,
      add_sub_cancel_left]
  have main := missing_pairs σ few.2 sorted s
  rw [← e] at main
  refine ⟨?_, main.trans ?_, main.trans (le_of_eq ?_)⟩
  · rw [e]
    refine sum_pos (fun _ _ => two_zpow_pos _) ⟨{s}, mem_filter.mpr ⟨single_antichain, fun h => ?_⟩⟩
    exact lt_irrefl s (h s (mem_singleton_self s))
  · refine (sum_le_sum fun B _ => sum_le_sum fun S _ => two_neg_le (le_max_right _ _)).trans (le_of_eq ?_)
    rw [sum_const, card_erase_of_mem (empty_mem_powerset _), card_powerset, Fin.card_Ici, nsmul_eq_mul,
      Nat.cast_sub Nat.one_le_two_pow]
    push_cast; rfl
  · let G : ℕ → ℚ := fun j => ∑ S ∈ antichains σ.order with ∀ p ∈ S, p < s,
      (2:ℚ)^(-(max (#S + j) (max (σ.d S) (σ.d {s})) : ℤ))
    have h1 := Finset.sum_powerset_apply_card G (x := Ici s)
    rw [Fin.card_Ici, ← add_sum_erase _ _ (empty_mem_powerset (Ici s)),
      ← add_sum_erase (range (w-s.val+1)) _ (mem_range.mpr (Nat.succ_pos _)), Nat.choose_zero_right, one_nsmul,
      card_empty, add_right_inj] at h1
    refine h1.trans ?_
    rw [show (range (w-s.val+1)).erase 0 = Icc 1 (w-s.val) by ext j; simp; omega]
    exact sum_congr rfl fun j _ => nsmul_eq_mul _ _

/-! ## Finitely many systems -/

/-- If at most `r` powers `2^(-x)` have a given sum, then the numbers `x` are bounded. -/
lemma bounded (r : ℕ) : ∀ q : ℚ, ∃ B : ℕ, ∀ (ι : Type) (s : Finset ι) (x : ι → ℕ), #s ≤ r →
    ∑ i ∈ s, (2:ℚ)^(-(x i : ℤ)) = q → ∀ i ∈ s, x i ≤ B := by
  induction r with
  | zero => exact fun q => ⟨0, fun ι s x h _ i hi => absurd (card_pos.mpr ⟨i, hi⟩) (by omega)⟩
  | succ r ih =>
    intro q
    rcases lt_or_ge 0 q with hq | hq
    · obtain ⟨N, hN⟩ := exists_nat_gt (((r+1 : ℕ) : ℚ)/q)
      have small : ((r+1 : ℕ) : ℚ) * 2^(-(N:ℤ)) < q := by
        have h1 : (N:ℚ) < 2^N := by exact_mod_cast Nat.lt_two_pow_self
        have h2 := (div_lt_iff₀ hq).mp (hN.trans h1)
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_lt_iff₀ (by positivity), mul_comm]
        exact h2
      choose B hB using ih
      refine ⟨max N ((range N).sup fun m => B (q - 2^(-(m:ℤ)))), ?_⟩
      intro ι s x hs sum i hi
      obtain ⟨j, hj, h⟩ : ∃ j ∈ s, q ≤ ((r+1 : ℕ) : ℚ) * 2^(-(x j : ℤ)) := by
        by_contra! h
        have h1 := sum_lt_sum_of_nonempty ⟨i, hi⟩ h
        rw [← mul_sum, sum, sum_const, nsmul_eq_mul] at h1
        have h2 : (#s : ℚ) ≤ ((r+1 : ℕ) : ℚ) := by exact_mod_cast hs
        exact absurd h1 (not_lt.mpr (mul_le_mul_of_nonneg_right h2 hq.le))
      have hx : x j < N := by
        by_contra! h'
        have h1 : (2:ℚ)^(-(x j : ℤ)) ≤ 2^(-(N:ℤ)) := two_neg_le (by exact_mod_cast h')
        exact absurd (h.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))) (not_le.mpr small)
      by_cases e : i = j
      · subst e; exact le_max_of_le_left hx.le
      · have h1 := hB (q - 2^(-(x j : ℤ))) ι (s.erase j) x (by rw [card_erase_of_mem hj]; omega)
          (by rw [← sum, ← add_sum_erase _ _ hj, add_sub_cancel_left]) i (mem_erase.mpr ⟨e, hi⟩)
        exact le_max_of_le_right (h1.trans (le_sup (f := fun m : ℕ => B (q - 2^(-(m:ℤ)))) (mem_range.mpr hx)))
    · refine ⟨0, fun ι s x _ sum i hi => absurd sum (ne_of_gt (hq.trans_lt ?_))⟩
      exact sum_pos (fun _ _ => two_zpow_pos _) ⟨i, hi⟩

/-- A finite set of numbers can be renamed to an initial piece. -/
lemma rename (U : Finset ℕ) : ∃ f : ℕ ≃ ℕ, ∀ x ∈ U, f x < #U := by
  induction U using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp⟩
  | insert a U ha ih =>
    obtain ⟨f, hf⟩ := ih
    have image : U.image f = range #U := by
      refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        exact mem_range.mpr (hf x hx)
      · rw [card_range, card_image_of_injective _ f.injective]
    have hb : ¬f a < #U := by
      intro h
      rw [← mem_range, ← image] at h
      obtain ⟨x, hx, h⟩ := mem_image.mp h
      exact ha (f.injective h ▸ hx)
    refine ⟨f.trans (Equiv.swap (f a) #U), fun x hx => ?_⟩
    rw [card_insert_of_notMem ha, Equiv.trans_apply]
    rcases mem_insert.mp hx with rfl | hx
    · rw [Equiv.swap_apply_left]; omega
    · have h1 := hf x hx
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; omega

/-- Two systems are the same up to renaming of the points outside the core and of the core points. -/
def Same (σ τ : Σ w : ℕ, System (Fin w) ℕ) : Prop :=
  ∃ (e : Fin σ.1 ≃ Fin τ.1) (f : ℕ ≃ ℕ),
    (∀ p q, σ.2.order.lt p q ↔ τ.2.order.lt (e p) (e q)) ∧ (∀ p, σ.2.upper p ↔ τ.2.upper (e p)) ∧
    ∀ p, τ.2.N (e p) = (σ.2.N p).map f.toEmbedding

lemma few_small {k₀ n₀ δ : ℕ} {σ : System (Fin w) ℕ} (hk : 2 ≤ k₀) (few : FewOutside k₀ n₀ δ σ) :
    w ≤ 3*2^n₀ ∧ δ ≤ n₀ := by
  have h1 : (2:ℚ)^n₀/k₀ ≤ 2^n₀ := div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ k₀))
  have h2 := few.1.trans h1
  have h3 : (1:ℚ) ≤ (4/3)^w := one_le_pow₀ (by norm_num)
  have h4 : (1:ℚ) ≤ 2^δ := one_le_pow₀ one_le_two
  constructor
  · have h5 := one_add_mul_le_pow (by norm_num : (-2:ℚ) ≤ 1/3) w
    have h6 : (4/3:ℚ)^w ≤ 2^n₀ := (le_mul_of_one_le_right (by positivity) h4).trans h2
    norm_num at h5
    have h7 : (w:ℚ) ≤ 3*2^n₀ := by linarith
    exact_mod_cast h7
  · have h6 : (2:ℚ)^δ ≤ 2^n₀ := (le_mul_of_one_le_left (by positivity) h3).trans h2
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp h6

/-- On `w` points and with core points below `M` there are only finitely many systems. -/
lemma finite_systems (w M : ℕ) : {σ : System (Fin w) ℕ | ∀ p, σ.N p ⊆ range M}.Finite := by
  let g : System (Fin w) ℕ → (Fin w → Fin w → Prop) × (Fin w → Prop) × (Fin w → Finset ℕ) :=
    fun σ => (σ.order.lt, σ.upper, σ.N)
  refine Set.Finite.of_injOn (f := g) (t := Set.univ ×ˢ Set.univ ×ˢ Set.pi Set.univ fun _ => ↑(range M).powerset)
    ?_ ?_ ?_
  · intro σ hσ
    exact ⟨Set.mem_univ _, Set.mem_univ _, fun p _ => mem_coe.mpr (mem_powerset.mpr (hσ p))⟩
  · rintro ⟨o, u, N, h1, h2, h3, h4⟩ - ⟨o', u', N', h1', h2', h3', h4'⟩ - h
    obtain ⟨h5, h6⟩ := Prod.mk.inj h
    obtain ⟨h6, h7⟩ := Prod.mk.inj h6
    have h5 : o = o' := PartialOrder.ext_lt fun x y => iff_of_eq (congrFun (congrFun h5 x) y)
    subst h5 h6 h7
    rfl
  · exact Set.finite_univ.prod (Set.finite_univ.prod (Set.Finite.pi fun _ => finite_toSet _))

theorem finite_search (k₀ n₀ : ℕ) (hk : 2 ≤ k₀) :
    ∃ F : Set (Σ w : ℕ, System (Fin w) ℕ), F.Finite ∧
      ∀ (δ w : ℕ) (σ : System (Fin w) ℕ), Scaled k₀ n₀ δ σ → FewOutside k₀ n₀ δ σ →
        ∃ τ ∈ F, Same ⟨w, σ⟩ τ := by
  choose B hB using fun w δ : ℕ => bounded (2^w) (share k₀ n₀ δ w)
  let M := (range (3*2^n₀+1)).sup fun w => (range (n₀+1)).sup fun δ => w * B w δ
  refine ⟨⋃ w ∈ Set.Iic (3*2^n₀), Sigma.mk w '' {σ | ∀ p, σ.N p ⊆ range M},
    (Set.finite_Iic _).biUnion fun w _ => (finite_systems w M).image _, fun δ w σ scaled few => ?_⟩
  obtain ⟨hw, hδ⟩ := few_small hk few
  have h1 (p : Fin w) : #(σ.N p) ≤ B w δ := by
    have h := hB w δ _ (antichains σ.order) σ.d
      ((card_le_univ _).trans (by rw [Fintype.card_finset, Fintype.card_fin])) scaled {p} single_antichain
    rwa [d_single] at h
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = univ.biUnion σ.N := ⟨_, rfl⟩
  have h2 : #U ≤ M := by
    have h3 := card_biUnion_le_card_mul univ σ.N (B w δ) fun p _ => h1 p
    rw [← hU] at h3
    rw [card_univ, Fintype.card_fin] at h3
    refine h3.trans (le_trans ?_ (le_sup (f := fun w => (range (n₀+1)).sup fun δ => w * B w δ)
      (mem_range.mpr (Nat.lt_succ_of_le hw))))
    exact le_sup (f := fun δ => w * B w δ) (mem_range.mpr (Nat.lt_succ_of_le hδ))
  obtain ⟨f, hf⟩ := rename U
  refine ⟨⟨w, σ.map (Equiv.refl _) f.toEmbedding⟩, Set.mem_iUnion₂.mpr ⟨w, hw, _, fun p x hx => ?_, rfl⟩,
    Equiv.refl _, f, fun _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ => rfl⟩
  obtain ⟨c, hc, rfl⟩ := mem_map.mp hx
  exact mem_range.mpr ((hf c (hU ▸ mem_biUnion.mpr ⟨p, mem_univ p, hc⟩)).trans_le h2)

end CliqueTopology.Steps
