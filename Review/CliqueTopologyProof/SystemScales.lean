module

public import Review.CliqueTopologyProof.SystemSteps

@[expose] public section

/-! # Systems for all numbers of points together

An order with `2^i·k₀` antichains on at most `n₀+i` points gives a system on `w` points, whose sum of the
numbers `2^(-d(S))` does not depend on `i`. Every such system gives an order again. -/

noncomputable section
namespace CliqueTopology.Steps

open Finset CliqueCounts
open scoped Classical

variable {W W' K K' : Type}

/-! ## Renaming -/

/-- The system with other names for the points and the core points. -/
def System.map (σ : System W K) (e : W' ≃ W) (f : K ↪ K') : System W' K' where
  order := @PartialOrder.lift W' W σ.order e e.injective
  upper p := σ.upper (e p)
  N p := (σ.N (e p)).map f
  nonempty p := (σ.nonempty (e p)).map
  above p q h hp := ⟨(σ.above _ _ h hp).1, map_subset_map.mpr (σ.above _ _ h hp).2⟩
  below p q h hq := ⟨(σ.below _ _ h hq).1, map_subset_map.mpr (σ.below _ _ h hq).2⟩
  across p q hp hq h := by
    obtain ⟨c, hc⟩ := h
    obtain ⟨h1, h2⟩ := (@mem_inter _ (_) _ _ _).mp hc
    obtain ⟨a, ha, rfl⟩ := mem_map.mp h1
    exact σ.across _ _ hp hq ⟨a, mem_inter.mpr ⟨ha, (mem_map' f).mp h2⟩⟩

lemma map_d (σ : System W K) (e : W' ≃ W) (f : K ↪ K') (S : Finset W') :
    (σ.map e f).d S = σ.d (S.map e.toEmbedding) := by
  rw [System.d, System.d, ← card_map f]
  congr 1
  ext x
  simp only [mem_biUnion, mem_map, System.map]
  constructor
  · rintro ⟨p, hp, c, hc, rfl⟩; exact ⟨c, ⟨_, ⟨p, hp, rfl⟩, hc⟩, rfl⟩
  · rintro ⟨c, ⟨_, ⟨p, hp, rfl⟩, hc⟩, rfl⟩; exact ⟨p, hp, c, hc, rfl⟩

lemma map_antichains [Fintype W] [Fintype W'] (σ : System W K) (e : W' ≃ W) (f : K ↪ K') (S : Finset W') :
    S ∈ antichains (σ.map e f).order ↔ S.map e.toEmbedding ∈ antichains σ.order := by
  rw [mem_antichains, mem_antichains]
  simp only [mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact Iff.rfl

lemma map_sum [Fintype W] [Fintype W'] (σ : System W K) (e : W' ≃ W) (f : K ↪ K') (g : ℕ → ℕ) :
    ∑ S ∈ antichains (σ.map e f).order, g ((σ.map e f).d S) = ∑ S ∈ antichains σ.order, g (σ.d S) :=
  sum_equiv e.finsetCongr (fun S => map_antichains σ e f S) fun S _ => congrArg g (map_d σ e f S)

/-- The same system with a finite set of core points. -/
def System.restrict (σ : System W K) (C : Finset K) (h : ∀ p, σ.N p ⊆ C) : System W {x // x ∈ C} where
  order := σ.order
  upper := σ.upper
  N p := (σ.N p).subtype (· ∈ C)
  nonempty p := by
    obtain ⟨c, hc⟩ := σ.nonempty p
    exact ⟨⟨c, h p hc⟩, mem_subtype.mpr hc⟩
  above p q hl hp := ⟨(σ.above _ _ hl hp).1, fun _ hc => mem_subtype.mpr ((σ.above _ _ hl hp).2 (mem_subtype.mp hc))⟩
  below p q hl hq := ⟨(σ.below _ _ hl hq).1, fun _ hc => mem_subtype.mpr ((σ.below _ _ hl hq).2 (mem_subtype.mp hc))⟩
  across p q hp hq h := by
    obtain ⟨c, hc⟩ := h
    obtain ⟨h1, h2⟩ := (@mem_inter _ (_) _ _ _).mp hc
    exact σ.across _ _ hp hq ⟨c.val, mem_inter.mpr ⟨mem_subtype.mp h1, mem_subtype.mp h2⟩⟩

lemma restrict_d (σ : System W K) (C : Finset K) (h : ∀ p, σ.N p ⊆ C) (S : Finset W) :
    (σ.restrict C h).d S = σ.d S := by
  rw [System.d, System.d, ← card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp only [mem_biUnion, mem_map, System.restrict, mem_subtype, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨c, ⟨p, hp, hc⟩, rfl⟩; exact ⟨p, hp, hc⟩
  · rintro ⟨p, hp, hc⟩; exact ⟨⟨x, h p hc⟩, ⟨p, hp, hc⟩, rfl⟩

/-! ## The equation -/

/-- The right side of the equation for a system, `2^(w+δ-n₀)·k₀`. -/
def share (k₀ n₀ δ w : ℕ) : ℚ := 2^((w + δ - n₀ : ℤ)) * k₀

/-- The equation: the sum of `2^(-d(S))` over all antichains `S` of the system. -/
def Scaled (k₀ n₀ δ : ℕ) {w : ℕ} (σ : System (Fin w) ℕ) : Prop :=
  ∑ S ∈ antichains σ.order, (2:ℚ)^(-(σ.d S : ℤ)) = share k₀ n₀ δ w

/-- The two conditions that leave only few points outside the core. -/
def FewOutside (k₀ n₀ δ : ℕ) {w : ℕ} (σ : System (Fin w) ℕ) : Prop :=
  (4/3:ℚ)^w * 2^δ ≤ 2^n₀/k₀ ∧ ∀ S ∈ antichains σ.order, #S ≤ σ.d S

theorem scaled_iff {k₀ n₀ δ w m i : ℕ} {σ : System (Fin w) ℕ} (hm : ∀ S, σ.d S ≤ m) (e : m + w + δ = n₀ + i) :
    Scaled k₀ n₀ δ σ ↔ ∑ S ∈ antichains σ.order, 2^(m - σ.d S) = 2^i*k₀ := by
  have h1 : ((∑ S ∈ antichains σ.order, 2^(m - σ.d S) : ℕ) : ℚ) =
      2^m * ∑ S ∈ antichains σ.order, (2:ℚ)^(-(σ.d S : ℤ)) := by
    rw [Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Nat.cast_sub (hm S)]
    rfl
  have h2 : ((2^i*k₀ : ℕ) : ℚ) = 2^m * share k₀ n₀ δ w := by
    rw [share, ← mul_assoc, ← zpow_natCast (2:ℚ) m, ← zpow_add₀ two_ne_zero,
      show (m:ℤ) + (w + δ - n₀) = (i:ℕ) by omega, zpow_natCast]
    push_cast; rfl
  have h3 : (2:ℚ)^m ≠ 0 := by positivity
  rw [Scaled, ← mul_right_inj' h3, ← h1, ← h2]
  exact Nat.cast_inj

lemma anti_eq {α : Type} [Fintype α] (P : PartialOrder α) : anti α = #(antichains P) := by
  rw [anti, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun S _ => (S : Set α)) ?_ (fun _ _ _ _ h => coe_injective h) ?_
  · intro S hS
    exact (mem_filter.mp (mem_coe.mp hS)).2
  · intro S hS
    exact ⟨S.toFinset, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by rw [Set.coe_toFinset]; exact hS⟩), Set.coe_toFinset S⟩

/-- From an order to a system. -/
theorem scales_order {α : Type} [Fintype α] (P : PartialOrder α) {k₀ n₀ i : ℕ} (hk : 2 ≤ k₀)
    (hp : Fintype.card α ≤ n₀+i) (hP : #(antichains P) = 2^i*k₀) :
    ∃ (δ w : ℕ) (σ : System (Fin w) ℕ), σ.d univ + δ + w ≤ n₀ + i ∧ Scaled k₀ n₀ δ σ ∧ FewOutside k₀ n₀ δ σ := by
  obtain ⟨C, hC, most⟩ := exists_max_image (antichains P) card ⟨∅, empty_antichain⟩
  obtain ⟨σ, -, -, -, size, count, few⟩ := largest_antichain (P := P) hC most
  obtain ⟨w, hw⟩ : ∃ w, w = Fintype.card {x // x ∉ C} := ⟨_, rfl⟩
  have card : #C + w = Fintype.card α := by
    have h1 := Fintype.card_subtype_compl (fun x => x ∈ C)
    have h2 := card_le_univ C
    rw [Fintype.card_coe] at h1
    omega
  obtain ⟨p, hp'⟩ : ∃ p, p = Fintype.card α := ⟨_, rfl⟩
  rw [← hp'] at card hp few
  obtain ⟨δ, hδ⟩ : ∃ δ, p + δ = n₀ + i := ⟨n₀+i-p, by omega⟩
  let e : Fin w ≃ {x // x ∉ C} := (Fintype.equivFinOfCardEq hw.symm).symm
  let f : {x // x ∈ C} ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  have hd (S : Finset (Fin w)) : (σ.map e f).d S ≤ #C := by
    rw [map_d, System.d]
    exact (card_le_univ _).trans (Fintype.card_coe C).le
  refine ⟨δ, w, σ.map e f, ?_, ?_, ?_, ?_⟩
  · have := hd univ; omega
  · rw [scaled_iff (m := #C) (i := i) hd (by omega), map_sum σ e f fun d => 2^(#C - d), ← count, hP]
  · have hk0 : (0:ℚ) < k₀ := by exact_mod_cast (by omega : 0 < k₀)
    rw [le_div_iff₀ hk0]
    rw [hP, show p - #C = w by omega] at few
    push_cast at few
    have h2 : (0:ℚ) < 2^i := by positivity
    refine le_of_mul_le_mul_left ?_ h2
    calc (2:ℚ)^i * ((4/3)^w * 2^δ * k₀) = (4/3)^w * 2^δ * (2^i * k₀) := by ring
      _ ≤ (4/3)^w * 2^δ * (2^p * (3/4)^w) := mul_le_mul_of_nonneg_left few (by positivity)
      _ = 2^(p+δ) * ((4/3)^w * (3/4)^w) := by rw [pow_add]; ring
      _ = 2^i * 2^n₀ := by rw [← mul_pow, hδ, pow_add]; norm_num; ring
  · intro S hS
    rw [map_d]
    have h1 := (size _ ((map_antichains σ e f S).mp hS)).1
    rwa [card_map] at h1

/-- From a topology to a system. -/
theorem scales_find {k₀ n₀ i : ℕ} (hk : 2 ≤ k₀) (hn : 1 ≤ n₀) (h : 2^i*k₀ ∈ T (n₀+i)) :
    ∃ (δ w : ℕ) (σ : System (Fin w) ℕ), σ.d univ + δ + w ≤ n₀ + i ∧ Scaled k₀ n₀ δ σ ∧ FewOutside k₀ n₀ δ σ := by
  rw [T_eq (by omega)] at h
  obtain ⟨p, hp, h⟩ := Set.mem_iUnion₂.mp h
  rw [T₀_eq] at h
  obtain ⟨P, hP⟩ := h
  exact scales_order P hk (by rw [Fintype.card_fin]; exact hp.2) (by rw [← anti_eq P, ← hP]; rfl)

/-- From a system to a topology. -/
theorem scales_use {k₀ n₀ i δ w : ℕ} (hk : 2 ≤ k₀) (hn : 1 ≤ n₀) (σ : System (Fin w) ℕ)
    (room : σ.d univ + δ + w ≤ n₀ + i) (h : Scaled k₀ n₀ δ σ) : 2^i*k₀ ∈ T (n₀+i) := by
  obtain ⟨m, hm⟩ : ∃ m, m + w + δ = n₀ + i := ⟨n₀+i-δ-w, by omega⟩
  obtain ⟨C, hC, card⟩ := Infinite.exists_superset_card_eq (univ.biUnion σ.N) m (by
    have h1 : #(univ.biUnion σ.N) = σ.d univ := by rw [System.d]; congr!
    omega)
  have sub (p) : σ.N p ⊆ C := fun c hc => hC (mem_biUnion.mpr ⟨p, mem_univ p, hc⟩)
  have hd (S : Finset (Fin w)) : σ.d S ≤ m := (σ.d_mono (subset_univ S)).trans (by omega)
  obtain ⟨P, -, -, -, -, count⟩ := system_order (σ.restrict C sub)
  rw [Fintype.card_coe, card] at count
  simp only [restrict_d] at count
  have count : #(antichains P) = 2^i*k₀ := count.trans ((scaled_iff hd hm).mp h)
  have size : Nat.card ({x // x ∈ C} ⊕ Fin w) = m + w := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, card]
  have pos : 1 ≤ m + w := by
    by_contra! h0
    have h1 : #(antichains P) ≤ 1 := by
      refine (card_le_univ _).trans ?_
      rw [Fintype.card_finset, ← Nat.card_eq_fintype_card, size, Nat.lt_one_iff.mp h0, pow_zero]
    have h2 : 1 * 2 ≤ 2^i*k₀ := Nat.mul_le_mul Nat.one_le_two_pow hk
    omega
  obtain ⟨Q, hQ⟩ := @anti_mem (m+w) _ P _ size
  rw [T_eq (by omega)]
  refine Set.mem_iUnion₂.mpr ⟨m+w, ⟨pos, by omega⟩, ?_⟩
  rw [T₀_eq]
  exact ⟨Q, by rw [hQ, anti_eq P, count]⟩

theorem scales {k₀ n₀ : ℕ} (hk : 2 ≤ k₀) (hn : 1 ≤ n₀) (i : ℕ) :
    (2^i*k₀ ∈ T (n₀+i) ↔ ∃ (δ w : ℕ) (σ : System (Fin w) ℕ),
      σ.d univ + δ + w ≤ n₀ + i ∧ Scaled k₀ n₀ δ σ) ∧
    (2^i*k₀ ∈ T (n₀+i) → ∃ (δ w : ℕ) (σ : System (Fin w) ℕ),
      σ.d univ + δ + w ≤ n₀ + i ∧ Scaled k₀ n₀ δ σ ∧ FewOutside k₀ n₀ δ σ) := by
  refine ⟨⟨fun h => ?_, fun ⟨δ, w, σ, h1, h2⟩ => scales_use hk hn σ h1 h2⟩, scales_find hk hn⟩
  obtain ⟨δ, w, σ, h1, h2, -⟩ := scales_find hk hn h
  exact ⟨δ, w, σ, h1, h2⟩

end CliqueTopology.Steps
