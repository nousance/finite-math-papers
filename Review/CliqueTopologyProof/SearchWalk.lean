module

public import Review.CliqueTopologyProof.SearchGo

@[expose] public section

/-! # The search goes through the true choice

`free`, `sort` and `leaf` go through all numbers of core points of each kind. If the result is `true`,
then the test at the end was `true` for the numbers that belong to the given point `x`. -/

noncomputable section
namespace CliqueTopology.Search

open Finset
open CliqueMore (force_eq)
open scoped Classical

variable {α κ : Type*} {σ : Sys α κ} {U b hi : ℕ} {l : List α} {x : α} {Q : Finset α}

/-- The state of the walk when the core points in `Dec` are decided. -/
structure Good (σ : Sys α κ) (U b : ℕ) (l : List α) (x : α) (Q : Finset α) (Dec : Finset κ) (m vx : ℕ)
    (T : List (ℕ × ℕ × ℕ)) : Prop where
  sub : Dec ⊆ σ.reach l.toFinset
  hm : m = #(σ.near x ∩ Dec)
  hv : vx = xnum σ U b l Q (σ.near x ∩ Dec)
  kinds : Kinds σ b (x :: l) T Dec

variable {Dec Z Z₀ : Finset κ} {m vx : ℕ} {T : List (ℕ × ℕ × ℕ)}

/-- What a group gives in the new list of kinds. -/
lemma kinds_step (h : Kinds σ b (x :: l) T Dec) (dis : Disjoint Z₀ Dec) (ne : Z₀.Nonempty) {A n k : ℕ}
    (hn : #Z₀ = n) (he : ∀ c ∈ Z₀, A = ty σ l c ∧ k = hole σ b l c) :
    (#(σ.near x ∩ Z₀) = n → Kinds σ b (x :: l) ((A + 2^l.length, n, k) :: T) (Z₀ ∪ Dec)) ∧
    (#(σ.near x ∩ Z₀) < n → Kinds σ b (x :: l) (if #(σ.near x ∩ Z₀) = 0 then (A, n, wide (b*2^l.length) k) :: T
      else (A + 2^l.length, #(σ.near x ∩ Z₀), k) :: (A, n - #(σ.near x ∩ Z₀), wide (b*2^l.length) k) :: T)
      (Z₀ ∪ Dec)) := by
  have inn : ∀ c ∈ σ.near x ∩ Z₀, A + 2^l.length = ty σ (x :: l) c ∧ k = hole σ b (x :: l) c := by
    intro c hc
    obtain ⟨h1, h2⟩ := mem_inter.mp hc
    obtain ⟨e1, e2⟩ := he c h2
    rw [ty_cons, ite_eq_left h1, hole_in h1, e1, e2]
    exact ⟨rfl, rfl⟩
  have out : ∀ c ∈ Z₀ \ σ.near x, A = ty σ (x :: l) c ∧ wide (b*2^l.length) k = hole σ b (x :: l) c := by
    intro c hc
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hc
    obtain ⟨e1, e2⟩ := he c h1
    rw [ty_cons, ite_eq_right h2, hole_out h2, e1, e2]
    exact ⟨rfl, rfl⟩
  have cards : #(σ.near x ∩ Z₀) + #(Z₀ \ σ.near x) = n := by
    rw [inter_comm, card_inter_add_card_sdiff, hn]
  constructor
  · intro e
    have : σ.near x ∩ Z₀ = Z₀ := eq_of_subset_of_card_le inter_subset_right (by omega)
    rw [this] at inn
    exact h.cons dis ne hn inn
  · intro lt
    have ne' : (Z₀ \ σ.near x).Nonempty := card_pos.mp (by omega)
    split_ifs with e
    · have : Z₀ \ σ.near x = Z₀ := eq_of_subset_of_card_le sdiff_subset (by omega)
      rw [this] at out
      exact h.cons dis ne hn out
    · have h1 := h.cons (disjoint_of_subset_left sdiff_subset dis) ne' (n := n - #(σ.near x ∩ Z₀)) (by omega) out
      have h2 := h1.cons (Z₀ := σ.near x ∩ Z₀) (by
        rw [disjoint_union_right]
        exact ⟨disjoint_left.mpr fun c h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).1,
          disjoint_of_subset_left inter_subset_right dis⟩) (card_pos.mp (Nat.pos_of_ne_zero e)) rfl inn
      have e2 : σ.near x ∩ Z₀ ∪ Z₀ \ σ.near x = Z₀ := by rw [inter_comm, union_comm, sdiff_union_inter]
      rwa [← union_assoc, e2] at h2

variable (hb : U+8 ≤ b) (nd : l.Nodup) (hU : #(σ.reach l.toFinset) ≤ U) (hhi : #(σ.near x) < hi)
include hb nd hU hhi

/-- One group of a free kind. -/
lemma free_group {n k A : ℕ} (good : Good σ U b l x Q Dec m vx T) (sub : Z₀ ⊆ σ.reach l.toFinset)
    (dis : Disjoint Z₀ Dec) (hn : #Z₀ = n) (he : ∀ c ∈ Z₀, A = ty σ l c ∧ k = hole σ b l c)
    {ih : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool} (ne : Z₀.Nonempty)
    (next : ∀ m' vx' T', Good σ U b l x Q (Z₀ ∪ Dec) m' vx' T' → ih m' vx' T' = true → False) :
    ∀ (r j m' vx' : ℕ) (D : Finset κ), j + r = n → D ⊆ σ.near x ∩ Z₀ → #D = j → m' = m + j →
      vx' = xnum σ U b l Q (σ.near x ∩ Dec ∪ D) →
      (Nat.rec (fun _ m vx => ih m vx ((Nat.add A (2^l.length), n, k) :: T))
      (fun _ rest j m vx =>
        pick (ih m vx (pick (Nat.beq j 0) ((A, n, wide (b*2^l.length) k) :: T)
            ((Nat.add A (2^l.length), j, k) :: (A, Nat.sub n j, wide (b*2^l.length) k) :: T)))
          (CliqueMore.force (Nat.succ m) fun m' => pick (Nat.ble hi m') true
            (CliqueMore.force (Nat.sub vx (Nat.shiftRight (Nat.land vx k) 1)) fun vx' => rest (Nat.succ j) m' vx'))
          false) r : ℕ → ℕ → ℕ → Bool) j m' vx' = true → False := by
  have hI := card_le_card (inter_subset_right (s₁ := σ.near x) (s₂ := Z₀))
  have done : ∀ {m' vx' : ℕ} {D : Finset κ}, D ⊆ σ.near x ∩ Z₀ → #D = #(σ.near x ∩ Z₀) → m' = m + #D →
      vx' = xnum σ U b l Q (σ.near x ∩ Dec ∪ D) → m' = #(σ.near x ∩ (Z₀ ∪ Dec)) ∧
        vx' = xnum σ U b l Q (σ.near x ∩ (Z₀ ∪ Dec)) := by
    intro m' vx' D hD e hm' hv'
    obtain rfl := eq_of_subset_of_card_le hD e.ge
    have e2 : σ.near x ∩ (Z₀ ∪ Dec) = σ.near x ∩ Dec ∪ σ.near x ∩ Z₀ := by
      rw [inter_union_distrib_left, union_comm]
    rw [e2]
    refine ⟨?_, hv'⟩
    rw [card_union_of_disjoint, hm', good.hm]
    exact disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right dis.symm)
  have gsub : Z₀ ∪ Dec ⊆ σ.reach l.toFinset := union_subset sub good.sub
  obtain ⟨k1, k2⟩ := kinds_step good.kinds dis ne hn he
  intro r
  induction r with
  | zero =>
    intro j m' vx' D hj hD hDj hm' hv' h
    have e : #(σ.near x ∩ Z₀) = n := by have := card_le_card hD; omega
    obtain ⟨h1, h2⟩ := done (m' := m') hD (by omega) (by omega) hv'
    exact next _ _ _ ⟨gsub, h1, h2, k1 e⟩ h
  | succ r ih' =>
    intro j m' vx' D hj hD hDj hm' hv' h
    dsimp only at h
    rw [pick_eq] at h
    split_ifs at h with h1
    by_cases e : j = #(σ.near x ∩ Z₀)
    · obtain ⟨h3, h4⟩ := done (m' := m') hD (by omega) (by omega) hv'
      refine next _ _ _ ⟨gsub, h3, h4, ?_⟩ h1
      have k3 := k2 (by omega)
      rw [← e] at k3
      rw [pick_eq]
      by_cases h0 : j = 0
      · rw [ite_eq_left h0] at k3
        rw [ite_eq_left (by simp [h0])]
        exact k3
      · rw [ite_eq_right h0] at k3
        rw [ite_eq_right (by simp [h0])]
        exact k3
    · have lt : #D < #(σ.near x ∩ Z₀) := by have := card_le_card hD; omega
      obtain ⟨c, hc, hcD⟩ := exists_mem_notMem_of_card_lt_card lt
      obtain ⟨hc1, hc2⟩ := mem_inter.mp hc
      have hm : m + #(σ.near x ∩ Z₀) ≤ #(σ.near x) := by
        rw [good.hm, ← card_union_of_disjoint]
        · exact card_le_card (union_subset inter_subset_left inter_subset_left)
        · exact disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right dis.symm)
      rw [force_eq, pick_eq, ite_eq_right (by simp; omega), force_eq] at h
      refine ih' (j+1) _ _ (insert c D) (by omega) (insert_subset hc hD) (by rw [card_insert_of_notMem hcD, hDj])
        (by rw [Nat.succ_eq_add_one]; omega) ?_ h
      rw [hv', xnum_one hb nd hU _ (sub hc2) _ (he c hc2).2, union_insert]
      · exact union_subset (inter_subset_right.trans good.sub) (hD.trans (inter_subset_right.trans sub))
      · intro h5
        rcases mem_union.mp h5 with h5 | h5
        · exact disjoint_left.mp dis hc2 (mem_inter.mp h5).2
        · exact hcD h5

/-- All free kinds. -/
theorem free_sound {lf : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool}
    (next : ∀ m vx T, Good σ U b l x Q (σ.reach l.toFinset) m vx T → lf m vx T = true → False) :
    ∀ (fl : List (ℕ × ℕ × ℕ)) (Z Dec : Finset κ) (m vx : ℕ) (T : List (ℕ × ℕ × ℕ)), Kinds σ b l fl Z →
      Good σ U b l x Q Dec m vx T → Disjoint Z Dec → Z ∪ Dec = σ.reach l.toFinset →
      free (2^l.length) (b*2^l.length) hi lf fl m vx T = true → False := by
  intro fl
  induction fl with
  | nil =>
    intro Z Dec m vx T hk good _ all h
    obtain rfl : Z = ∅ := hk
    rw [empty_union] at all
    exact next _ _ _ (all ▸ good) h
  | cons e fl ih =>
    intro Z Dec m vx T hk good dis all h
    obtain ⟨Z₀, hZ, ne, hn, he, hk⟩ := hk
    refine free_group hb nd hU hhi good ((hZ.trans subset_union_left).trans all.le)
      (disjoint_of_subset_left hZ dis) hn he ne ?_ e.2.1 0 m vx ∅ (by omega) (empty_subset _) card_empty rfl
      (by rw [union_empty]; exact good.hv) h
    intro m' vx' T' good' h'
    refine ih (Z \ Z₀) (Z₀ ∪ Dec) m' vx' T' hk good' ?_ ?_ h'
    · rw [disjoint_union_right]
      exact ⟨sdiff_disjoint, disjoint_of_subset_left sdiff_subset dis⟩
    · rw [← union_assoc, sdiff_union_of_subset hZ, all]

/-- The kinds that are decided by the side and the set `Q`. -/
theorem sort_sound {full none : ℕ} {fr : List (ℕ × ℕ × ℕ) → ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool}
    (hfull : ∀ c ∈ σ.reach l.toFinset, Nat.land (ty σ l c) full ≠ 0 → c ∈ σ.near x)
    (hnone : ∀ c ∈ σ.reach l.toFinset, Nat.land (ty σ l c) none ≠ 0 → c ∉ σ.near x)
    (next : ∀ (fl : List (ℕ × ℕ × ℕ)) (Z Dec : Finset κ) (m vx : ℕ) (T : List (ℕ × ℕ × ℕ)), Kinds σ b l fl Z →
      Good σ U b l x Q Dec m vx T → Disjoint Z Dec → Z ∪ Dec = σ.reach l.toFinset → fr fl m vx T = true → False) :
    ∀ (rem fl : List (ℕ × ℕ × ℕ)) (Y Z Dec : Finset κ) (m vx : ℕ) (T : List (ℕ × ℕ × ℕ)), Kinds σ b l rem Y →
      Kinds σ b l fl Z → Good σ U b l x Q Dec m vx T → Disjoint Y Z → Disjoint (Y ∪ Z) Dec →
      Y ∪ Z ∪ Dec = σ.reach l.toFinset →
      sort (2^l.length) (b*2^l.length) hi full none fr rem fl m vx T = true → False := by
  intro rem
  induction rem with
  | nil =>
    intro fl Y Z Dec m vx T hk hk' good _ dis all h
    obtain rfl : Y = ∅ := hk
    rw [empty_union] at all dis
    exact next _ _ _ _ _ _ hk' good dis all h
  | cons e rem ih =>
    intro fl Y Z Dec m vx T hk hk' good dYZ dis all h
    obtain ⟨Z₀, hZ, ne, hn, he, hk⟩ := hk
    obtain ⟨c₀, hc₀⟩ := ne
    have sub : Z₀ ⊆ σ.reach l.toFinset := ((hZ.trans subset_union_left).trans subset_union_left).trans all.le
    have d1 : Disjoint Z₀ Dec := disjoint_of_subset_left (hZ.trans subset_union_left) dis
    have d2 : Disjoint (Y \ Z₀) Z := disjoint_of_subset_left sdiff_subset dYZ
    have d3 : Disjoint (Y \ Z₀ ∪ Z) (Z₀ ∪ Dec) := by
      rw [disjoint_union_right, disjoint_union_left]
      exact ⟨⟨sdiff_disjoint, (disjoint_of_subset_left hZ dYZ).symm⟩,
        disjoint_of_subset_left (union_subset_union sdiff_subset subset_rfl) dis⟩
    have a1 : Y \ Z₀ ∪ Z ∪ (Z₀ ∪ Dec) = σ.reach l.toFinset := by
      rw [← all, ← union_assoc, union_right_comm _ Z Z₀, sdiff_union_of_subset hZ]
    have gsub : Z₀ ∪ Dec ⊆ σ.reach l.toFinset := union_subset sub good.sub
    obtain ⟨k1, k2⟩ := kinds_step good.kinds d1 ⟨c₀, hc₀⟩ hn he
    have hun : σ.near x ∩ (Z₀ ∪ Dec) = σ.near x ∩ Dec ∪ σ.near x ∩ Z₀ := by
      rw [inter_union_distrib_left, union_comm]
    have dis' : Disjoint (σ.near x ∩ Dec) (σ.near x ∩ Z₀) :=
      disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right d1.symm)
    change pick (Nat.beq (Nat.land e.1 full) 0) (pick (Nat.beq (Nat.land e.1 none) 0)
      (sort _ _ hi full none fr rem (e :: fl) m vx T)
      (sort _ _ hi full none fr rem fl m vx ((e.1, e.2.1, wide (b*2^l.length) e.2.2) :: T)))
      (pick (Nat.beq (Nat.land e.1 none) 0)
        (CliqueMore.force (Nat.add m e.2.1) fun m' => pick (Nat.ble hi m') true
          (CliqueMore.force (Nat.land vx e.2.2) fun w =>
            CliqueMore.force (Nat.add (Nat.sub vx w) (Nat.shiftRight w e.2.1)) fun vx' =>
            sort _ _ hi full none fr rem fl m' vx' ((Nat.add e.1 (2^l.length), e.2.1, e.2.2) :: T))) true) = true at h
    rw [pick_eq, pick_eq, pick_eq] at h
    split_ifs at h with h1 h2 h2
    · -- a free kind
      refine ih (e :: fl) (Y \ Z₀) (Z₀ ∪ Z) Dec m vx T hk ?_ good ?_ ?_ ?_ h
      · exact hk'.cons (disjoint_of_subset_left hZ dYZ) ⟨c₀, hc₀⟩ hn he
      · rw [disjoint_union_right]; exact ⟨sdiff_disjoint, d2⟩
      · rw [← union_assoc, sdiff_union_of_subset hZ]; exact dis
      · rw [← union_assoc, sdiff_union_of_subset hZ]; exact all
    · -- a kind that does not belong to `x`
      have e0 : σ.near x ∩ Z₀ = ∅ := by
        refine disjoint_iff_inter_eq_empty.mp (disjoint_right.mpr fun c hc => hnone c (sub hc) ?_)
        rw [← (he c hc).1]
        simpa using h2
      rw [e0, card_empty] at k2
      refine ih fl (Y \ Z₀) Z (Z₀ ∪ Dec) m vx _ hk hk' ⟨gsub, ?_, ?_, k2 ?_⟩ d2 d3 a1 h
      · rw [hun, e0, union_empty]; exact good.hm
      · rw [hun, e0, union_empty]; exact good.hv
      · rw [← hn]; exact card_pos.mpr ⟨c₀, hc₀⟩
    · -- a kind that belongs to `x`
      have e0 : σ.near x ∩ Z₀ = Z₀ := by
        refine inter_eq_right.mpr fun c hc => hfull c (sub hc) ?_
        rw [← (he c hc).1]
        simpa using h1
      rw [e0] at k1 hun dis'
      have hm : m + #Z₀ = #(σ.near x ∩ (Z₀ ∪ Dec)) := by
        rw [hun, card_union_of_disjoint dis', good.hm]
      have hm' := card_le_card (inter_subset_left (s₁ := σ.near x) (s₂ := Z₀ ∪ Dec))
      rw [force_eq, pick_eq, ite_eq_right (by
        rw [Nat.ble_eq, Nat.add_eq, ← hn]; omega), force_eq, force_eq] at h
      refine ih fl (Y \ Z₀) Z (Z₀ ∪ Dec) _ _ _ hk hk' ⟨gsub, ?_, ?_, k1 hn⟩ d2 d3 a1 h
      · rw [Nat.add_eq, ← hn]; exact hm
      · rw [good.hv, ← hn, hun]
        refine (xnum_split hb nd hU (inter_subset_right.trans good.sub) sub dis' (c' := c₀) ?_ (he c₀ hc₀).2).2
        exact fun c hc => (he c hc).1.symm.trans (he c₀ hc₀).1
    · -- both cannot happen
      have h3 := hfull c₀ (sub hc₀) (by rw [← (he c₀ hc₀).1]; simpa using h1)
      exact hnone c₀ (sub hc₀) (by rw [← (he c₀ hc₀).1]; simpa using h2) h3

omit hb nd hU hhi in
/-- All numbers of new core points. -/
theorem leaf_true {F lo : ℕ} {val : ℕ → ℕ → List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool} {f : ℕ}
    (h : leaf F lo hi val m vx T = true) (h1 : lo ≤ m + f) (h2 : m + f < hi) :
    val m vx T (Nat.mod vx F) f = true := by
  have key : ∀ (k f₀ : ℕ), (Nat.rec (fun _ => true) (fun _ ih f => pick (val m vx T (Nat.mod vx F) f)
      (CliqueMore.force (Nat.succ f) ih) false) k : ℕ → Bool) f₀ = true → ∀ f, f₀ ≤ f → f < f₀ + k →
      val m vx T (Nat.mod vx F) f = true := by
    intro k
    induction k with
    | zero => intro f₀ _ f h1 h2; omega
    | succ k ih =>
      intro f₀ h f h1 h2
      dsimp only at h
      rw [pick_eq, force_eq] at h
      split_ifs at h with h3
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact h3
      · exact ih _ h f h1 (by rw [Nat.succ_eq_add_one]; omega)
  rw [leaf, force_eq, force_eq] at h
  refine key _ _ h f ?_ ?_
  · rw [Nat.sub_eq]; omega
  · rw [Nat.sub_eq, Nat.sub_eq, Nat.sub_eq]; omega

end CliqueTopology.Search
