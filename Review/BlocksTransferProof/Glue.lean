module

public import Review.BlocksTransferProof.Tree

set_option linter.unusedSectionVars false
@[expose] public section

/-! # A plan that crosses each gap once -/

noncomputable section
open Finset LostStable
open scoped Classical
namespace ChangingBlocks
namespace Transfer

variable {X : Type*} {d : X → X → ℝ}

/-- Two plans joined by moving the mass δ from a to c. -/
theorem glue (tri : ∀ x y z, d x z ≤ d x y + d y z) {A C : Finset X} (dis : Disjoint A C) {a c : X}
    (ha : a ∈ A) (hc : c ∈ C) {u v : X → ℝ} (hu : ∀ x ∈ A ∪ C, 0 ≤ u x) (hv : ∀ x ∈ A ∪ C, 0 ≤ v x)
    {δ : ℝ} (hδ : 0 ≤ δ) {p q : X → X → ℝ}
    (Pp : Plan A u (fun x => v x + if x = a then δ else 0) p)
    (Pq : Plan C (fun x => u x + if x = c then δ else 0) v q) :
    ∃ π, Plan (A ∪ C) u v π ∧ ∑ x ∈ A ∪ C, ∑ y ∈ A ∪ C, π x y * d x y ≤
      ∑ x ∈ A, ∑ y ∈ A, p x y * d x y + ∑ x ∈ C, ∑ y ∈ C, q x y * d x y + δ * d a c := by
  set V := v a + δ with hV
  set W := u c + δ with hW
  have va := hv a (Finset.mem_union_left _ ha)
  have uc := hu c (Finset.mem_union_right _ hc)
  obtain ⟨P, Q, κ, P0, Q0, κ0, P1, Q1, κW, κV, QW, PV⟩ : ∃ P Q κ : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ κ ∧
      P ≤ 1 ∧ Q ≤ 1 ∧ κ * W = P ∧ κ * V = Q ∧ Q * W = δ ∧ P * V = δ := by
    rcases hδ.eq_or_lt with h | h
    · exact ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, zero_le_one, zero_le_one, by simp, by simp, by simp [← h],
        by simp [← h]⟩
    · have V0 : 0 < V := by linarith
      have W0 : 0 < W := by linarith
      exact ⟨δ/V, δ/W, δ/(V*W), by positivity, by positivity, by positivity,
        (div_le_one V0).mpr (by linarith), (div_le_one W0).mpr (by linarith), by field_simp,
        by field_simp, by field_simp, by field_simp⟩
  have pout : ∀ x y, x ∉ A ∨ y ∉ A → p x y = 0 := fun x y h => Pp.outside x y fun k =>
    h.elim (fun h => h k.1) fun h => h k.2
  have qout : ∀ x y, x ∉ C ∨ y ∉ C → q x y = 0 := fun x y h => Pq.outside x y fun k =>
    h.elim (fun h => h k.1) fun h => h k.2
  have AC : ∀ x ∈ A, x ∉ C := fun x h k => Finset.disjoint_left.mp dis h k
  have CA : ∀ x ∈ C, x ∉ A := fun x h k => Finset.disjoint_left.mp dis k h
  have ca : c ≠ a := fun e => CA c hc (e ▸ ha)
  -- sums over the union reduce to one side
  have sA : ∀ f : X → ℝ, (∀ x ∉ A, f x = 0) → ∑ x ∈ A ∪ C, f x = ∑ x ∈ A, f x := fun f h =>
    (Finset.sum_subset Finset.subset_union_left fun x _ k => h x k).symm
  have sC : ∀ f : X → ℝ, (∀ x ∉ C, f x = 0) → ∑ x ∈ A ∪ C, f x = ∑ x ∈ C, f x := fun f h =>
    (Finset.sum_subset Finset.subset_union_right fun x _ k => h x k).symm
  have pa : ∑ x ∈ A ∪ C, p x a = V := by
    rw [sA _ fun x h => pout x a (Or.inl h), Pp.right a ha]; simp [hV]
  have qc : ∑ y ∈ A ∪ C, q c y = W := by
    rw [sC _ fun x h => qout c x (Or.inr h), Pq.left c hc]; simp [hW]
  have pick : ∀ (z : X), z ∈ A ∪ C → ∀ f : X → ℝ,
      ∑ y ∈ A ∪ C, (if y = z then f y else 0) = f z := fun z hz f => by
    rw [Finset.sum_ite_eq', ite_eq_left hz]
  have aU : a ∈ A ∪ C := Finset.mem_union_left _ ha
  have cU : c ∈ A ∪ C := Finset.mem_union_right _ hc
  let π : X → X → ℝ := fun x y => (p x y - if y = a then P * p x a else 0) + κ * (p x a * q c y) +
    (q x y - if x = c then Q * q c y else 0)
  refine ⟨π, ⟨fun x y => ?_, fun x hx => ?_, fun y hy => ?_, fun x y h => ?_⟩, ?_⟩
  · have h1 : 0 ≤ p x y - if y = a then P * p x a else 0 := by
      split_ifs with e
      · subst e; nlinarith [Pp.nonneg x y]
      · linarith [Pp.nonneg x y]
    have h2 : 0 ≤ q x y - if x = c then Q * q c y else 0 := by
      split_ifs with e
      · subst e; nlinarith [Pq.nonneg x y]
      · linarith [Pq.nonneg x y]
    have h3 := mul_nonneg κ0 (mul_nonneg (Pp.nonneg x a) (Pq.nonneg c y))
    linarith
  · have e : ∑ y ∈ A ∪ C, π x y = ∑ y ∈ A ∪ C, p x y + ∑ y ∈ A ∪ C, q x y -
        if x = c then Q * W else 0 := by
      simp only [π, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [pick a aU fun _ => P * p x a, ← Finset.mul_sum, ← Finset.mul_sum, qc, mul_left_comm, κW]
      split_ifs with e
      · rw [← Finset.mul_sum, qc]; ring
      · rw [Finset.sum_const_zero]; ring
    rw [e, QW]
    rcases Finset.mem_union.mp hx with h | h
    · have ne : x ≠ c := fun e => AC x h (e ▸ hc)
      rw [sA _ fun y k => pout x y (Or.inr k), Pp.left x h,
        Finset.sum_eq_zero fun y _ => qout x y (Or.inl (AC x h)), ite_eq_right ne]
      ring
    · rw [sC _ fun y k => qout x y (Or.inr k), Pq.left x h,
        Finset.sum_eq_zero fun y _ => pout x y (Or.inl (CA x h))]
      ring
  · have e : ∑ x ∈ A ∪ C, π x y = ∑ x ∈ A ∪ C, p x y + ∑ x ∈ A ∪ C, q x y -
        if y = a then P * V else 0 := by
      simp only [π, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [pick c cU fun _ => Q * q c y, ← Finset.mul_sum, ← Finset.sum_mul, pa, ← mul_assoc, κV]
      split_ifs with e
      · rw [← Finset.mul_sum, pa]; ring
      · rw [Finset.sum_const_zero]; ring
    rw [e, PV]
    rcases Finset.mem_union.mp hy with h | h
    · rw [sA _ fun x k => pout x y (Or.inl k), Pp.right y h,
        Finset.sum_eq_zero fun x _ => qout x y (Or.inr (AC y h))]
      ring
    · have ne : y ≠ a := fun e => CA y h (e ▸ ha)
      rw [sC _ fun x k => qout x y (Or.inl k), Pq.right y h,
        Finset.sum_eq_zero fun x _ => pout x y (Or.inr (CA y h)), ite_eq_right ne]
      ring
  · have aut : ∀ z : X, z ∉ A ∪ C → z ∉ A ∧ z ∉ C := fun z hz =>
      ⟨fun k => hz (Finset.mem_union_left _ k), fun k => hz (Finset.mem_union_right _ k)⟩
    have key : ∀ x y, (x ∉ A ∪ C ∨ y ∉ A ∪ C) → π x y = 0 := by
      intro x y h
      simp only [π]
      rcases h with h | h
      · obtain ⟨h1, h2⟩ := aut x h
        have ne : x ≠ c := fun e => h2 (e ▸ hc)
        rw [pout x y (Or.inl h1), pout x a (Or.inl h1), qout x y (Or.inl h2), ite_eq_right ne]
        simp
      · obtain ⟨h1, h2⟩ := aut y h
        have ne : y ≠ a := fun e => h1 (e ▸ ha)
        rw [pout x y (Or.inr h1), qout c y (Or.inr h2), qout x y (Or.inr h2), ite_eq_right ne]
        simp
    refine key x y ?_
    by_contra k
    push Not at k
    exact h k
  · -- the cost
    set cp := ∑ x ∈ A ∪ C, p x a * d x a with hcp
    set cq := ∑ y ∈ A ∪ C, q c y * d c y with hcq
    have cross : ∑ x ∈ A ∪ C, ∑ y ∈ A ∪ C, κ * (p x a * q c y) * d x y ≤ P * cp + δ * d a c + Q * cq := by
      have h1 : ∑ x ∈ A ∪ C, ∑ y ∈ A ∪ C, κ * (p x a * q c y) * d x y ≤
          ∑ x ∈ A ∪ C, ∑ y ∈ A ∪ C, κ * (p x a * q c y) * (d x a + d a c + d c y) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg κ0 (mul_nonneg (Pp.nonneg x a) (Pq.nonneg c y)))
        linarith [tri x a y, tri a c y]
      have h2 : ∑ x ∈ A ∪ C, ∑ y ∈ A ∪ C, κ * (p x a * q c y) * (d x a + d a c + d c y) =
          κ * (cp * W + V * W * d a c + V * cq) := by
        have inn : ∀ x, ∑ y ∈ A ∪ C, κ * (p x a * q c y) * (d x a + d a c + d c y) =
            κ * W * (p x a * d x a) + κ * (d a c * W + cq) * p x a := by
          intro x
          rw [← qc, hcq]
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, mul_add, add_mul]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [Finset.sum_congr rfl fun x _ => inn x, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, pa, ← hcp]
        ring
      rw [h2] at h1
      have e : κ * (cp * W + V * W * d a c + V * cq) = (κ * W) * cp + (κ * V) * W * d a c + (κ * V) * cq := by
        ring
      rw [e, κW, κV, QW] at h1
      exact h1
    have e : ∑ x ∈ A ∪ C, ∑ y ∈ A ∪ C, π x y * d x y =
        ∑ x ∈ A ∪ C, ∑ y ∈ A ∪ C, p x y * d x y + ∑ x ∈ A ∪ C, ∑ y ∈ A ∪ C, q x y * d x y +
        ∑ x ∈ A ∪ C, ∑ y ∈ A ∪ C, κ * (p x a * q c y) * d x y - P * cp - Q * cq := by
      have h1 : ∑ x ∈ A ∪ C, ∑ y ∈ A ∪ C, (if y = a then P * p x a else 0) * d x y = P * cp := by
        rw [hcp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [ite_mul, zero_mul]
        rw [pick a aU fun y => P * p x a * d x y]; ring
      have h2 : ∑ x ∈ A ∪ C, ∑ y ∈ A ∪ C, (if x = c then Q * q c y else 0) * d x y = Q * cq := by
        rw [Finset.sum_comm, hcq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [ite_mul, zero_mul]
        rw [pick c cU fun x => Q * q c y * d x y]; ring
      rw [← h1, ← h2]
      simp only [π, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    have pU : ∑ x ∈ A ∪ C, ∑ y ∈ A ∪ C, p x y * d x y = ∑ x ∈ A, ∑ y ∈ A, p x y * d x y := by
      rw [sA _ fun x h => Finset.sum_eq_zero fun y _ => by rw [pout x y (Or.inl h), zero_mul]]
      exact Finset.sum_congr rfl fun x _ => sA _ fun y h => by rw [pout x y (Or.inr h), zero_mul]
    have qU : ∑ x ∈ A ∪ C, ∑ y ∈ A ∪ C, q x y * d x y = ∑ x ∈ C, ∑ y ∈ C, q x y * d x y := by
      rw [sC _ fun x h => Finset.sum_eq_zero fun y _ => by rw [qout x y (Or.inl h), zero_mul]]
      exact Finset.sum_congr rfl fun x _ => sC _ fun y h => by rw [qout x y (Or.inr h), zero_mul]
    rw [e, pU, qU]
    linarith

/-- The balance on one side of a cut, after the mass that crosses is added at the point p. -/
theorem side_balanced (sym : ∀ x y, d x y = d y x) {S A : Finset X} (hA : A ⊆ S) {r : ℝ}
    (As : sep d S r A) (Ac : conn d r A) {w w' : X → ℝ} {M : ℝ}
    (bal : ∀ B ⊆ S, B.Nonempty → (S \ B).Nonempty → ∀ s ≥ 0, (∀ a ∈ B, ∀ b ∈ S \ B, s ≤ d a b) →
      s * |∑ x ∈ B, w x| ≤ M) {p : X} (same : ∀ x ∈ A, x ≠ p → w' x = w x)
    (zero : ∑ x ∈ A, w' x = 0) : ∀ B ⊆ A, B.Nonempty → (A \ B).Nonempty → ∀ s ≥ 0,
      (∀ a ∈ B, ∀ b ∈ A \ B, s ≤ d a b) → s * |∑ x ∈ B, w' x| ≤ M := by
  have main : ∀ B ⊆ A, B.Nonempty → (A \ B).Nonempty → ∀ s ≥ 0,
      (∀ a ∈ B, ∀ b ∈ A \ B, s ≤ d a b) → p ∉ B → s * |∑ x ∈ B, w' x| ≤ M := by
    intro B hB n1 n2 s s0 hs pB
    obtain ⟨a, ha, b, hb, le⟩ := Ac B hB n1 n2
    have sr : s ≤ r := (hs a ha b hb).trans le
    rw [Finset.sum_congr rfl fun x hx => same x (hB hx) fun e => pB (e ▸ hx)]
    refine bal B (hB.trans hA) n1 (n2.mono (Finset.sdiff_subset_sdiff hA subset_rfl)) s s0 ?_
    intro x hx y hy
    obtain ⟨yS, yB⟩ := Finset.mem_sdiff.mp hy
    by_cases k : y ∈ A
    · exact hs x hx y (Finset.mem_sdiff.mpr ⟨k, yB⟩)
    · exact sr.trans (As x (hB hx) y (Finset.mem_sdiff.mpr ⟨yS, k⟩))
  intro B hB n1 n2 s s0 hs
  by_cases pB : p ∈ B
  · have := main (A \ B) Finset.sdiff_subset n2 (by rwa [Finset.sdiff_sdiff_eq_self hB]) s s0
      (fun x hx y hy => by
        rw [Finset.sdiff_sdiff_eq_self hB] at hy
        rw [sym]; exact hs y hy x hx) fun h => (Finset.mem_sdiff.mp h).2 pB
    have e := Finset.sum_sdiff hB (f := w')
    rw [zero] at e
    rwa [eq_neg_of_add_eq_zero_left e, abs_neg] at this
  · exact main B hB n1 n2 s s0 hs pB

theorem sharp_plan (h0 : ∀ x, d x x = 0) (sym : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) (hd : ∀ x y, 0 ≤ d x y) :
    ∀ (N : ℕ) (S : Finset X), S.card = N + 1 → ∀ (u v : X → ℝ) (M : ℝ), (∀ x ∈ S, 0 ≤ u x) →
      (∀ x ∈ S, 0 ≤ v x) → ∑ x ∈ S, u x = ∑ x ∈ S, v x → Balanced d S u v M →
      ∃ π, Plan S u v π ∧ ∑ x ∈ S, ∑ y ∈ S, π x y * d x y ≤ N * M := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S hS u v M hu hv tot bal
  rcases Nat.eq_zero_or_pos N with rfl | N0
  · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hS
    rw [Finset.sum_singleton, Finset.sum_singleton] at tot
    refine ⟨fun x y => if x = z ∧ y = z then u z else 0, ⟨fun x y => ?_, fun x hx => ?_, fun y hy => ?_,
      fun x y h => ite_eq_right (by simpa using h)⟩, ?_⟩
    · split_ifs
      · exact hu z (by simp)
      · exact le_rfl
    · rw [Finset.mem_singleton.mp hx]; simp
    · rw [Finset.mem_singleton.mp hy]; simp [tot]
    · simp [h0]
  · obtain ⟨A₀, r, a₀, c₀, AS₀, ha₀, hc₀, e₀, As₀, Ac₀, Cc₀⟩ := exists_cut sym (S := S) (by omega)
    -- name the side with more mass in u by A
    have go : ∀ (A : Finset X) (a c : X), A ⊆ S → a ∈ A → c ∈ S \ A → d a c = r → sep d S r A →
        sep d S r (S \ A) → conn d r A → conn d r (S \ A) → 0 ≤ ∑ x ∈ A, (u x - v x) →
        ∃ π, Plan S u v π ∧ ∑ x ∈ S, ∑ y ∈ S, π x y * d x y ≤ N * M := by
      intro A a c AS ha hc e As Cs Ac Cc pos
      set δ := ∑ x ∈ A, (u x - v x) with hδ
      have U : A ∪ (S \ A) = S := Finset.union_sdiff_of_subset AS
      have cards : A.card + (S \ A).card = N + 1 := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card AS, hS]
      have p1 := Finset.card_pos.mpr ⟨a, ha⟩
      have p2 := Finset.card_pos.mpr ⟨c, hc⟩
      have rest : ∑ x ∈ S \ A, (u x - v x) = -δ := by
        have := Finset.sum_sdiff AS (f := fun x => u x - v x)
        rw [Finset.sum_sub_distrib (s := S), tot, sub_self] at this
        linarith
      have ta : ∑ x ∈ A, (if x = a then δ else 0) = δ := by rw [Finset.sum_ite_eq', ite_eq_left ha]
      have tc : ∑ x ∈ S \ A, (if x = c then δ else 0) = δ := by
        rw [Finset.sum_ite_eq', ite_eq_left hc]
      have rM : δ * d a c ≤ M := by
        have := bal A AS ⟨a, ha⟩ ⟨c, hc⟩ r (e ▸ hd a c) As
        rw [← hδ, abs_of_nonneg pos] at this
        rw [e, mul_comm]; exact this
      obtain ⟨p, Pp, cp⟩ := ih (A.card - 1) (by omega) A (by omega) u
        (fun x => v x + if x = a then δ else 0) M (fun x hx => hu x (AS hx))
        (fun x hx => add_nonneg (hv x (AS hx)) (by split_ifs <;> linarith))
        (by rw [Finset.sum_add_distrib, ta, hδ, Finset.sum_sub_distrib]; ring)
        (side_balanced sym AS As Ac bal (p := a) (fun x _ ne => by simp [ne]) (by
          simp only [sub_add_eq_sub_sub, Finset.sum_sub_distrib]
          rw [ta, hδ, Finset.sum_sub_distrib]; ring))
      obtain ⟨q, Pq, cq⟩ := ih ((S \ A).card - 1) (by omega) (S \ A) (by omega)
        (fun x => u x + if x = c then δ else 0) v M
        (fun x hx => add_nonneg (hu x (Finset.sdiff_subset hx)) (by split_ifs <;> linarith))
        (fun x hx => hv x (Finset.sdiff_subset hx))
        (by
          rw [Finset.sum_sub_distrib] at rest
          rw [Finset.sum_add_distrib, tc]; linarith)
        (side_balanced sym Finset.sdiff_subset Cs Cc bal (p := c) (fun x _ ne => by simp [ne]) (by
          have : ∀ x, u x + (if x = c then δ else 0) - v x = (u x - v x) + if x = c then δ else 0 :=
            fun x => by ring
          simp only [this]
          rw [Finset.sum_add_distrib, tc, rest]; ring))
      obtain ⟨π, Pπ, cπ⟩ := glue tri Finset.disjoint_sdiff ha hc (by rw [U]; exact hu)
        (by rw [U]; exact hv) pos Pp Pq
      rw [U] at Pπ cπ
      refine ⟨π, Pπ, cπ.trans ?_⟩
      have c1 : ((A.card - 1 : ℕ) : ℝ) + ((S \ A).card - 1 : ℕ) + 1 = N := by
        have : A.card - 1 + ((S \ A).card - 1) + 1 = N := by omega
        exact_mod_cast this
      calc _ ≤ ((A.card - 1 : ℕ) : ℝ) * M + ((S \ A).card - 1 : ℕ) * M + M := by linarith
        _ = N * M := by rw [← c1]; ring
    have dd : S \ (S \ A₀) = A₀ := Finset.sdiff_sdiff_eq_self AS₀
    have flip : sep d S r (S \ A₀) := fun x hx y hy => by
      rw [dd] at hy; rw [sym]; exact As₀ y hy x hx
    rcases le_total 0 (∑ x ∈ A₀, (u x - v x)) with h | h
    · exact go A₀ a₀ c₀ AS₀ ha₀ hc₀ e₀ As₀ flip Ac₀ Cc₀ h
    · refine go (S \ A₀) c₀ a₀ Finset.sdiff_subset hc₀ (dd.symm ▸ ha₀) ((sym _ _).trans e₀) flip
        (dd.symm ▸ As₀) Cc₀ (dd.symm ▸ Ac₀) ?_
      have := Finset.sum_sdiff AS₀ (f := fun x => u x - v x)
      rw [Finset.sum_sub_distrib (s := S), tot, sub_self] at this
      linarith

end Transfer
end ChangingBlocks
