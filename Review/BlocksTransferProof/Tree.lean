module

public import Review.LostStableProof.Transport

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Moving mass with one crossing for each point but one -/

noncomputable section
open Finset
open scoped Classical
namespace ChangingBlocks
namespace Transfer

variable {X : Type*} {d : X → X → ℝ}

/-- Every division of C has two points at distance at most r. -/
def conn (d : X → X → ℝ) (r : ℝ) (C : Finset X) : Prop :=
  ∀ A ⊆ C, A.Nonempty → (C \ A).Nonempty → ∃ a ∈ A, ∃ b ∈ C \ A, d a b ≤ r

/-- The points of A have distance at least r from the other points of S. -/
def sep (d : X → X → ℝ) (S : Finset X) (r : ℝ) (A : Finset X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ S \ A, r ≤ d a b

theorem conn_least {S A : Finset X} {r : ℝ} (sym : ∀ x y, d x y = d y x)
    (hr : sep d S r A) {P : Finset X → Prop} (least : ∀ B ⊆ A, P B → sep d S r B → A.card ≤ B.card)
    (split : ∀ B ⊆ A, B.Nonempty → (A \ B).Nonempty → P B ∨ P (A \ B)) : conn d r A := by
  intro B hB n1 n2
  by_contra no
  push Not at no
  have s1 : sep d S r B := by
    intro a ha b hb
    obtain ⟨bS, nb⟩ := Finset.mem_sdiff.mp hb
    by_cases k : b ∈ A
    · exact (no a ha b (Finset.mem_sdiff.mpr ⟨k, nb⟩)).le
    · exact hr a (hB ha) b (Finset.mem_sdiff.mpr ⟨bS, k⟩)
  have s2 : sep d S r (A \ B) := by
    intro a ha b hb
    obtain ⟨bS, nb⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨aA, aB⟩ := Finset.mem_sdiff.mp ha
    by_cases k : b ∈ B
    · rw [sym]; exact (no b k a ha).le
    · exact hr a aA b (Finset.mem_sdiff.mpr ⟨bS, fun h => nb (Finset.mem_sdiff.mpr ⟨h, k⟩)⟩)
  have c := Finset.card_sdiff_add_card_eq_card hB
  have p1 := Finset.card_pos.mpr n1
  have p2 := Finset.card_pos.mpr n2
  rcases split B hB n1 n2 with h | h
  · have := least B hB h s1; omega
  · have := least _ Finset.sdiff_subset h s2; omega

/-- A division at the largest gap whose two sides have no larger gaps. -/
theorem exists_cut (sym : ∀ x y, d x y = d y x) {S : Finset X} (hS : 2 ≤ S.card) :
    ∃ (A : Finset X) (r : ℝ) (a c : X), A ⊆ S ∧ a ∈ A ∧ c ∈ S \ A ∧ d a c = r ∧ sep d S r A ∧
      conn d r A ∧ conn d r (S \ A) := by
  -- the least distance across a division
  let F := S.powerset.filter fun A => A.Nonempty ∧ (S \ A).Nonempty
  have gapx : ∀ A : Finset X, ∃ g : ℝ, A ∈ F → (∃ a ∈ A, ∃ b ∈ S \ A, d a b = g) ∧ sep d S g A := by
    intro A
    by_cases h : A ∈ F
    · obtain ⟨-, n1, n2⟩ := Finset.mem_filter.mp h
      obtain ⟨p, hp, low⟩ := (A ×ˢ (S \ A)).exists_min_image (fun p => d p.1 p.2) (n1.product n2)
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      exact ⟨d p.1 p.2, fun _ => ⟨⟨p.1, h1, p.2, h2, rfl⟩, fun a ha b hb =>
        low (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)⟩⟩
    · exact ⟨0, fun k => absurd k h⟩
  choose g hg using gapx
  have ne : F.Nonempty := by
    obtain ⟨x, hx, y, hy, nxy⟩ := Finset.one_lt_card.mp hS
    exact ⟨{x}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simpa using hx), by simp,
      ⟨y, Finset.mem_sdiff.mpr ⟨hy, by simpa using Ne.symm nxy⟩⟩⟩⟩
  obtain ⟨A₀, h0, top⟩ := F.exists_max_image g ne
  set r := g A₀ with hr
  have memF : ∀ {A : Finset X}, A ∈ F ↔ A ⊆ S ∧ A.Nonempty ∧ (S \ A).Nonempty := fun {A} => by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
  -- a least set at the largest gap
  obtain ⟨B, hB, least⟩ := (F.filter fun A => sep d S r A).exists_min_image Finset.card
    ⟨A₀, Finset.mem_filter.mpr ⟨h0, (hg A₀ h0).2⟩⟩
  obtain ⟨BF, Bs⟩ := Finset.mem_filter.mp hB
  obtain ⟨BS, B1, B2⟩ := memF.mp BF
  have inner : ∀ {A B : Finset X}, A ⊆ S → (S \ A).Nonempty → B ⊆ A → B.Nonempty → B ∈ F :=
    fun {A B} hA n hB h => memF.mpr ⟨hB.trans hA, h, n.mono (Finset.sdiff_subset_sdiff subset_rfl hB)⟩
  have Bc : conn d r B := conn_least (P := fun A => A.Nonempty) sym Bs
    (fun A hA n s => least A (Finset.mem_filter.mpr ⟨inner BS B2 hA n, s⟩)) fun _ _ n _ => Or.inl n
  -- a largest connected set at this gap
  obtain ⟨C, hC, most⟩ := (F.filter fun A => sep d S r A ∧ conn d r A).exists_max_image Finset.card
    ⟨B, Finset.mem_filter.mpr ⟨BF, Bs, Bc⟩⟩
  obtain ⟨CF, Cs, Cc⟩ := Finset.mem_filter.mp hC
  obtain ⟨CS, C1, C2⟩ := memF.mp CF
  obtain ⟨⟨c, hc, a, ha, e⟩, _⟩ := hg C CF
  have ca : d c a = r := le_antisymm (e ▸ top C CF) (Cs c hc a ha)
  have flip : ∀ {A : Finset X}, A ⊆ S → sep d S r A → sep d S r (S \ A) := fun {A} hA s x hx y hy => by
    rw [sym]
    refine s y ?_ x hx
    rw [Finset.sdiff_sdiff_eq_self hA] at hy; exact hy
  obtain ⟨K, hK, leastK⟩ := (S.powerset.filter fun K => K ⊆ S \ C ∧ a ∈ K ∧ sep d S r K).exists_min_image
    Finset.card ⟨S \ C, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
      subset_rfl, ha, flip CS Cs⟩⟩
  obtain ⟨KS, KC, aK, Ks⟩ := Finset.mem_filter.mp hK
  have KS := Finset.mem_powerset.mp KS
  have Kc : conn d r K := conn_least (P := fun A => a ∈ A) sym Ks
    (fun A hA n s => leastK A (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hA.trans KS), hA.trans KC, n, s⟩)) fun A hA _ _ => by
        by_cases h : a ∈ A
        · exact Or.inl h
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨aK, h⟩)
  have dis : Disjoint C K := Finset.disjoint_left.mpr fun x h k => (Finset.mem_sdiff.mp (KC k)).2 h
  have whole : S \ C = K := by
    by_contra no
    have out : (S \ (C ∪ K)).Nonempty := by
      by_contra k
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at k
      refine no (Finset.Subset.antisymm (fun x hx => ?_) KC)
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp (k h1)).resolve_left h2
    have us : sep d S r (C ∪ K) := fun x hx y hy => by
      obtain ⟨yS, yn⟩ := Finset.mem_sdiff.mp hy
      rcases Finset.mem_union.mp hx with h | h
      · exact Cs x h y (Finset.mem_sdiff.mpr ⟨yS, fun k => yn (Finset.mem_union_left _ k)⟩)
      · exact Ks x h y (Finset.mem_sdiff.mpr ⟨yS, fun k => yn (Finset.mem_union_right _ k)⟩)
    have uc : conn d r (C ∪ K) := by
      intro P hP n1 n2
      -- a division of C or of K, or the division into C and K
      have part : ∀ Q ⊆ C ∪ K, conn d r Q → (Q ∩ P).Nonempty → (Q \ P).Nonempty →
          ∃ a ∈ P, ∃ b ∈ (C ∪ K) \ P, d a b ≤ r := by
        intro Q hQ cQ m1 m2
        obtain ⟨x, hx, y, hy, le⟩ := cQ (Q ∩ P) Finset.inter_subset_left m1 (by
          rwa [Finset.sdiff_inter_self_left])
        rw [Finset.sdiff_inter_self_left] at hy
        obtain ⟨y1, y2⟩ := Finset.mem_sdiff.mp hy
        exact ⟨x, (Finset.mem_inter.mp hx).2, y, Finset.mem_sdiff.mpr ⟨hQ y1, y2⟩, le⟩
      by_contra bad
      have side : ∀ Q ⊆ C ∪ K, conn d r Q → ∀ q ∈ Q, (q ∈ P → Q ⊆ P) ∧ (q ∉ P → ∀ x ∈ Q, x ∉ P) := by
        intro Q hQ cQ q hq
        refine ⟨fun h x hx => ?_, fun h x hx k => ?_⟩
        · by_contra k
          exact bad (part Q hQ cQ ⟨q, Finset.mem_inter.mpr ⟨hq, h⟩⟩ ⟨x, Finset.mem_sdiff.mpr ⟨hx, k⟩⟩)
        · exact bad (part Q hQ cQ ⟨x, Finset.mem_inter.mpr ⟨hx, k⟩⟩ ⟨q, Finset.mem_sdiff.mpr ⟨hq, h⟩⟩)
      have sC := side C Finset.subset_union_left Cc c hc
      have sK := side K Finset.subset_union_right Kc a aK
      have cu : c ∈ C ∪ K := Finset.mem_union_left _ hc
      have au : a ∈ C ∪ K := Finset.mem_union_right _ aK
      by_cases h1 : c ∈ P <;> by_cases h2 : a ∈ P
      · obtain ⟨x, hx⟩ := n2
        obtain ⟨x1, x2⟩ := Finset.mem_sdiff.mp hx
        rcases Finset.mem_union.mp x1 with h | h
        · exact x2 (sC.1 h1 h)
        · exact x2 (sK.1 h2 h)
      · exact bad ⟨c, h1, a, Finset.mem_sdiff.mpr ⟨au, h2⟩, ca.le⟩
      · exact bad ⟨a, h2, c, Finset.mem_sdiff.mpr ⟨cu, h1⟩, (sym a c).trans_le ca.le⟩
      · obtain ⟨x, hx⟩ := n1
        rcases Finset.mem_union.mp (hP hx) with h | h
        · exact sC.2 h1 x h hx
        · exact sK.2 h2 x h hx
    have := most (C ∪ K) (Finset.mem_filter.mpr ⟨memF.mpr ⟨Finset.union_subset CS KS,
      C1.mono Finset.subset_union_left, out⟩, us, uc⟩)
    rw [Finset.card_union_of_disjoint dis] at this
    have := Finset.card_pos.mpr ⟨a, aK⟩
    omega
  exact ⟨C, r, c, a, CS, hc, ha, ca, Cs, Cc, whole ▸ Kc⟩

end Transfer
end ChangingBlocks
