module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-!
# Moving mass on a finite set, bounded by the imbalance across gaps
-/

noncomputable section
open Finset
open scoped Classical
namespace LostStable

variable {X : Type*}

/-- A way to move the masses u to the masses v on S. -/
structure Plan (S : Finset X) (u v : X → ℝ) (π : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ π x y
  left : ∀ x ∈ S, ∑ y ∈ S, π x y = u x
  right : ∀ y ∈ S, ∑ x ∈ S, π x y = v y
  outside : ∀ x y, ¬ (x ∈ S ∧ y ∈ S) → π x y = 0

/-- Imbalance across a gap s is at most M/s. -/
def Balanced (d : X → X → ℝ) (S : Finset X) (u v : X → ℝ) (M : ℝ) : Prop :=
  ∀ A ⊆ S, A.Nonempty → (S \ A).Nonempty → ∀ s ≥ 0, (∀ a ∈ A, ∀ b ∈ S \ A, s ≤ d a b) →
    s * |∑ a ∈ A, (u a - v a)| ≤ M

variable {d : X → X → ℝ}

/-- If every division of S has two points at distance at most s, all distances are at most |S| s. -/
theorem chain (h0 : ∀ x, d x x = 0) (tri : ∀ x y z, d x z ≤ d x y + d y z) {S : Finset X} {s : ℝ}
    (hs : 0 ≤ s) (H : ∀ A ⊆ S, A.Nonempty → (S \ A).Nonempty → ∃ a ∈ A, ∃ b ∈ S \ A, d a b ≤ s)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : d x y ≤ S.card * s := by
  have grow : ∀ j < S.card, ∃ A ⊆ S, x ∈ A ∧ j + 1 ≤ A.card ∧ ∀ a ∈ A, d x a ≤ j * s := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨{x}, by simpa using hx, by simp, by simp, by simp [h0]⟩
    | succ j ih =>
      intro hj
      obtain ⟨A, hA, xA, cA, dA⟩ := ih (by omega)
      by_cases full : j + 2 ≤ A.card
      · refine ⟨A, hA, xA, full, fun a ha => (dA a ha).trans ?_⟩
        exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hs
      have ne : (S \ A).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hA]
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := H A hA ⟨x, xA⟩ ne
      have hb := Finset.mem_sdiff.mp hb
      refine ⟨insert b A, Finset.insert_subset hb.1 hA, Finset.mem_insert_of_mem xA, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hb.2]
        omega
      · intro c hc
        push_cast
        rcases Finset.mem_insert.mp hc with rfl | hc
        · have := tri x a c
          have := dA a ha
          linarith
        · have := dA c hc
          linarith
  have pos : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
  obtain ⟨A, hA, _, cA, dA⟩ := grow (S.card - 1) (by omega)
  have : A = S := Finset.eq_of_subset_of_card_le hA (by omega)
  refine (dA y (this ▸ hy)).trans (mul_le_mul_of_nonneg_right ?_ hs)
  exact_mod_cast Nat.sub_le _ _

/-- The constant for N points. -/
def K : ℕ → ℝ
  | 0 => 0
  | N+1 => (N+1) + 2 * (K N * (2*(N+1)))

theorem K_nonneg : ∀ N, 0 ≤ K N
  | 0 => le_rfl
  | N+1 => by
    have := K_nonneg N
    unfold K
    positivity

theorem K_mono : Monotone K := by
  refine monotone_nat_of_le_succ fun N => ?_
  have := K_nonneg N
  change K N ≤ (N+1) + 2 * (K N * (2*(N+1)))
  have h : (0:ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [mul_nonneg this h]

theorem Balanced.nonneg {S : Finset X} {u v : X → ℝ} {M : ℝ} (b : Balanced d S u v M)
    {A : Finset X} (h1 : A ⊆ S) (h2 : A.Nonempty) (h3 : (S \ A).Nonempty) (hd : ∀ x y, 0 ≤ d x y) :
    0 ≤ M := by
  have := b A h1 h2 h3 0 le_rfl fun a _ c _ => hd a c
  simpa using this

/-- Mass can be moved at a cost of at most a constant times the imbalance bound. -/
theorem exists_plan (hd : ∀ x y, 0 ≤ d x y) (h0 : ∀ x, d x x = 0) (sym : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) :
    ∀ (N : ℕ) (S : Finset X), S.card = N → ∀ (u v : X → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x ∈ S, 0 ≤ u x) → (∀ x ∈ S, 0 ≤ v x) → ∑ x ∈ S, u x = ∑ x ∈ S, v x →
      Balanced d S u v M → ∃ π, Plan S u v π ∧ ∑ x ∈ S, ∑ y ∈ S, π x y * d x y ≤ K N * M := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S hS u v M hM hu hv tot bal
  -- a set with at most one point
  by_cases small : N ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with rfl | rfl
    · rw [Finset.card_eq_zero] at hS
      subst hS
      exact ⟨fun _ _ => 0, ⟨fun _ _ => le_rfl, by simp, by simp, fun _ _ _ => rfl⟩, by simp [K]⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
      simp only [Finset.sum_singleton] at tot
      refine ⟨fun x y => if x = a ∧ y = a then u a else 0, ⟨fun x y => ?_, ?_, ?_, ?_⟩, ?_⟩
      · split_ifs
        · exact hu a (by simp)
        · exact le_rfl
      · simp
      · simp [tot]
      · intro x y h
        exact ite_eq_right (by simpa using h)
      · simpa [h0] using mul_nonneg (K_nonneg 1) hM
  push Not at small
  -- the division with the largest gap
  let gap (A : Finset X) : ℝ := if h : (A ×ˢ (S \ A)).Nonempty then
    (A ×ˢ (S \ A)).inf' h fun z => d z.1 z.2 else 0
  let F := S.powerset.filter fun A => A.Nonempty ∧ (S \ A).Nonempty
  have hF : F.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    refine ⟨{x}, Finset.mem_filter.mpr ⟨by simpa using hx, by simp, ?_⟩⟩
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (by simpa using hx)]
    simp only [Finset.card_singleton]
    omega
  obtain ⟨A, hA, mx⟩ := Finset.exists_max_image F gap hF
  obtain ⟨hAS, Ane, Bne⟩ := Finset.mem_filter.mp hA
  have hAS := Finset.mem_powerset.mp hAS
  have gap_le {A : Finset X} {a b : X} (ha : a ∈ A) (hb : b ∈ S \ A) : gap A ≤ d a b := by
    have m : (a, b) ∈ A ×ˢ (S \ A) := Finset.mem_product.mpr ⟨ha, hb⟩
    have e : gap A = (A ×ˢ (S \ A)).inf' ⟨_, m⟩ fun z => d z.1 z.2 := dite_eq_left ⟨_, m⟩
    rw [e]
    exact Finset.inf'_le (fun z : X × X => d z.1 z.2) m
  have gap_at {A : Finset X} (h1 : A.Nonempty) (h2 : (S \ A).Nonempty) :
      ∃ a ∈ A, ∃ b ∈ S \ A, d a b = gap A := by
    have ne : (A ×ˢ (S \ A)).Nonempty := h1.product h2
    have e : gap A = (A ×ˢ (S \ A)).inf' ne fun z => d z.1 z.2 := dite_eq_left ne
    rw [e]
    obtain ⟨z, hz, e⟩ := Finset.exists_mem_eq_inf' ne fun z : X × X => d z.1 z.2
    exact ⟨z.1, (Finset.mem_product.mp hz).1, z.2, (Finset.mem_product.mp hz).2, e.symm⟩
  set s := gap A with hs
  have s0 : 0 ≤ s := by
    obtain ⟨a, _, b, _, e⟩ := gap_at Ane Bne
    rw [hs, ← e]
    exact hd a b
  have diam {x y : X} (hx : x ∈ S) (hy : y ∈ S) : d x y ≤ N * s := by
    rw [← hS]
    refine chain h0 tri s0 (fun C hC h1 h2 => ?_) hx hy
    obtain ⟨a, ha, b, hb, e⟩ := gap_at h1 h2
    exact ⟨a, ha, b, hb, e.le.trans (mx C (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC, h1, h2⟩))⟩
  -- without loss of generality u has more mass on A
  set B := S \ A with hB
  have dis : Disjoint A B := Finset.disjoint_sdiff
  have uni : A ∪ B = S := Finset.union_sdiff_of_subset hAS
  have hBS : B ⊆ S := Finset.sdiff_subset
  have cA : A.card < N := by
    have := Finset.card_union_of_disjoint dis
    rw [uni, hS] at this
    have := Finset.card_pos.mpr Bne
    omega
  have cB : B.card < N := by
    have := Finset.card_union_of_disjoint dis
    rw [uni, hS] at this
    have := Finset.card_pos.mpr Ane
    omega
  have cross : ∀ a ∈ A, ∀ b ∈ B, s ≤ d a b := fun a ha b hb => gap_le ha hb
  -- it suffices to split off a common amount t
  have main (u' v' : X → ℝ) (t : ℝ) (ht : 0 ≤ t) (hst : s * t ≤ M)
      (hu' : ∀ x ∈ S, 0 ≤ u' x ∧ u' x ≤ u x) (hv' : ∀ x ∈ S, 0 ≤ v' x ∧ v' x ≤ v x)
      (tu : ∑ x ∈ S, u' x = t) (tv : ∑ x ∈ S, v' x = t)
      (totA : ∑ x ∈ A, (u x - u' x) = ∑ x ∈ A, (v x - v' x))
      (totB : ∑ x ∈ B, (u x - u' x) = ∑ x ∈ B, (v x - v' x)) :
      ∃ π, Plan S u v π ∧ ∑ x ∈ S, ∑ y ∈ S, π x y * d x y ≤ K N * M := by
    have half {C : Finset X} (hC : C = A ∨ C = B)
        (totC : ∑ x ∈ C, (u x - u' x) = ∑ x ∈ C, (v x - v' x)) :
        ∃ π, Plan C (fun x => u x - u' x) (fun x => v x - v' x) π ∧
          ∑ x ∈ C, ∑ y ∈ C, π x y * d x y ≤ K (N-1) * (M * (2*N)) := by
      have hCS : C ⊆ S := by rcases hC with rfl | rfl <;> assumption
      have cC : C.card < N := by rcases hC with rfl | rfl <;> assumption
      have hN : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      have hM' : 0 ≤ M * (2*N) := by positivity
      have bb : Balanced d C (fun x => u x - u' x) (fun x => v x - v' x) (M * (2*N)) := by
        intro D hD Dne Ene r r0 hr
        -- D is one side of a division of C
        have hDS : D ⊆ S := hD.trans hCS
        have sne : (S \ D).Nonempty := Ene.mono (Finset.sdiff_subset_sdiff hCS le_rfl)
        have dev : |∑ a ∈ D, ((u a - u' a) - (v a - v' a))| ≤ |∑ a ∈ D, (u a - v a)| + t := by
          have e : ∑ a ∈ D, ((u a - u' a) - (v a - v' a)) =
              ∑ a ∈ D, (u a - v a) - (∑ a ∈ D, u' a - ∑ a ∈ D, v' a) := by
            simp only [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun a _ => by ring
          have b1 : ∑ a ∈ D, u' a ≤ t := tu ▸ Finset.sum_le_sum_of_subset_of_nonneg hDS
            fun x hx _ => (hu' x hx).1
          have b2 : ∑ a ∈ D, v' a ≤ t := tv ▸ Finset.sum_le_sum_of_subset_of_nonneg hDS
            fun x hx _ => (hv' x hx).1
          have b3 : 0 ≤ ∑ a ∈ D, u' a := Finset.sum_nonneg fun x hx => (hu' x (hDS hx)).1
          have b4 : 0 ≤ ∑ a ∈ D, v' a := Finset.sum_nonneg fun x hx => (hv' x (hDS hx)).1
          rw [e]
          refine (abs_sub _ _).trans (add_le_add_right ?_ _)
          rw [abs_le]
          constructor <;> linarith
        -- the gap q of the division of S satisfies r ≤ N q or r ≤ q
        have small_gap : r ≤ N * s := by
          obtain ⟨a, ha⟩ := Dne
          obtain ⟨b, hb⟩ := Ene
          exact (hr a ha b hb).trans (diam (hDS ha) (hCS (Finset.mem_sdiff.mp hb).1))
        have b1 : min r s * |∑ a ∈ D, (u a - v a)| ≤ M := by
          refine bal D hDS Dne sne (min r s) (le_min r0 s0) fun a ha b hb => ?_
          by_cases h : b ∈ C
          · exact (min_le_left _ _).trans (hr a ha b (Finset.mem_sdiff.mpr
              ⟨h, (Finset.mem_sdiff.mp hb).2⟩))
          · refine (min_le_right _ _).trans ?_
            have aC := hD ha
            have bS := (Finset.mem_sdiff.mp hb).1
            rcases hC with rfl | rfl
            · exact cross a aC b (Finset.mem_sdiff.mpr ⟨bS, h⟩)
            · rw [sym]
              refine cross b ?_ a aC
              by_contra k
              exact h (Finset.mem_sdiff.mpr ⟨bS, k⟩)
        have b2 : r ≤ N * min r s := by
          rcases min_choice r s with h | h <;> rw [h]
          · nlinarith
          · exact small_gap
        have w0 := abs_nonneg (∑ a ∈ D, (u a - v a))
        calc r * |∑ a ∈ D, ((u a - u' a) - (v a - v' a))|
            ≤ r * (|∑ a ∈ D, (u a - v a)| + t) := mul_le_mul_of_nonneg_left dev r0
          _ = r * |∑ a ∈ D, (u a - v a)| + r * t := mul_add _ _ _
          _ ≤ (N * min r s) * |∑ a ∈ D, (u a - v a)| + (N * s) * t :=
              add_le_add (mul_le_mul_of_nonneg_right b2 w0) (mul_le_mul_of_nonneg_right small_gap ht)
          _ = N * (min r s * |∑ a ∈ D, (u a - v a)|) + N * (s * t) := by ring
          _ ≤ N * M + N * M := add_le_add (mul_le_mul_of_nonneg_left b1 (by linarith))
              (mul_le_mul_of_nonneg_left hst (by linarith))
          _ = M * (2*N) := by ring
      obtain ⟨π, plan, cost⟩ := ih C.card cC C rfl (fun x => u x - u' x) (fun x => v x - v' x)
        (M * (2*N)) hM' (fun x hx => sub_nonneg.mpr (hu' x (hCS hx)).2)
        (fun x hx => sub_nonneg.mpr (hv' x (hCS hx)).2) totC bb
      exact ⟨π, plan, cost.trans (mul_le_mul_of_nonneg_right (K_mono (by omega)) hM')⟩
    obtain ⟨π₁, p₁, c₁⟩ := half (.inl rfl) totA
    obtain ⟨π₂, p₂, c₂⟩ := half (.inr rfl) totB
    -- the amount t is moved anyhow
    let ρ (x y : X) : ℝ := if x ∈ S ∧ y ∈ S then u' x * v' y / t else 0
    have hρ {x y : X} (hx : x ∈ S) (hy : y ∈ S) : ρ x y = u' x * v' y / t := ite_eq_left ⟨hx, hy⟩
    have zero_u (h : t = 0) {x : X} (hx : x ∈ S) : u' x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y hy => (hu' y hy).1).mp (tu.trans h) x hx
    have zero_v (h : t = 0) {x : X} (hx : x ∈ S) : v' x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y hy => (hv' y hy).1).mp (tv.trans h) x hx
    have ρ0 (x y) : 0 ≤ ρ x y := by
      by_cases h : x ∈ S ∧ y ∈ S
      · rw [hρ h.1 h.2]
        exact div_nonneg (mul_nonneg (hu' x h.1).1 (hv' y h.2).1) ht
      · exact (ite_eq_right h).ge
    have ρl {x : X} (hx : x ∈ S) : ∑ y ∈ S, ρ x y = u' x := by
      rw [Finset.sum_congr rfl fun y hy => hρ hx hy, ← Finset.sum_div, ← Finset.mul_sum, tv]
      by_cases h : t = 0
      · rw [zero_u h hx]; simp
      · field_simp
    have ρr {y : X} (hy : y ∈ S) : ∑ x ∈ S, ρ x y = v' y := by
      rw [Finset.sum_congr rfl fun x hx => hρ hx hy, ← Finset.sum_div, ← Finset.sum_mul, tu]
      by_cases h : t = 0
      · rw [zero_v h hy]; simp
      · field_simp
    have out₁ {x y : X} (h : ¬ (x ∈ A ∧ y ∈ A)) : π₁ x y = 0 := p₁.outside x y h
    have out₂ {x y : X} (h : ¬ (x ∈ B ∧ y ∈ B)) : π₂ x y = 0 := p₂.outside x y h
    have sumA {F : X → ℝ} (h : ∀ x ∈ B, F x = 0) : ∑ x ∈ S, F x = ∑ x ∈ A, F x := by
      rw [← uni, Finset.sum_union dis, Finset.sum_eq_zero h, add_zero]
    have sumB {F : X → ℝ} (h : ∀ x ∈ A, F x = 0) : ∑ x ∈ S, F x = ∑ x ∈ B, F x := by
      rw [← uni, Finset.sum_union dis, Finset.sum_eq_zero h, zero_add]
    have notA {x : X} (h : x ∈ B) : x ∉ A := (Finset.mem_sdiff.mp h).2
    have notB {x : X} (h : x ∈ A) : x ∉ B := fun k => notA k h
    refine ⟨fun x y => π₁ x y + π₂ x y + ρ x y, ⟨fun x y => ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact add_nonneg (add_nonneg (p₁.nonneg _ _) (p₂.nonneg _ _)) (ρ0 _ _)
    · intro x hx
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ρl hx]
      by_cases hA : x ∈ A
      · rw [sumA fun y hy => out₁ fun k => notA hy k.2, p₁.left x hA,
          Finset.sum_eq_zero fun y _ => out₂ fun k => notB hA k.1]
        ring
      · have hB : x ∈ B := Finset.mem_sdiff.mpr ⟨hx, hA⟩
        rw [sumB fun y hy => out₂ fun k => notB hy k.2, p₂.left x hB,
          Finset.sum_eq_zero fun y _ => out₁ fun k => hA k.1]
        ring
    · intro y hy
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ρr hy]
      by_cases hA : y ∈ A
      · rw [sumA fun x hx => out₁ fun k => notA hx k.1, p₁.right y hA,
          Finset.sum_eq_zero fun x _ => out₂ fun k => notB hA k.2]
        ring
      · have hB : y ∈ B := Finset.mem_sdiff.mpr ⟨hy, hA⟩
        rw [sumB fun x hx => out₂ fun k => notB hx k.1, p₂.right y hB,
          Finset.sum_eq_zero fun x _ => out₁ fun k => hA k.2]
        ring
    · intro x y h
      rw [out₁ fun k => h ⟨hAS k.1, hAS k.2⟩, out₂ fun k => h ⟨hBS k.1, hBS k.2⟩,
        show ρ x y = 0 from ite_eq_right h]
      ring
    · have e₁ : ∑ x ∈ S, ∑ y ∈ S, π₁ x y * d x y = ∑ x ∈ A, ∑ y ∈ A, π₁ x y * d x y := by
        rw [sumA fun x hx => Finset.sum_eq_zero fun y _ => by rw [out₁ fun k => notA hx k.1, zero_mul]]
        exact Finset.sum_congr rfl fun x _ => sumA fun y hy => by
          rw [out₁ fun k => notA hy k.2, zero_mul]
      have e₂ : ∑ x ∈ S, ∑ y ∈ S, π₂ x y * d x y = ∑ x ∈ B, ∑ y ∈ B, π₂ x y * d x y := by
        rw [sumB fun x hx => Finset.sum_eq_zero fun y _ => by rw [out₂ fun k => notB hx k.1, zero_mul]]
        exact Finset.sum_congr rfl fun x _ => sumB fun y hy => by
          rw [out₂ fun k => notB hy k.2, zero_mul]
      have e₃ : ∑ x ∈ S, ∑ y ∈ S, ρ x y * d x y ≤ N * M := by
        calc _ ≤ ∑ x ∈ S, ∑ y ∈ S, ρ x y * (N * s) := Finset.sum_le_sum fun x hx =>
              Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (diam hx hy) (ρ0 x y)
          _ = t * (N * s) := by
              simp only [← Finset.sum_mul]
              rw [Finset.sum_congr rfl fun x hx => ρl hx, tu]
          _ = N * (s * t) := by ring
          _ ≤ N * M := mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _)
      simp only [add_mul, Finset.sum_add_distrib, e₁, e₂]
      have hK : K N = N + 2 * (K (N-1) * (2*N)) := by
        obtain ⟨n, rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by omega⟩
        simp [K]
      rw [hK]
      linarith [c₁, c₂, e₃]
  -- the amount to move across the gap
  have spl (F : X → ℝ) : ∑ x ∈ S, F x = ∑ x ∈ A, F x + ∑ x ∈ B, F x := by
    rw [← uni, Finset.sum_union dis]
  have wA := bal A hAS Ane Bne s s0 cross
  rw [Finset.sum_sub_distrib] at wA
  rw [spl u, spl v] at tot
  -- scale the masses on one side
  have scale {C D : Finset X} (dCD : Disjoint C D) (hS : C ∪ D = S) (u : X → ℝ) (hu : ∀ x ∈ S, 0 ≤ u x) (t : ℝ)
      (ht : 0 ≤ t) (htu : t ≤ ∑ x ∈ C, u x) : ∃ u' : X → ℝ, (∀ x ∈ S, 0 ≤ u' x ∧ u' x ≤ u x) ∧
        ∑ x ∈ C, u' x = t ∧ ∑ x ∈ D, u' x = 0 := by
    by_cases h : ∑ x ∈ C, u x = 0
    · have t0 : t = 0 := le_antisymm (h ▸ htu) ht
      exact ⟨fun _ => 0, fun x hx => ⟨le_rfl, hu x hx⟩, by simp [t0], by simp⟩
    · have pos : 0 < ∑ x ∈ C, u x := lt_of_le_of_ne (ht.trans htu) (Ne.symm h)
      refine ⟨fun x => if x ∈ C then u x * (t / ∑ x ∈ C, u x) else 0, fun x hx => ?_, ?_, ?_⟩
      · have q0 : 0 ≤ t / ∑ x ∈ C, u x := div_nonneg ht pos.le
        have q1 : t / ∑ x ∈ C, u x ≤ 1 := (div_le_one pos).mpr htu
        have := hu x hx
        by_cases hC : x ∈ C
        · simp only [hC, ite_true]
          exact ⟨mul_nonneg this q0, mul_le_of_le_one_right this q1⟩
        · simp only [hC, ite_false]
          exact ⟨le_rfl, this⟩
      · rw [Finset.sum_congr rfl fun x hx => ite_eq_left hx, ← Finset.sum_mul]
        field_simp
      · exact Finset.sum_eq_zero fun x hx => ite_eq_right fun k =>
          Finset.disjoint_left.mp dCD k hx
  have uni' : B ∪ A = S := by rw [Finset.union_comm]; exact uni
  have vA0 : 0 ≤ ∑ x ∈ A, v x := Finset.sum_nonneg fun x hx => hv x (hAS hx)
  have uA0 : 0 ≤ ∑ x ∈ A, u x := Finset.sum_nonneg fun x hx => hu x (hAS hx)
  have vB0 : 0 ≤ ∑ x ∈ B, v x := Finset.sum_nonneg fun x hx => hv x (hBS hx)
  have uB0 : 0 ≤ ∑ x ∈ B, u x := Finset.sum_nonneg fun x hx => hu x (hBS hx)
  rcases le_total (∑ x ∈ A, v x) (∑ x ∈ A, u x) with le | le
  · rw [abs_of_nonneg (sub_nonneg.mpr le)] at wA
    obtain ⟨u', hu', a1, a2⟩ := scale dis uni u hu (∑ x ∈ A, u x - ∑ x ∈ A, v x)
      (sub_nonneg.mpr le) (by linarith)
    obtain ⟨v', hv', b1, b2⟩ := scale dis.symm uni' v hv (∑ x ∈ A, u x - ∑ x ∈ A, v x)
      (sub_nonneg.mpr le) (by linarith)
    refine main u' v' _ (sub_nonneg.mpr le) wA hu' hv' (by rw [spl, a1, a2, add_zero])
      (by rw [spl, b1, b2, zero_add]) ?_ ?_
    · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, a1, b2]; ring
    · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, a2, b1]; linarith
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr le)] at wA
    obtain ⟨u', hu', a1, a2⟩ := scale dis.symm uni' u hu (∑ x ∈ A, v x - ∑ x ∈ A, u x)
      (sub_nonneg.mpr le) (by linarith)
    obtain ⟨v', hv', b1, b2⟩ := scale dis uni v hv (∑ x ∈ A, v x - ∑ x ∈ A, u x)
      (sub_nonneg.mpr le) (by linarith)
    refine main u' v' _ (sub_nonneg.mpr le) wA hu' hv' (by rw [spl, a1, a2, zero_add])
      (by rw [spl, b1, b2, add_zero]) ?_ ?_
    · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, a2, b1]; ring
    · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, a1, b2]; linarith

end LostStable
