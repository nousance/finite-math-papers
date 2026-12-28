module

public import Review.CubeSectionThresholdProof.OrderStatement
public import Mathlib.SetTheory.Ordinal.Principal
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Facts on order types of sets of real numbers

A set of real numbers is read from its largest element down. An upper bound for its order type is a
strictly antitone map into the ordinals, a lower bound a strictly antitone map from the ordinals. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionOrderType.Rank

open Ordinal
open scoped Classical

/-- A strictly antitone map from `X` into the ordinals below `o`. -/
def Bounded (X : Set ℝ) (o : Ordinal.{0}) : Prop :=
  ∃ f : ℝ → Ordinal.{0}, StrictAntiOn f X ∧ ∀ x ∈ X, f x < o

lemma Bounded.mono {X Y : Set ℝ} {o p : Ordinal.{0}} (h : Bounded Y o) (hs : X ⊆ Y) (hp : o ≤ p) :
    Bounded X p := by
  obtain ⟨f, hf, hb⟩ := h
  exact ⟨f, hf.mono hs, fun x hx => (hb x (hs hx)).trans_le hp⟩

lemma Bounded.no_sequence {X : Set ℝ} {o : Ordinal.{0}} (h : Bounded X o) :
    ¬ ∃ f : ℕ → ℝ, StrictMono f ∧ ∀ n, f n ∈ X := by
  obtain ⟨f, hf, -⟩ := h
  rintro ⟨s, hs, hX⟩
  exact not_strictAnti_of_wellFoundedLT (fun n => f (s n)) fun m n hmn => hf (hX m) (hX n) (hs hmn)

/-- The order type of a bounded set, as an isomorphism with an initial segment of the ordinals. -/
theorem Bounded.iso {X : Set ℝ} {O : Ordinal.{0}} (h : Bounded X O) :
    ∃ o ≤ O, Nonempty (OrderDual X ≃o Set.Iio o) := by
  obtain ⟨f, hf, hb⟩ := h
  let F : OrderDual X → Ordinal.{0} := fun x => f (OrderDual.ofDual x).1
  have hF : StrictMono F := fun x y hxy =>
    hf (OrderDual.ofDual y).2 (OrderDual.ofDual x).2 (OrderDual.ofDual_lt_ofDual.mpr hxy)
  have : WellFoundedLT (OrderDual X) := hF.wellFoundedLT
  let r : OrderDual X → OrderDual X → Prop := (· < ·)
  have key : ∀ x, typein r x ≤ F x := by
    intro x
    induction x using WellFoundedLT.induction with
    | _ x ih =>
      refine le_of_forall_lt fun c hc => ?_
      obtain ⟨y, rfl⟩ := typein_surj r (hc.trans (typein_lt_type r x))
      have hyx : y < x := (typein_lt_typein r).mp hc
      exact (ih y hyx).trans_lt (hF hyx)
  refine ⟨type r, le_of_forall_lt fun c hc => ?_, ⟨(OrderIso.ofRelIsoLT (enum r)).symm⟩⟩
  obtain ⟨y, rfl⟩ := typein_surj r hc
  exact (key y).trans_lt (hb _ (OrderDual.ofDual y).2)

/-- The partial sums of a sequence of ordinals. -/
def partialSum (o : ℕ → Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => 0
  | n+1 => partialSum o n + o n

lemma partialSum_mono (o : ℕ → Ordinal.{0}) : Monotone (partialSum o) :=
  monotone_nat_of_le_succ fun _ => le_self_add

lemma partialSum_lt {o : ℕ → Ordinal.{0}} {e : Ordinal.{0}} (h : ∀ n, o n < ω ^ e) (n : ℕ) :
    partialSum o n < ω ^ e := by
  induction n with
  | zero => exact opow_pos _ omega0_pos
  | succ n ih => exact isPrincipal_add_omega0_opow e ih (h n)

/-- The second fact: `X` is cut into the pieces of the elements of level `0, 1, …`, and a larger element
has a level at most as large. -/
theorem Bounded.glue {X : Set ℝ} (l : ℝ → ℕ) (hl : ∀ x ∈ X, ∀ y ∈ X, x < y → l y ≤ l x)
    {o : ℕ → Ordinal.{0}} (h : ∀ m, Bounded {x ∈ X | l x = m} (o m))
    {O : Ordinal.{0}} (hO : ∀ n, partialSum o n ≤ O) : Bounded X O := by
  choose f hf hb using h
  have hs : ∀ x ∈ X, partialSum o (l x) + f (l x) x < partialSum o (l x + 1) := fun x hx =>
    (add_lt_add_iff_left _).mpr (hb (l x) x ⟨hx, rfl⟩)
  refine ⟨fun x => partialSum o (l x) + f (l x) x, fun x hx y hy hxy => ?_, fun x hx =>
    (hs x hx).trans_le (hO _)⟩
  rcases (hl x hx y hy hxy).eq_or_lt with he | hlt
  · change partialSum o (l y) + f (l y) y < partialSum o (l x) + f (l x) x
    rw [he]
    exact (add_lt_add_iff_left _).mpr (hf (l x) ⟨hx, rfl⟩ ⟨hy, he⟩ hxy)
  · exact ((hs y hy).trans_le (partialSum_mono o hlt)).trans_le le_self_add

/-- The third fact, for a set with the least element `0`: strictly antitone maps from every `ω^D` into
the positive elements give an order type above `ω^ω`. -/
theorem lower {X : Set ℝ} {o : Ordinal.{0}} (e : OrderDual X ≃o Set.Iio o) (h0 : (0:ℝ) ∈ X)
    (h : ∀ D : ℕ, ∃ g : Ordinal.{0} → ℝ, StrictAntiOn g (Set.Iio (ω ^ (D : Ordinal.{0}))) ∧
      ∀ u < ω ^ (D : Ordinal.{0}), g u ∈ X ∧ 0 < g u) :
    ω ^ ω + 1 ≤ o := by
  let F : ∀ x ∈ X, Ordinal.{0} := fun x hx => (e (OrderDual.toDual ⟨x, hx⟩)).1
  have hF : ∀ x hx y hy, x < y → F y hy < F x hx := by
    intro x hx y hy hxy
    exact e.strictMono (OrderDual.toDual_lt_toDual.mpr (show (⟨x, hx⟩ : X) < ⟨y, hy⟩ from hxy))
  have hz : ω ^ ω ≤ F 0 h0 := by
    refine (opow_le_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).mpr fun d hd => ?_
    obtain ⟨D, rfl⟩ := lt_omega0.mp hd
    obtain ⟨g, hg, hX⟩ := h D
    have key : ∀ u, ∀ hu : u < ω ^ (D : Ordinal.{0}), u ≤ F (g u) (hX u hu).1 := by
      intro u
      induction u using WellFoundedLT.induction with
      | _ u ih =>
        intro hu
        refine le_of_forall_lt fun v hv => ?_
        exact (ih v hv (hv.trans hu)).trans_lt (hF _ _ _ _ (hg (hv.trans hu) hu hv))
    exact le_of_forall_lt fun u hu => (key u hu).trans_lt (hF _ _ _ _ (hX u hu).2)
  exact Order.add_one_le_of_lt (hz.trans_lt (e (OrderDual.toDual ⟨0, h0⟩)).2)

end FiniteMath.Verification.CubeSectionOrderType.Rank
