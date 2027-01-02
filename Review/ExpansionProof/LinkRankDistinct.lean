module

public import Review.ExpansionProof.LinkRankDefs
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

/-! # Ordered columns from distinct antipodal pairs

Choose the representative of each sign pair with a positive entry at
one fixed row. The columns of a board are distinct up to sign precisely
when their representatives form an embedding. Each column still has an
independent choice of orientation.
-/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Finset Expansion
open scoped Classical Matrix

variable {m b : ℕ}

private def orient (s : Bool) (v : Fin m → Bool) : Fin m → Bool :=
  fun i => if s then v i else !(v i)

private theorem signs_orient (s : Bool) (v : Fin m → Bool) :
    Core.signs (orient s v) = Core.sign s • Core.signs v := by
  funext i
  cases s <;> cases hi : v i <;>
    simp [Core.signs, Core.sign, Review.ExpansionGeometry.sign, orient, hi]

private def positive (u : Fin m) (v : Fin m → Bool) : Fin m → Bool :=
  orient (v u) v

private theorem positive_at (u : Fin m) (v : Fin m → Bool) : positive u v u = true := by
  cases h : v u <;> simp [positive, orient, h]

private theorem recover (u : Fin m) (v : Fin m → Bool) :
    orient (v u) (positive u v) = v := by
  funext i
  cases h : v u <;> simp [positive, orient, h]

private theorem positive_orient (u : Fin m) (v : Fin m → Bool) (s : Bool) :
    positive u (orient s v) = positive u v := by
  funext i
  cases s <;> cases h : v u <;> simp [positive, orient, h]

private theorem same_positive (u : Fin m) (v w : Fin m → Bool) :
    positive u v = positive u w ↔ ∃ s, v = orient s w := by
  constructor
  · intro h
    refine ⟨if v u then w u else !(w u), ?_⟩
    calc
      v = orient (v u) (positive u w) := by rw [← h, recover]
      _ = _ := by
        funext i
        cases v u <;> cases hw : w u <;> simp [positive, orient, hw]
  · rintro ⟨s, rfl⟩
    exact positive_orient u w s

private def column (x : SignArray m b) (j : Fin b) : Fin m → Bool :=
  fun i => x i j

private theorem same_class (x : SignArray m b) (u : Fin m) (j k : Fin b) :
    let W := Submodule.span ℝ (Set.range (signMatrix x)ᵀ.col)
    Lift.classRep W j = Lift.classRep W k ↔
      positive u (column x j) = positive u (column x k) := by
  dsimp only
  rw [← Lift.copy_iff_rep, same_positive]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    funext i
    apply Review.ExpansionGeometry.sign_injective
    exact (hs _ (Submodule.subset_span (Set.mem_range_self i))).trans
      (congrFun (signs_orient s (column x k)) i).symm
  · rintro ⟨s, hs⟩
    refine ⟨s, fun y hy => ?_⟩
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact congrFun ((congrArg Core.signs hs).trans (signs_orient s (column x k))) i
    | zero => simp
    | add z w _ _ hz hw => simp [hz, hw, mul_add]
    | smul c z _ hz => simp [hz, mul_left_comm]

private theorem types_iff (x : SignArray m b) (u : Fin m) :
    types (signMatrix x)ᵀ = b ↔ Function.Injective (fun j => positive u (column x j)) := by
  let W := Submodule.span ℝ (Set.range (signMatrix x)ᵀ.col)
  change (univ.image (Lift.classRep W)).card = b ↔ _
  constructor
  · intro h j k he
    have hc : (univ.image (Lift.classRep W)).card = (univ : Finset (Fin b)).card :=
      h.trans (by simp)
    exact card_image_iff.mp hc (mem_univ j) (mem_univ k) ((same_class x u j k).mpr he)
  · intro h
    have hi : Function.Injective (Lift.classRep W) :=
      fun j k he => h ((same_class x u j k).mp he)
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]

private def reps (V : Core.Space m) (u : Fin m) : Finset (Fin m → Bool) :=
  (Core.accepted V).filter fun v => v u = true

private theorem positive_mem {V : Core.Space m} (u : Fin m) (v : Fin m → Bool)
    (h : Core.signs v ∈ V) : positive u v ∈ reps V u := by
  refine mem_filter.mpr ⟨Core.mem_accepted.mpr ?_, positive_at u v⟩
  rw [positive, signs_orient]
  exact V.smul_mem _ h

private def decode (V : Core.Space m) (u : Fin m) (q : Bool × ↥(reps V u)) : Fin m → Bool :=
  orient q.1 q.2.val

private theorem decode_mem (V : Core.Space m) (u : Fin m) (q : Bool × ↥(reps V u)) :
    Core.signs (decode V u q) ∈ V := by
  rw [decode, signs_orient]
  exact V.smul_mem _ (Core.mem_accepted.mp (mem_filter.mp q.2.property).1)

private theorem positive_decode (V : Core.Space m) (u : Fin m) (q : Bool × ↥(reps V u)) :
    positive u (decode V u q) = q.2.val := by
  rw [decode, positive_orient, positive, (mem_filter.mp q.2.property).2]
  rfl

private theorem decode_inj (V : Core.Space m) (u : Fin m) : Function.Injective (decode V u) := by
  have read (q : Bool × ↥(reps V u)) : decode V u q u = q.1 := by
    cases hs : q.1 <;> simp [decode, orient, hs, (mem_filter.mp q.2.property).2]
  intro p q hpq
  refine Prod.ext (by rw [← read p, ← read q, hpq]) (Subtype.ext ?_)
  rw [← positive_decode V u p, ← positive_decode V u q, hpq]

private theorem reps_card (V : Core.Space m) (u : Fin m) :
    (reps V u).card = (Core.accepted V).card / 2 := by
  have he : Core.accepted V = univ.image (decode V u) := by
    ext v
    rw [Core.mem_accepted, mem_image]
    constructor
    · intro h
      exact ⟨⟨v u, positive u v, positive_mem u v h⟩, mem_univ _, recover u v⟩
    · rintro ⟨q, _, rfl⟩
      exact decode_mem V u q
  rw [he, card_image_of_injective _ (decode_inj V u), card_univ, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_coe]
  omega

private def assemble (V : Core.Space m) (u : Fin m) (b : ℕ)
    (q : (Fin b → Bool) × (Fin b ↪ ↥(reps V u))) : SignArray m b :=
  fun i j => decode V u (q.1 j, q.2 j) i

private theorem assemble_inj (V : Core.Space m) (u : Fin m) (b : ℕ) :
    Function.Injective (assemble V u b) := by
  intro p q hpq
  have he (j : Fin b) : (p.1 j, p.2 j) = (q.1 j, q.2 j) :=
    decode_inj V u (funext fun i => congrFun (congrFun hpq i) j)
  exact Prod.ext (funext fun j => congrArg Prod.fst (he j))
    (Function.Embedding.ext fun j => congrArg Prod.snd (he j))

/-- Count ordered columns up to independent sign choices in any subspace
with at least one ambient coordinate. -/
theorem distinct_count_at (V : Core.Space m) (u : Fin m) (b : ℕ) :
    distinctCount V b = 2^b * ((Core.accepted V).card / 2).descFactorial b := by
  have he : ((univ : Finset (SignArray m b)).filter fun x =>
      fits V (signMatrix x) ∧ types (signMatrix x)ᵀ = b) = univ.image (assemble V u b) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image, types_iff x u]
    constructor
    · rintro ⟨hf, hi⟩
      let e : Fin b ↪ ↥(reps V u) :=
        ⟨fun j => ⟨positive u (column x j), positive_mem u (column x j) (hf j)⟩,
          fun _ _ h => hi (congrArg Subtype.val h)⟩
      refine ⟨(x u, e), ?_⟩
      funext i j
      exact congrFun (recover u (column x j)) i
    · rintro ⟨q, rfl⟩
      refine ⟨fun j => decode_mem V u (q.1 j, q.2 j), ?_⟩
      intro j k hjk
      apply q.2.injective
      apply Subtype.ext
      exact (positive_decode V u (q.1 j, q.2 j)).symm.trans
        (hjk.trans (positive_decode V u (q.1 k, q.2 k)))
  rw [distinctCount, he, card_image_of_injective _ (assemble_inj V u b), card_univ,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_embedding_eq,
    Fintype.card_coe, Fintype.card_fin, reps_card]

theorem distinct_count (V : Core.Space 5) (b : ℕ) (hv : (Core.accepted V).card = 12) :
    distinctCount V b = 2^b * Nat.descFactorial 6 b := by
  rw [distinct_count_at V 0 b, hv]

end FiniteMath.Boundary.Links.Fiber
end
