module

public import Review.CubeSectionProof.TriplePeaks
public import Review.CubeSectionProof.FixedLower

@[expose] public section
/-!
# A direct cubic lower bound without classifying the large sections
-/
noncomputable section
namespace CliqueCounts.Triples
open Finset
open scoped Classical

open CubeSections

/-- A 3-subset gives four nonnegative gaps. Sorting the first two
requires just one bit of side information. -/
abbrev Selections (k : ℕ) := ↥((range (k-167)).powersetCard 3)

def pos {k : ℕ} (s : Selections k) : Fin 3 ↪o ℕ :=
  s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2

structure Shape where
  i : ℕ
  j : ℕ
  e : ℕ
  z : ℕ
  flip : Bool

def shape {k : ℕ} (s : Selections k) : Shape :=
  let x := pos s 0
  let y := pos s 1-x-1
  ⟨min x y+55,max x y+110,pos s 2-pos s 1,k-168-pos s 2,decide (x ≤ y)⟩

lemma format {k : ℕ} (s : Selections k) :
    Spaced (shape s).i (shape s).j (shape s).e ∧
    4+(shape s).i+(shape s).j+(shape s).e+(shape s).z = k := by
  have ha := (pos s).strictMono (show (0:Fin 3) < 1 by decide)
  have hb := (pos s).strictMono (show (1:Fin 3) < 2 by decide)
  have hc : pos s 2 < k-167 := mem_range.mp ((mem_powersetCard.mp s.property).1
    (s.val.orderEmbOfFin_mem (mem_powersetCard.mp s.property).2 2))
  dsimp only [shape]
  constructor
  · constructor <;> omega
  · omega

lemma shape_inj {k : ℕ} : Function.Injective (shape (k := k)) := by
  intro s t he
  have ha := (pos s).strictMono (show (0:Fin 3) < 1 by decide)
  have hb := (pos s).strictMono (show (1:Fin 3) < 2 by decide)
  have hc := (pos t).strictMono (show (0:Fin 3) < 1 by decide)
  have hd := (pos t).strictMono (show (1:Fin 3) < 2 by decide)
  simp only [shape,Shape.mk.injEq,decide_eq_decide] at he
  have e : (pos s : Fin 3 → ℕ) = pos t := by
    ext l
    revert l
    simp only [Fin.forall_fin_succ]
    change pos s 0 = pos t 0 ∧ pos s 1 = pos t 1 ∧ pos s 2 = pos t 2 ∧ _
    simp
    omega
  apply Subtype.ext
  have es : univ.image (pos s) = s.val := image_orderEmbOfFin_univ _ _
  have et : univ.image (pos t) = t.val := image_orderEmbOfFin_univ _ _
  rwa [e,et,eq_comm] at es

def emit {k : ℕ} (s : Pattern × Selections k) : Bool × ℕ :=
  let r := shape s.2
  (r.flip,value s.1 r.i r.j r.e r.z)

theorem distinct {k : ℕ} : Function.Injective (emit (k := k)) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ h
  obtain ⟨eq,hi,hj,he,hz⟩ := recover (r := a) (r' := b) (format s).1 (format t).1
    (z := (shape s).z) (z' := (shape t).z) (Prod.mk.inj h).2
  refine Prod.ext eq (shape_inj ?_)
  have hf : (shape s).flip = (shape t).flip := (Prod.mk.inj h).1
  exact congrArg₂ (fun a b => Shape.mk a b (shape s).e (shape s).z (shape s).flip) hi hj
    |>.trans (by rw [he,hz,hf])

theorem missing {k : ℕ} {α : ℝ} (ha : α ≤ 3/16) (s : Pattern × Selections k) :
    (emit s).2 ∈ linearTail k α \ graphTail k α := by
  obtain ⟨hs,hk⟩ := format s.2
  let r := shape s.2
  change 4+r.i+r.j+r.e+r.z = k at hk
  change value s.1 r.i r.j r.e r.z ∈ _
  have hi := realized s.1 r.i r.j r.e r.z hs.pos
  rw [hk] at hi
  refine ⟨⟨hi,?_⟩,fun h => excluded s.1 hs hk h.1⟩
  have hl : 3*(2:ℝ)^(k-4) < value s.1 r.i r.j r.e r.z := by
    exact_mod_cast large k s.1 hk
  apply le_trans _ hl.le
  apply le_trans (mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ 2^k))
  rw [show (2:ℝ)^k = 2^4*2^(k-4) by rw [←pow_add,show 4+(k-4)=k by omega]]
  exact le_of_eq (by ring)

/-- Every density cutoff at or below three sixteenths includes at least
twice choose(k-167,3) distinct section sizes that no graph realizes. -/
theorem lower (k : ℕ) {α : ℝ} (ha : α ≤ 3/16) :
    2*(k-167).choose 3 ≤ (linearTail k α \ graphTail k α).ncard := by
  have sub : Set.range (emit (k := k)) ⊆ (Set.univ : Set Bool) ×ˢ
      (linearTail k α \ graphTail k α) := by
    rintro _ ⟨s,rfl⟩
    exact ⟨Set.mem_univ _,missing ha s⟩
  have le := Set.ncard_le_ncard sub (Set.finite_univ.prod
    ((linear_finite k α).subset Set.sdiff_subset))
  rw [Set.ncard_prod,Set.ncard_univ,Set.ncard_range_of_injective distinct,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_bool] at le
  simp only [Pattern,Selections,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,
    card_powersetCard,card_range] at le
  omega

end CliqueCounts.Triples
