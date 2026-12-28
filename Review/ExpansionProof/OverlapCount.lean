module

public import Review.ExpansionProof.OverlapDefs

@[expose] public section

/-! # Joint success by conditioning on the overlap

The shared block contributes a binomial coefficient. On each remaining
part of a support, count positives giving a signed sum of magnitude one
after the shared contribution. Every unused input is free.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.Overlap

open Finset

variable {k : ℕ} {f g : Form k}

/-- `u` is the full support size, `n` the size outside the overlap and
`t` the number of positive signs on the overlap. -/
def ways (u n t : ℕ) : ℕ :=
  ∑ r ∈ range (n+1), if good u (r+t) then n.choose r else 0

/-- Number of joint successes restricted to the union of the supports. -/
def joint (u v h : ℕ) : ℕ :=
  ∑ t ∈ range (h+1), h.choose t * (ways u (u-h) t * ways v (v-h) t)

private def choices (S : Finset (Fin k)) (u t : ℕ) :=
  S.powerset.filter fun A => good u (A.card + t)

private theorem mem_choices {S A : Finset (Fin k)} {u t : ℕ} :
    A ∈ choices S u t ↔ A ⊆ S ∧ good u (A.card+t) := by simp [choices]

private theorem card_choices (S : Finset (Fin k)) (u t : ℕ) :
    (choices S u t).card = ways u S.card t := by
  have hm : Set.MapsTo card ↑(choices S u t) ↑(range (S.card+1)) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_choices.mp h).1))
  rw [card_eq_sum_card_fiberwise hm, ways]
  refine sum_congr rfl fun r _ => ?_
  split
  · rename_i h
    rw [← card_powersetCard]
    congr 1
    ext A
    rw [mem_filter, mem_choices, mem_powersetCard]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨ha, he⟩ => ⟨⟨ha, he.symm ▸ h⟩, he⟩⟩
  · rename_i hn
    rw [card_eq_zero]
    ext A
    simp only [mem_filter, mem_choices, notMem_empty, iff_false]
    rintro ⟨⟨_, h⟩, he⟩
    exact hn (he ▸ h)

variable (S T : Finset (Fin k)) (b x : Fin k → Bool)

private theorem hits_split :
    (hits b x S).card = (hits b x (S \ T)).card + (hits b x (S ∩ T)).card := by
  have h : hits b x S = hits b x (S \ T) ∪ hits b x (S ∩ T) := by
    ext i
    simp only [hits, mem_filter, mem_sdiff, mem_inter, mem_union]
    tauto
  rw [h, card_union_of_disjoint]
  rw [disjoint_left]
  simp only [hits, mem_filter, mem_sdiff, mem_inter]
  tauto

private abbrev Pieces (k : ℕ) :=
  Finset (Fin k) × Finset (Fin k) × Finset (Fin k) × Finset (Fin k)

private def pieces : Pieces k :=
  (hits b x (S ∩ T), hits b x (S \ T), hits b x (T \ S), hits b x (S ∪ T)ᶜ)

private def combine (p : Pieces k) : Fin k → Bool := fun i =>
  if i ∈ p.1 ∪ p.2.1 ∪ p.2.2.1 ∪ p.2.2.2 then b i else !(b i)

private theorem combine_pieces : combine b (pieces S T b x) = x := by
  funext i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    cases hx : x i <;> cases hb : b i <;> simp [combine, pieces, hits, hs, ht, hx, hb]

private theorem pieces_combine (A B C D : Finset (Fin k)) (ha : A ⊆ S ∩ T)
    (hb : B ⊆ S \ T) (hc : C ⊆ T \ S) (hd : D ⊆ (S ∪ T)ᶜ) :
    pieces S T b (combine b (A,B,C,D)) = (A,B,C,D) := by
  have h (U : Finset (Fin k)) :
      hits b (combine b (A,B,C,D)) U = U ∩ (A ∪ B ∪ C ∪ D) := by
    ext i
    rw [hits, mem_filter, mem_inter]
    change (i ∈ U ∧ (if i ∈ A ∪ B ∪ C ∪ D then b i else !(b i)) = b i) ↔ _
    by_cases hi : i ∈ A ∪ B ∪ C ∪ D
    · rw [ite_eq_left hi, and_iff_left rfl, and_iff_left hi]
    · rw [ite_eq_right hi]
      simp only [hi, Bool.not_eq_self, and_false]
  simp only [pieces, h, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    ext i
    have ha' : i ∈ A → i ∈ S ∩ T := @ha i
    have hb' : i ∈ B → i ∈ S \ T := @hb i
    have hc' : i ∈ C → i ∈ T \ S := @hc i
    have hd' : i ∈ D → i ∈ (S ∪ T)ᶜ := @hd i
    simp only [mem_inter, mem_sdiff, mem_compl, mem_union] at ha' hb' hc' hd' ⊢
    tauto

private def candidates (t : ℕ) :=
  powersetCard t (S ∩ T) ×ˢ
    (choices (S \ T) S.card t ×ˢ
      (choices (T \ S) T.card t ×ˢ (S ∪ T)ᶜ.powerset))

private theorem card_candidates (t : ℕ) :
    (candidates S T t).card = (S ∩ T).card.choose t *
      (ways S.card (S.card - (S ∩ T).card) t * ways T.card (T.card - (S ∩ T).card) t) *
        2^(k-(S ∪ T).card) := by
  simp only [candidates, card_product, card_powersetCard, card_choices, card_powerset,
    card_compl, Fintype.card_fin, card_sdiff, inter_comm T S, mul_assoc]

variable {b : Fin k → Bool} {e d : Bool}

private theorem mem_pieces (hf : Oriented f b e) (hg : Oriented g b d) (t : ℕ) :
    x ∈ (valid f ∩ valid g).filter
        (fun y => (hits b y (support f ∩ support g)).card = t) ↔
    pieces (support f) (support g) b x ∈ candidates (support f) (support g) t := by
  have hsub (U : Finset (Fin k)) : hits b x U ⊆ U := filter_subset _ _
  simp only [mem_filter, mem_inter, valid_iff hf, valid_iff hg, pieces, candidates, mem_product,
    mem_powersetCard, mem_choices, mem_powerset, hsub, true_and, and_true]
  rw [hits_split (support f) (support g), hits_split (support g) (support f),
    inter_comm (support g) (support f)]
  constructor
  · rintro ⟨⟨h, h'⟩, rfl⟩
    exact ⟨rfl, h, h'⟩
  · rintro ⟨rfl, h, h'⟩
    exact ⟨⟨h, h'⟩, rfl⟩

private theorem card_fiber (hf : Oriented f b e) (hg : Oriented g b d) (t : ℕ) :
    ((valid f ∩ valid g).filter
        (fun y => (hits b y (support f ∩ support g)).card = t)).card =
    (candidates (support f) (support g) t).card := by
  refine card_bij (fun x _ => pieces (support f) (support g) b x)
    (fun x => (mem_pieces x hf hg t).mp) ?_ ?_
  · exact fun _ _ _ _ h => (Function.LeftInverse.injective
      (combine_pieces (support f) (support g) b)) h
  · rintro ⟨A, B, C, D⟩ h
    have hs := h
    simp only [candidates, mem_product, mem_powersetCard, mem_choices, mem_powerset] at hs
    have he := pieces_combine _ _ b A B C D hs.1.1 hs.2.1.1 hs.2.2.1.1 hs.2.2.2
    exact ⟨_, (mem_pieces _ hf hg t).mpr (he.symm ▸ h), he⟩

/-- Exact number of sign inputs accepted by both aligned forms, including
an independent factor from all coordinates absent from both. -/
theorem card_pair (hf : ∀ j, ternary (coeff f j)) (hg : ∀ j, ternary (coeff g j))
    (ha : Aligned f g) :
    (valid f ∩ valid g).card =
      joint (support f).card (support g).card (support f ∩ support g).card *
        2^(k - (support f ∪ support g).card) := by
  obtain ⟨b, e, hf', hg'⟩ := orient_pair hf hg ha
  have hm : Set.MapsTo (fun y => (hits b y (support f ∩ support g)).card)
      ↑(valid f ∩ valid g : Finset _) ↑(range ((support f ∩ support g).card+1)) :=
    fun _ _ => mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _))
  rw [card_eq_sum_card_fiberwise hm, joint, sum_mul]
  exact sum_congr rfl fun t _ => (card_fiber hf' hg' t).trans (card_candidates _ _ t)

end FiniteMath.Boundary.Core.Overlap
end
