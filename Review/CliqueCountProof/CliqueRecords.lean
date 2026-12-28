module

public import Review.CliqueCountProof.CliqueHistogram

@[expose] public section
/-!
# Reconstruct common neighbourhoods from a histogram
-/
noncomputable section
namespace CliqueCounts.Window
open Finset
open scoped Classical

variable {V : Type*}

def record (G : SimpleGraph V) (X : Finset V) (x : V) : ↥X.powerset :=
  ⟨X.filter (fun v => ¬G.Adj x v), mem_powerset.mpr (filter_subset _ _)⟩

def tally (G : SimpleGraph V) (C X : Finset V) (A : ↥X.powerset) :=
  #{x ∈ C | record G X x = A}

def recover (X : Finset V) (f : ↥X.powerset → ℕ) (S : Finset V) :=
  ∑ A : ↥X.powerset, if Disjoint S (A : Finset V) then f A else 0

lemma recover_tally (G : SimpleGraph V) (C X S : Finset V) (hs : S ⊆ X) :
    recover X (tally G C X) S = #(common G C S) := by
  unfold recover tally
  rw [card_eq_sum_card_fiberwise (f := record G X) (s := common G C S) (t := univ)
    (by exact fun _ _ => mem_univ _)]
  refine sum_congr rfl fun A _ => ?_
  have ok (x : V) (hx : record G X x = A) :
      (∀ v ∈ S, G.Adj x v) ↔ Disjoint S (A : Finset V) := by
    subst A
    change _ ↔ Disjoint S (X.filter fun v => ¬G.Adj x v)
    refine ⟨fun h => disjoint_left.mpr fun v hv hm => (mem_filter.mp hm).2 (h v hv), ?_⟩
    intro h v hv
    by_contra hn
    exact disjoint_left.mp h hv (mem_filter.mpr ⟨hs hv,hn⟩)
  split
  next hd =>
    apply congrArg card
    ext x
    simp only [mem_filter,mem_common]
    exact ⟨fun h => ⟨⟨h.1,(ok x h.2).mpr hd⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  next hn =>
    symm
    rw [card_eq_zero,filter_eq_empty_iff]
    exact fun x hx hp => hn ((ok x hp).mp (mem_common.mp hx).2)

lemma transpose (G : SimpleGraph V) (C X : Finset V) (p : V → ℕ) :
    ∑ A, cost X p A * tally G C X A = ∑ v ∈ X, p v * #(missed G C v) := by
  have h (A : ↥X.powerset) :
      cost X p A * tally G C X A = ∑ x ∈ C with record G X x = A, cost X p (record G X x) := by
    rw [show cost X p A * tally G C X A =
        ∑ _x ∈ C with record G X _x = A, cost X p A by simp [tally,mul_comm]]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  simp_rw [h]
  rw [sum_fiberwise C (record G X)]
  simp only [cost,record,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [←sum_filter]
  simp [missed,mul_comm]

variable [Fintype V]

lemma tally_mem (G : SimpleGraph V) (C X : Finset V) (p : V → ℕ) {F : ℕ}
    (hc : ∑ v ∈ X, p v * #(missed G C v) ≤ F) :
    tally G C X ∈ histograms (cost X p) (Fintype.card V) F := by
  rw [←transpose] at hc
  exact mem_histograms (fun _ => card_le_univ _) hc

def summaries (X : Finset V) (p : V → ℕ) (F : ℕ) :=
  (histograms (cost X p) (Fintype.card V) F).image (recover X)

theorem card_summaries {X : Finset V} {p : V → ℕ} {m K F b : ℕ}
    (hn : Fintype.card V+1 ≤ 2^b) (hb : 2 ≤ b) (hp : Cheap X p m K) :
    #(summaries X p F) ≤ 2^(F+2*(b*2^(m+2*K))) := by
  apply card_image_le.trans
  apply histogram_count hn hb
  push_cast
  exact subset_mass hp

end CliqueCounts.Window
