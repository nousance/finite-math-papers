module

public import Review.CubeSectionProof.CliqueFree

@[expose] public section
/-!
# An elementary star bound with no minimal-edge-subgraph assumption
-/
noncomputable section
namespace CliqueCounts.Deletion
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {S T : Finset V} {u v x : V}

def Degree (G : SimpleGraph V) (S : Finset V) (d : ℕ) :=
  ∀ v ∈ S, #(conflicts G S v) ≤ d

lemma Degree.sub {d : ℕ} (h : Degree G S d) (ht : T ⊆ S) : Degree G T d := by
  intro x hx
  exact (card_le_card (filter_subset_filter _ ht)).trans (h _ (ht hx))

private lemma survivor (h : support G S = S) (hu : u ∈ S)
    (hm : ∀ z ∈ S, #(conflicts G S u) ≤ #(conflicts G S z))
    (hv : v ∈ conflicts G S u) :
    rest G S v ⊆ support G ((S.erase v).erase u) := by
  intro x hx
  obtain ⟨he,hn⟩ := mem_sdiff.mp hx
  obtain ⟨hxv,hi⟩ := mem_erase.mp he
  have hxu : x ≠ u := by rintro rfl; exact hn (flip hu hv)
  have hm' : x ∈ (S.erase v).erase u := mem_erase.mpr ⟨hxu,he⟩
  have hx' : x ∈ support G S := h.symm ▸ hi
  obtain ⟨y,hy⟩ := (mem_filter.mp hx').2
  have hy' : ∃ z ∈ conflicts G S x, z ≠ u := by
    by_contra! bad
    have le : #(conflicts G S x) ≤ 1 := card_le_one.mpr fun a ha b hb =>
      (bad a ha).trans (bad b hb).symm
    have e := card_le_one.mp ((hm x hi).trans le)
    have hux : u ∈ conflicts G S x := bad y hy ▸ hy
    exact hxv (e x (flip hi hux) v hv)
  obtain ⟨z,hz,hzu⟩ := hy'
  have hzv : z ≠ v := by rintro rfl; exact hn (flip hi hz)
  have zz := mem_conflicts.mp hz
  exact mem_filter.mpr ⟨hm',⟨z,mem_conflicts.mpr
    ⟨mem_erase.mpr ⟨hzu,mem_erase.mpr ⟨hzv,zz.1⟩⟩,zz.2⟩⟩⟩

theorem peel {d : ℕ} (h : support G S = S) (hs : S.Nonempty) (hd : Degree G S d) :
    ∃ T ⊆ S, support G T = T ∧
      ∃ j, 1 ≤ j ∧ j ≤ d ∧ #S = #T+j+1 ∧ num G S ≤ (2^j+1)*num G T := by
  obtain ⟨u,hu,hm⟩ := exists_min_image S (fun x => #(conflicts G S x)) hs
  have hi : u ∈ support G S := h.symm ▸ hu
  obtain ⟨v,hv⟩ := (mem_filter.mp hi).2
  obtain ⟨hvs,hne,_⟩ := mem_conflicts.mp hv
  let T := support G ((S.erase v).erase u)
  have st : T ⊆ (S.erase v).erase u := support_sub
  have ss := st.trans (erase_subset ..)
  have sub : rest G S v ⊆ T := survivor h hu hm hv
  have hx := rest_size (G := G) hvs
  have hj := card_le_card sub
  have hw := card_erase_add_one hvs
  have hz := card_erase_add_one (mem_erase.mpr ⟨hne.symm,hu⟩ : u ∈ S.erase v)
  have hq := card_le_card st
  have := hd v hvs
  refine ⟨T,ss.trans (erase_subset ..),full_support _ _,#(S.erase v)-#T,by omega,by omega,
    by omega,?_⟩
  rw [split_count G hvs,add_mul,one_mul]
  exact Nat.add_le_add (restriction G ss).1 (mono G sub)

def degree (big : Bool) := if big then 4 else 3

def cap (big : Bool) : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 5
  | 4 => 9
  | 5 => if big then 17 else 15
  | 6 => 27
  | 7 => if big then 51 else 45
  | _ => if big then 85 else 81

private lemma step : ∀ b : Bool, ∀ i j : Fin 9,
    1 ≤ j.val → j.val ≤ degree b → i.val + j.val + 1 ≤ 8 →
    (2^j.val+1)*cap b i.val ≤ cap b (i.val+j.val+1) := by decide

theorem bound (b : Bool) (hs : #S ≤ 8) (h : support G S = S)
    (hd : Degree G S (degree b)) : num G S ≤ cap b #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain e|hn := eq_empty_or_nonempty S
    · subst S
      exact trivial_bound G ∅
    obtain ⟨T,ht,hf,j,hj,hl,he,ha⟩ := peel h hn hd
    have lt : T ⊂ S := ssubset_iff_of_subset ht |>.mpr (by
      by_contra! contra
      have le : S ⊆ T := fun _ hv => contra _ hv
      have := card_le_card le
      omega)
    have hT := ih T lt (by omega) hf (hd.sub ht)
    rw [he]
    exact ha.trans ((Nat.mul_le_mul_left _ hT).trans
      (step b ⟨#T,by omega⟩ ⟨j,by omega⟩ hj hl (by dsimp; omega)))

theorem with_free (b : Bool) (hs : #S ≤ 8) (hd : Degree G S (degree b)) :
    num G S ≤ 2^(#S-#(support G S)) * cap b #(support G S) := by
  rw [free G S]
  exact Nat.mul_le_mul_left _ (bound b ((card_le_card support_sub).trans hs)
    (full_support G S) (hd.sub support_sub))

end CliqueCounts.Deletion
