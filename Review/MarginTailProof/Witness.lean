module

public import Review.MarginTailProof.Signed

@[expose] public section

/-! # Three exceptional events on independent admitted rows -/

noncomputable section
namespace MarginPoly.Tail
open Finset MarginGood MarginGain
open scoped Classical

variable {n d h k m c J l Q : ℕ} {η p : ℝ}

variable {I B : Type} [Fintype I] [Fintype B] {T : ℕ}

lemma modular_equiv {X : I → Word n} (h : Modular Q J X) (e : B ≃ I) :
    Modular Q J (X ∘ e) := by
  obtain ⟨γ,t,⟨U,sz,nz⟩,eq⟩ := h
  refine ⟨γ ∘ e,t,⟨U.image e.symm,by rwa [card_image_of_injective _ e.symm.injective],?_⟩,?_⟩
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.1 hb
    simpa using nz i hi
  · intro j
    rw [← eq j]
    exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma predict_equiv {X : I → Word n} (h : Predict J X) (e : B ≃ I) :
    Predict J (X ∘ e) := by
  obtain ⟨μ,q,size,nz,b⟩ := h
  refine ⟨μ ∘ e,q,by rwa [Fintype.card_congr e],fun i => nz _,fun j => ?_⟩
  have a : val (μ ∘ e) q (col (X ∘ e) j) = val μ q (col X j) := by
    unfold MarginGain.val
    rw [← Equiv.sum_comp e (fun i => if col X j i then μ i else 0)]
    rfl
  rw [a]
  exact b j

def Witness (W : Finset (Word n)) (L : ℕ)
    (P : ∀ l : ℕ, (Fin l → Word n) → Prop) : Prop :=
  ∃ (l : ℕ) (X : Fin l → Word n), l ≤ L ∧ (∀ i, X i ∈ W) ∧ Free X ∧ P l X

lemma long_excluded (hn : 0 < n) {W D : Finset (Word n)} (sub : D ⊆ W) (size : #D ≤ 2*m)
    (short : ∀ E ⊆ D, #E ≤ J → ¬ Fault (Fin.elim0 : Fin 0 → Word n) E)
    (long : ¬Witness W (2*m) (fun _ => Predict J)) : Free (enum D) := by
  by_contra dep
  obtain ⟨A,y,μ,q,a,hy,ne,f,H,nz,fault⟩ := dep_free hn dep
  have large : J ≤ #A := by
    have : ¬ #(insert y A) ≤ J := fun h => short _ (insert_subset hy a) h fault
    rw [card_insert_of_notMem ne] at this
    omega
  let e := A.equivFin.symm
  apply long
  refine ⟨_,enum A ∘ e, (card_le_card a).trans size, fun i => sub (a (e i).2),
    free_equiv f e, predict_equiv ?_ e⟩
  refine ⟨μ,q,by rwa [Fintype.card_coe],nz, fun j => ?_⟩
  rw [H j, bit]
  split_ifs <;> simp [Binary]

lemma image_size {A : Finset (Word n)} (x : Slots m → A) :
    #(univ.image (fun i => (x i : Word n))) =
      #(@image _ _ (fun _ _ => Classical.propDecidable _) x univ) := by
  let : DecidableEq A := fun _ _ => Classical.propDecidable _
  rw [← card_image_of_injective (univ.image x) (show Function.Injective (enum A) from Subtype.val_injective),
    image_image]
  rfl

theorem witness (hn : 0 < n) (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (J1 : 1 ≤ J) {v : Point n h} (hv : ¬ Split d k m (palette J T) J v) :
    Witness (words d v) (T*J) (fun _ X => prob p (patterns X) ≤ (1-η^2)^T) ∨
    Witness (words d v) (2*m) (fun _ => Predict J) ∨
    Witness (words d v) (2*m) (fun _ => Modular (2^(k+1)) J) := by
  by_contra! u
  obtain ⟨stop, long, no⟩ := u
  obtain ⟨f, short⟩ := short_colors hn hη p1 p2 (show ¬ AtStep η p J T (words d v) from stop)
  let A (i) := (words d v).filter fun y => f y = i
  apply hv
  refine ⟨A, ?_, ?_, fun i x size z => ?_⟩
  · intro i _ j _ ne
    exact disjoint_left.2 fun y hy h' =>
      ne ((mem_filter.1 hy).2.symm.trans (mem_filter.1 h').2)
  · ext y
    exact ⟨fun hy => by obtain ⟨i, -, e⟩ := mem_biUnion.1 hy; exact (mem_filter.1 e).1,
      fun hy => mem_biUnion.2 ⟨f y,mem_univ _,mem_filter.2 ⟨hy,rfl⟩⟩⟩
  · by_contra! bad
    let y := fun j => (x j : Word n)
    let D := univ.image y
    have big : m + J < #D := (image_size x).symm ▸ size
    have small : #D ≤ 2*m :=
      card_image_le.trans (by rw [card_univ,Fintype.card_sum,Fintype.card_fin]; omega)
    have use (w) (hw : w ∈ D) : w ∈ words d v ∧ f w = i := by
      obtain ⟨j,-,rfl⟩ := mem_image.1 hw
      exact mem_filter.1 (x j).2
    have sub : D ⊆ words d v := fun w hw => (use w hw).1
    have mono := short D sub (by omega) fun w hw w' hw' =>
      (use w hw).2.trans (use w' hw').2.symm
    have free := long_excluded hn sub small mono long
    let e := D.equivFin.symm
    exact no ⟨_, enum D ∘ e, small, fun j => sub (e j).2, free_equiv free e,
      modular_equiv (modular_of_test hn y big z bad) e⟩

end MarginPoly.Tail
