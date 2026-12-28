module

public import Review.CliqueCountProof.CliqueWidth

@[expose] public section
/-!
# Describing the sparse neighbours inside a fixed group

A symbol is a label from the small exterior and a bit saying whether
the current list ends here. Empty lists need no symbol. Only the function
counting how often a query meets a list is needed after decoding.
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

variable {V : Type*}

/-- One incidence with the selected outside vertices costs this indicator. -/
def hit (A : Finset V) : Finset V → ℕ :=
  fun S => if Disjoint S A then 0 else 1

abbrev PartialLists (V : Type*) := Finset V × (Finset V → ℕ)

/-- The first field is the list still being read, the second counts the
completed lists meeting each possible query. -/
def extend (st : PartialLists V) (v : V) : Finset (PartialLists V) :=
  {(insert v st.1,st.2), (∅,hit (insert v st.1) + st.2)}

def words (X : Finset V) : ℕ → Finset (PartialLists V)
  | 0 => {(∅,0)}
  | a+1 => (words X a).biUnion fun st => X.biUnion (extend st)

private lemma card_words (X : Finset V) (a : ℕ) : #(words X a) ≤ (#X*2)^a := by
  induction a with
  | zero => simp [words]
  | succ a ih =>
    rw [words,pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right _ ih)
    apply card_biUnion_le_card_mul
    intro st _
    apply card_biUnion_le_card_mul
    intro v _
    exact card_le_two

private lemma can_write {X A : Finset V} {f : Finset V → ℕ} {a : ℕ}
    (start : (∅,f) ∈ words X a) (sub : A ⊆ X) :
    (A,f) ∈ words X (a+#A) := by
  induction A using Finset.induction_on with
  | empty => simpa using start
  | @insert v A hv ih =>
    rw [card_insert_of_notMem hv, ← add_assoc,words]
    obtain ⟨vx,ax⟩ := insert_subset_iff.mp sub
    refine mem_biUnion.mpr ⟨(A,f), ih ax,mem_biUnion.mpr ⟨v,vx,?_⟩⟩
    exact mem_insert_self ..

private lemma can_close {X A : Finset V} {f : Finset V → ℕ} {a : ℕ}
    (start : (∅,f) ∈ words X a) (sub : A ⊆ X) :
    (∅,hit A + f) ∈ words X (a+#A) := by
  obtain h|⟨v,hv⟩ := eq_empty_or_nonempty A
  · rw [h, show hit (∅ : Finset V) = 0 by ext; simp [hit],zero_add,card_empty,add_zero]
    exact start
  have hx := can_write start ((erase_subset v A).trans sub)
  have he : a + #A = a + #(A.erase v) + 1 := by rw [card_erase_of_mem hv]; have := card_pos.mpr ⟨v,hv⟩; omega
  rw [he,words]
  refine mem_biUnion.mpr ⟨_,hx,mem_biUnion.mpr ⟨v,sub hv,?_⟩⟩
  simp [extend,insert_erase hv]

/-- The decoded functions, for lists of exactly a incidences. -/
def listProfiles (X : Finset V) (a : ℕ) : Finset (Finset V → ℕ) :=
  (words X a).image Prod.snd

theorem card_listProfiles (X : Finset V) (a : ℕ) :
    #(listProfiles X a) ≤ (#X*2+1)^a :=
  card_image_le.trans ((card_words X a).trans (Nat.pow_le_pow_left (by omega) _))

theorem lists_encode {W : Type*} (X : Finset V) (T : Finset W) (A : W → Finset V)
    (sub : ∀ i ∈ T, A i ⊆ X) :
    (∑ i ∈ T, hit (A i)) ∈ listProfiles X (∑ i ∈ T, #(A i)) := by
  have key : (∅,∑ i ∈ T, hit (A i)) ∈ words X (∑ i ∈ T, #(A i)) := by
    induction T using Finset.induction_on with
    | empty => simp [words]
    | @insert i T hi ih =>
      rw [sum_insert hi,sum_insert hi,add_comm (#(A i))]
      exact can_close (ih (fun j hj => sub j (mem_insert_of_mem hj))) (sub i (mem_insert_self ..))
  exact mem_image.mpr ⟨_,key,rfl⟩

/-- Allocate a total of at most F incidences over the groups. Each group
also stores its total number of vertices, including all empty lists. -/
def groupCodes (X : Finset V) (n F : ℕ) (I : Type*) [Fintype I] :
    Finset (I → ℕ × (Finset V → ℕ)) :=
  let A := Fintype.piFinset (fun _ : I => range (F+1))
  (A.filter fun f => ∑ i, f i ≤ F).biUnion fun f =>
    Fintype.piFinset fun i => range (n+1) ×ˢ listProfiles X (f i)

theorem card_groupCodes (X : Finset V) (n F : ℕ) (I : Type*) [Fintype I] :
    #(groupCodes X n F I) ≤ ((F+1)*(n+1))^Fintype.card I * (#X*2+1)^F := by
  unfold groupCodes
  dsimp only
  rw [mul_pow,mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (show
    #((Fintype.piFinset (fun _ : I => range (F+1))).filter fun f => ∑ i, f i ≤ F) ≤
      (F+1)^Fintype.card I from ?_))
  · apply card_biUnion_le_card_mul
    intro f hf
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ i, ((n+1) * (#X*2+1)^(f i)) := by
        apply prod_le_prod
        intro i _
        rw [card_product,card_range]
        exact Nat.mul_le_mul_left _ (card_listProfiles X (f i))
      _ ≤ _ := by
        rw [prod_mul_distrib,prod_const,card_univ,prod_pow_eq_pow_sum]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (mem_filter.mp hf).2)
  · apply le_trans (card_le_card (filter_subset _ _))
    rw [Fintype.card_piFinset]
    simp

theorem encode_groups {W I : Type*} [Fintype I] (X : Finset V) (n F : ℕ)
    (T : I → Finset W) (A : W → Finset V)
    (sub : ∀ i, ∀ v ∈ T i, A v ⊆ X) (size : ∀ i, #(T i) ≤ n)
    (cost : ∑ i, ∑ v ∈ T i, #(A v) ≤ F) :
    (fun i => (#(T i),∑ v ∈ T i, hit (A v))) ∈ groupCodes X n F I := by
  let f := fun i => ∑ v ∈ T i, #(A v)
  refine mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,cost⟩,?_⟩
  · intro i
    exact mem_range.mpr (Nat.lt_succ_of_le ((single_le_sum (f := f)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans cost))
  · exact Fintype.mem_piFinset.mpr fun i => mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (size i)),lists_encode X (T i) A (sub i)⟩

end CliqueCounts
