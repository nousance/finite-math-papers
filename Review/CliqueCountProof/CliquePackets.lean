module

public import Review.CliqueCountProof.CliqueRecords

@[expose] public section
/-!
# Counting weighted descriptions with a carry and suffix
-/
noncomputable section
namespace CliqueCounts.Window
open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

def tables (X : Finset V) (m K : ℕ) : Finset (V → ℕ) :=
  (Fintype.piFinset (fun v => if v ∈ X then range (Fintype.card V+1) else {0})).filter
    fun p => Cheap X p m K

lemma table_count (X : Finset V) (m K : ℕ) :
    #(tables X m K) ≤ (Fintype.card V+1)^#X := by
  apply (card_le_card (filter_subset _ _)).trans
  rw [Fintype.card_piFinset]
  have e (v : V) : #(if v ∈ X then range (Fintype.card V+1) else {0}) =
      if v ∈ X then Fintype.card V+1 else 1 := by split <;> simp
  simp_rw [e,←prod_filter]
  simp

def sums (V : Type*) [Fintype V] (w m K F : ℕ) :=
  (shortSets (univ : Finset V) w).biUnion fun X =>
    (tables X m K).biUnion fun p =>
      ((X ×ˢ X).powerset ×ˢ summaries X p F).image (readSum X)

def bits (w m K b F : ℕ) := b*w+b*w+w*w+(F+2*(b*2^(m+2*K)))

private lemma sums_count {b : ℕ} (hn : Fintype.card V+1 ≤ 2^b) (hb : 2 ≤ b) (w m K F : ℕ) :
    #(sums V w m K F) ≤ 2^bits w m K b F := by
  unfold bits
  rw [pow_add,pow_add,pow_add,mul_assoc,mul_assoc]
  have key : (Fintype.card V+1)^w ≤ 2^(b*w) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hn w
  have lab := card_shortSets (univ : Finset V) w
  rw [card_univ] at lab
  apply le_trans _ (Nat.mul_le_mul_right _ (lab.trans key))
  apply card_biUnion_le_card_mul
  intro X hx
  have hw := (mem_shortSets.mp hx).2
  have ctr := (table_count X m K).trans ((Nat.pow_le_pow_right (by omega) hw).trans key)
  apply le_trans _ (Nat.mul_le_mul_right _ ctr)
  apply card_biUnion_le_card_mul
  intro p hp
  apply card_image_le.trans
  rw [card_product,card_powerset,card_product]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hw hw))
    (card_summaries hn hb (mem_filter.mp hp).2)

def packets (V : Type*) [Fintype V] (w m K F q : ℕ) : Finset ℕ :=
  let d := 2^(Fintype.card V-q)
  (sums V w m K F ×ˢ range 2 ×ˢ range d).image (finish d)

theorem packet_count {b : ℕ} (hn : Fintype.card V+1 ≤ 2^b) (hb : 2 ≤ b) (w m K F q : ℕ) :
    #(packets V w m K F q) ≤ 2^(bits w m K b F + (1+(Fintype.card V-q))) := by
  apply card_image_le.trans
  rw [card_product,card_product,card_range,card_range,pow_add,pow_add,pow_one]
  exact Nat.mul_le_mul_right _ (sums_count hn hb w m K F)

theorem encode {G : SimpleGraph V} {C : Finset V} (hc : G.IsClique (C : Set V))
    {w m K F q : ℕ} (hq : q ≤ Fintype.card V) (hw : #(Cᶜ) ≤ w)
    {p : V → ℕ} (hp : p ∈ tables (active G C q) m K)
    (cost : ∑ v ∈ active G C q, p v * #(missed G C v) ≤ F) :
    #(cliques G) ∈ packets V w m K F q := by
  let X := active G C q
  let A := (outside G C).filter (avoids (expensive G C q))
  let d := 2^(Fintype.card V-q)
  let a := ∑ S ∈ A, 2 ^ #(common G C S)
  have enc : a ∈ sums V w m K F := by
    obtain ⟨E,hE,eq⟩ := encode_choices G C q
    have hx : X ∈ shortSets univ w :=
      mem_shortSets.mpr ⟨subset_univ _,(card_le_card sdiff_subset).trans hw⟩
    have hf : recover X (tally G C X) ∈ summaries X p F :=
      mem_image.mpr ⟨_,tally_mem G C X p cost,rfl⟩
    refine mem_biUnion.mpr ⟨X,hx,mem_biUnion.mpr ⟨p,hp,mem_image.mpr
      ⟨(E,_),mem_product.mpr ⟨hE,hf⟩,?_⟩⟩⟩
    apply sum_congr eq
    intro S hs
    rw [← eq] at hs
    exact congrArg (fun b => (2:ℕ)^b)
      (recover_tally G C X S (mem_powerset.mp (mem_filter.mp hs).1))
  obtain ⟨c, hc', he⟩ := (expensive_preserves hc q hq).2
  change #(cliques G) / d = a / d + c at he
  refine mem_image.mpr ⟨(a,c,#(cliques G) % d),mem_product.mpr ⟨enc,mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hc'),mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))⟩⟩,?_⟩
  dsimp only [finish]
  rw [← he,mul_comm,Nat.div_add_mod]

end CliqueCounts.Window
