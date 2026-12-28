module

public import Review.CliqueCountProof.CliqueCharge

@[expose] public section
/-!
# A finite upper bound from a quadratic choice of resolution
-/
noncomputable section
namespace CliqueCounts.Window
open Finset
open scoped Classical

def collection (n D s T : ℕ) :=
  (range (T+1)).biUnion fun m =>
    packets (Fin n) (3*D) m (2^s) (2^(8*(2^s)+m)/32) (2^(8*(2^s)+m))

lemma initial_size {s D : ℕ} (hs : 16 ≤ s) (hd : D ≤ (2^s)^4) :
    D+1 ≤ 2^(8*2^s) := by
  have := scale_size hs
  apply Nat.lt_of_le_of_lt hd
  rw [←pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

private lemma covered {n D s T : ℕ} (hs : 16 ≤ s) (hd : D ≤ (2^s)^4)
    (ht : T ≤ (s+8)*2^s) (fit : 2^(8*2^s+T) ≤ n)
    (gap : 2*(s+8)*D+(16*s)^2 < T^2)
    (G : SimpleGraph (Fin n)) (large : 2^(n-D) < #(cliques G)) :
    #(cliques G) ∈ collection n D s T := by
  obtain ⟨C,hC,mx⟩ := exists_max_image (cliques G) card (card_pos.mp (pos_cliques G))
  have hc := mem_cliques.mp hC
  have large : 2^(Fintype.card (Fin n)-D) < #(cliques G) := by simpa using large
  have hw := small_exterior hc mx large
  have hh := (card_le_card (expensive_anti G C (initial_size hs hd))).trans (few_expensive hc large)
  obtain ⟨m,hm,hp,he⟩ := select_resolution (by omega) ht gap hh
  refine mem_biUnion.mpr ⟨m,mem_range.mpr (Nat.lt_succ_of_le hm),store hs hp hd hc hw ?_ he⟩
  rw [Fintype.card_fin]
  exact (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hm _)).trans fit

theorem upper {n D s T : ℕ} (hs : 16 ≤ s) (hn : n+1 ≤ 2^(2*(2^s)^2))
    (hd : D ≤ (2^s)^4) (ht : T ≤ (s+8)*2^s) (fit : 2^(8*2^s+T) ≤ n)
    (gap : 2*(s+8)*D+(16*s)^2 < T^2) :
    #(spectrum n) ≤ 2^(n-D+1) := by
  let K := 2^s
  let b := 2*K^2
  have hb : 2 ≤ b := Nat.le_mul_of_pos_right _ (by dsimp [K]; positivity)
  have small : #(collection n D s T) ≤ 2^(n-D) := by
    have ht' : T+1 ≤ 2^b := by
      have hp : 8*2^s+T < 2^(8*2^s+T) := Nat.lt_two_pow_self
      apply le_trans _ hn
      omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos b)
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    calc
      _ ≤ ∑ _i ∈ range (T+1), 2^(n-D) := by
        refine sum_le_sum fun m hm => ?_
        have hq : 2^(8*K+m) ≤ n := (Nat.pow_le_pow_right (by decide)
          (Nat.add_le_add_left (Nat.le_of_lt_succ (mem_range.mp hm)) (8*K))).trans fit
        have hv : Fintype.card (Fin n)+1 ≤ 2^b := by simpa using hn
        apply (Nat.mul_le_mul_right _ (packet_count hv hb (3*D) m K
          (2^(8*K+m)/32) (2^(8*K+m)))).trans
        rw [←pow_add,Fintype.card_fin]
        have he := fits (m := m) hs hd
        change bits (3*D) m K b (2^(8*K+m)/32)+D+b+1 ≤ 2^(8*K+m) at he
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by
        rw [sum_const,card_range,smul_eq_mul,mul_comm]
        exact Nat.mul_le_mul_left _ ht'
  have sub : spectrum n ⊆ Icc 1 (2^(n-D)) ∪ collection n D s T := by
    intro y hy
    obtain ⟨G,rfl⟩ := mem_spectrum.mp hy
    exact mem_union.mpr ((le_or_gt _ _).imp (fun h => mem_Icc.mpr ⟨pos_cliques G,h⟩)
      (covered hs hd ht fit gap G))
  refine ((card_le_card sub).trans (card_union_le ..)).trans ?_
  rw [Nat.card_Icc,pow_succ,Nat.add_sub_cancel]
  omega

end CliqueCounts.Window
