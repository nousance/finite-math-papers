module

public import Review.CliqueCountProof.CliqueMass

@[expose] public section
/-!
# The full description fits even after signalling the resolution
-/
noncomputable section
namespace CliqueCounts.Window
open Finset
open scoped Classical

lemma scale_size {s : ℕ} (hs : 16 ≤ s) : 16*s ≤ 2^s := by
  induction s,hs using Nat.le_induction with
  | base => decide
  | succ s hs ih => rw [pow_succ]; omega

private lemma fixed {K D : ℕ} (hk : 1 ≤ K) (hd : D ≤ K^4) :
    let b := 2*K^2
    let w := 3*D
    b*w+b*w+w*w+D+b+1 ≤ 32*K^8 := by
  dsimp
  have h8 (i : ℕ) (h : i ≤ 8) := Nat.pow_le_pow_right hk h
  calc
    _ ≤ 2*K^2*(3*K^4)+2*K^2*(3*K^4)+(3*K^4)*(3*K^4)+K^4+2*K^2+1 := by gcongr
    _ = 12*K^6 + 9*K^8 + K^4 + 2*K^2 + 1 := by ring
    _ ≤ _ := by
      have h0 := h8 0 (by decide)
      rw [pow_zero] at h0
      have := h8 6 (by decide)
      have := h8 4 (by decide)
      have := h8 2 (by decide)
      omega

lemma fits {s m D : ℕ} (hs : 16 ≤ s) (hd : D ≤ (2^s)^4) :
    let K := 2^s
    let q := 2^(8*K+m)
    let b := 2*K^2
    bits (3*D) m K b (q/32) + D + b + 1 ≤ q := by
  intro K q b
  have big : 16*s ≤ K := scale_size hs
  have hp : 128*K^8 ≤ q := by
    change 2^7*(2^s)^8 ≤ _
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (show 7+s*8 ≤ 8*K+m by omega)
  have mid : 4*(2*(b*2^(m+2*K))) ≤ q := by
    change 2^2*(2^1*(2^1*(2^s)^2*2^(m+2*K))) ≤ _
    rw [←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h := fixed (show 1 ≤ K by omega) hd
  change b*(3*D)+b*(3*D)+3*D*(3*D)+D+b+1 ≤ 32*K^8 at h
  unfold bits
  omega

variable {V : Type*} [Fintype V]

theorem store {G : SimpleGraph V} {C : Finset V} {s m D a : ℕ}
    (hs : 16 ≤ s) (hm : 16*s ≤ m) (hd : D ≤ (2^s)^4)
    (hc : G.IsClique (C : Set V)) (hw : #(Cᶜ) ≤ 3*D)
    (hq : 2^(a+m) ≤ Fintype.card V) (he : Near G C a m (s+8) (2^s)) :
    #(cliques G) ∈ packets V (3*D) m (2^s) (2^(a+m)/32) (2^(a+m)) := by
  let X := active G C (2^(a+m))
  obtain ⟨p,hp,hz,degrees⟩ := schedule (Nat.two_pow_pos s) he
  have hx : #X ≤ 3*(2^s)^4 :=
    (card_le_card sdiff_subset).trans (hw.trans (Nat.mul_le_mul_left _ hd))
  have hcst := paid (show 16 ≤ 2^s from (show 16 ≤ 16*s by omega).trans (scale_size hs))
    hm hx _ hp degrees
  refine encode hc hq hw (p := p) ?_ hcst
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun v => ?_,cheap_of_bounded hp⟩
  split
  next hv => exact mem_range.mpr (Nat.lt_succ_of_le ((hp.1 v hv).trans (card_le_univ _)))
  next hv => exact mem_singleton.mpr (hz v hv)

end CliqueCounts.Window
