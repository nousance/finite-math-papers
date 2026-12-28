module

public import Review.CliqueMoreProof.CliquePad
public import Review.CliqueMoreProof.CliqueFast

@[expose] public section
/-!
# A graph on 1153 vertices with 10^300 + 2026 cliques

The blocks and the data come from the program of the paper. Here the graph is built again and its
cliques are counted by the kernel.
-/
namespace CliqueMore
open Finset

/-- The blocks (a, ℓ, t, g) on 946 core vertices. -/
def largeBlocks : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 1, 0), (1, 0, 1, 0), (2, 0, 1, 0), (3, 0, 1, 0), (4, 7, 5, 4), (644, 6, 2, 4),
    (772, 5, 3, 4), (868, 4, 2, 4), (900, 3, 3, 4)]

/-- Digit p is the data bit for place p. -/
def largeData : ℕ :=
  0x9c1eb298fe01b45f9d4d53ba028e5aade376e4500458be73fc15eef07c4cb446231ac8a635964ca136c1ceb7fc58970b6f3cd98d4f3b88958d6930b6d2ed96ea65c0137621f3fbe1c9b012620b8062e62bcca94f02f958ff2905f174b6c546682fa13106012538e60dfede2534f851f4efc3f9c

/-- What the correcting vertices add. -/
def largeGap : ℕ := 0xfe43c8800759ba46dd * 2^924

/-- The rows after the core of 995 vertices. -/
def largeTail : List ℕ := blocksRows largeData 995 largeBlocks ++ digitRows largeGap 996

/-- The graph on 1114 vertices. -/
def largeRows : List ℕ := (List.range 995).map full ++ largeTail

/-- Compare a list, starting with vertex i, with the packed rows. -/
def sameRows (R : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, r :: L => Nat.beq r (readRow 995 1200 R i) && sameRows R (i+1) L

lemma sameRows_spec {R : ℕ} : ∀ {i : ℕ} {L : List ℕ}, sameRows R i L = true →
    ∀ k < L.length, L.getD k 0 = readRow 995 1200 R (i+k)
  | i, [], _, k, hk => by simp at hk
  | i, r :: L, h, k, hk => by
    simp only [sameRows, Bool.and_eq_true, Nat.beq_eq] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      rw [List.getD_cons_succ, show i+(k+1) = i+1+k by omega]
      exact sameRows_spec h.2 k (by simpa using hk)

/-- The edges 01, 02, …, that are replaced to reach 1153 vertices. -/
def largeSteps : List (ℕ × ℕ) := (List.range 39).map fun i => (0, i+1)

theorem large_low : (lowCheck 0 largeRows && Nat.beq largeRows.length 1114) = true := by decide +kernel

theorem large_same : force (packRows 1200 largeTail) (fun R => sameRows R 0 largeRows) = true := by
  decide +kernel

theorem large_pad : (match padAll largeSteps largeRows with
    | some K => Nat.beq K.length 1153 && Nat.beq (missing 0 K) 27704
    | none => false) = true := by decide +kernel

/-- For each vertex after the core, the data vertices of its block, the first vertex of the block and
the number of smaller vertices of the block that it sees. -/
def certificates : ℕ → List (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | e, (a, l, t, g) :: L =>
    let slots := l+2*g
    let D := full (2^l)*2^(a-g+(t-1)*2^l+(2^l-1+2*g))
    ((List.range (slots+t)).map fun i => (D, e, min i slots)) ++ certificates (e+(slots+t)) L

def largeCertificates : List (ℕ × ℕ × ℕ) := certificates 995 largeBlocks ++ List.replicate 35 (0, 995, 0)

theorem large_certificates : largeCertificates.length = 119 := by decide +kernel

/-- The kernel adds over all choices of vertices outside the core. -/
theorem large_count : force (packRows 1200 largeTail) (fun R =>
    match insideAll (readRow 995 1200 R) 995 995 largeCertificates (2^995) with
    | some c => Nat.beq c (10^300+2026)
    | none => false) = true := by
  decide +kernel

lemma readRow_core (R : ℕ) : ∀ i < 995, ∀ j < i, (readRow 995 1200 R i).testBit j = true := by
  intro i hi j hj
  have h : Nat.blt i 995 = true := by simpa using hi
  rw [readRow, h, cond_true]
  change (2^i-1).testBit j = true
  rw [Nat.testBit_two_pow_sub_one]; simpa using hj

theorem large_exists : ∃ K : List ℕ, Low K ∧ K.length = 1153 ∧ missing 0 K = 27704 ∧
    cl (listGraph K) (range 1153) = 10^300+2026 := by
  have h1 := large_low
  rw [Bool.and_eq_true, Nat.beq_eq] at h1
  have low : Low largeRows := fun j => by simpa using lowCheck_spec h1.1 j
  have h2 := large_same
  rw [force_eq] at h2
  have h3 := large_count
  rw [force_eq] at h3
  have h4 := large_pad
  split at h4
  · rename_i K hK
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h4
    obtain ⟨k1, _, k3⟩ := padAll_spec low hK
    refine ⟨K, k1, h4.1, h4.2, ?_⟩
    split at h3
    swap
    · cases h3
    rename_i c hc
    rw [Nat.beq_eq] at h3
    have start : 2^995 = cl (lower (readRow 995 1200 (packRows 1200 largeTail))) (range 995) := by
      rw [cl_complete, card_range]
      intro i hi j hj hne
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact .inr ⟨hl, readRow_core _ j hj i hl⟩
      · exact .inl ⟨hl, readRow_core _ i hi j hl⟩
    have h5 := insideAll_spec (by norm_num) (readRow_core _) hc start
    rw [large_certificates] at h5
    rw [← h4.1, k3, h1.2, ← h3, h5]
    refine cl_congr fun a ha b hb => ?_
    have ea := sameRows_spec h2 a (by rw [h1.2]; exact mem_range.mp ha)
    have eb := sameRows_spec h2 b (by rw [h1.2]; exact mem_range.mp hb)
    rw [zero_add] at ea eb
    change (_ ∧ (largeRows.getD a 0).testBit b = true) ∨ (_ ∧ (largeRows.getD b 0).testBit a = true) ↔ _
    rw [ea, eb]
    rfl
  · cases h4

open scoped Classical in
theorem graph_1153 : ∃ G : SimpleGraph (Fin 1153),
    #(univ.filter fun S : Finset (Fin 1153) => G.IsClique (S : Set (Fin 1153))) = 10^300+2026 ∧
      #(univ.filter fun p : Fin 1153 × Fin 1153 => p.1 < p.2 ∧ ¬G.Adj p.1 p.2) = 27704 := by
  obtain ⟨K, h1, h2, h3, h4⟩ := large_exists
  have h5 := finGraph_missing h1 (by rw [h2]; norm_num)
  rw [h3] at h5
  revert h5
  rw [h2]
  exact fun h5 => ⟨finGraph K 1153, (finGraph_count K 1153).trans h4, h5⟩

end CliqueMore
