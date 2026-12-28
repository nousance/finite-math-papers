module

public import Review.CubeSectionProof.CliqueFew

@[expose] public section
/-!
# No graph on nine vertices has 127 cliques
-/
noncomputable section
namespace CliqueCounts.Deletion
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {v : V}

private lemma residual_degree {U : Finset V} (h : #U = 8)
    (lo : 111 ≤ num G U) (hi : num G U ≤ 127) : Degree G U (degree true) := by
  intro u hu
  have size := rest_size (G := G) hu
  have he := card_erase_add_one hu
  by_contra! lt
  change 4 < #(conflicts G U u) at lt
  have hb : num G (rest G U u) ≤ 4 := (trivial_bound _ _).trans
    (Nat.pow_le_pow_right (by decide) (show #(rest G U u) ≤ 2 by omega))
  have he' : #(U.erase u) = 7 := by omega
  have hg := gap G (U.erase u)
  rw [he'] at hg
  have := split_count G hu
  omega

private lemma multiple {U : Finset V} (h : #U = 8)
    (lo : 111 ≤ num G U) (hi : num G U ≤ 127) : 8 ∣ num G U := by
  have le := with_free true h.le (residual_degree h lo hi)
  have he := (card_le_card (support_sub (G := G) (S := U))).trans h.le
  have hh : #(support G U) ≤ 5 := by
    by_contra! hz
    have e : #(support G U) = 6 ∨ #(support G U) = 7 ∨ #(support G U) = 8 := by omega
    rcases e with a|a|a <;> rw [a,h] at le <;> norm_num [cap] at le <;> omega
  rw [free G U]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ)
    (show 3 ≤ #U-#(support G U) by omega)) _

private lemma many (hn : #S = 9) (hc : num G S = 127)
    (hv : v ∈ S) (hm : 4 ≤ #(conflicts G S v)) : False := by
  let d := #(conflicts G S v)
  let U := S.erase v
  let J := rest G S v
  have e : num G U + num G J = 127 := (split_count G hv).symm.trans hc
  have hu : #U = 8 := by unfold U; have := card_erase_add_one hv; omega
  have hj : #J+d = 8 := by unfold J d; have := rest_size (G := G) hv; omega
  change 4 ≤ d at hm
  have hb : num G J ≤ 16 := (trivial_bound _ _).trans
    (Nat.pow_le_pow_right (by decide) (show #J ≤ 4 by omega))
  have ha := multiple (G := G) hu (by omega) (by omega)
  have b : num G J = 7 ∨ num G J = 15 := by omega
  have rel : num G U ≤ 2^d * num G J := remove_le hv
  have g := gap G J
  have top : 2^d * (2:ℕ)^#J = 256 := by rw [←pow_add,add_comm,hj]; rfl
  have z : 2^d * num G J = 256 ∨ 2^d * num G J ≤ 192 := by
    rcases g with g|g
    · exact .inl (by rwa [g])
    right
    have hh := Nat.mul_le_mul_left (2^d) g
    rw [mul_left_comm _ 4,mul_left_comm _ 3,top] at hh
    omega
  have cases : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases cases with h|h|h|h|h <;> rw [h] at rel z <;> norm_num at rel z <;> omega

theorem excluded (hn : #S = 9) : num G S ≠ 127 := by
  intro hc
  have h := odd_full (show num G S % 2 = 1 by rw [hc])
  obtain ⟨x,hx,hm⟩ := exists_max_image S (fun u => #(conflicts G S u))
    (card_pos.mp (by omega))
  by_cases small : #(conflicts G S x) ≤ 3
  · exact few hn hc h hx hm rfl small
  · exact many hn hc hx (by omega)

private lemma other (n : ℕ) (hn : n = 9) : 127 ∉ spectrum n := by
  intro h
  obtain ⟨G,hG⟩ := mem_spectrum.mp h
  apply excluded (G := G) (S := univ) (by simpa using hn)
  have eq : family G univ = cliques G := by ext; simp
  rwa [num,eq]

theorem not_in_spectrum : 127 ∉ spectrum 9 := other 9 rfl

end CliqueCounts.Deletion
