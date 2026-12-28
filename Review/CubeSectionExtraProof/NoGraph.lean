module

public import Review.CubeSectionProof.CliqueStars

@[expose] public section
/-!
# Two families of integers that are not clique counts
-/
noncomputable section
namespace CliqueCounts.Deletion
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {c u v : V}

lemma rest_bound {d : ℕ} (hv : v ∈ S) (h : d ≤ #(conflicts G S v)) :
    2^(d+1)*num G (rest G S v) ≤ 2^#S := by
  have a := rest_size (G := G) hv
  calc
    _ ≤ 2^(d+1)*2^#(rest G S v) := Nat.mul_le_mul_left _ (trivial_bound ..)
    _ = 2^(d+1+#(rest G S v)) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

lemma num_empty : num G ∅ = 1 := by simp [num,family,filter_singleton]

/-- With no conflicts the count is a power of two. -/
lemma num_free (h : support G S = ∅) : num G S = 2^#S := by
  rw [free G S,h,num_empty,card_empty,Nat.sub_zero,mul_one]

lemma some_conflict (h : (support G S).Nonempty) : 4*num G S ≤ 3*2^#S := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨hv,hn⟩ := mem_filter.mp hv
  have a := rest_bound hv (card_pos.mpr hn)
  have e := card_erase_add_one hv
  have b := trivial_bound G (S.erase v)
  rw [split_count G hv]
  rw [← e,pow_succ] at a ⊢
  omega

/-- A matching is excluded by divisibility by three. -/
lemma matched (h : Degree G S 1) (hv : (support G S).Nonempty) : 3 ∣ num G S := by
  obtain ⟨v,hv⟩ := hv
  obtain ⟨hs,u,hu⟩ := mem_filter.mp hv
  have hu' := mem_conflicts.mp hu
  have rs : rest G S v = (S.erase v).erase u := by
    unfold rest
    ext x
    simp only [mem_sdiff,mem_erase]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨fun e => b (e ▸ hu),a⟩
    · rintro ⟨a,b⟩
      exact ⟨b,fun k => a (card_le_one.mp (h v hs) x k u hu)⟩
  have hue : u ∈ S.erase v := mem_erase.mpr ⟨hu'.2.1,hu'.1⟩
  have clear : conflicts G (S.erase v) u = ∅ := by
    by_contra! ⟨x,hx⟩
    have hx := mem_conflicts.mp hx
    have e := card_le_one.mp (h u hu'.1) x (mem_conflicts.mpr
      ⟨erase_subset _ _ hx.1,hx.2⟩) v (flip hs hu)
    exact (mem_erase.mp hx.1).1 e
  have two : num G (S.erase v) = 2*num G ((S.erase v).erase u) := by
    rw [split_count G hue,rest,clear,sdiff_empty]
    ring
  rw [split_count G hs,rs,two]
  exact ⟨_,by ring⟩

lemma three_free (s : ℕ) : ¬3 ∣ 2^s := by
  induction s with
  | zero => decide
  | succ s ih => rw [pow_succ]; omega

/-- No graph on `6+m` vertices has `35*2^m` cliques. -/
theorem no_thirty_five {m : ℕ} (hn : #S = m+6) : num G S ≠ 35*2^m := by
  intro h
  have hs : (support G S).Nonempty := by
    by_contra! e
    rw [num_free e,hn,pow_add] at h
    have := Nat.two_pow_pos m
    omega
  by_cases deg : Degree G S 1
  · have a := matched deg hs
    have b := three_free m
    omega
  unfold Degree at deg
  push Not at deg
  obtain ⟨c,hc,d⟩ := deg
  have a := rest_bound (G := G) hc (d := 2) (by omega)
  have s := split_count G hc
  have eh := card_erase_add_one hc
  rw [h] at s
  rw [hn,pow_add 2 m 6] at a
  norm_num at a
  by_cases fr : support G (S.erase c) = ∅
  · have e := num_free fr
    have fr' : support G (rest G S c) = ∅ := by
      rw [← subset_empty,← fr]
      exact support_mono G sdiff_subset
    rw [num_free fr'] at s
    rw [show #(S.erase c) = m+5 by omega,pow_add] at e
    apply three_free #(rest G S c)
    omega
  · have e := some_conflict (ne_empty_iff_nonempty.mp fr)
    rw [show #(S.erase c) = m+5 by omega,pow_add] at e
    have := Nat.two_pow_pos m
    omega

/-- Two rounds of deletion leave at most nine sixteenths. -/
lemma few_left (hd : Degree G S 4) (h : 4 ≤ #(support G S)) : 16*num G S ≤ 9*2^#S := by
  have one {T : Finset V} (hT : support G T = T) (hs : T.Nonempty) (hd : Degree G T 4) :
      ∃ U ⊆ T, support G U = U ∧ ∃ j, 1 ≤ j ∧ j ≤ 4 ∧ #T = #U+j+1 ∧
        num G T ≤ (2^j+1)*num G U := peel hT hs hd
  have hf := full_support G S
  have hsub : support G S ⊆ S := support_sub
  have key : 16*num G (support G S) ≤ 9*2^#(support G S) := by
    obtain ⟨U,hU,hUf,j,hj,hj',hc,hn⟩ := one hf (card_pos.mp (by omega)) (hd.sub hsub)
    rw [hc,pow_add,pow_add]
    rcases U.eq_empty_or_nonempty with rfl|hUn
    · rw [num_empty] at hn
      rw [card_empty] at hc ⊢
      have : j = 3 ∨ j = 4 := by omega
      rcases this with rfl|rfl <;> omega
    · obtain ⟨W,_,_,i,hi,hi',hc',hn'⟩ := one hUf hUn (hd.sub (hU.trans hsub))
      have t := trivial_bound G W
      rw [hc',pow_add,pow_add]
      have a : num G U ≤ (2^i+1)*2^#W := hn'.trans (Nat.mul_le_mul_left _ t)
      have b : num G (support G S) ≤ (2^j+1)*((2^i+1)*2^#W) := hn.trans (Nat.mul_le_mul_left _ a)
      generalize 2^#W = P at *
      have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      have hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases hj with rfl|rfl|rfl|rfl <;> rcases hi with rfl|rfl|rfl|rfl <;> omega
  have le := card_le_card hsub
  rw [free G S,show 9*2^#S = 2^(#S-#(support G S))*(9*2^#(support G S)) by
    rw [mul_left_comm,← pow_add,Nat.sub_add_cancel le],mul_left_comm]
  exact Nat.mul_le_mul_left _ key

/-- If every vertex has one to three conflicts, the square of the clique count
is at most three to the number of vertices. -/
theorem sparse3 (hf : support G S = S) (hd : Degree G S 3) : (num G S)^2 ≤ 3^#S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain rfl|hs := eq_empty_or_nonempty S
    · simp [num_empty]
    obtain ⟨T,ht,hf',j,hj,hl,he,ha⟩ := peel hf hs hd
    have lt : T ⊂ S := ⟨ht,fun h => by have := card_le_card h; omega⟩
    have hT := ih T lt hf' (hd.sub ht)
    have star : (2^j+1)^2 ≤ 3^(j+1) := by
      have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl|rfl|rfl <;> decide
    calc
      _ ≤ ((2^j+1)*num G T)^2 := Nat.pow_le_pow_left ha _
      _ = (2^j+1)^2*(num G T)^2 := mul_pow ..
      _ ≤ 3^(j+1)*3^#T := Nat.mul_le_mul star hT
      _ = _ := by rw [mul_comm,← pow_add,← add_assoc,← he]

/-- An odd multiple of `2^e` is not a multiple of a larger power. -/
lemma low_bit {e s x y : ℕ} (hs : e < s) (h : 15*2^e + 2^s*y = 2^s*x) : False := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt hs
  have p := Nat.two_pow_pos e
  have a : 2^e*(15+2*(2^d*y)) = 2^e*(2*(2^d*x)) := by
    rw [pow_succ,pow_add] at h
    linarith
  have := Nat.eq_of_mul_eq_mul_left p a
  omega

/-- The target exceeds the star bound, even after allowing extra vertices in the support. -/
private lemma above_stars (f r : ℕ) :
    3^(f+6+r) < ((20*2^f+15)*2^r)^2 := by
  have base : 3^(f+6) < (20*2^f+15)^2 := by
    by_cases h : f < 3
    · have e : f = 0 ∨ f = 1 ∨ f = 2 := by omega
      rcases e with rfl | rfl | rfl <;> decide
    obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h)
    calc
      _ = 3^g * 3^9 := by rw [← pow_add,add_assoc]
      _ ≤ 4^g * 3^9 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ < 4^g * 160^2 := Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
      _ = (20*2^(g+3))^2 := by rw [show 4 = 2^2 by decide,← pow_mul,mul_comm 2 g,pow_mul]; ring
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  rw [pow_add 3 _ r,mul_pow]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left (3^(f+6))
    (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) r))
    (by rw [← pow_mul,mul_comm 2 r,pow_mul]
        exact Nat.mul_lt_mul_of_pos_right base (by positivity))

/-- A density above nine sixteenths leaves at most three vertices with conflicts. -/
private lemma small_support (h : 9*2^#S < 16*num G S) : #(support G S) ≤ 3 := by
  by_cases hd : Degree G S 4
  · by_contra! big
    exact h.not_ge (few_left hd big)
  unfold Degree at hd
  push Not at hd
  obtain ⟨v,hv,d⟩ := hd
  have a := rest_bound (G := G) hv (d := 5) (by omega)
  have b := trivial_bound G (S.erase v)
  rw [split_count G hv] at h
  rw [← card_erase_add_one hv,pow_succ] at a h
  omega

/-- The multiple of one eighth in the deletion count is forced. -/
private lemma deletion_value {f e y b : ℕ}
    (hs : 20*2^(f+e)+15*2^e = 4*2^(f+e)*y+b)
    (ha : 4*2^(f+e)*y ≤ 32*2^(f+e)) (hb : b ≤ 2*2^(f+e)) :
    b = 15*2^e := by
  have p := Nat.two_pow_pos e
  by_cases h0 : f = 0
  · rw [h0,zero_add] at hs ha hb
    omega
  by_cases h1 : f = 1
  · rw [h1,pow_add] at hs hb
    rcases lt_or_ge y 7 with hy|hy
    · have := Nat.mul_le_mul_left (4*(2^1*2^e)) (show y ≤ 6 by omega)
      omega
    · have := Nat.mul_le_mul_left (4*(2^1*2^e)) hy
      omega
  have large : 4*2^e ≤ 2^(f+e) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ f by omega))
  have hy : y = 5 := by
    rcases lt_or_ge y 5 with hy|hy
    · have := Nat.mul_le_mul_left (4*2^(f+e)) (show y ≤ 4 by omega)
      omega
    by_contra! ne
    have := Nat.mul_le_mul_left (4*2^(f+e)) (show 6 ≤ y by omega)
    omega
  rw [hy] at hs
  omega

/-- For every `k = f+e+6`, no graph on `k` vertices has the proposed count. -/
theorem no_five {f e : ℕ} (hn : #S = f+e+6) :
    num G S ≠ 5*2^(f+e+2) + 15*2^e := by
  intro h
  have hN : num G S = 20*2^(f+e) + 15*2^e := by rw [h,pow_add 2 _ 2]; ring
  by_cases deg : Degree G S 3
  · have le := card_le_card (support_sub (G := G) (S := S))
    have fr := free G S
    rw [hN] at fr
    have small : #S-#(support G S) ≤ e := by
      by_contra! lt
      obtain ⟨g,hg⟩ := Nat.exists_eq_add_of_le (show e+1 ≤ #S-#(support G S) by omega)
      apply low_bit (e := e) (s := e+1) (y := 10*2^f) (x := 2^g*num G (support G S)) (by omega)
      rw [hg,pow_add 2 (e+1),pow_add 2 f e,pow_succ] at fr
      rw [pow_succ]
      linarith
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le small
    have count : num G (support G S) = (20*2^f+15)*2^r := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (#S-#(support G S)))
      rw [← fr,pow_add 2 f e,hr,pow_add]
      ring
    have bound := sparse3 (full_support G S) (deg.sub support_sub)
    rw [count,show #(support G S) = f+6+r by omega] at bound
    exact (above_stars f r).not_ge bound
  unfold Degree at deg
  push Not at deg
  obtain ⟨c,hc,d⟩ := deg
  have a := rest_bound (G := G) hc (d := 4) (by omega)
  have s := split_count G hc
  have eh := card_erase_add_one hc
  have fullH : 2^#(S.erase c) = 32*2^(f+e) := by
    rw [show #(S.erase c) = 5+(f+e) by omega,pow_add]
    norm_num
  rw [hn,pow_add 2 _ 6] at a
  rw [hN] at s
  have pe := Nat.two_pow_pos e
  have tiny : #(support G (S.erase c)) ≤ 3 := small_support (by rw [fullH]; omega)
  have e1 := free G (S.erase c)
  obtain ⟨g,hg⟩ := Nat.exists_eq_add_of_le
    (show f+e+2 ≤ #(S.erase c)-#(support G (S.erase c)) by omega)
  have eq : num G (S.erase c) = 4*2^(f+e)*(2^g*num G (support G (S.erase c))) := by
    rw [e1,hg,pow_add 2 _ g,pow_add 2 _ 2]
    ring
  have b := trivial_bound G (S.erase c)
  rw [fullH,eq] at b
  rw [eq] at s
  have hr := deletion_value s b (by omega)
  have t : #(support G (rest G S c)) ≤ 3 :=
    (card_le_card (support_mono G (show rest G S c ⊆ S.erase c from sdiff_subset))).trans tiny
  have e2 := free G (rest G S c)
  rw [hr] at e2
  rcases lt_or_ge e (#(rest G S c)-#(support G (rest G S c))) with lt|ge
  · exact low_bit (y := 0) lt (by simpa using e2)
  · have j : num G (support G (rest G S c)) ≤ 8 :=
      (trivial_bound ..).trans (Nat.pow_le_pow_right (by decide : 0 < 2) t)
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (show 0 < 2 by decide) ge) j
    omega

end CliqueCounts.Deletion
