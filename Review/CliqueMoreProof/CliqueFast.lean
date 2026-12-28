module

public import Review.CliqueMoreProof.CliqueRows

@[expose] public section
/-!
# A faster count for the vertices of a block

Vertices e, …, e + J - 1 are pairwise adjacent and joined to a complete set of core vertices. Some
core vertices, the set D, are data vertices. Outside D the sets of core vertices missed by the
different vertices are disjoint. We branch on the J vertices and stop as soon as no data vertex is
left, since the remaining sum is then a product.
-/
namespace CliqueMore
open Finset

/-- One of the J vertices: the number w of missed core vertices outside D, its data vertices, and for
this vertex and all smaller ones the sum of the w and the product of the 2^w + 1. -/
structure Entry where
  w : ℕ
  seen : ℕ
  sum : ℕ
  prod : ℕ

/-- Add over all choices among the listed vertices. There are x core vertices outside D left, and
the data vertices V. -/
def run : List Entry → ℕ → ℕ → ℕ
  | [], x, V => Nat.pow 2 (Nat.add x (ones V))
  | p :: l, x, V => bif Nat.beq V 0 then Nat.mul p.prod (Nat.pow 2 (Nat.sub x p.sum)) else
      Nat.add (run l x V) (force (Nat.sub x p.w) fun x' => force (Nat.land V p.seen) fun V' => run l x' V')

/-- The entries of the vertices e, …, e + J - 1, the largest first, with the set of all core vertices
in B that one of them misses. The result is empty if an assumption fails. -/
def entries (r : ℕ → ℕ) (e B D : ℕ) : ℕ → Option (List Entry × ℕ × ℕ × ℕ)
  | 0 => some ([], 0, 0, 1)
  | J+1 =>
    match entries r e B D J with
    | none => none
    | some (l, acc, W, Q) =>
      force (r (e+J)) fun s =>
      force (B ^^^ (B &&& s)) fun miss =>
      force (ones miss) fun w =>
      force (D &&& s) fun seen =>
      force (W+w) fun W' =>
      force (Q*(2^w+1)) fun Q' =>
      force (acc ||| miss) fun acc' =>
      bif Nat.beq (acc &&& miss) 0 && Nat.beq ((s >>> e) &&& (2^J-1)) (2^J-1) then
        some (⟨w, seen, W', Q'⟩ :: l, acc', W', Q')
      else none

lemma bits_and (a b : ℕ) : bits (a &&& b) = bits a ∩ bits b := by
  ext i; simp [mem_bits, Nat.testBit_and]

lemma bits_or (a b : ℕ) : bits (a ||| b) = bits a ∪ bits b := by
  ext i; simp [mem_bits, Nat.testBit_or]

lemma bits_miss (B s : ℕ) : bits (B ^^^ (B &&& s)) = bits B \ bits s := by
  ext i
  rw [mem_sdiff, mem_bits, mem_bits, mem_bits, Nat.testBit_xor, Nat.testBit_and]
  cases B.testBit i <;> cases s.testBit i <;> simp

lemma bits_zero : bits 0 = ∅ := by simp [bits]

lemma bits_eq_empty {s : ℕ} (h : bits s = ∅) : s = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit, Bool.eq_false_iff]
  intro hi
  have := mem_bits.mpr hi
  rw [h] at this
  simp at this

section
open scoped Classical
attribute [-instance] instDecidableRelNatAdjLower
variable {r : ℕ → ℕ} {m e B D : ℕ}

theorem entries_spec (hm : m ≤ 2048) (he : m ≤ e) (core : ∀ i < m, ∀ j < i, (r i).testBit j)
    (hB : B < 2^m) (hD : D < 2^m) (hBD : B &&& D = 0) :
    ∀ (J : ℕ) {l : List Entry} {acc W Q : ℕ}, entries r e B D J = some (l, acc, W, Q) →
      acc < 2^m ∧ bits acc ⊆ bits B ∧ W = #(bits acc) ∧ ∀ A : Finset ℕ, bits acc ⊆ A → A ⊆ bits B →
        (cl (lower r) (A ∪ Ico e (e+J)) = Q*2^(#A-W)) ∧
        ∀ V, bits V ⊆ bits D → cl (lower r) (A ∪ bits V ∪ Ico e (e+J)) = run l #A V := by
  have small {s i : ℕ} (hs : s < 2^m) (hi : i ∈ bits s) : i < m :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ((Nat.ge_two_pow_of_testBit (mem_bits.mp hi)).trans_lt hs)
  have complete {U : Finset ℕ} (hU : ∀ i ∈ U, i < m) : (lower r).IsClique (U : Set ℕ) := by
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact .inr ⟨hl, core j (hU j hj) i hl⟩
    · exact .inl ⟨hl, core i (hU i hi) j hl⟩
  have big : 2^m ≤ 2^2048 := Nat.pow_le_pow_right (by decide) hm
  have dis {A : Finset ℕ} {V : ℕ} (hA : A ⊆ bits B) (hV : bits V ⊆ bits D) : Disjoint A (bits V) := by
    rw [disjoint_left]
    intro i h1 h2
    have : i ∈ bits (B &&& D) := by rw [bits_and]; exact mem_inter.mpr ⟨hA h1, hV h2⟩
    rw [hBD, bits_zero] at this
    simp at this
  have sizeV {V : ℕ} (hV : bits V ⊆ bits D) : V < 2^2048 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [Bool.eq_false_iff]
    intro ht
    have := small hD (hV (mem_bits.mpr ht))
    omega
  intro J
  induction J with
  | zero =>
    intro l acc W Q h
    simp only [entries, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨Nat.two_pow_pos _, by simp [bits_zero], by simp [bits_zero], fun A _ hA => ⟨?_, fun V hV => ?_⟩⟩
    · rw [add_zero, Ico_self, union_empty, cl_complete (complete fun i hi => small hB (hA hi)), one_mul, Nat.sub_zero]
    · rw [add_zero, Ico_self, union_empty, cl_complete (complete fun i hi => by
        rcases mem_union.mp hi with h | h
        · exact small hB (hA h)
        · exact small hD (hV h)), card_union_of_disjoint (dis hA hV), card_bits (sizeV hV)]
      rfl
  | succ J ih =>
    intro l acc W Q h
    unfold entries at h
    split at h
    · cases h
    rename_i l₀ acc₀ W₀ Q₀ h₀
    obtain ⟨i1, i0, i2, i3⟩ := ih h₀
    simp only [force_eq] at h
    set s := r (e+J)
    set miss := B ^^^ (B &&& s)
    by_cases hc : (Nat.beq (acc₀ &&& miss) 0 && Nat.beq ((s >>> e) &&& (2^J-1)) (2^J-1)) = true
    swap
    · rw [Bool.eq_false_iff.mpr hc, cond_false] at h; cases h
    rw [hc, cond_true, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hc
    obtain ⟨c1, c2⟩ := hc
    have hmiss : bits miss = bits B \ bits s := bits_miss B s
    have missB : bits miss ⊆ bits B := by rw [hmiss]; exact sdiff_subset
    have missm : miss < 2^m := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [Bool.eq_false_iff]
      intro ht
      have := small hB (missB (mem_bits.mpr ht))
      omega
    have hw : ones miss = #(bits miss) := (card_bits (missm.trans_le big)).symm
    have sep : Disjoint (bits acc₀) (bits miss) := by
      rw [disjoint_iff_inter_eq_empty, ← bits_and, c1, bits_zero]
    have below (j : ℕ) (hj : j < J) : s.testBit (e+j) = true := by
      have := congrArg (fun x => x.testBit j) c2
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, hj, decide_true,
        Bool.and_true] at this
      exact this
    have adj {i : ℕ} (hi : i < e+J) : (lower r).Adj (e+J) i ↔ s.testBit i = true :=
      ⟨fun h => h.elim (·.2) fun h => absurd h.1 (by omega), fun h => .inl ⟨hi, h⟩⟩
    refine ⟨?_, ?_, ?_, fun A hacc hA => ?_⟩
    · exact Nat.or_lt_two_pow i1 missm
    · rw [bits_or]; exact union_subset i0 missB
    · rw [bits_or, card_union_of_disjoint sep, i2, hw]
    rw [bits_or] at hacc
    have acc1 : bits acc₀ ⊆ A := subset_union_left.trans hacc
    have acc2 : bits miss ⊆ A := subset_union_right.trans hacc
    set A' := A \ bits miss
    have hA' : A' ⊆ bits B := sdiff_subset.trans hA
    have acc3 : bits acc₀ ⊆ A' := fun i hi => mem_sdiff.mpr ⟨acc1 hi, disjoint_left.mp sep hi⟩
    have cardA : #A' = #A - ones miss := by rw [card_sdiff_of_subset acc2, hw]
    have cardW : W₀ + ones miss ≤ #A := by
      rw [i2, hw, ← card_union_of_disjoint sep]; exact card_le_card hacc
    have filA {i : ℕ} (hi : i ∈ A) : s.testBit i = true ↔ i ∉ bits miss := by
      rw [hmiss, mem_sdiff, not_and, not_not, ← mem_bits]
      exact ⟨fun h _ => h, fun h => h (hA hi)⟩
    have step (V : ℕ) (hV : bits V ⊆ bits D) : cl (lower r) (A ∪ bits V ∪ Ico e (e+(J+1))) =
        cl (lower r) (A ∪ bits V ∪ Ico e (e+J)) + cl (lower r) (A' ∪ bits (V &&& s) ∪ Ico e (e+J)) := by
      have lt {i : ℕ} (hi : i ∈ A ∪ bits V ∪ Ico e (e+J)) : i < e+J := by
        rcases mem_union.mp hi with h | h
        · rcases mem_union.mp h with h | h
          · have := small hB (hA h); omega
          · have := small hD (hV h); omega
        · exact (mem_Ico.mp h).2
      have hv : e+J ∉ A ∪ bits V ∪ Ico e (e+J) := fun h => lt_irrefl _ (lt h)
      have hins : A ∪ bits V ∪ Ico e (e+(J+1)) = insert (e+J) (A ∪ bits V ∪ Ico e (e+J)) := by
        ext x
        simp only [mem_union, mem_Ico, mem_insert]
        constructor
        · rintro (h | h)
          · exact .inr (.inl h)
          · by_cases hx : x = e+J
            · exact .inl hx
            · exact .inr (.inr (by omega))
        · rintro (h | h | h)
          · exact .inr (by omega)
          · exact .inl h
          · exact .inr (by omega)
      rw [hins, cl_insert hv]
      congr 2
      ext i
      rw [mem_filter]
      constructor
      · rintro ⟨hi, ha⟩
        have ht := (adj (lt hi)).mp ha
        rcases mem_union.mp hi with h | h
        · rcases mem_union.mp h with h | h
          · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨h, (filA h).mp ht⟩))
          · refine mem_union_left _ (mem_union_right _ ?_)
            rw [bits_and]; exact mem_inter.mpr ⟨h, mem_bits.mpr ht⟩
        · exact mem_union_right _ h
      · intro h
        rcases mem_union.mp h with h | h
        · rcases mem_union.mp h with h | h
          · obtain ⟨h1, h2⟩ := mem_sdiff.mp h
            have hi : i ∈ A ∪ bits V ∪ Ico e (e+J) := mem_union_left _ (mem_union_left _ h1)
            exact ⟨hi, (adj (lt hi)).mpr ((filA h1).mpr h2)⟩
          · rw [bits_and] at h
            obtain ⟨h1, h2⟩ := mem_inter.mp h
            have hi : i ∈ A ∪ bits V ∪ Ico e (e+J) := mem_union_left _ (mem_union_right _ h1)
            exact ⟨hi, (adj (lt hi)).mpr (mem_bits.mp h2)⟩
        · have hi : i ∈ A ∪ bits V ∪ Ico e (e+J) := mem_union_right _ h
          have hh := mem_Ico.mp h
          have := below (i-e) (by omega)
          rw [Nat.add_sub_of_le hh.1] at this
          exact ⟨hi, (adj (lt hi)).mpr this⟩
    have closed : cl (lower r) (A ∪ Ico e (e+(J+1))) = Q₀*(2^ones miss+1)*2^(#A-(W₀+ones miss)) := by
      have h0 := step 0 (by rw [bits_zero]; exact empty_subset _)
      rw [Nat.zero_and, bits_zero, union_empty, union_empty] at h0
      rw [h0, (i3 A acc1 hA).1, (i3 A' acc3 hA').1, cardA]
      have e1 : #A - W₀ = ones miss + (#A-(W₀+ones miss)) := by omega
      have e2 : #A - ones miss - W₀ = #A-(W₀+ones miss) := by omega
      rw [e1, e2, pow_add]; ring
    refine ⟨closed, fun V hV => ?_⟩
    have hV' : bits (V &&& s) ⊆ bits D := by rw [bits_and]; exact inter_subset_left.trans hV
    have hVs : V &&& (D &&& s) = V &&& s := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and]
      cases hvi : V.testBit i
      · simp
      · have : D.testBit i = true := mem_bits.mp (hV (mem_bits.mpr hvi))
        simp [this]
    rw [run]
    by_cases h0 : V = 0
    · subst h0
      rw [bits_zero, union_empty, closed]; rfl
    · have : Nat.beq V 0 = false := by rw [Bool.eq_false_iff]; simpa using h0
      rw [this, cond_false, force_eq, force_eq]
      change _ = run l₀ #A V + run l₀ (#A - ones miss) (V &&& (D &&& s))
      rw [step V hV, (i3 A acc1 hA).2 V hV, (i3 A' acc3 hA').2 _ hV', cardA, hVs]

/-- Count the cliques inside s, which consists of core vertices and e, …, e + J - 1. -/
def inside (r : ℕ → ℕ) (m s : ℕ) (p : ℕ × ℕ × ℕ) : Option ℕ :=
  force (s &&& (2^m-1)) fun A =>
  force (A &&& p.1) fun V =>
  force (A ^^^ V) fun B =>
  bif Nat.beq s (A + (2^p.2.2-1)*2^p.2.1) && Nat.ble m p.2.1 then
    match entries r p.2.1 B V p.2.2 with
    | none => none
    | some (l, _) => some (run l (ones B) V)
  else none

theorem inside_spec {s c : ℕ} {p : ℕ × ℕ × ℕ} (hm : m ≤ 2048) (core : ∀ i < m, ∀ j < i, (r i).testBit j)
    (h : inside r m s p = some c) : cl (lower r) (bits s) = c := by
  obtain ⟨D, e, J⟩ := p
  unfold inside at h
  simp only [force_eq] at h
  set A := s &&& (2^m-1)
  set V := A &&& D
  set B := A ^^^ V
  by_cases hc : (Nat.beq s (A + (2^J-1)*2^e) && Nat.ble m e) = true
  swap
  · rw [Bool.eq_false_iff.mpr hc, cond_false] at h; cases h
  rw [hc, cond_true] at h
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
  obtain ⟨hs, he⟩ := hc
  have hA : A < 2^m := by
    change s &&& (2^m-1) < 2^m
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have bV : bits V = bits A ∩ bits D := bits_and A D
  have bB : bits B = bits A \ bits D := bits_miss A D
  have hV : V < 2^m := Nat.and_le_left.trans_lt hA
  have hB : B < 2^m := Nat.xor_lt_two_pow hA hV
  have h0 : B &&& V = 0 := by
    apply bits_eq_empty
    rw [bits_and, bB, bV]
    ext i; simp only [mem_inter, mem_sdiff]; simp; tauto
  have parts : bits s = bits B ∪ bits V ∪ Ico e (e+J) := by
    have h1 : bits B ∪ bits V = bits A := by rw [bB, bV]; ext i; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    rw [h1]
    ext i
    have hA' : A < 2^e := hA.trans_le (Nat.pow_le_pow_right (by decide) he)
    rw [mem_union, mem_bits, mem_bits, mem_Ico]
    conv_lhs => rw [hs, add_comm, mul_comm]
    rw [Nat.testBit_two_pow_mul_add _ hA']
    split_ifs with hi
    · exact ⟨.inl, fun h => h.elim id fun h => absurd h.1 (by omega)⟩
    · rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq,
        Nat.testBit_lt_two_pow (hA'.trans_le (Nat.pow_le_pow_right (by decide) (by omega : e ≤ i)))]
      simp only [Bool.false_eq_true, false_or]
      omega
  split at h
  · cases h
  rename_i l t hl
  obtain rfl := Option.some.inj h
  obtain ⟨acc, W, Q⟩ := t
  obtain ⟨_, sub, _, h3⟩ := entries_spec hm he core hB hV h0 J hl
  rw [parts, (h3 _ sub subset_rfl).2 V subset_rfl, card_bits (hB.trans_le (Nat.pow_le_pow_right (by decide) hm))]

/-- Add the counts for the largest vertices v, v + 1, …, one for each entry of the list. -/
def insideAll (r : ℕ → ℕ) (m : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → ℕ → Option ℕ
  | _, [], c => some c
  | v, p :: L, c =>
    match inside r m ((2^v-1) &&& r v) p with
    | none => none
    | some d => force (c+d) (insideAll r m (v+1) L)

theorem insideAll_spec (hm : m ≤ 2048) (core : ∀ i < m, ∀ j < i, (r i).testBit j) :
    ∀ {L : List (ℕ × ℕ × ℕ)} {v c d : ℕ}, insideAll r m v L c = some d →
      c = cl (lower r) (range v) → d = cl (lower r) (range (v+L.length))
  | [], v, c, d, h, hc => by obtain rfl := Option.some.inj h; exact hc
  | p :: L, v, c, d, h, hc => by
    unfold insideAll at h
    split at h
    · cases h
    rename_i a ha
    rw [force_eq] at h
    rw [List.length_cons, show v+(L.length+1) = v+1+L.length by omega]
    refine insideAll_spec hm core h ?_
    rw [cl_step hm core, hc, count_eq hm core v _ (Nat.and_le_left.trans_lt (Nat.sub_lt (Nat.two_pow_pos _) one_pos)),
      inside_spec hm core ha]

end
end CliqueMore
