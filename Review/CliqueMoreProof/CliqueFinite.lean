module

public import Review.CliqueCountProof.CliqueInterval

@[expose] public section
/-!
# The finite inequalities for a list of blocks

The number of cliques that meet a block is at most 2^m for each nonempty clique of the block
alone. This is sharper than the bound used in the asymptotic theorem.
-/
namespace CliqueMore
open Finset CliqueCounts CliqueCounts.Addresses
open scoped Classical

section
variable {A X : Type} [Fintype A] [Fintype X]

/-- A clique is determined by its two parts, and its outer part is a clique. -/
lemma outer_bound (P : Part A X) :
    #(cliques (partGraph P)) ≤ 2^Fintype.card A * #(cliques P.edges) := by
  have : #((univ : Finset (Finset A)) ×ˢ cliques P.edges) = 2^Fintype.card A * #(cliques P.edges) := by
    rw [card_product, card_univ, Fintype.card_finset]
  rw [← this]
  apply card_le_card_of_injOn fun S => (S.preimage Sum.inl Sum.inl_injective.injOn,
    S.preimage Sum.inr Sum.inr_injective.injOn)
  · intro S hS
    refine mem_coe.mpr (mem_product.mpr ⟨mem_univ _, mem_cliques.mpr ?_⟩)
    intro x hx y hy hne
    simp only [coe_preimage, Set.mem_preimage, mem_coe] at hx hy
    exact (mem_cliques.mp hS) hx hy (Sum.inr_injective.ne hne)
  · intro S _ T _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    ext (a | x)
    · simpa using congrArg (a ∈ ·) h1
    · simpa using congrArg (x ∈ ·) h2
end

lemma shell_cliques (t : ℕ) (W : Type) [Fintype W] :
    #(cliques (shellGraph t W)) ≤ (t+1)*2^Fintype.card W := by
  have : #((univ : Finset (Option (Fin t))) ×ˢ (univ : Finset (Finset W))) = (t+1)*2^Fintype.card W := by
    simp
  rw [← this]
  let F : Option (Fin t) × Finset W → Finset (Shell t W) := fun p =>
    (match p.1 with | none => ∅ | some i => {Sum.inl i}) ∪ p.2.map Function.Embedding.inr
  refine (card_le_card ?_).trans (card_image_le (f := F))
  intro S hS
  have hc := mem_cliques.mp hS
  by_cases h : ∃ i, Sum.inl i ∈ S
  · obtain ⟨i, hi⟩ := h
    refine mem_image.mpr ⟨(some i, S.preimage Sum.inr Sum.inr_injective.injOn), by simp, ?_⟩
    ext (j | x)
    · simp only [F, mem_union, mem_singleton, mem_map, mem_preimage]
      constructor
      · rintro (h | ⟨_, _, h⟩)
        · exact h ▸ hi
        · cases h
      · intro hj
        refine .inl ?_
        by_contra hne
        exact hc hj hi hne
    · simp [F]
  · refine mem_image.mpr ⟨(none, S.preimage Sum.inr Sum.inr_injective.injOn), by simp, ?_⟩
    ext (j | x)
    · simp only [F, mem_union, mem_map, mem_preimage]
      constructor
      · rintro (h | ⟨_, _, h⟩)
        · simp at h
        · cases h
      · exact fun hj => absurd ⟨j, hj⟩ h
    · simp [F]

variable {m a b k E d l F z n y ℓ g t : ℕ}

/-- A version of the block theorem with the sharper bound. -/
theorem block_parts (hℓ : ℓ < 2^g) (hg : g ≤ a) (ht : 0 < t) (hcore : a + (t+1)*2^ℓ + g - 1 ≤ m) :
    Encodes m a (a+t*2^ℓ) (ℓ+2*g+t) (((1+t)*2^(ℓ+2*g)-1)*2^m) := by
  let B := binary ℓ g hℓ
  have cardW : Fintype.card (Slots ℓ g) = ℓ+2*g := by simp [Slots, mul_comm]
  have ha : Fintype.card (B.Local a t) ≤ m := (B.core_size hg ht).le.trans hcore
  let P := B.block a t
  let F := fun w => #(cliques (partGraph (P w))) - 2^Fintype.card (B.Local a t)
  have card (w) : #(cliques (partGraph (P w))) = 2^Fintype.card (B.Local a t) + F w :=
    (Nat.add_sub_of_le (core_le _)).symm
  have small (w) : F w ≤ ((1+t)*2^(ℓ+2*g)-1)*2^m := by
    have h1 := outer_bound (P w)
    have h2 := shell_cliques t (Slots ℓ g)
    rw [cardW] at h2
    have h3 := h1.trans (Nat.mul_le_mul_left _ h2)
    have h4 : F w ≤ 2^Fintype.card (B.Local a t) * ((1+t)*2^(ℓ+2*g)-1) := by
      rw [Nat.mul_sub, mul_one, add_comm 1 t]; exact Nat.sub_le_sub_right h3 _
    rw [mul_comm]
    exact h4.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ha))
  refine ⟨F ∅, fun offset y he => ?_⟩
  have bit (j) (hj : j < t*2^ℓ) (w : Finset ℕ) (hw : w ⊆ range j) :
      offset + F (insert j w) ≡ offset + F w + 2^(a+j) [MOD 2^(a+j+1)] := by
    let i : Fin t := ⟨j / 2^ℓ, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hj⟩
    let v : Fin (2^ℓ) := ⟨j % 2^ℓ, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    have he : position i v = j := by
      dsimp only [position, i, v]
      rw [add_comm, mul_comm, Nat.mod_add_div]
    have hn : position i v ∉ w := fun hm => ne_of_lt (mem_range.mp (hw hm)) he
    have ht := (B.edge hg i v w hn).toggle
    rw [he] at ht
    change #(cliques (partGraph (P (insert j w)))) ≡ #(cliques (partGraph (P w))) + _ [MOD _] at ht
    rw [card, card, add_assoc (2^Fintype.card _) (F w)] at ht
    rw [add_assoc offset (F w)]
    exact (Nat.ModEq.add_left_cancel' _ ht).add_left _
  obtain ⟨w, _, hit⟩ := lift_word (fun w => offset + F w) bit y he
  refine ⟨F w, small w, Attaches.of_part (P w) ha ?_ (card w), hit⟩
  rw [Fintype.card_sum, Fintype.card_fin, cardW, add_comm]

/-- A single vertex has one nonempty part. -/
theorem single_part (h : a < m) : Encodes m a (a+1) 1 (2^m) := by
  refine ⟨2^a, fun x y he => ?_⟩
  rcases next_bit (Nat.two_pow_pos _) he with eq | eq
  · exact ⟨_, Nat.pow_le_pow_right (by decide) h.le, Attaches.single h.le, by rwa [pow_succ]⟩
  · refine ⟨_, Nat.pow_le_pow_right (by decide) h, Attaches.single h, ?_⟩
    rw [add_assoc, ← mul_two, ← pow_succ] at eq
    exact eq

/-- The inequality (finite) of the paper suffices. -/
theorem finite_target (h : Encodes m 0 b k (E*2^m)) (hb : b ≤ m) (hm : m < z)
    (small : E*2^m ≤ 2^(z-1)) (room : (z-1)+k+(z-b+2) ≤ n)
    (hn : n < y) (lo : 2^z ≤ y) (hi : y < 2^(z+1)) : y ∈ spectrum n := by
  obtain ⟨c, hc, p, hres⟩ := h.start (2^(z-1)) y
  have hle : 2^(z-1)+c ≤ y := by
    apply le_trans _ lo
    apply (Nat.add_le_add_left (hc.trans small) _).trans
    rw [← mul_two, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hgap : y-(2^(z-1)+c) < 2^(z-1+2) := by
    rw [show z-1+2 = z+1 by omega]
    exact (Nat.sub_le _ _).trans_lt hi
  obtain ⟨l, hl, f⟩ := Attaches.correct (by omega : b ≤ z-1+1) hgap ((Nat.modEq_iff_dvd' hle).mp hres)
  have H := ((p.grow (by omega : m ≤ z-1)).add f).mem
  rw [← add_assoc (2^(z-1)) c, Nat.add_sub_of_le hle] at H
  exact pad (by omega) hn H

private lemma digits_attach {w : ℕ} (h : b+w ≤ m) (hd : d < 2^w) : ∃ k ≤ w, Attaches m k (2^b*d) := by
  induction w generalizing b d with
  | zero => obtain rfl : d = 0 := by simpa using hd
            exact ⟨0, le_rfl, by simpa using Attaches.zero m⟩
  | succ w ih =>
    have ht : d/2 < 2^w := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [← pow_succ]; exact hd)
    obtain ⟨k, hk, at'⟩ := ih (b := b+1) (by omega) ht
    have eq : 2^b*d = 2^(b+1)*(d/2) + 2^b*(d%2) := by
      rw [pow_succ, mul_assoc, ← Nat.mul_add, add_comm (2*(d/2)), Nat.mod_add_div]
    rw [eq]
    rcases (show d%2 = 0 ∨ d%2 = 1 by omega) with h0 | h1
    · exact ⟨k, by omega, by simpa [h0]⟩
    · exact ⟨k+1, by omega, by simpa [h1] using at'.add (Attaches.single (show b ≤ m by omega))⟩

/-- The small construction. -/
theorem small_target (room : 2*z ≤ n) (hn : n < y) (lo : 2^z ≤ y) (hi : y < 2^(z+1)) : y ∈ spectrum n := by
  obtain ⟨k, hk, h⟩ := digits_attach (m := z) (b := 0) (w := z) (d := y-2^z) (by omega) (by rw [pow_succ] at hi; omega)
  have H := h.mem
  rw [pow_zero, one_mul, Nat.add_sub_of_le lo] at H
  exact pad (by omega) hn H

/-! ## Lists of blocks -/

/-- The block (a, ℓ, t, g) fits on m core vertices. The first case is a single vertex that sees a
or a + 1 core vertices. -/
def Fit (m a ℓ t g : ℕ) : Prop :=
  (ℓ = 0 ∧ t = 1 ∧ g = 0 ∧ a+1 ≤ m) ∨
    (ℓ+1 ≤ 2^g ∧ 1 ≤ g ∧ g ≤ a ∧ 1 ≤ t ∧ a+(t+1)*2^ℓ+g-1 ≤ m)

instance : Decidable (Fit m a ℓ t g) := inferInstanceAs (Decidable (_ ∨ _))

lemma Fit.encodes (h : Fit m a ℓ t g) : a+t*2^ℓ ≤ m ∧
    Encodes m a (a+t*2^ℓ) (ℓ+2*g+t) (((1+t)*2^(ℓ+2*g)-1)*2^m) := by
  rcases h with ⟨rfl, rfl, rfl, h⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact ⟨by simpa using h, by simpa using single_part (show a < m from h)⟩
  · refine ⟨?_, block_parts h1 h3 h4 h5⟩
    rw [add_one_mul] at h5
    have := Nat.two_pow_pos ℓ
    omega

/-- Data (ℓ, t, g) for consecutive blocks that start at place a and end below place b. -/
def Chain (m : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → ℕ → Prop
  | a, [], b => a = b
  | a, (ℓ, t, g) :: l, b => Fit m a ℓ t g ∧ Chain m (a+t*2^ℓ) l b

def parts (l : List (ℕ × ℕ × ℕ)) : ℕ := (l.map fun p => (1+p.2.1)*2^(p.1+2*p.2.2)-1).sum
def extra (l : List (ℕ × ℕ × ℕ)) : ℕ := (l.map fun p => p.1+2*p.2.2+p.2.1).sum

lemma Chain.encodes : ∀ {l : List (ℕ × ℕ × ℕ)} {a : ℕ}, Chain m a l b → a ≤ m →
    b ≤ m ∧ Encodes m a b (extra l) (parts l*2^m)
  | [], a, h, ha => by
    obtain rfl : a = b := h
    exact ⟨ha, by simpa [parts, extra] using Encodes.zero m a⟩
  | (ℓ, t, g) :: l, a, h, ha => by
    obtain ⟨h1, h2⟩ := h.1.encodes
    obtain ⟨h3, h4⟩ := Chain.encodes h.2 h1
    exact ⟨h3, by simpa [parts, extra, add_mul] using h2.add h4⟩

/-! ## The planner and the table -/

/-- Blocks from place a on, by the greedy rule of the paper with at least t₀ selectors. -/
def plan (m g t₀ : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | f+1, a =>
    let r := m-a
    if 2*g*(t₀+2) ≤ r then
      let ℓ := Nat.log2 (r/(t₀+2))
      let t := r/2^ℓ-2
      (ℓ, t, g) :: plan m g t₀ f (a+t*2^ℓ)
    else []

/-- The parameters for targets with leading place z. -/
def blocksFor (z : ℕ) : ℕ × List (ℕ × ℕ × ℕ) :=
  let L := (z-1).log2+1
  let u := (L-1).log2+1
  let g := L.log2+1
  let m := z-5*L
  (m, List.replicate g (0, 1, 0) ++ plan m g (L/u) 12 g)

/-- Check the chain and return its last place. -/
def endOf (m : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Option ℕ
  | a, [] => some a
  | a, (ℓ, t, g) :: l => if Fit m a ℓ t g then endOf m (a+t*2^ℓ) l else none

lemma endOf_chain : ∀ {l : List (ℕ × ℕ × ℕ)} {a b : ℕ}, endOf m a l = some b → Chain m a l b
  | [], a, b, h => by obtain rfl := Option.some.inj h; exact rfl
  | (ℓ, t, g) :: l, a, b, h => by
    unfold endOf at h
    split_ifs at h with hf
    exact ⟨hf, endOf_chain h⟩

/-- All conditions for the leading place z. -/
def good (n z : ℕ) : Bool :=
  decide (2*z ≤ n) || (let p := blocksFor z
    match endOf p.1 0 p.2 with
    | none => false
    | some b => decide (p.1 < z ∧ parts p.2*2^p.1 ≤ 2^(z-1) ∧ (z-1)+extra p.2+(z-b+2) ≤ n))

theorem good_target (h : good n z = true) (hn : n < y) (lo : 2^z ≤ y) (hi : y < 2^(z+1)) :
    y ∈ spectrum n := by
  rcases (Bool.or_eq_true ..).mp h with h | h
  · exact small_target (of_decide_eq_true h) hn lo hi
  · simp only at h
    split at h
    · cases h
    · rename_i b hb
      obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
      obtain ⟨h4, h5⟩ := (endOf_chain hb).encodes (Nat.zero_le _)
      exact finite_target h5 h4 h1 h2 h3 hn lo hi

theorem table_row {n e : ℕ} (h : (List.range e).all (good n) = true) :
    ∀ y, n < y → y < 2^e → y ∈ spectrum n := by
  intro y hn hy
  have h0 : y ≠ 0 := by omega
  have hz : Nat.log 2 y < e := Nat.log_lt_of_lt_pow h0 hy
  exact good_target (List.all_eq_true.mp h _ (List.mem_range.mpr hz)) hn (Nat.pow_log_le_self 2 h0)
    (Nat.lt_pow_succ_log_self (by decide) _)

theorem check_512 : (List.range 382).all (good 512) = true := by decide +kernel
theorem check_1024 : (List.range 869).all (good 1024) = true := by decide +kernel
theorem check_1153 : (List.range 997).all (good 1153) = true := by decide +kernel

end CliqueMore
