module

public import Review.BinaryProductProof.GrowWords

@[expose] public section

/-! # The sum over the points outside one representative -/

noncomputable section
namespace SignProjection.Grow.Six

open Finset Spanning
open scoped Classical

/-- What the check of one representative contains. -/
structure Sound (r : Rep) (b k : Fin 6 → ℕ) : Prop where
  bits : ∀ z, r.mask.testBit z = true → z < 32
  pos : 0 < r.size
  le : r.size ≤ 512
  extras : extrasOk r.mask r.extras = true
  dual : Dual r.size r.whole r.basis b k
  others : ∀ z ∈ r.others, r.whole.testBit z = true
  inside : ∀ d ∈ thin (domains r.size r.forms), inside r.whole d = true
  closed : close 0 (thin (domains r.size r.forms)) (zeros r.extras) = r.mask
  moves : movesOk r.mask (zeros r.extras) (thin (domains r.size r.forms)) 32 0 r.moves = true
  col : (r.extras = [] → same (columnRow r.forms) r.col = true) ∧ (r.extras ≠ [] → same [] r.col = true)

theorem sound_of_ok {r : Rep} (bits : ∀ z, r.mask.testBit z = true → z < 32) (ok : r.ok = true) :
    ∃ b k, Sound r b k := by
  simp only [Rep.ok, Rep.okWith, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, allInside_iff, points_iff, Nat.beq_eq] at ok
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ok
  obtain ⟨b, k, D⟩ := dual_of_ok h4
  refine ⟨b, k, bits, h1, h2, h3, D, h5, h6, h7, h8, fun e => ?_, fun e => ?_⟩
  · rw [e] at h9; exact h9
  · cases c : r.extras with
    | nil => exact (e c).elim
    | cons a l => rw [c] at h9; exact h9

namespace Sound

variable {r : Rep} {b k : Fin 6 → ℕ} (S : Sound r b k)
include S

omit S in
/-- The sign patterns with a form. -/
theorem forms_eq : r.forms = (chosen (patterns r.size r.basis r.others) 32).reverse.map fun y => comb y r.basis :=
  formsOf_eq _ _ _

theorem whole_below {z : ℕ} (h : r.whole.testBit z = true) : z < 32 := by
  have : ∀ (l : List (ℕ × ℕ)) (P : ℕ), extrasOk P l = true → (∀ z, P.testBit z = true → z < 32) →
      (spanning P l).testBit z = true → z < 32 := by
    intro l
    induction l with
    | nil => exact fun P _ h1 h2 => h1 z h2
    | cons e l ih =>
      intro P ok h1 h2
      obtain ⟨-, -, h3, h4⟩ := extrasOk_cons.mp ok
      refine ih _ h4 (fun w hw => ?_) h2
      rw [lor_bit, Bool.or_eq_true, dot_bit, decide_eq_true_eq] at hw
      rcases hw with hw | rfl
      · exact h1 w hw
      · exact h3
  exact this _ _ S.extras S.bits h

theorem good_whole {f : Space 6} : Good f (pts r.whole) ↔ ∀ z, r.whole.testBit z = true → IsSign (f ⬝ᵥ pt z) := by
  constructor
  · exact fun h z hz => h _ ((pt_mem (S.whole_below hz)).mpr hz)
  · intro h x hx
    obtain ⟨z, -, hz, rfl⟩ := mem_pts.mp hx
    exact h z hz

theorem level_sign {y z : ℕ} (hz : z < 32) :
    (level 384 (3072-r.size) (3072+r.size) (comb y r.basis)).testBit z = true ↔ IsSign (form r.size r.basis y ⬝ᵥ pt z) := by
  rw [level_bit, form_sign S.pos S.le]
  exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩

omit S in
/-- A test on the domains is a test on the forms. -/
theorem domain_iff {G : ℕ → Prop} (hG : G full) : (∀ d ∈ thin (domains r.size r.forms), G d) ↔
    ∀ y ∈ chosen (patterns r.size r.basis r.others) 32, G (level 384 (3072-r.size) (3072+r.size) (comb y r.basis)) := by
  rw [domains_eq, forms_eq, List.map_map]
  simp only [mem_thin, List.mem_map, List.mem_reverse, Function.comp_apply]
  constructor
  · intro h y hy
    by_cases c : level 384 (3072-r.size) (3072+r.size) (comb y r.basis) = full
    · rw [c]; exact hG
    · exact h _ ⟨⟨y, hy, rfl⟩, c⟩
  · rintro h d ⟨⟨y, hy, rfl⟩, -⟩
    exact h y hy

theorem good_iff {f : Space 6} : Good f (pts r.whole) ↔ ∃ y ∈ chosen (patterns r.size r.basis r.others) 32,
    f = form r.size r.basis y ∨ f = -form r.size r.basis y := by
  rw [S.good_whole]
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := exists_pattern S.dual S.pos fun j => h _ (S.dual.mem j)
    refine ⟨y, mem_chosen.mpr ⟨hy, (patterns_bit _ _).mpr ⟨hy, fun z hz => ?_⟩⟩, e⟩
    rw [accept_bit S.dual, ← form_sign S.pos S.le]
    refine ⟨hy, ?_⟩
    have := h z (S.others z hz)
    rcases e with e | e
    · rwa [e] at this
    · rw [e, neg_dotProduct] at this
      exact isSign_neg.mp this
  · rintro ⟨y, hy, e⟩ z hz
    have := (domain_iff (G := fun d => Six.inside r.whole d = true) (inside_iff.mpr fun w hw => by
      rw [full_bit]; exact decide_eq_true (S.whole_below hw))).mp S.inside y hy
    have := (S.level_sign (S.whole_below hz)).mp (inside_iff.mp this z hz)
    rcases e with rfl | rfl
    · exact this
    · rw [neg_dotProduct]; exact isSign_neg.mpr this

omit S in
theorem mask_whole {z : ℕ} (h : r.mask.testBit z = true) : r.whole.testBit z = true := spanning_sub h

theorem mask_zeros {z : ℕ} (h : r.mask.testBit z = true) : (zeros r.extras).testBit z = true :=
  zeros_mem S.extras (S.bits z h) h

/-- The completion of the set with more points of its span. -/
theorem close_eq {p : ℕ} (hp : ∀ w, p.testBit w = true → (zeros r.extras).testBit w = true) :
    cl (pts (Nat.lor r.mask p)) = pts (close p (thin (domains r.size r.forms)) (zeros r.extras)) := by
  have good : ∀ f, Good f (pts (Nat.lor r.mask p)) ↔ (∀ w, r.mask.testBit w = true → IsSign (f ⬝ᵥ pt w)) ∧
      ∀ w, p.testBit w = true → IsSign (f ⬝ᵥ pt w) := by
    intro f
    constructor
    · intro h
      refine ⟨fun w hw => h _ ((pt_mem (S.bits w hw)).mpr (by rw [lor_bit, hw]; rfl)), fun w hw =>
        h _ ((pt_mem (zeros_below (hp w hw))).mpr (by rw [lor_bit, hw, Bool.or_true]))⟩
    · rintro ⟨h1, h2⟩ x hx
      obtain ⟨z, -, hz, rfl⟩ := mem_pts.mp hx
      rw [lor_bit, Bool.or_eq_true] at hz
      exact hz.elim (h1 z) (h2 z)
  refine half_ext (cl_half _) (pts_half _) fun z hz => ?_
  rw [pt_mem hz, close_bit, domain_iff (G := fun d => Six.inside p d = true → d.testBit z = true)
    fun _ => by rw [full_bit]; exact decide_eq_true hz]
  constructor
  · intro h
    obtain ⟨-, all⟩ := mem_filter.mp h
    refine ⟨zeros_dot.mpr ⟨hz, fun e he => ?_⟩, fun y hy hin => ?_⟩
    · have := dot_span (f := vec 64 (Six.dual e.2)) (g := 0) (P := pts (Nat.lor r.mask p)) (fun x hx => ?_)
        (cl_span (pts_half _) h)
      · rwa [zero_dotProduct] at this
      · obtain ⟨w, -, hw, rfl⟩ := mem_pts.mp hx
        rw [lor_bit, Bool.or_eq_true] at hw
        rw [zero_dotProduct]
        exact (zeros_dot.mp (hw.elim S.mask_zeros (hp w))).2 e he
    · rw [S.level_sign hz]
      refine all _ ((good _).mpr ⟨fun w hw => ?_, fun w hw => ?_⟩)
      · exact S.good_whole.mp (S.good_iff.mpr ⟨y, hy, Or.inl rfl⟩) w (mask_whole hw)
      · exact (S.level_sign (zeros_below (hp w hw))).mp (inside_iff.mp hin w hw)
  · rintro ⟨h0, h⟩
    refine mem_filter.mpr ⟨pt_half z, fun f hf => ?_⟩
    obtain ⟨h1, h2⟩ := (good f).mp hf
    obtain ⟨g, g1, g2⟩ := extras_lift S.extras f
    have gw : Good g (pts r.whole) := S.good_whole.mpr fun w hw => by
      rcases g2 w (S.whole_below hw) hw with c | c
      · rw [g1 w (S.mask_zeros c)]; exact h1 w c
      · exact Or.inl c
    obtain ⟨y, hy, e⟩ := S.good_iff.mp gw
    have at_ : ∀ w, IsSign (g ⬝ᵥ pt w) ↔ IsSign (form r.size r.basis y ⬝ᵥ pt w) := fun w => by
      rcases e with rfl | rfl
      · exact Iff.rfl
      · rw [neg_dotProduct]; exact isSign_neg
    rw [← g1 z h0, at_, ← S.level_sign hz]
    refine h y hy (inside_iff.mpr fun w hw => ?_)
    rw [S.level_sign (zeros_below (hp w hw)), ← at_, g1 w (hp w hw)]
    exact h2 w hw

theorem closed_eq : cl (pts r.mask) = pts r.mask := by
  have := S.close_eq (p := 0) (by simp)
  rw [S.closed] at this
  rwa [show Nat.lor r.mask 0 = r.mask from Nat.or_zero _] at this

/-- The certificate computes the completion with one more point. -/
theorem child_eq {x : ℕ} (hx : x < 32) : cl (insert (pt x) (pts r.mask)) =
    pts (child r.mask (zeros r.extras) (thin (domains r.size r.forms)) x) := by
  rw [child, has_eq]
  cases c : (zeros r.extras).testBit x
  · obtain ⟨n, n1, n2⟩ := extras_out S.extras hx c
    rw [Bool.cond_false, cl_outside (pts_half _) (pt_half x), S.closed_eq, pts_insert hx]
    intro h
    refine n2 ?_
    have := dot_span (f := n) (g := 0) (P := pts r.mask) (fun y hy => ?_) h
    · rwa [zero_dotProduct] at this
    · obtain ⟨z, -, hz, rfl⟩ := mem_pts.mp hy
      rw [zero_dotProduct]; exact n1 z hz
  · rw [Bool.cond_true, pts_insert hx]
    refine S.close_eq fun w hw => ?_
    rw [dot_bit, decide_eq_true_eq] at hw
    exact hw ▸ c

theorem spans_iff : Spans (pts r.mask) ↔ r.extras = [] := by
  constructor
  · intro sp
    cases c : r.extras with
    | nil => rfl
    | cons e l =>
      have ok := S.extras
      rw [c] at ok
      obtain ⟨h1, h2, h3, -⟩ := extrasOk_cons.mp ok
      have := dot_span (f := vec 64 (Six.dual e.2)) (g := 0) (P := pts r.mask) (fun y hy => ?_)
        (x := pt e.1) (by rw [spanP, show _ = _ from sp]; trivial)
      · rw [zero_dotProduct] at this
        rw [zero_level.mpr ⟨h3, this⟩] at h2
        exact absurd h2 (by decide)
      · obtain ⟨z, -, hz, rfl⟩ := mem_pts.mp hy
        rw [zero_dotProduct]; exact (zero_level.mp (h1 z hz)).2
  · intro e
    have w : r.whole = r.mask := by rw [Rep.whole, e]; rfl
    by_contra no
    obtain ⟨x, hx⟩ : ∃ x, x ∉ spanP (pts r.mask) := by
      by_contra all
      exact no (eq_top_iff.mpr fun x _ => by by_contra h; exact all ⟨x, h⟩)
    obtain ⟨g, g1, g2⟩ := exists_separate hx
    have zero : g = 0 := by
      rw [expand S.dual S.pos g]
      refine sum_eq_zero fun j _ => ?_
      rw [g1 _ (Submodule.subset_span ((pt_mem (S.dual.below j)).mpr (w ▸ S.dual.mem j))), zero_smul]
    rw [zero, zero_dotProduct] at g2
    exact zero_ne_one g2

/-- The points outside, with the representatives of the new completions. -/
theorem moves_sum {K : Type*} [CommRing K] {w : Finset (Space 6) → K} (hw : Invariant w) :
    (∀ v ∈ r.moves, target v < 1547) ∧ ∑ x ∈ half 6 \ pts r.mask, w (cl (insert x (pts r.mask))) =
      (r.moves.map fun v => w (pts (maskOf (target v)))).sum := by
  have key : ∀ n x (M : List ℕ), x + n ≤ 32 →
      movesOk r.mask (zeros r.extras) (thin (domains r.size r.forms)) n x M = true →
      (∀ v ∈ M, target v < 1547) ∧ (∑ i ∈ range n, if r.mask.testBit (x+i) = true then 0 else
        w (cl (insert (pt (x+i)) (pts r.mask)))) = (M.map fun v => w (pts (maskOf (target v)))).sum := by
    intro n
    induction n with
    | zero =>
      intro x M _ h
      have : M = [] := List.isEmpty_iff.mp h
      subst this; simp
    | succ n ih =>
      intro x M hx h
      rw [sum_range_succ', add_zero]
      have shift : ∀ i, x+(i+1) = x.succ+i := fun i => by omega
      simp only [shift]
      cases c : r.mask.testBit x
      · cases M with
        | nil =>
          change (cond (has r.mask x) _ false) = true at h
          rw [has_eq, c] at h; exact absurd h (by simp)
        | cons v M =>
          change (cond (has r.mask x) _ (Nat.beq (word 12 (Nat.shiftRight v 11) (maskOf (target v)))
            (child r.mask (zeros r.extras) (thin (domains r.size r.forms)) x) && (Nat.blt (target v) 1547 &&
              movesOk r.mask (zeros r.extras) (thin (domains r.size r.forms)) n x.succ M))) = true at h
          rw [has_eq, c, Bool.cond_false, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
          obtain ⟨h1, h2⟩ := ih x.succ M (by omega) h.2.2
          rw [h2, List.map_cons, List.sum_cons, List.forall_mem_cons, S.child_eq (by omega), ← h.1,
            hw _ _ (pts_half _) (pts_half _) (word_orbit 12 (Nat.shiftRight v 11) (maskOf (target v)))]
          exact ⟨⟨h.2.1, h1⟩, by simp [add_comm]⟩
      · have h' : movesOk r.mask (zeros r.extras) (thin (domains r.size r.forms)) n x.succ M = true := by
          change (cond (has r.mask x) (movesOk r.mask (zeros r.extras) (thin (domains r.size r.forms)) n x.succ M) _) = true at h
          rwa [has_eq, c] at h
        obtain ⟨h1, h2⟩ := ih x.succ M (by omega) h'
        rw [h2]
        exact ⟨h1, by simp⟩
  obtain ⟨h1, h2⟩ := key 32 0 r.moves (by norm_num) S.moves
  refine ⟨h1, ?_⟩
  rw [← h2, sum_outside_range]
  simp only [zero_add]

/-- The number of points outside. -/
theorem moves_length : #(pts r.mask) + r.moves.length = 32 := by
  have h := (S.moves_sum (K := ℤ) (w := fun _ => 1) fun _ _ _ _ _ => rfl).2
  rw [sum_const, List.map_const', List.sum_replicate, card_sdiff_of_subset (pts_half _)] at h
  have c : #(half 6) = 32 := by
    have e : half 6 = (range 32).image pt := by
      ext x
      constructor
      · intro hx
        obtain ⟨z, hz, rfl⟩ := exists_pt hx
        exact mem_image_of_mem _ (mem_range.mpr hz)
      · intro hx
        obtain ⟨z, -, rfl⟩ := mem_image.mp hx
        exact pt_half z
    rw [e, card_image_of_injOn fun z hz w hw => pt_inj (mem_range.mp hz) (mem_range.mp hw), card_range]
  have le := card_le_card (pts_half r.mask)
  rw [c] at h le
  simp only [nsmul_eq_mul, mul_one] at h
  have : 32 - #(pts r.mask) = r.moves.length := by exact_mod_cast h
  omega

end Sound

end SignProjection.Grow.Six
