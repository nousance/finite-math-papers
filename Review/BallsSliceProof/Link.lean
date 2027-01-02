module

public import Review.BallsSliceProof.Compare
public import Review.BallsGroupsProof.Profile

@[expose] public section

/-! # The environment of a table and the words on the participating rows -/

set_option linter.unusedSectionVars false
noncomputable section
namespace BallsSlice
open Finset MeasureTheory
open BallsNormal (lam chi lam_pos lam_ge lam_sum res coef Nonaffine gauss)
open BallsGroup (Table env Same total Grouped rowsOf Alike W M Frequent places)
open BallsStrip (tables)
open scoped Classical

variable {n d h : ℕ} {G : Type} [Fintype G] {ρ : Fin n → Option G} {F : Finset G} {p : ℝ} {f : ℕ → ℝ}

/-- The participating rows, as a type without instances of its own. -/
def Row (ρ : Fin n → Option G) (F : Finset G) : Type := {k : Fin n // k ∈ rowsOf ρ F}
instance : Fintype (Row ρ F) := inferInstanceAs (Fintype {k : Fin n // k ∈ rowsOf ρ F})
def Lab (G : Type) : Type := Option G
def lab (o : Option G) : Lab G := o
lemma lab_eq {o o' : Option G} : lab o = lab o' ↔ o = o' := Iff.rfl
def row : Row ρ F ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
def mk (k : Fin n) (h : k ∈ rowsOf ρ F) : Row ρ F := ⟨k, h⟩
lemma row_mk (k : Fin n) (h : k ∈ rowsOf ρ F) : row (mk k h) = k := rfl
lemma row_mem (k : Row ρ F) : row k ∈ rowsOf ρ F := Subtype.prop k
lemma mk_row (k : Row ρ F) (h : row k ∈ rowsOf ρ F) : mk (row k) h = k := rfl
def grp (ρ : Fin n → Option G) (F : Finset G) (k : Row ρ F) : Lab G := lab (ρ (row k))
def read (ρ : Fin n → Option G) (F : Finset G) (X : Table n) (j : Fin n) : Finset (Row ρ F) := {k | X (row k) j = true}
def up (J : Finset (Row ρ F)) : Finset (Fin n) := J.map row

lemma mem_rows {k : Fin n} : k ∈ rowsOf ρ F ↔ ∃ g ∈ F, ρ k = some g := by unfold rowsOf; simp
lemma mem_read {X : Table n} {j : Fin n} {k : Row ρ F} : k ∈ read ρ F X j ↔ X (row k) j = true := by simp [read]

lemma up_filter (J : Finset (Row ρ F)) {P : Fin n → Prop} {Q : Row ρ F → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ k, Q k ↔ P (row k)) :
    #{k ∈ up J | P k} = #{k ∈ J | Q k} := by
  unfold up; rw [filter_map, card_map]; congr 1; exact filter_congr fun k _ => (h k).symm

/-- Counting rows with a property that only participating rows have. -/
lemma count_row {P : Fin n → Prop} {Q : Row ρ F → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ k, Q k ↔ P (row k)) (hP : ∀ k, P k → k ∈ rowsOf ρ F) :
    #{k | Q k} = #{k | P k} := by
  rw [← card_map row]
  congr 1; ext i
  simp only [Finset.mem_map, mem_filter, mem_univ, true_and, h]
  exact ⟨by rintro ⟨k, a, rfl⟩; exact a, fun a => ⟨mk i (hP i a), a, rfl⟩⟩

lemma up_group (J : Finset (Row ρ F)) (o : Option G) [DecidablePred fun k => ρ k = o] : #{k ∈ up J | ρ k = o} = #{k ∈ J | grp ρ F k = lab o} :=
  up_filter J (P := fun k => ρ k = o) (Q := fun k => grp ρ F k = lab o) fun k => lab_eq

lemma up_alike {I J : Finset (Row ρ F)} : Alike ρ (up I) (up J) ↔ Like (grp ρ F) I J := by
  constructor
  · intro h o
    have e := h (show Option G from o)
    rw [up_group, up_group] at e; exact e
  · intro h o; rw [up_group, up_group]; exact h (lab o)

lemma up_inj : Function.Injective (up (ρ := ρ) (F := F)) := map_injective _

lemma up_of {I : Finset (Fin n)} (hI : I ⊆ rowsOf ρ F) : ∃ I' : Finset (Row ρ F), up I' = I :=
  ⟨univ.filter fun k => row k ∈ I, by
    ext i; unfold up; simp only [Finset.mem_map, mem_filter, mem_univ, true_and]
    exact ⟨by rintro ⟨k, a, rfl⟩; exact a, fun a => ⟨mk i (hI a), a, rfl⟩⟩⟩

lemma total_read (X : Table n) {g : G} (hg : g ∈ F) (j : Fin n) : total ρ X g j = #{k ∈ read ρ F X j | grp ρ F k = lab (some g)} := by
  unfold total
  refine (count_row (ρ := ρ) (F := F) (P := fun i => ρ i = some g ∧ X i j = true) (Q := fun k => k ∈ read ρ F X j ∧ grp ρ F k = lab (some g))
    (fun k => ?_) fun k hk => mem_rows.2 ⟨g, hg, hk.1⟩).symm.trans ?_
  · rw [mem_read]; exact and_comm
  · congr 1; ext k; simp

lemma read_like {X Y : Table n} (s : Same ρ X Y) (j : Fin n) : Like (grp ρ F) (read ρ F X j) (read ρ F Y j) := by
  intro o
  by_cases h : ∃ g ∈ F, o = lab (some g)
  · obtain ⟨g, hg, rfl⟩ := h
    rw [← total_read X hg, ← total_read Y hg, s.2]
  · have : ∀ Z : Finset (Row ρ F), #{k ∈ Z | grp ρ F k = o} = 0 := fun Z => by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro k _ hk
      obtain ⟨g, hg, e⟩ := mem_rows.1 (row_mem k)
      exact h ⟨g, hg, by rw [← hk]; exact e⟩
    rw [this, this]

lemma env_iff {X₀ : Table n} (h₀ : X₀ ∈ tables n d) {X : Table n} : X ∈ env ρ d X₀ ↔ (∀ i, #{j | X i j = true} = d) ∧ Same ρ X₀ X := by
  unfold env
  simp only [mem_filter]
  refine ⟨fun h => ⟨(mem_filter.1 h.1).2.1, h.2⟩, fun h => ⟨mem_filter.2 ⟨mem_univ _, h.1, fun j => ?_⟩, h.2⟩⟩
  rw [← (mem_filter.1 h₀).2.2 j]
  rw [card_eq_sum_card_fiberwise (f := ρ) (t := univ) fun _ _ => mem_coe.2 (mem_univ _),
    card_eq_sum_card_fiberwise (s := {i | X₀ i j = true}) (f := ρ) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
  refine sum_congr rfl fun o _ => ?_
  rcases o with _ | g
  · congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
    exact and_congr_left fun hi => by rw [h.2.1 i hi]
  · have := h.2.2 g j
    unfold total at this
    simp only [filter_filter]; simpa only [and_comm] using this.symm

/-- Replace the participating rows. -/
def put (X : Table n) (y : Fin n → Finset (Row ρ F)) : Table n := fun k j => if h : k ∈ rowsOf ρ F then decide (mk k h ∈ y j) else X k j

lemma read_put (X : Table n) (y : Fin n → Finset (Row ρ F)) : read ρ F (put X y) = y := by
  funext j; ext k; rw [mem_read]; unfold put; rw [dite_eq_left (row_mem k), mk_row]; simp

lemma put_put (X : Table n) (y y' : Fin n → Finset (Row ρ F)) : put (put X y) y' = put X y' := by
  funext k j; unfold put; split_ifs <;> rfl

lemma put_read (X : Table n) : put X (read ρ F X) = X := by
  funext k j; unfold put; split_ifs with h
  · simp [mem_read, row_mk]
  · rfl

lemma read_fam {X₀ X : Table n} (h₀ : X₀ ∈ tables n d) (hX : X ∈ env ρ d X₀) : read ρ F X ∈ fam (grp ρ F) d (read ρ F X₀) := by
  obtain ⟨a, b⟩ := (env_iff h₀).1 hX
  exact mem_filter.2 ⟨mem_univ _, fun j => read_like b j, fun k => by simp only [mem_read]; exact a (row k)⟩

lemma put_env {X₀ X : Table n} (h₀ : X₀ ∈ tables n d) (hX : X ∈ env ρ d X₀) {y : Fin n → Finset (Row ρ F)}
    (hy : y ∈ fam (grp ρ F) d (read ρ F X₀)) : put X y ∈ env ρ d X₀ := by
  obtain ⟨a, b⟩ := (env_iff h₀).1 hX
  obtain ⟨y1, y2⟩ := (mem_filter.1 hy).2
  refine (env_iff h₀).2 ⟨fun k => ?_, fun k hk => ?_, fun g j => ?_⟩
  · by_cases h : k ∈ rowsOf ρ F
    · rw [← y2 (mk k h)]; congr 1; ext j; simp [put, h]
    · rw [← a k]; congr 1; ext j; simp [put, h]
  · have : k ∉ rowsOf ρ F := fun h => by obtain ⟨g, _, e⟩ := mem_rows.1 h; rw [hk] at e; simp at e
    rw [b.1 k hk]; funext j; simp [put, this]
  · by_cases hg : g ∈ F
    · rw [total_read _ hg, total_read _ hg, read_put, y1 j]
    · rw [b.2 g j]; unfold total; congr 1; ext k
      simp only [mem_filter, mem_univ, true_and]
      refine and_congr_right fun hk => ?_
      have : k ∉ rowsOf ρ F := fun h => by obtain ⟨g', hg', e⟩ := mem_rows.1 h; rw [hk] at e; exact hg (Option.some.inj e ▸ hg')
      simp [put, this]

/-- The words on the participating rows are uniform on their family. -/
theorem env_ratio {X₀ : Table n} (h₀ : X₀ ∈ tables n d) (E : (Fin n → Finset (Row ρ F)) → Prop) :
    (#{X ∈ env ρ d X₀ | E (read ρ F X)} : ℝ) / #(env ρ d X₀) = (#{y ∈ fam (grp ρ F) d (read ρ F X₀) | E y} : ℝ) / #(fam (grp ρ F) d (read ρ F X₀)) := by
  have self : X₀ ∈ env ρ d X₀ := mem_filter.2 ⟨h₀, (⟨fun _ _ => rfl, fun _ _ => rfl⟩ : Same ρ X₀ X₀)⟩
  set N := #{X ∈ env ρ d X₀ | read ρ F X = read ρ F X₀} with hN
  have fib : ∀ y ∈ fam (grp ρ F) d (read ρ F X₀), #{X ∈ env ρ d X₀ | read ρ F X = y} = N := by
    intro y hy
    refine card_nbij' (fun X => put X (read ρ F X₀)) (fun X => put X y) ?_ ?_ ?_ ?_
    · intro X hX
      obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hX)
      exact mem_coe.2 (mem_filter.2 ⟨put_env h₀ a (read_fam h₀ self), read_put _ _⟩)
    · intro X hX
      obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hX)
      exact mem_coe.2 (mem_filter.2 ⟨put_env h₀ a hy, read_put _ _⟩)
    · intro X hX
      obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hX)
      change put (put X _) y = X; rw [put_put, ← b, put_read]
    · intro X hX
      obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hX)
      change put (put X _) _ = X; rw [put_put, ← b, put_read]
  have N0 : (0 : ℝ) < N := by exact Nat.cast_pos.2 (card_pos.2 ⟨X₀, mem_filter.2 ⟨self, rfl⟩⟩)
  have key : ∀ E : (Fin n → Finset (Row ρ F)) → Prop, (#{X ∈ env ρ d X₀ | E (read ρ F X)} : ℝ) = #{y ∈ fam (grp ρ F) d (read ρ F X₀) | E y} * N := by
    intro E
    have : #{X ∈ env ρ d X₀ | E (read ρ F X)} = #{y ∈ fam (grp ρ F) d (read ρ F X₀) | E y} * N := by
      rw [card_eq_sum_card_fiberwise (f := read ρ F) (t := {y ∈ fam (grp ρ F) d (read ρ F X₀) | E y})]
      · rw [← smul_eq_mul, ← sum_const]
        refine sum_congr rfl fun y hy => ?_
        obtain ⟨a, b⟩ := mem_filter.1 hy
        rw [← fib y a, filter_filter]
        congr 1; ext X; simp only [mem_filter]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by rw [h.2]; exact b, h.2⟩⟩
      · intro X hX
        obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hX)
        exact mem_coe.2 (mem_filter.2 ⟨read_fam h₀ a, b⟩)
    exact_mod_cast this
  have t := key fun _ => True
  simp only [filter_true] at t
  rw [key E, t, mul_div_mul_right _ _ N0.ne']

lemma W_read (X : Table n) (I : Finset (Row ρ F)) : W h p f X (up I) = ∑ j, cell h p f I (read ρ F X j) := by
  unfold W cell
  refine sum_congr rfl fun j _ => ?_
  have e : #{k ∈ up I | X k j = true} = #(I ∩ read ρ F X j) := by
    rw [up_filter I (P := fun k => X k j = true) (Q := fun k => X (row k) j = true) fun k => Iff.rfl]
    congr 1; ext k; simp [mem_read]
  rw [e]

lemma M_read (X : Table n) (I : Finset (Row ρ F)) : M h p f ρ X (up I) = ∑ j, psi h p f (grp ρ F) I (read ρ F X j) := by
  have b : ∀ g : Finset (Fin n) → ℝ, ∑ J with Alike ρ (up I) J, g J = ∑ J with Like (grp ρ F) I J, g (up J) := by
    intro g
    symm
    refine sum_bij (fun J _ => up J) (fun J hJ => ?_) (fun _ _ _ _ e => up_inj e) (fun J hJ => ?_) fun _ _ => rfl
    · exact mem_filter.2 ⟨mem_univ _, up_alike.2 (mem_filter.1 hJ).2⟩
    · have hJ := (mem_filter.1 hJ).2
      obtain ⟨J', rfl⟩ := up_of (ρ := ρ) (F := F) (I := J) fun k hk => by
        obtain ⟨-, i, hi, e⟩ := mem_filter.1 (BallsGroup.alike_zone hJ hk)
        obtain ⟨i', -, rfl⟩ := Finset.mem_map.1 hi
        obtain ⟨g, hg, e'⟩ := mem_rows.1 (row_mem i')
        exact mem_rows.2 ⟨g, hg, by rw [e]; exact e'⟩
      exact ⟨J', mem_filter.2 ⟨mem_univ _, up_alike.1 hJ⟩, rfl⟩
  have c : (#{J | Alike ρ (up I) J} : ℝ) = #{J | Like (grp ρ F) I J} := by
    have := b fun _ => 1
    simpa using this
  unfold M psi
  rw [c, b, ← sum_div]; congr 1
  simp only [W_read]
  exact sum_comm

lemma grp_size (k : Row ρ F) : ∃ g ∈ F, ρ (row k) = some g ∧ size (grp ρ F) k = BallsGroup.size ρ g := by
  obtain ⟨g, hg, e⟩ := mem_rows.1 (row_mem k)
  refine ⟨g, hg, e, ?_⟩
  unfold size BallsGroup.size
  refine count_row (P := fun i => ρ i = some g) (Q := fun i => grp ρ F i = grp ρ F k) (fun i => ?_) fun i hi => mem_rows.2 ⟨g, hg, hi⟩
  unfold grp; rw [lab_eq, e]

lemma many_lam {S Γ : Type} [Fintype S] (r : S → Γ) (x : Finset S) : (many r x : ℝ) * lam p x = ∑ y with Like r x y, lam p y := by
  rw [sum_congr rfl fun y hy => by rw [BallsNormal.lam_eq, like_card (mem_filter.1 hy).2, ← BallsNormal.lam_eq], sum_const, nsmul_eq_mul]; rfl

/-- The frequency test in terms of words. -/
theorem freq_read {X₀ : Table n} (hF : #F ≤ 2 * h) (ft : Frequent h p ρ X₀) (x : Finset (Row ρ F)) :
    |(#{j | Like (grp ρ F) (read ρ F X₀ j) x} : ℝ) / n - many (grp ρ F) x * lam p x| ≤ (n : ℝ) ^ (-(1 / 8) : ℝ) := by
  let t : G → ℕ := fun g => #{k ∈ x | grp ρ F k = lab (some g)}
  have like : ∀ y : Finset (Row ρ F), Like (grp ρ F) y x ↔ ∀ g ∈ F, #{k ∈ y | grp ρ F k = lab (some g)} = t g := by
    intro y
    refine ⟨fun h g _ => h _, fun h o => ?_⟩
    by_cases ho : ∃ g ∈ F, o = lab (some g)
    · obtain ⟨g, hg, rfl⟩ := ho; exact h g hg
    · have : ∀ Z : Finset (Row ρ F), #{k ∈ Z | grp ρ F k = o} = 0 := fun Z => by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro k _ hk
        obtain ⟨g, hg, e⟩ := mem_rows.1 (row_mem k)
        exact ho ⟨g, hg, by rw [← hk]; exact e⟩
      rw [this, this]
  have a : #{j | Like (grp ρ F) (read ρ F X₀ j) x} = #{j | ∀ g ∈ F, total ρ X₀ g j = t g} := by
    congr 1; ext j; simp only [mem_filter, mem_univ, true_and, like]
    exact forall_congr' fun g => forall_congr' fun hg => by rw [total_read X₀ hg]
  have b : (many (grp ρ F) x : ℝ) * lam p x = ∏ g ∈ F, ((BallsGroup.size ρ g).choose (t g) : ℝ) * p ^ t g * (1 - p) ^ (BallsGroup.size ρ g - t g) := by
    have mem : ∀ k : Row ρ F, ∃ g : F, ρ (row k) = some g.1 := fun k => by obtain ⟨g, hg, e⟩ := mem_rows.1 (row_mem k); exact ⟨⟨g, hg⟩, e⟩
    choose r hr using mem
    have rr : ∀ (k : Row ρ F) (g : F), r k = g ↔ grp ρ F k = lab (some g.1) := fun i g => by
      unfold grp; rw [lab_eq, hr i]; exact ⟨fun h => by rw [h], fun h => Subtype.ext (Option.some.inj h)⟩
    have pp := BallsGroup.pattern_prob r (fun g : F => t g) p (fun g => BallsGroup.size ρ g) (fun g => by
      unfold BallsGroup.size
      rw [Fintype.card_subtype]
      refine count_row (P := fun i => ρ i = some g.1) (Q := fun i => r i = g) (fun i => ?_) fun i hi => mem_rows.2 ⟨g.1, g.2, hi⟩
      rw [rr]; exact lab_eq)
    rw [← prod_coe_sort F, ← pp, many_lam]
    symm
    refine sum_bij' (fun (w : Row ρ F → Bool) _ => univ.filter fun k => w k = true) (fun y _ k => decide (k ∈ y)) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      have hw := (mem_filter.1 hw).2
      refine mem_filter.2 ⟨mem_univ _, Like.symm ((like _).2 fun g hg => ?_)⟩
      rw [← hw ⟨g, hg⟩, filter_filter]; congr 1; ext k; simp [rr, and_comm]
    · intro y hy
      have hy := (like y).1 (mem_filter.1 hy).2.symm
      refine mem_filter.2 ⟨mem_univ _, fun g => ?_⟩
      rw [← hy g.1 g.2]; congr 1; ext k; simp [rr, and_comm]
    · intro w _; funext k; simp
    · intro y _; ext k; simp
    · intro w _; unfold BallsGroup.word lam; simp
  rw [a, b]
  exact ft F hF t

end BallsSlice
