module

public import Review.BinaryProductProof.FrontTableSides
public import Review.BinaryProductProof.FrontApex

@[expose] public section

/-! # The table of a configuration with sizes in `F_m`

If there is a triangle and the sizes are a pair in `F_m`, then the configuration has the table of a
threshold graph. The proof is by induction. If the graph of the triangle has an isolated vertex,
one point is an apex and is taken away. Otherwise points and functions are exchanged. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

variable {m : ℕ} {X : Type} {Φ : Set (X → ℝ)}

/-- With an apex, half of the functions are left without it. -/
theorem trace_half [Finite X] (c : Config m Φ) {r : X} (a : Apex Φ r)
    (complete : ∀ g ∈ Submodule.span ℝ Φ, (∀ x, g x = 0 ∨ g x = 1) → g ∈ Φ) :
    Φ.ncard = 2 * (trace Φ {x | x ≠ r}).ncard := by
  rw [c.half r]
  congr 1
  let R : (X → ℝ) → {x | x ≠ r} → ℝ := fun g x => g x.val
  have eq : trace Φ {x | x ≠ r} = R '' {φ | φ ∈ Φ ∧ φ r = 0} := by
    apply Subset.antisymm
    · rintro _ ⟨g, hg, rfl⟩
      rcases c.bin g hg r with h | h
      · exact ⟨g, ⟨hg, h⟩, rfl⟩
      · have off : ∀ x, x ≠ r → (g - Pi.single r 1 : X → ℝ) x = g x := fun x hx => by
          simp [Pi.single_eq_of_ne hx]
        refine ⟨g - Pi.single r 1, ⟨complete _ (sub_mem (Submodule.subset_span hg) a) fun x => ?_,
          by simp [h]⟩, funext fun x => off x.val x.property⟩
        by_cases hx : x = r
        · subst hx; simp [h]
        · rw [off x hx]; exact c.bin g hg x
    · exact image_mono fun g hg => hg.1
  rw [eq]
  refine (InjOn.ncard_image fun g hg h hh e => funext fun x => ?_).symm
  by_cases hx : x = r
  · rw [hx, hg.2, hh.2]
  · exact congrFun e ⟨x, hx⟩

/-- The step for a graph with an isolated vertex. -/
theorem table_isolated [Fintype X] {Φ : Set (X → ℝ)}
    (ih : ∀ {Y : Type} [Fintype Y] {Ψ : Set (Y → ℝ)}, Config m Ψ →
      ∀ {ψ : Fin m → Y → ℝ}, Flag Ψ ψ → ∀ {b : ℕ}, Ψ.ncard = 2*b →
      (Fintype.card Y, b) ∈ front m → ∃ G : SimpleGraph (Fin m), Threshold G ∧ IsTable Ψ G)
    (c : Config (m+1) Φ) {φ : Fin (m+1) → X → ℝ} (f : Flag Φ φ) {b : ℕ} (hb : Φ.ncard = 2*b)
    (h : (Fintype.card X, b) ∈ front (m+1)) (iso : Isolated (graph (lex (m+1)) φ)) :
    ∃ G : SimpleGraph (Fin (m+1)), Threshold G ∧ IsTable Φ G := by
  have t := c.tight f hb h
  obtain ⟨r, a⟩ := t.apex f iso
  have complete : ∀ g ∈ Submodule.span ℝ Φ, (∀ x, g x = 0 ∨ g x = 1) → g ∈ Φ :=
    fun g hg bin => (t.tight φ f).complete c f hg bin
  have c' := c.remove_config a
  obtain ⟨ψ, f'⟩ := c.remove f a
  obtain ⟨b', hb', below⟩ := c'.below f'
  have half := trace_half c a complete
  have points : Fintype.card X = Fintype.card {x | x ≠ r} + 1 := by
    have : Fintype.card {x | x ≠ r} = Fintype.card X - 1 := by
      change Fintype.card {x // ¬ x = r} = _
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have pos : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨r⟩
    omega
  -- the sizes without the apex are a pair in `F_m`
  have mem : (Fintype.card {x | x ≠ r}, b') ∈ front m := by
    obtain ⟨⟨u, v⟩, huv, le⟩ := below
    have l1 : Fintype.card {x | x ≠ r} ≤ u := le.1
    have l2 : b' ≤ v := le.2
    have := antichain h (q := (u+1, 2*v))
      ⟨by change _ ≤ u + 1; omega, by change b ≤ 2*v; omega⟩ (Below.succ ⟨_, huv, le_rfl⟩)
    obtain ⟨e1, e2⟩ := Prod.mk.inj this
    have e1 : Fintype.card {x | x ≠ r} = u := by omega
    have e2 : b' = v := by omega
    rw [e1, e2]; exact huv
  obtain ⟨H, th, table⟩ := ih c' f' hb' mem
  exact ⟨apart H, apart_threshold th, table.apart a c.bin complete⟩

/-- Proposition 22. -/
theorem Config.table [Fintype X] (c : Config m Φ) {φ : Fin m → X → ℝ} (f : Flag Φ φ) {b : ℕ}
    (hb : Φ.ncard = 2*b) (h : (Fintype.card X, b) ∈ front m) :
    ∃ G : SimpleGraph (Fin m), Threshold G ∧ IsTable Φ G := by
  induction m generalizing X b with
  | zero =>
    -- one point and two functions
    have one : Fintype.card X = 1 := (Prod.mk.inj (show (Fintype.card X, b) = (1, 1) from h)).1
    obtain ⟨p, hp⟩ := Fintype.card_eq_one_iff.1 one
    refine ⟨⊥, ⟨Fintype.equivFin (Fin 0), ∅, fun v => v.elim0⟩, ?_⟩
    have none : ∀ K : Finset (Fin 0), K = ∅ := fun K => Finset.eq_empty_of_isEmpty K
    let e : X ≃ {K : Finset (Fin 0) // (⊥ : SimpleGraph (Fin 0)).IsClique (K : Set (Fin 0))} :=
      Equiv.ofBijective (fun _ => ⟨∅, by simp⟩) ⟨fun x y _ => (hp x).trans (hp y).symm,
        fun K => ⟨p, Subtype.ext (none K.val).symm⟩⟩
    refine ⟨e, fun _ => 1, fun _ => .inl rfl, fun g => ⟨fun hg => ?_, ?_⟩⟩
    · refine ⟨∅, 1 - 2 * g p, by simp, ?_, fun x => ?_⟩
      · rcases c.bin g hg p with h | h <;> rw [h] <;> norm_num
      · rw [hp x, none (e p).val]; simp
    · rintro ⟨I, s, -, hs, value⟩
      have value : ∀ x, 1 - 2 * g x = s := fun x => by
        have := value x
        rw [none I, none (e x).val] at this
        simpa using this
      rcases hs with rfl | rfl
      · have : g = 0 := funext fun x => by have := value x; simp only [Pi.zero_apply]; linarith
        rw [this]; exact c.zero
      · have : g = 1 := funext fun x => by have := value x; simp only [Pi.one_apply]; linarith
        rw [this]; exact c.one
  | succ m ih =>
    by_cases iso : Isolated (graph (lex (m+1)) φ)
    · exact table_isolated (fun c _ f _ hb h => ih c f hb h) c f hb h iso
    · obtain ⟨mem, p, q, hp, low, diag⟩ := f
      have fin : (At Φ p).Finite := c.finite.subset fun φ h => h.1
      let _ : Fintype (At Φ p) := fin.fintype
      have card : Fintype.card (At Φ p) = b := by
        have := c.half p
        rw [hb, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at this
        exact (Nat.eq_of_mul_eq_mul_left two_pos this).symm
      obtain ⟨H, th, table⟩ := table_isolated (fun c _ f _ hb h => ih c f hb h)
        (dual_config c mem hp low diag) (dual_flag c mem hp low diag) (dual_ncard c p)
        (by rw [card]; exact front_swap h)
        (dual_isolated c mem hp low diag hb h (Nat.succ_pos m) iso)
      exact ⟨Hᶜ, threshold_compl th, table.transpose c p⟩

end SignProjection.Front
