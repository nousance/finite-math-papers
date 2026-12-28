module

public import Review.CliqueWindowProof.Short
public import Review.CliqueWindowProof.SearchFour
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-! # The value 507 needs five points in a window of width nine

The search of `SearchDefs` misses no frame. -/

noncomputable section
namespace CliqueTopology
namespace Windows

open Finset

/-! ## Packed numbers -/

theorem land_step {a c : ℕ} (x y : ℕ) (ha : a < 4096) (hc : c < 4096) :
    (a + 4096*x) &&& (c + 4096*y) = (a &&& c) + 4096*(x &&& y) := by
  have h1 := Nat.and_mod_two_pow (a := a + 4096*x) (b := c + 4096*y) (n := 12)
  have h2 := Nat.and_div_two_pow (a := a + 4096*x) (b := c + 4096*y) (n := 12)
  rw [show 2^12 = 4096 from rfl] at h1 h2
  rw [show (a + 4096*x) % 4096 = a by omega, show (c + 4096*y) % 4096 = c by omega] at h1
  rw [show (a + 4096*x) / 4096 = x by omega, show (c + 4096*y) / 4096 = y by omega] at h2
  rw [← h1, ← h2]
  exact (Nat.mod_add_div _ _).symm

variable {ι : Type}

theorem pack_congr {l : List ι} {f g : ι → ℕ} (h : ∀ I ∈ l, f I = g I) : pack l f = pack l g := by
  induction l with
  | nil => rfl
  | cons I l ih =>
    rw [pack, pack, h I List.mem_cons_self, ih fun J hJ => h J (List.mem_cons_of_mem _ hJ)]

theorem pack_land {l : List ι} {f g : ι → ℕ} (hf : ∀ I ∈ l, f I < 4096) (hg : ∀ I, g I < 4096) :
    pack l f &&& pack l g = pack l fun I => f I &&& g I := by
  induction l with
  | nil => exact Nat.and_zero 0
  | cons I l ih =>
    rw [pack, pack, pack, land_step _ _ (hf I List.mem_cons_self) (hg I),
      ih fun J hJ => hf J (List.mem_cons_of_mem _ hJ)]

theorem pack_mask {l : List ι} {f : ι → ℕ} (hf : ∀ I ∈ l, f I < 4096) (b : ι → Bool) :
    (pack l f &&& pack l fun I => if b I then 4095 else 0) = pack l fun I => if b I then f I else 0 := by
  rw [pack_land hf fun I => by split <;> omega]
  refine pack_congr fun I hI => ?_
  split
  · exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 12) (hf I hI)
  · exact Nat.and_zero _

theorem pack_add (l : List ι) (f g : ι → ℕ) : pack l f + pack l g = pack l fun I => f I + g I := by
  induction l with
  | nil => rfl
  | cons I l ih =>
    rw [pack, pack, pack, ← ih]
    ring

theorem pack_sum (l : List ι) (f : ι → ℕ) : pack l f % 4095 = (l.map f).sum % 4095 := by
  induction l with
  | nil => rfl
  | cons I l ih =>
    rw [pack, List.map_cons, List.sum_cons]
    omega

theorem units_eq : units = pack (List.replicate 20 ()) fun _ => 1 := by decide +kernel

theorem pack_even {l : List ι} {f : ι → ℕ} (hf : ∀ I ∈ l, f I < 4096) {n : ℕ} (hn : l.length ≤ n)
    (h : (pack l f &&& pack (List.replicate n ()) fun _ => 1) = 0) : ∀ I ∈ l, f I % 2 = 0 := by
  induction l generalizing n with
  | nil => intro I hI; cases hI
  | cons J l ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by simp at hn; omega⟩
    rw [List.replicate_succ, pack, pack, land_step _ _ (hf J List.mem_cons_self) (by omega),
      Nat.and_one_is_mod] at h
    intro I hI
    rcases List.mem_cons.mp hI with rfl | hI
    · omega
    · exact ih (fun J hJ => hf J (List.mem_cons_of_mem _ hJ)) (Nat.le_of_succ_le_succ hn) (by omega) I hI

/-! ## Adding columns -/

/-- The sum of the state after the columns in `L`. -/
def val (F : List ι) (f : ι → ℕ) (L : List (ι → Bool)) : ℕ :=
  (F.map fun I => f I * 2^(L.countP fun c => c I)).sum

variable {F : List ι} {f : ι → ℕ}

theorem small_of (h : (F.map f).sum < 2048) : ∀ I ∈ F, f I < 4096 := fun I hI => by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := f) hI)
  omega

theorem sum_mod_two {f g : ι → ℕ} (h : ∀ I ∈ F, f I % 2 = g I % 2) :
    (F.map f).sum % 2 = (F.map g).sum % 2 := by
  induction F with
  | nil => rfl
  | cons I l ih =>
    have h1 := h I List.mem_cons_self
    have h2 := ih fun J hJ => h J (List.mem_cons_of_mem _ hJ)
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    omega

theorem stop_sound (hF : F.length ≤ 20) {u : ι → Bool} {r : ℕ} (hf : (F.map f).sum < 2048)
    (h : stop (pack F fun I => if u I then 4095 else 0) r (pack F f) = true) {L : List (ι → Bool)}
    (hL : ∀ c ∈ L, ∀ I, c I = true → u I = true) (hr : L.length ≤ r) : val F f L ≠ 507 := by
  have fixed (I : ι) (hI : u I = false) : L.countP (fun c => c I) = 0 := by
    rw [List.countP_eq_zero]
    intro c hc h
    rw [hL c hc I h] at hI
    cases hI
  have hs : pack F f % 4095 = (F.map f).sum := by
    rw [pack_sum]
    omega
  have hg : (F.map fun I => if u I then f I else 0).sum ≤ (F.map f).sum :=
    List.sum_le_sum fun I _ => by split <;> omega
  simp only [stop, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, hs,
    pack_mask (small_of hf)] at h
  rcases h with (h | h) | ⟨h1, h2⟩
  · have : (F.map f).sum ≤ val F f L :=
      List.sum_le_sum fun I _ => Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  · rw [pack_sum, Nat.mod_eq_of_lt (by omega)] at h
    have : val F f L ≤ (F.map f).sum + (F.map fun I => if u I then f I else 0).sum * (2^r-1) := by
      rw [← List.sum_map_mul_right, ← List.sum_map_add]
      refine List.sum_le_sum fun I _ => ?_
      cases hu : u I
      · rw [fixed I hu]
        simp
      · have h1 : 2^(L.countP fun c => c I) ≤ 2^r :=
          Nat.pow_le_pow_right two_pos (List.countP_le_length.trans hr)
        obtain ⟨w, hw⟩ : ∃ w, 2^r = w+1 := ⟨2^r-1, by have := Nat.two_pow_pos r; omega⟩
        rw [hw] at h1 ⊢
        simp only [ite_true, Nat.add_sub_cancel]
        calc _ ≤ f I * (w+1) := Nat.mul_le_mul_left _ h1
          _ = _ := by ring
    omega
  · have even := pack_even (n := 20) (l := F) (f := fun I => if u I then f I else 0)
      (fun I hI => by have := small_of hf I hI; split <;> omega) hF (by rw [← units_eq]; exact h2)
    have : val F f L % 2 = (F.map f).sum % 2 := by
      refine sum_mod_two fun I hI => ?_
      cases hu : u I
      · rw [fixed I hu, pow_zero, mul_one]
      · have := even I hI
        simp only [hu, ite_true] at this
        rw [Nat.mul_mod, this]
        simp
    omega

theorem loop_sound (hF : F.length ≤ 20) {next : ℕ → ℕ → Bool} {b : ι → Bool} {T : List (ι → Bool)}
    (hn : ∀ r f, (F.map f).sum < 2048 → next r (pack F f) = true →
      ∀ L, (∀ c ∈ L, c ∈ T) → L.length ≤ r → val F f L ≠ 507) :
    ∀ r f, (F.map f).sum < 2048 → loop next (pack F fun I => if b I then 4095 else 0)
      (pack F fun I => if (b :: T).any (fun c => c I) then 4095 else 0) r (pack F f) = true →
      ∀ L, (∀ c ∈ L, c ∈ b :: T) → L.length ≤ r → val F f L ≠ 507 := by
  have up {L : List (ι → Bool)} (hL : ∀ c ∈ L, c ∈ b :: T) :
      ∀ c ∈ L, ∀ I, c I = true → (b :: T).any (fun c => c I) = true :=
    fun c hc I h => List.any_eq_true.mpr ⟨c, hL c hc, h⟩
  intro r
  induction r with
  | zero =>
    intro f hf h L hL hr
    rw [loop, Bool.or_eq_true] at h
    rcases h with h | h
    · exact stop_sound hF hf h (up hL) hr
    · obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hr)
      exact hn 0 f hf h [] (fun c hc => by cases hc) le_rfl
  | succ r ih =>
    intro f hf h L hL hr
    rw [loop, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases Bool.eq_false_or_eq_true (stop (pack F fun I => if (b :: T).any (fun c => c I) then 4095 else 0)
      (r+1) (pack F f)) with hs | hs
    · exact stop_sound hF hf hs (up hL) hr
    · rw [hs] at h
      obtain ⟨h1, h2⟩ := h.resolve_left (by simp)
      by_cases hb : b ∈ L
      · obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
        rw [pack_mask (small_of hf), pack_add] at h2
        have small : (F.map f).sum ≤ 507 := by
          by_contra hlt
          rw [stop, pack_sum, Nat.mod_eq_of_lt (by omega), show Nat.blt 507 (F.map f).sum = true from
            Nat.blt_eq.mpr (by omega)] at hs
          simp at hs
        have hg : (F.map fun I => if b I then f I else 0).sum ≤ (F.map f).sum :=
          List.sum_le_sum fun I _ => by split <;> omega
        have := ih _ (by rw [List.sum_map_add]; omega) h2 (s ++ t)
          (fun c hc => hL c (by
            rcases List.mem_append.mp hc with hc | hc <;> simp [hc]))
          (by simp at hr ⊢; omega)
        convert this using 1
        unfold val
        congr 1
        refine List.map_congr_left fun I _ => ?_
        rw [List.countP_append, List.countP_append, List.countP_cons]
        cases hI : b I
        · simp [hI]
        · simp only [hI, ite_true, ← add_assoc, pow_succ]
          ring
      · refine hn (r+1) f hf h1 L (fun c hc => ?_) hr
        rcases List.mem_cons.mp (hL c hc) with rfl | h
        · exact absurd hc hb
        · exact h

/-- The search is right. -/
theorem go_sound (hF : F.length ≤ 20) : ∀ (T : List (ι → Bool)) r f, (F.map f).sum < 2048 →
    go (codes F T) r (pack F f) = true → ∀ L, (∀ c ∈ L, c ∈ T) → L.length ≤ r → val F f L ≠ 507
  | [], r, f, hf, h, L, hL, _ => by
    have : L = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc => by cases hL c hc
    subst this
    simp only [codes, go, Bool.not_eq_true', pack_sum, Nat.mod_eq_of_lt (show (F.map f).sum < 4095 by omega)]
      at h
    have h := Nat.ne_of_beq_eq_false h
    simpa [val] using h
  | b :: T, r, f, hf, h, L, hL, hr => loop_sound hF (go_sound hF T) r f hf h L hL hr

/-! ## Frames -/

variable {s : ℕ}

theorem mem_subsets (hs : s ≤ 4) (S : Finset (Fin s)) : S ∈ subsets s := by
  interval_cases s <;> revert S <;> decide +kernel

theorem nodup_subsets (hs : s ≤ 4) : (subsets s).Nodup := by
  interval_cases s <;> decide +kernel

theorem length_flats (ρ : Fin s → ℕ) (hs : s ≤ 4) : (flats ρ).length ≤ 20 := by
  refine (List.length_filter_le _ _).trans ?_
  rw [subsets, List.length_map, List.length_reverse, List.length_range]
  exact (Nat.pow_le_pow_right two_pos hs).trans (by decide)

open scoped Classical in
/-- The search covers the frames whose levels are ordered as in `ρ`. -/
theorem search_sound (hs : s ≤ 4) {ρ : Fin s → ℕ} (h : search ρ) (G : Frame (Fin 9) (Fin s)) (up : G.Up)
    (hρ : ∀ x y, ρ x < ρ y ↔ G.level x < G.level y) : G.meeting ≠ 507 := by
  have same (x y) : ρ x = ρ y ↔ G.level x = G.level y := by
    have h1 := hρ x y
    have h2 := hρ y x
    constructor
    · intro e
      exact le_antisymm (not_lt.mp fun h => by have := h2.mpr h; omega)
        (not_lt.mp fun h => by have := h1.mpr h; omega)
    · intro e
      rw [e] at h1 h2
      have h1 := mt h1.mp (lt_irrefl _)
      have h2 := mt h2.mp (lt_irrefl _)
      omega
  let col (c : Fin 9) : Finset (Fin s) := univ.filter fun x => c ∈ G.sees x
  let L : List (Finset (Fin s) → Bool) := (List.finRange 9).map fun c I => decide (I ⊆ col c)
  have mem : ∀ k ∈ L, k ∈ kinds ρ := by
    intro k hk
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hk
    refine List.mem_map.mpr ⟨col c, List.mem_filter.mpr ⟨mem_subsets hs _, ?_⟩, by
      funext I
      congr⟩
    rw [decide_eq_true_eq]
    intro x y hxy hy
    refine mem_filter.mpr ⟨mem_univ _, G.nested x y ⟨fun _ => up y, fun _ => up x⟩ ?_ (mem_filter.mp hy).2⟩
    rw [abs_of_pos (up x), abs_of_pos (up y)]
    exact (hρ x y).mp hxy
  have start : ((flats ρ).map fun _ => 1).sum < 2048 := by
    have := length_flats ρ hs
    simp
    omega
  have key := go_sound (length_flats ρ hs) (kinds ρ) 9 (fun _ => 1) start h L mem (by simp [L])
  convert key using 1
  have nodup : (flats ρ).Nodup := (nodup_subsets hs).filter _
  rw [G.meeting_eq, val, ← List.sum_toFinset _ nodup]
  refine sum_congr ?_ fun S _ => ?_
  · ext S
    simp only [List.mem_toFinset, flats, List.mem_filter, mem_subsets hs S, true_and, decide_eq_true_eq,
      same]
    exact ⟨fun h => ⟨(mem_filter.mp h).2.2, (mem_filter.mp h).2.1⟩,
      fun h => mem_filter.mpr ⟨mem_univ _, h.2, h.1⟩⟩
  · rw [one_mul]
    congr 1
    rw [List.countP_map, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
      ((List.nodup_finRange 9).filter _)]
    congr 1
    ext c
    rw [Frame.mem_common]
    simp [col, subset_iff]

open scoped Classical in
/-- With at most four points on one side of a core of nine points, it cannot happen that exactly 507
antichains meet these points. -/
theorem excluded {s : ℕ} (hs : s ≤ 4) (G : Frame (Fin 9) (Fin s)) (up : G.Up) : G.meeting ≠ 507 := by
  obtain ⟨E, e1, e2⟩ := G.rename (Tuple.sort G.level)
  have mono : Monotone E.level := by
    have : E.level = G.level ∘ Tuple.sort G.level := funext fun x => (e1 x).1
    rw [this]
    exact Tuple.monotone_sort _
  have up' : E.Up := fun x => by
    rw [(e1 x).1]
    exact up _
  rw [← e2]
  have use {ρ : Fin s → ℕ} (h : search ρ) (hρ : ∀ x y, ρ x < ρ y ↔ E.level x < E.level y) :
      E.meeting ≠ 507 := search_sound hs h E up' hρ
  interval_cases s
  · rw [E.meeting_eq]
    rw [sum_eq_zero fun S hS => ?_]
    · decide
    · obtain ⟨x, -⟩ := (mem_filter.mp hS).2.2
      exact x.elim0
  · exact use search_1 (by simp [Fin.forall_fin_one])
  · rcases (mono (show (0 : Fin 2) ≤ 1 by decide)).eq_or_lt with h | h
    · exact use search_2 (by simp [Fin.forall_fin_two, h])
    · exact use search_11 (by simp [Fin.forall_fin_two, h, h.le])
  · rcases (mono (show (0 : Fin 3) ≤ 1 by decide)).eq_or_lt with h | h <;>
      rcases (mono (show (1 : Fin 3) ≤ 2 by decide)).eq_or_lt with h' | h'
    · exact use search_3 (by simp [Fin.forall_fin_succ, h, h'])
    · exact use search_21 (by simp [Fin.forall_fin_succ, h, h', h'.le])
    · exact use search_12 (by simp [Fin.forall_fin_succ, h, ← h', h.le])
    · exact use search_111 (by simp [Fin.forall_fin_succ, h, h', h.le, h'.le, h.trans h', (h.trans h').le])
  · rcases (mono (show (0 : Fin 4) ≤ 1 by decide)).eq_or_lt with h | h <;>
      rcases (mono (show (1 : Fin 4) ≤ 2 by decide)).eq_or_lt with h' | h' <;>
      rcases (mono (show (2 : Fin 4) ≤ 3 by decide)).eq_or_lt with h'' | h''
    · exact use search_4 (by
        simp [Fin.forall_fin_succ]
        constructorm* _ ∧ _ <;> linarith)
    · exact use search_31 (by
        simp [Fin.forall_fin_succ]
        constructorm* _ ∧ _ <;> linarith)
    · exact use search_22 (by
        simp [Fin.forall_fin_succ]
        constructorm* _ ∧ _ <;> linarith)
    · exact use search_211 (by
        simp [Fin.forall_fin_succ]
        constructorm* _ ∧ _ <;> linarith)
    · exact use search_13 (by
        simp [Fin.forall_fin_succ]
        constructorm* _ ∧ _ <;> linarith)
    · exact use search_121 (by
        simp [Fin.forall_fin_succ]
        constructorm* _ ∧ _ <;> linarith)
    · exact use search_112 (by
        simp [Fin.forall_fin_succ]
        constructorm* _ ∧ _ <;> linarith)
    · exact use search_1111 (by
        simp [Fin.forall_fin_succ]
        constructorm* _ ∧ _ <;> linarith)

end Windows
end CliqueTopology
