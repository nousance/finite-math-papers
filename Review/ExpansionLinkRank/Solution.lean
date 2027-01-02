module

public import Review.ExpansionLinkProof.RankTable
public import Review.ExpansionLinkProof.RankSmall
public import Review.ExpansionLinkProof.RankExample
public import Review.ExpansionLinkProof.RankGrowth

@[expose] public section

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkRank

open Filter Finset Module Topology
open scoped Classical Matrix
open FiniteMath.Boundary.Links

/-- Full-row counts follow from smaller ranks, and every count of rank `s ≤ 3` follows from
full-row counts. -/
theorem full_rows (d n : ℕ) (h1 : 1 ≤ d) (h4 : d ≤ 4) (hn : d ≤ n) :
    ranked d n d + ∑ s ∈ Ico 1 d, ranked d n s = 2^(d*n) ∧
      ∀ s ∈ Ico 1 d, ranked d n s + blocks d s * blocks n s * ranked s s s =
        blocks d s * ranked s n s + blocks n s * ranked s d s := by
  refine ⟨full_split d n h1 hn, fun s hs => ?_⟩
  have := mem_Ico.mp hs
  exact low_total d n s (by omega) (by omega) (by omega)

#print axioms full_rows

theorem full_values : ranked 1 1 1 = 2 ∧ ranked 2 2 2 = 8 ∧ ranked 3 3 3 = 192 ∧
    ranked 4 4 4 = 22272 :=
  ⟨v11, v22, v33, v44⟩

#print axioms full_values

private theorem table (m d a q u : ℕ) (hd : d + 2 = m) (hb : blocks m d = a)
    (hq : ranked d m d = q) (hu : ranked d d d = u) (r : ℕ) (hr : ranked m m d = r) :
    count m m d OneSide = (a + a) * (q - a * u) ∧ count m m d Both = a * a * u ∧
      count m m d OneSide + count m m d Both + count m m d Neither = r := by
  subst hb hq hu hr
  exact ⟨one_side_count hd, both_count hd, three_parts m d⟩

/-- The table of arrays with exact deficiency two. -/
theorem finite_table :
    (ranked 4 4 2 = 6272 ∧ count 4 4 2 OneSide = 0 ∧ count 4 4 2 Both = 6272 ∧
      count 4 4 2 Neither = 0) ∧
    (ranked 5 5 3 = 3456000 ∧ count 5 5 3 OneSide = 1536000 ∧ count 5 5 3 Both = 1920000 ∧
      count 5 5 3 Neither = 0) ∧
    (ranked 6 6 4 = 6471168000 ∧ count 6 6 4 OneSide = 4025548800 ∧ count 6 6 4 Both = 1505587200 ∧
      count 6 6 4 Neither = 940032000) := by
  obtain ⟨a1, a2, a3⟩ := table 4 2 28 224 8 rfl (b 4 2 28 (by decide)) q2.2.2.1 v22 _ t442
  obtain ⟨b1, b2, b3⟩ := table 5 3 100 26880 192 rfl (b 5 3 100 (by decide)) v35 v33 _ t553
  obtain ⟨c1, c2, c3⟩ := table 6 4 260 13532160 22272 rfl (b 6 4 260 (by decide)) v46 v44 _ t664
  norm_num at a1 a2 b1 b2 c1 c2
  rw [a1, a2] at a3
  rw [b1, b2] at b3
  rw [c1, c2] at c3
  exact ⟨⟨t442, a1, a2, by omega⟩, ⟨t553, b1, b2, by omega⟩, ⟨t664, c1, c2, by omega⟩⟩

#print axioms finite_table

/-- The chances of a unique side. For `5 × 5` each of the `100 + 100` possible witnesses then has
probability `1/200`. -/
theorem unique_side :
    (count 5 5 3 OneSide : ℝ) / ranked 5 5 3 = 4/9 ∧
    (count 6 6 4 OneSide : ℝ) / ranked 6 6 4 = 13104/21065 ∧
    {V : Space 5 | Maximal 2 V}.ncard = 100 ∧
    ∀ V : Space 5, Maximal 2 V →
      (count 5 5 3 (fun A => Fits V A ∧ ¬ Witness 2 Aᵀ) : ℝ) / count 5 5 3 OneSide = 1/200 ∧
      (count 5 5 3 (fun A => Fits V Aᵀ ∧ ¬ Witness 2 A) : ℝ) / count 5 5 3 OneSide = 1/200 := by
  obtain ⟨-, ⟨r5, u5, -⟩, ⟨r6, u6, -⟩⟩ := finite_table
  refine ⟨by rw [r5, u5]; norm_num, by rw [r6, u6]; norm_num,
    (ExpansionLinkSupport.ncard_maximal (by decide : 2 ≤ 5)).trans (by decide), fun V hV => ?_⟩
  rw [row_only (d := 3) rfl hV, column_only (d := 3) rfl hV, u5, v35, v33, b 5 3 100 (by decide)]
  norm_num

#print axioms unique_side

/-- Four by four: `6400` of the `65536` arrays have deficiency at least two, all of them have a
witness on each side, and the witnesses are counted by `8192` triples and `6144` pairs of pairs. -/
theorem four_by_four :
    Fintype.card (Fin 4 → Fin 4 → Bool) = 65536 ∧
    (univ.filter fun x : Fin 4 → Fin 4 → Bool => (board x).rank + 2 ≤ 4).card = 6400 ∧
    (∀ x : Fin 4 → Fin 4 → Bool, (board x).rank + 2 ≤ 4 →
      Witness 2 (board x) ∧ Witness 2 (board x)ᵀ) ∧
    occurrences (m := 4) Triple = 8192 ∧ occurrences (m := 4) TwoPairs = 6144 := by
  refine ⟨by simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; norm_num, four_low,
    fun x h => ⟨four_witness x h, four_witness (fun j i => x i j) ?_⟩, triples_four, pairs_four⟩
  rw [← board_transpose, Matrix.rank_transpose]
  exact h

#print axioms four_by_four

/-- At ranks one and two both sides have a witness at their own deficiencies. At rank three at
least one side has. -/
theorem witnesses_below_four (m n d : ℕ) (hd : 1 ≤ d) (x : Fin m → Fin n → Bool)
    (hr : (board x).rank = d) :
    (d ≤ 2 → Witness (m-d) (board x) ∧ Witness (n-d) (board x)ᵀ) ∧
    (d ≤ 3 → Witness (m-d) (board x) ∨ Witness (n-d) (board x)ᵀ) :=
  ⟨fun h2 => ⟨low_witness hd h2 x hr,
    low_witness hd h2 (fun j i => x i j) ((Matrix.rank_transpose (board x)).trans hr)⟩,
    fun h3 => low_either h3 x hr⟩

#print axioms witnesses_below_four

/-- The array of the paper has rank four, by the row relation and one minor. No two of its rows
and no two of its columns agree up to sign, so neither side has a witness. -/
theorem five_example :
    (∃ x, five = board x) ∧ five 0 + five 1 + five 2 + five 3 = 0 ∧
    (five.submatrix ![0,1,2,4] ![0,1,2,3]).det = 8 ∧ five.rank = 4 ∧
    (∀ i j, i ≠ j → ¬ Same five i j ∧ ¬ Same fiveᵀ i j) ∧
    ¬ Witness 1 five ∧ ¬ Witness 1 fiveᵀ := by
  refine ⟨⟨_, five_eq⟩, ?_, ?_, ?_, five_distinct, five_witness⟩
  · funext j
    fin_cases j <;> norm_num [five]
  · rw [five_eq]
    exact Fiber.four_minor
  · rw [five_eq]
    exact Fiber.four_rank

#print axioms five_example

/-- Repeating a row and a column keeps rank four and five types on each side at size six, and
again neither side has a witness. -/
theorem six_example :
    let A : Board 6 6 := five.submatrix ![0,1,2,3,4,0] ![0,1,2,3,4,0]
    A.rank = 4 ∧ types A = 5 ∧ types Aᵀ = 5 ∧ Neither A := by
  intro A
  rw [show A = board sixBoard from six_eq]
  exact ⟨six_rank, six_types, six_symm, six_neither⟩

#print axioms six_example

/-- The three reduced shapes at rank four and the correction at size six. -/
theorem reduced_counts :
    sector 5 5 4 5 5 = 921600 ∧ sector 5 6 4 5 6 = 1843200 ∧ sector 6 5 4 6 5 = 1843200 ∧
    blocks 6 5 = 30 ∧ blocks 6 6 = 1 ∧
    921600 * (blocks 6 5 * blocks 6 5 + 2 * blocks 6 5 * blocks 6 6 + 2 * blocks 6 6 * blocks 6 5) =
      940032000 := by
  have h5 := b 6 5 30 (by decide)
  have h6 := b 6 6 1 (by decide)
  have h56 : Fiber.sector 5 6 4 5 6 = 1843200 := (Fiber.reduced_five 6 (by decide)).trans (by decide)
  refine ⟨(sector_eq ..).trans ((Fiber.reduced_five 5 le_rfl).trans (by decide)),
    (sector_eq ..).trans h56, ?_, h5, h6, by rw [h5, h6]⟩
  rw [sector_eq, Fiber.sector_transpose, h56]

#print axioms reduced_counts

/-- The maps onto `a` blocks miss at most the fraction `a (1-1/a)^t`, and so the number of signed
partitions is asymptotic to `(2a)^t / (2^a a!)`. -/
theorem blocks_growth (a : ℕ) (ha : 1 ≤ a) :
    (∀ t, 1 - (a.factorial * Nat.stirlingSecond t a : ℝ) / a^t ≤ a * (1 - 1/a)^t) ∧
    Tendsto (fun t : ℕ => (blocks t a : ℝ) / ((2*a)^t / (2^a * a.factorial))) atTop (𝓝 1) :=
  ⟨miss_real ha, blocks_tendsto ha⟩

#print axioms blocks_growth

/-- A fixed sector grows like `(2a)^m (2b)^n`, for independent `m` and `n`. On squares a nonempty
sector has exponential base `4ab`. -/
theorem sector_growth (d a b : ℕ) (hd : 1 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Tendsto (fun z : ℕ × ℕ => (sector z.1 z.2 d a b : ℝ) / ((2*a)^z.1 * (2*b)^z.2))
      (atTop ×ˢ atTop) (𝓝 (sector a b d a b / (2^a * a.factorial * (2^b * b.factorial)))) ∧
    (0 < sector a b d a b →
      Tendsto (fun n : ℕ => (sector n n d a b : ℝ)^(1/(n:ℝ))) atTop (𝓝 (4*a*b))) :=
  ⟨sector_tendsto d hd ha hb, root_tendsto d hd ha hb⟩

#print axioms sector_growth

end FiniteMath.Verification.ExpansionLinkRank
end
