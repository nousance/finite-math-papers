module

public import Review.CliqueMoreProof.CliqueRows

@[expose] public section

/-! # Certificates for the explicit ranges

A plan is a list of blocks `(ℓ, t, g)`. The first unit has `a₀ = t₁(2g₁+3) - 1` single points. The
functions run in the kernel. The numbers are those of the section on plans: `h_k`, `m_k`, `b`, `X`
and the bound `U`. -/

namespace CliqueTopology.Ranges

/-- The product of `1 + 2^w` over the weights `t·2^i` of the positions `1, …, j`. -/
def positions (t : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => positions t j * (1 + 2^(t*2^(j+1)))

/-- The bound for the antichains that meet one block with `h` shift points. -/
def blockBound (h ℓ t g : ℕ) : ℕ :=
  (2*t+1) * ((1+2^(3*t)) * (1+2^(2*t)) * positions t (ℓ-1) * (1+2^(2*t))^(2*g)) * 2^(h+2^ℓ+2*t-1)

/-- Go through the blocks. Here `a` is the first place of the next block, `m` and `m'` are the last
core points used by the last unit and by the one before it, `top` is the largest of them, `U` the
bound so far and `X` the number of further points so far. The result is `none` if the plan is not
admissible, and otherwise `(b, top, U, X)`. -/
def scan : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | [], a, _, m', top, U, X => bif Nat.ble m' a then some (a, top, U, X) else none
  | (ℓ, t, g) :: l, a, m, m', top, U, X =>
    let c := t*(2*g+3)
    let h := a+1-c
    bif Nat.ble 1 ℓ && Nat.ble 1 t && Nat.ble ℓ (2^g) && Nat.ble c (a+1) && Nat.ble m' h then
      let a' := a+t*2^ℓ
      let k := a'+2^ℓ+t*(2*g+2)
      scan l a' k m (max top k) (U + blockBound h ℓ t g) (X+ℓ+1+2*g+2*t)
    else none

/-- The numbers `(b, top, U, X)` of a plan with `h₁ = 0`. -/
def numbers : List (ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ × ℕ)
  | [] => none
  | (ℓ, t, g) :: l =>
    let a := t*(2*g+3)-1
    scan ((ℓ, t, g) :: l) a a 0 a (2^(a+1)) a

/-- The least `n ≥ 515` with `z ≤ r(n)·n`. -/
def least (z : ℕ) : ℕ :=
  bif Nat.ble (4*z) (3*735) then max 515 ((4*z+2)/3) else
  bif Nat.ble (5*z) (4*1698) then max 736 ((5*z+3)/4) else
  bif Nat.ble (10*z) (9*3899) then max 1699 ((10*z+8)/9) else max 3900 ((20*z+18)/19)

/-- The lower bound for `n` in a certificate, for the `k` values of `z` from `first` on. -/
def room (first X b : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => Nat.ble (2*(first+k)+X+3) (least (first+k)+b) && room first X b k

/-- The plan gives a certificate for all pairs `(n, z)` with `first ≤ z ≤ last`, `n < 2z`,
`515 ≤ n < 67960` and `z ≤ r(n)·n`. -/
def good (p : ℕ × ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
  match numbers p.2.2 with
  | none => false
  | some (b, top, U, X) =>
    Nat.ble (top+2) p.1 && Nat.ble U (2^(p.1-2)) && Nat.ble (p.1+1) (X+2^(p.1-1-b)) &&
      room p.1 X b (p.2.1+1-p.1)

/-- The intervals follow one another from `z` to the value returned. -/
def cover : ℕ → List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) → Option ℕ
  | z, [] => some z
  | z, (first, last, _) :: l => bif Nat.beq first z && Nat.ble first last then cover (last+1) l else none

/-- The plan gives a certificate for all pairs `(n, z)` with `first ≤ z ≤ last`, for one `n`. -/
def goodFor (n : ℕ) (p : ℕ × ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
  match numbers p.2.2 with
  | none => false
  | some (b, top, U, X) =>
    Nat.ble (top+2) p.1 && Nat.ble U (2^(p.1-2)) && Nat.ble (n+2) (p.1+X+2^(p.1-1-b)) &&
      Nat.ble (2*p.2.1+X+3) (n+b)

end CliqueTopology.Ranges
