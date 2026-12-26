module

@[expose] public section

/-!
# Mixed-Logit / Sigmoid Vanishing-Derivatives Conjecture (`Challenge.lean`)

Self-contained Challenge specification (core Lean 4 `Init` only; zero internal or external
imports; zero division, modulo, or natural-number subtraction) for the Bajari-Fox-Kim-Ryan
Mixed-Logit Vanishing-Derivatives Conjecture on `P_0(X) = X`, `P_{n+1}(X) = X(1 - X) P_n'(X)`:

1. **Eight unconditional theorems** (`chal_thm1_half_degree_reduction` through
   `chal_thm8_bounded_order_non_coincidence_le_40`): exact half-degree symmetric reduction
   `W_n(X(1 - X))`, complete absence of rational zeros on `(0, 1) \ {1/2}` across all `n >= 1`,
   consecutive-order non-coincidence `P_m(x) = 0 -> P_{m+1}(x) != 0` across all `m >= 1` over any
   ordered ring satisfying Rolle's property (`ChPolyRolleSpec`), general Fermat-periodicity
   non-coincidence, universal root non-coincidence for all prime orders `n = p`, all
   prime-plus-one orders `n = p + 1`, and all power-of-two orders `n = 2^r`, and complete
   unconditional verification for all pairs `1 <= m, n <= 40`.
2. **One global conditional theorem** (`chal_thm9_global_conditional_unique_vanishing_order`),
   explicitly parameterized by `ChEulerianHalfIrredSpec` (the Frobenius-Carlitz-Heidrich
   half-degree Eulerian Q-irreducibility hypothesis for `W_n`, `n >= 3`).
-/

namespace SigmoidVanishingChallenge

abbrev ChPoly := List Int

def chCoeff : ChPoly → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => chCoeff cs k

def ChPolyEq (P Q : ChPoly) : Prop :=
  ∀ k : Nat, chCoeff P k = chCoeff Q k

def chTrim : ChPoly → ChPoly
  | [] => []
  | c :: cs =>
    match chTrim cs with
    | [] => if c == 0 then [] else [c]
    | ts => c :: ts

def chDegAux : ChPoly → Nat
  | [] => 0
  | [_] => 0
  | _ :: y :: ys => chDegAux (y :: ys) + 1

def chDeg (P : ChPoly) : Nat :=
  chDegAux (chTrim P)

def chAdd : ChPoly → ChPoly → ChPoly
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (p + q) :: chAdd ps qs

def chScale (a : Int) : ChPoly → ChPoly
  | [] => []
  | p :: ps => (a * p) :: chScale a ps

def chMul : ChPoly → ChPoly → ChPoly
  | [], _ => []
  | p :: ps, qs => chAdd (chScale p qs) (0 :: chMul ps qs)

def chDerivAux : Nat → ChPoly → ChPoly
  | _, [] => []
  | k, c :: cs => (Int.ofNat k * c) :: chDerivAux (k + 1) cs

def chDeriv : ChPoly → ChPoly
  | [] => []
  | _ :: cs => chDerivAux 1 cs

def chComp : ChPoly → ChPoly → ChPoly
  | [], _ => []
  | c :: cs, Q => chAdd [c] (chMul Q (chComp cs Q))

def ChIrreducibleQ (P : ChPoly) : Prop :=
  1 ≤ chDeg P ∧
  ∀ (m : Nat) (A B : ChPoly),
    1 ≤ m → 1 ≤ chDeg A → 1 ≤ chDeg B →
    ChPolyEq (chScale (Int.ofNat m) P) (chMul A B) → False

def ChIsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def ChIsCoprime (a b : Nat) : Prop :=
  ∀ d : Nat, d ∣ a → d ∣ b → d = 1

def ChIsOdd (n : Nat) : Prop :=
  ∃ k : Nat, n = 2 * k + 1

def chIsOddBool : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => chIsOddBool n

def chPow2 : Nat → Nat
  | 0 => 1
  | r + 1 => 2 * chPow2 r

/-- Sigmoid derivative polynomials `P_0(X) = X`, `P_{n+1}(X) = X(1 - X) P_n'(X)`. -/
def chSigmoidDerivPoly : Nat → ChPoly
  | 0 => [0, 1]
  | n + 1 => chMul [0, 1, -1] (chDeriv (chSigmoidDerivPoly n))

/-- Core polynomials `Q_n(X)` satisfying `P_n(X) = X(1 - X) Q_n(X)` for `n >= 1`. -/
def chCorePoly : Nat → ChPoly
  | 0 => []
  | 1 => [1]
  | n + 2 =>
    chAdd (chMul [1, -2] (chCorePoly (n + 1)))
          (chMul [0, 1, -1] (chDeriv (chCorePoly (n + 1))))

/-- Half-degree symmetric polynomials `W_n(s)` (`s = X(1 - X)`). -/
def chHalfSigmoidPoly : Nat → ChPoly
  | 0 => []
  | 1 => [1]
  | n + 1 =>
    if chIsOddBool n then
      chDeriv (0 :: chHalfSigmoidPoly n)
    else
      chAdd (chMul [1, -6] (chHalfSigmoidPoly n))
            (chMul [0, 1, -4] (chDeriv (chHalfSigmoidPoly n)))

/-- Strictly linearly ordered commutative ring specification. -/
structure ChOrderedRingSpec (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  lt : R → R → Prop
  ofInt : Int → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  lt_irrefl : ∀ a : R, ¬ lt a a
  lt_trans : ∀ a b c : R, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : R, lt a b ∨ a = b ∨ lt b a
  zero_lt_one : lt zero one
  add_lt_add_left : ∀ a b c : R, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : R, lt zero a → lt zero b → lt zero (mul a b)
  ofInt_zero : ofInt 0 = zero
  ofInt_one : ofInt 1 = one
  ofInt_add : ∀ m n : Int, ofInt (m + n) = add (ofInt m) (ofInt n)
  ofInt_neg : ∀ m : Int, ofInt (-m) = neg (ofInt m)
  ofInt_mul : ∀ m n : Int, ofInt (m * n) = mul (ofInt m) (ofInt n)

def chEval {R : Type} (S : ChOrderedRingSpec R) : ChPoly → R → R
  | [], _ => S.zero
  | c :: cs, x => S.add (S.ofInt c) (S.mul x (chEval S cs x))

/-- Membership `x in (0, 1/2)` encoded as `0 < x` and `x + x < 1`. -/
def ChInOpenZeroHalf {R : Type} (S : ChOrderedRingSpec R) (x : R) : Prop :=
  S.lt S.zero x ∧ S.lt (S.add x x) S.one

/-- Standard polynomial Rolle property over an ordered commutative ring `(R, S)`. -/
def ChPolyRolleSpec {R : Type} (S : ChOrderedRingSpec R) : Prop :=
  ∀ (P : ChPoly) (a b : R),
    S.lt a b →
    chEval S P a = S.zero →
    chEval S P b = S.zero →
    ∃ c : R, S.lt a c ∧ S.lt c b ∧ chEval S (chDeriv P) c = S.zero

/-- Frobenius-Carlitz-Heidrich half-degree Eulerian Q-irreducibility hypothesis. -/
def ChEulerianHalfIrredSpec : Prop :=
  ∀ n : Nat, 3 ≤ n → ChIrreducibleQ (chHalfSigmoidPoly n)

/-- **Theorem 1 (Unconditional)**: Exact factorization `P_n(X) = X(1 - X) Q_n(X)` and
    half-degree symmetric reduction `Q_{2k+1}(X) = W_{2k+1}(X(1 - X))`,
    `Q_{2k}(X) = (1 - 2X) W_{2k}(X(1 - X))`. -/
theorem chal_thm1_half_degree_reduction {n : Nat} (hn : 1 ≤ n) :
    ChPolyEq (chSigmoidDerivPoly n) (chMul [0, 1, -1] (chCorePoly n)) ∧
    ((ChIsOdd n → ChPolyEq (chCorePoly n) (chComp (chHalfSigmoidPoly n) [0, 1, -1])) ∧
     (¬ ChIsOdd n → ChPolyEq (chCorePoly n)
        (chMul [1, -2] (chComp (chHalfSigmoidPoly n) [0, 1, -1])))) := by
  sorry

/-- **Theorem 2 (Unconditional)**: Complete absence of rational roots of `P_n` in
    `(0, 1) \ {1/2}` across all orders `n >= 1`. -/
theorem chal_thm2_no_rational_zeros {R : Type} (S : ChOrderedRingSpec R)
    {n a b : Nat} (hn : 1 ≤ n) (ha : 1 ≤ a) (hab : a < b) (hne_half : 2 * a ≠ b)
    (hcop : ChIsCoprime a b) {x : R}
    (hbx : S.mul (S.ofInt (Int.ofNat b)) x = S.ofInt (Int.ofNat a)) :
    chEval S (chSigmoidDerivPoly n) x ≠ S.zero := by
  sorry

/-- **Theorem 3 (Unconditional over Rolle Ordered Rings)**: Consecutive orders `m` and `m + 1`
    never share a root on `(0, 1/2)` for any `m >= 1`. -/
theorem chal_thm3_consecutive_order_non_coincidence {R : Type} (S : ChOrderedRingSpec R)
    (hRolle : ChPolyRolleSpec S)
    {m : Nat} (hm : 1 ≤ m) {x : R} (hx : ChInOpenZeroHalf S x)
    (hPm : chEval S (chSigmoidDerivPoly m) x = S.zero) :
    chEval S (chSigmoidDerivPoly (m + 1)) x ≠ S.zero := by
  sorry

/-- **Theorem 4 (Unconditional)**: General Fermat-periodicity root non-coincidence for
    `n = 1 + q * (p - 1)` or `n = 2 + q * (p - 1)` whenever `1 <= m < p` for an odd prime `p`. -/
theorem chal_thm4_fermat_periodicity_non_coincidence {R : Type} (S : ChOrderedRingSpec R)
    {m n p p1 q : Nat} (hm1 : 1 ≤ m) (hmn : m < n)
    (hp : ChIsPrime p) (hp_odd : ChIsOdd p) (hpm : m < p) (hp1 : p1 + 1 = p) (hq : 1 ≤ q)
    (hper : n = 1 + q * p1 ∨ n = 2 + q * p1)
    {x : R} (hx : ChInOpenZeroHalf S x)
    (hPm : chEval S (chSigmoidDerivPoly m) x = S.zero) :
    chEval S (chSigmoidDerivPoly n) x ≠ S.zero := by
  sorry

/-- **Theorem 5 (Unconditional)**: Universal root non-coincidence for all prime orders `n = p`
    against every `1 <= m < p` (via Reverse Eisenstein Q-irreducibility of `W_p`). -/
theorem chal_thm5_prime_order_non_coincidence {R : Type} (S : ChOrderedRingSpec R)
    {m p : Nat} (hm1 : 1 ≤ m) (hmp : m < p) (hp : ChIsPrime p)
    {x : R} (hx : ChInOpenZeroHalf S x)
    (hPm : chEval S (chSigmoidDerivPoly m) x = S.zero) :
    chEval S (chSigmoidDerivPoly p) x ≠ S.zero := by
  sorry

/-- **Theorem 6 (Unconditional)**: Universal root non-coincidence for all prime-plus-one orders
    `n = p + 1` (`p` odd prime) against every `1 <= m < p + 1` (via Reverse Eisenstein
    Q-irreducibility of `W_{p+1}`). -/
theorem chal_thm6_prime_plus_one_order_non_coincidence {R : Type} (S : ChOrderedRingSpec R)
    {m p : Nat} (hm1 : 1 ≤ m) (hmp : m < p + 1) (hp : ChIsPrime p) (hp_odd : ChIsOdd p)
    {x : R} (hx : ChInOpenZeroHalf S x)
    (hPm : chEval S (chSigmoidDerivPoly m) x = S.zero) :
    chEval S (chSigmoidDerivPoly (p + 1)) x ≠ S.zero := by
  sorry

/-- **Theorem 7 (Unconditional)**: Universal root non-coincidence for all power-of-two orders
    `n = 2^r` (`r >= 1`) against every `1 <= m < 2^r` (via 2-adic De Wannemacker Stirling
    valuations and Standard Eisenstein Q-irreducibility of `E_r(w)` at `p = 2`). -/
theorem chal_thm7_power_of_two_order_non_coincidence {R : Type} (S : ChOrderedRingSpec R)
    {m r : Nat} (hr1 : 1 ≤ r) (hm1 : 1 ≤ m) (hmr : m < chPow2 r)
    {x : R} (hx : ChInOpenZeroHalf S x)
    (hPm : chEval S (chSigmoidDerivPoly m) x = S.zero) :
    chEval S (chSigmoidDerivPoly (chPow2 r)) x ≠ S.zero := by
  sorry

/-- **Theorem 8 (Unconditional)**: Complete resolution of the Mixed-Logit Vanishing-Derivatives
    Conjecture across all bounded orders `1 <= m, n <= 40` (`780` distinct order pairs). -/
theorem chal_thm8_bounded_order_non_coincidence_le_40 {R : Type} (S : ChOrderedRingSpec R)
    {m n : Nat} (hm1 : 1 ≤ m) (hm40 : m ≤ 40) (hn1 : 1 ≤ n) (hn40 : n ≤ 40)
    {x : R} (hx : ChInOpenZeroHalf S x)
    (hPm : chEval S (chSigmoidDerivPoly m) x = S.zero)
    (hPn : chEval S (chSigmoidDerivPoly n) x = S.zero) :
    m = n := by
  sorry

/-- **Theorem 9 (Conditional on `ChEulerianHalfIrredSpec`)**: Global unique vanishing-order
    theorem across all `m, n >= 1` under half-degree Eulerian Q-irreducibility. -/
theorem chal_thm9_global_conditional_unique_vanishing_order
    (hIrred : ChEulerianHalfIrredSpec)
    {R : Type} (S : ChOrderedRingSpec R)
    {m n : Nat} (hm1 : 1 ≤ m) (hn1 : 1 ≤ n)
    {x : R} (hx : ChInOpenZeroHalf S x)
    (hPm : chEval S (chSigmoidDerivPoly m) x = S.zero)
    (hPn : chEval S (chSigmoidDerivPoly n) x = S.zero) :
    m = n := by
  sorry

end SigmoidVanishingChallenge
