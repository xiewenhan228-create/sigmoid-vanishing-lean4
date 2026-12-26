module

public import SigmoidVanishing.Poly

@[expose] public section

/-!
# Sigmoid Derivative Polynomials: Stirling, Half-Degree, Eulerian & Rational Non-Vanishing
(`SigmoidVanishing/SigmoidStirling.lean`)

Establishes:
1. Exact derivative rules (`polyDeriv_add`, `polyDeriv_scale`, `polyDeriv_mul`, `polyDeriv_comp`);
2. Exact factorization `P_n(X) = X(1 - X) Q_n(X)` and Stirling/surjection formula
   `Q_n(X) = ∑_{k=1}^n (-1)^{k-1} k! S(n, k) X^{k-1}` with `Q_n(0) = 1` and `lead(Q_n) = (-1)^{n-1} n!`;
3. Reflection symmetry `P_n(1 - X) = (-1)^{n-1} P_n(X)` and `Q_n(1 - X) = (-1)^{n-1} Q_n(X)`;
4. Half-degree symmetric reduction `W_n(s)` in `s = X(1 - X)`;
5. Exact algebraic bridge to classical Eulerian polynomials `A_n(u)`;
6. **Complete Rational Zero Non-Vanishing Theorem**: for all `n ≥ 1` and all rational values
   `x = a / b` (`1 ≤ a < b`, `2a ≠ b`, `gcd(a, b) = 1`) in any ordered ring `R`, `P_n(x) ≠ 0`.
-/

namespace SigmoidVanishing

macro "by_contra " h:ident : tactic =>
  `(tactic| refine Classical.byContradiction (fun $h => ?_))

theorem polyEq_of_trim_eq {P Q : IntPoly} (h : polyTrim P = polyTrim Q) : PolyEq P Q := by
  intro k; rw [← polyCoeff_trim P k, ← polyCoeff_trim Q k, h]

/-! ### Helper Arithmetic & Step-Unfolding Lemmas -/

theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b)
  · rfl
  · exact False.elim (h (eq_of_beq hb))

theorem int_ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

theorem int_ofNat_sub {a b : Nat} (h : b ≤ a) :
    Int.ofNat (a - b) = Int.ofNat a - Int.ofNat b := by
  have h1 : (a - b) + b = a := Nat.sub_add_cancel h
  have h2 : Int.ofNat ((a - b) + b) = Int.ofNat (a - b) + Int.ofNat b := rfl
  rw [h1] at h2
  simp only [Int.ofNat_eq_natCast] at h2 ⊢
  omega

theorem finSumInt_succ (m : Nat) (f : Nat → Int) :
    finSumInt (m + 1) f = finSumInt m f + f m := rfl

theorem polyMul_cons (p : Int) (ps qs : IntPoly) :
    polyMul (p :: ps) qs = polyAdd (polyScale p qs) (0 :: polyMul ps qs) := rfl

theorem polyComp_cons (c : Int) (cs Q : IntPoly) :
    polyComp (c :: cs) Q = polyAdd [c] (polyMul Q (polyComp cs Q)) := rfl

theorem polyPow_succ (P : IntPoly) (n : Nat) :
    polyPow P (n + 1) = polyMul P (polyPow P n) := rfl

@[simp] theorem polyCoeff_singleton (c : Int) (k : Nat) :
    polyCoeff [c] k = if k = 0 then c else 0 := by
  cases k <;> rfl

theorem polyMul_const_left (c : Int) (Q : IntPoly) :
    PolyEq (polyMul [c] Q) (polyScale c Q) := by
  intro k
  rw [polyMul_cons, polyCoeff_add, polyCoeff_scale]
  have hz : polyCoeff (0 :: polyMul [] Q) k = 0 := by cases k <;> rfl
  rw [hz, Int.add_zero]

/-! ### Additional Polynomial Identities (Multiplication, Derivative & Chain Rule) -/

theorem polyMul_nil_right (P : IntPoly) : PolyEq (polyMul P []) [] := by
  intro k
  rw [polyCoeff_mul]
  simp only [polyCoeff_nil, Int.mul_zero]
  exact finSumInt_zero_fn (k + 1)

theorem polyMul_comm (P Q : IntPoly) : PolyEq (polyMul P Q) (polyMul Q P) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_mul]
  have hrev : ∀ (n : Nat) (f : Nat → Int),
      finSumInt n f = finSumInt n (fun i => f (n - 1 - i)) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro f
      rw [finSumInt_succ_first, finSumInt_succ]
      simp only [Nat.succ_sub_one, Nat.sub_self]
      rw [Int.add_comm (f 0), ih (fun i => f (i + 1))]
      congr 1
      apply finSumInt_congr
      intro i hi
      have hidx : m - 1 - i + 1 = m - i := by omega
      rw [hidx]
  rw [hrev (k + 1)]
  apply finSumInt_congr
  intro i hi
  simp only [Nat.add_sub_cancel]
  have hsub : k - (k - i) = i := by omega
  rw [hsub, Int.mul_comm]

theorem polyAdd_comm (P Q : IntPoly) : PolyEq (polyAdd P Q) (polyAdd Q P) := by
  intro k; rw [polyCoeff_add, polyCoeff_add, Int.add_comm]

theorem polyAdd_assoc (P Q R : IntPoly) :
    PolyEq (polyAdd (polyAdd P Q) R) (polyAdd P (polyAdd Q R)) := by
  intro k; simp [Int.add_assoc]

theorem polyMul_add (P Q R : IntPoly) :
    PolyEq (polyMul P (polyAdd Q R)) (polyAdd (polyMul P Q) (polyMul P R)) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_add, polyCoeff_mul, polyCoeff_mul, ← finSumInt_add]
  apply finSumInt_congr
  intro i _
  rw [polyCoeff_add, Int.mul_add]

theorem polyAdd_mul (P Q R : IntPoly) :
    PolyEq (polyMul (polyAdd P Q) R) (polyAdd (polyMul P R) (polyMul Q R)) := by
  intro k
  rw [polyMul_comm (polyAdd P Q) R k, polyMul_add R P Q k, polyCoeff_add,
      polyMul_comm R P k, polyMul_comm R Q k, ← polyCoeff_add]

theorem polyScale_mul (c : Int) (P Q : IntPoly) :
    PolyEq (polyMul (polyScale c P) Q) (polyScale c (polyMul P Q)) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_scale, polyCoeff_mul, ← finSumInt_mul_left]
  apply finSumInt_congr
  intro i _
  rw [polyCoeff_scale, Int.mul_assoc]

theorem polyMul_scale (P : IntPoly) (c : Int) (Q : IntPoly) :
    PolyEq (polyMul P (polyScale c Q)) (polyScale c (polyMul P Q)) := by
  intro k
  rw [polyMul_comm P (polyScale c Q) k, polyScale_mul c Q P k,
      polyCoeff_scale, polyMul_comm Q P k, ← polyCoeff_scale]

theorem PolyEq.mul_left {P1 P2 : IntPoly} (Q : IntPoly) (h : PolyEq P1 P2) :
    PolyEq (polyMul P1 Q) (polyMul P2 Q) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_mul]
  apply finSumInt_congr
  intro i _; rw [h i]

theorem PolyEq.mul_right (P : IntPoly) {Q1 Q2 : IntPoly} (h : PolyEq Q1 Q2) :
    PolyEq (polyMul P Q1) (polyMul P Q2) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_mul]
  apply finSumInt_congr
  intro i _; rw [h (k - i)]

theorem PolyEq.add_congr {A1 A2 B1 B2 : IntPoly} (h1 : PolyEq A1 A2) (h2 : PolyEq B1 B2) :
    PolyEq (polyAdd A1 B1) (polyAdd A2 B2) := by
  intro k; rw [polyCoeff_add, polyCoeff_add, h1 k, h2 k]

theorem PolyEq.deriv_congr {P Q : IntPoly} (h : PolyEq P Q) :
    PolyEq (polyDeriv P) (polyDeriv Q) := by
  intro k; rw [polyCoeff_deriv, polyCoeff_deriv, h (k + 1)]

theorem polyDeriv_add (P Q : IntPoly) :
    PolyEq (polyDeriv (polyAdd P Q)) (polyAdd (polyDeriv P) (polyDeriv Q)) := by
  intro k
  rw [polyCoeff_deriv, polyCoeff_add, polyCoeff_add, polyCoeff_deriv, polyCoeff_deriv, Int.mul_add]

theorem polyDeriv_scale (c : Int) (P : IntPoly) :
    PolyEq (polyDeriv (polyScale c P)) (polyScale c (polyDeriv P)) := by
  intro k
  rw [polyCoeff_deriv, polyCoeff_scale, polyCoeff_scale, polyCoeff_deriv]
  grind

theorem polyDeriv_cons (c : Int) (cs : IntPoly) :
    PolyEq (polyDeriv (c :: cs)) (polyAdd cs (0 :: polyDeriv cs)) := by
  intro k
  rw [polyCoeff_deriv, polyCoeff_add]
  cases k with
  | zero =>
    simp
  | succ k' =>
    simp only [polyCoeff_cons_succ, polyCoeff_deriv]
    have h1 : Int.ofNat (k' + 1 + 1) = 1 + Int.ofNat (k' + 1) := by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [h1, Int.add_mul, Int.one_mul]

theorem polyMul_zero_cons (P Q : IntPoly) :
    PolyEq (polyMul (0 :: P) Q) (0 :: polyMul P Q) := by
  intro k
  rw [polyMul_cons, polyCoeff_add, polyCoeff_scale, Int.zero_mul, Int.zero_add]

theorem polyMul_assoc (P Q R : IntPoly) :
    PolyEq (polyMul (polyMul P Q) R) (polyMul P (polyMul Q R)) := by
  induction P with
  | nil => intro k; rfl
  | cons p ps ih =>
    intro k
    rw [polyMul_cons, polyMul_cons]
    have h1 := polyAdd_mul (polyScale p Q) (0 :: polyMul ps Q) R k
    rw [h1, polyCoeff_add, polyCoeff_add]
    have hleft : polyCoeff (polyMul (polyScale p Q) R) k =
        polyCoeff (polyScale p (polyMul Q R)) k := polyScale_mul p Q R k
    have hright : polyCoeff (polyMul (0 :: polyMul ps Q) R) k =
        polyCoeff (0 :: polyMul ps (polyMul Q R)) k := by
      rw [polyMul_zero_cons]
      cases k with
      | zero => rfl
      | succ k' => simp [ih k']
    rw [hleft, hright]

theorem polyDeriv_mul (P Q : IntPoly) :
    PolyEq (polyDeriv (polyMul P Q))
      (polyAdd (polyMul (polyDeriv P) Q) (polyMul P (polyDeriv Q))) := by
  induction P with
  | nil => intro k; rfl
  | cons p ps ih =>
    intro k
    rw [polyMul_cons (p := p), polyMul_cons (p := p)]
    rw [polyDeriv_add _ _ k, polyCoeff_add, polyDeriv_scale p Q k]
    have h0 : PolyEq (polyDeriv (0 :: polyMul ps Q))
        (polyAdd (polyMul ps Q) (0 :: polyAdd (polyMul (polyDeriv ps) Q) (polyMul ps (polyDeriv Q)))) := by
      apply PolyEq.trans (polyDeriv_cons 0 (polyMul ps Q))
      apply PolyEq.add_congr (PolyEq.refl _)
      intro m; cases m with
      | zero => rfl
      | succ m' => exact ih m'
    rw [h0 k]
    have hdp : PolyEq (polyMul (polyDeriv (p :: ps)) Q)
        (polyAdd (polyMul ps Q) (0 :: polyMul (polyDeriv ps) Q)) := by
      apply PolyEq.trans (PolyEq.mul_left Q (polyDeriv_cons p ps))
      apply PolyEq.trans (polyAdd_mul ps (0 :: polyDeriv ps) Q)
      apply PolyEq.add_congr (PolyEq.refl _) (polyMul_zero_cons (polyDeriv ps) Q)
    rw [polyCoeff_add, polyCoeff_add, hdp k]
    simp only [polyCoeff_add, polyCoeff_scale]
    cases k with
    | zero =>
      simp only [polyCoeff_cons_zero]
      omega
    | succ k' =>
      simp only [polyCoeff_cons_succ, polyCoeff_add]
      omega

theorem polyComp_add (A B Q : IntPoly) :
    PolyEq (polyComp (polyAdd A B) Q) (polyAdd (polyComp A Q) (polyComp B Q)) := by
  induction A generalizing B with
  | nil => intro m; simp [polyAdd, polyComp]
  | cons a as iha =>
    cases B with
    | nil => intro m; simp [polyAdd, polyComp]
    | cons b bs =>
      intro m
      simp only [polyAdd]
      rw [polyComp_cons, polyComp_cons, polyComp_cons, polyCoeff_add, polyCoeff_add, polyCoeff_add]
      have hmul := PolyEq.trans (PolyEq.mul_right Q (iha bs)) (polyMul_add Q (polyComp as Q) (polyComp bs Q)) m
      rw [hmul, polyCoeff_add]
      cases m <;> simp <;> omega

theorem polyComp_congr_left {A1 A2 : IntPoly} (Q : IntPoly) (heq : PolyEq A1 A2) :
    PolyEq (polyComp A1 Q) (polyComp A2 Q) := by
  have htrim : ∀ L : IntPoly, PolyEq (polyComp (polyTrim L) Q) (polyComp L Q) := by
    intro L
    induction L with
    | nil => exact PolyEq.refl _
    | cons x xs ihL =>
      unfold polyTrim
      generalize ht : polyTrim xs = ts
      rw [ht] at ihL
      cases ts with
      | nil =>
        have h0 : PolyEq (polyComp xs Q) [] := PolyEq.symm ihL
        by_cases hx : (x == 0) = true
        · have hx0 : x = 0 := eq_of_beq hx
          simp only [hx, ↓reduceIte]
          intro idx
          rw [polyComp_cons, polyCoeff_add, PolyEq.mul_right Q h0 idx, polyMul_nil_right Q idx, hx0]
          cases idx <;> rfl
        · simp only [hx, Bool.false_eq_true, ↓reduceIte]
          intro idx
          rw [polyComp_cons, polyComp_cons, polyCoeff_add, polyCoeff_add,
              PolyEq.mul_right Q h0 idx, show polyComp [] Q = [] from rfl, polyMul_nil_right Q idx]
      | cons t ts' =>
        rw [polyComp_cons, polyComp_cons]
        exact PolyEq.add_congr (PolyEq.refl _) (PolyEq.mul_right Q ihL)
  intro m
  rw [← htrim A1 m, ← htrim A2 m, polyTrim_eq_of_PolyEq heq]

theorem polyDeriv_comp (P Q : IntPoly) :
    PolyEq (polyDeriv (polyComp P Q))
      (polyMul (polyDeriv Q) (polyComp (polyDeriv P) Q)) := by
  induction P with
  | nil =>
    intro k
    simp only [polyComp, polyDeriv]
    exact (polyMul_nil_right (polyDeriv Q) k).symm
  | cons c cs ih =>
    intro k
    rw [polyComp_cons]
    have h1 := polyDeriv_add [c] (polyMul Q (polyComp cs Q)) k
    rw [h1, polyCoeff_add]
    have hc0 : polyCoeff (polyDeriv [c]) k = 0 := by cases k <;> rfl
    rw [hc0, Int.zero_add, polyDeriv_mul Q (polyComp cs Q) k, polyCoeff_add]
    have h2 : PolyEq (polyMul Q (polyDeriv (polyComp cs Q)))
        (polyMul (polyDeriv Q) (polyMul Q (polyComp (polyDeriv cs) Q))) := by
      apply PolyEq.trans (PolyEq.mul_right Q ih)
      apply PolyEq.trans (PolyEq.symm (polyMul_assoc Q (polyDeriv Q) _))
      apply PolyEq.trans (PolyEq.mul_left _ (polyMul_comm Q (polyDeriv Q)))
      exact polyMul_assoc (polyDeriv Q) Q _
    rw [h2 k, ← polyCoeff_add, ← polyMul_add (polyDeriv Q) _ _ k]
    apply PolyEq.mul_right (polyDeriv Q)
    have hcomp_zcons : ∀ A : IntPoly, PolyEq (polyComp (0 :: A) Q) (polyMul Q (polyComp A Q)) := by
      intro A m
      rw [polyComp_cons, polyCoeff_add]
      cases m <;> simp
    apply PolyEq.symm
    apply PolyEq.trans (polyComp_congr_left Q (polyDeriv_cons c cs))
    apply PolyEq.trans (polyComp_add cs (0 :: polyDeriv cs) Q)
    exact PolyEq.add_congr (PolyEq.refl _) (hcomp_zcons (polyDeriv cs))

/-! ### Sigmoid Derivative Polynomials, Core Polynomials, Surjection Counts & Half-Degree Reduction -/

def sigmoidDerivPoly : Nat → IntPoly
  | 0 => [0, 1]
  | n + 1 => polyMul [0, 1, -1] (polyDeriv (sigmoidDerivPoly n))

theorem sigmoidDerivPoly_succ (n : Nat) :
    sigmoidDerivPoly (n + 1) = polyMul [0, 1, -1] (polyDeriv (sigmoidDerivPoly n)) := rfl

def corePoly : Nat → IntPoly
  | 0 => []
  | 1 => [1]
  | n + 2 =>
    polyAdd (polyMul [1, -2] (corePoly (n + 1)))
            (polyMul [0, 1, -1] (polyDeriv (corePoly (n + 1))))

theorem corePoly_succ_succ (n : Nat) :
    corePoly (n + 2) =
      polyAdd (polyMul [1, -2] (corePoly (n + 1)))
              (polyMul [0, 1, -1] (polyDeriv (corePoly (n + 1)))) := rfl

/-- Surjection counts `F(n, k) = k! S(n, k)`. -/
def surjCount : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * (surjCount n (k + 1) + surjCount n k)

/-- Half-degree symmetric polynomials `W_n(s)` where `s = X(1 - X)`. -/
def halfSigmoidPoly : Nat → IntPoly
  | 0 => []
  | 1 => [1]
  | n + 1 =>
    if n % 2 == 1 then
      polyDeriv (0 :: halfSigmoidPoly n)
    else
      polyAdd (polyMul [1, -6] (halfSigmoidPoly n))
              (polyMul [0, 1, -4] (polyDeriv (halfSigmoidPoly n)))

theorem halfSigmoidPoly_succ_succ (m : Nat) :
    halfSigmoidPoly (m + 2) =
      if (m + 1) % 2 == 1 then
        polyDeriv (0 :: halfSigmoidPoly (m + 1))
      else
        polyAdd (polyMul [1, -6] (halfSigmoidPoly (m + 1)))
                (polyMul [0, 1, -4] (polyDeriv (halfSigmoidPoly (m + 1)))) := rfl

/-- Classical Eulerian polynomials `A_n(u)` (`A_1(u) = 1`, `A_{n+1}(u) = (1 + n u) A_n(u) + (u - u²) A_n'(u)`). -/
def eulerianPoly : Nat → IntPoly
  | 0 => []
  | 1 => [1]
  | n + 1 =>
    polyAdd (polyMul [1, Int.ofNat n] (eulerianPoly n))
            (polyMul [0, 1, -1] (polyDeriv (eulerianPoly n)))

theorem sigmoidDerivPoly_eq_mul_core : ∀ n : Nat, 1 ≤ n →
    PolyEq (sigmoidDerivPoly n) (polyMul [0, 1, -1] (corePoly n))
  | 0, h => by omega
  | 1, _ => polyEq_of_trim_eq rfl
  | n + 2, _ => by
    have ih := sigmoidDerivPoly_eq_mul_core (n + 1) (by omega)
    rw [sigmoidDerivPoly_succ (n + 1), corePoly_succ_succ n]
    apply PolyEq.trans (PolyEq.mul_right [0, 1, -1] (PolyEq.deriv_congr ih))
    apply PolyEq.mul_right [0, 1, -1]
    apply PolyEq.trans (polyDeriv_mul [0, 1, -1] (corePoly (n + 1)))
    have hd : PolyEq (polyDeriv [0, 1, -1]) [1, -2] := by
      intro k
      cases k with
      | zero => rfl
      | succ k1 =>
        cases k1 with
        | zero => rfl
        | succ k2 => rfl
    exact PolyEq.add_congr (PolyEq.mul_left _ hd) (PolyEq.refl _)

def altSign (k : Nat) : Int :=
  if k % 2 == 0 then 1 else -1

theorem altSign_succ (k : Nat) : altSign (k + 1) = - altSign k := by
  unfold altSign
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h0 : k % 2 = 1 := by omega
    have h1 : (k + 1) % 2 = 0 := by omega
    simp [h0, h1]

theorem polyCoeff_mul_linear (a b : Int) (Q : IntPoly) (k : Nat) :
    polyCoeff (polyMul [a, b] Q) k =
      a * polyCoeff Q k + b * (if k == 0 then 0 else polyCoeff Q (k - 1)) := by
  rw [polyMul_cons, polyMul_cons, polyCoeff_add, polyCoeff_scale]
  cases k with
  | zero => simp
  | succ k' =>
    rw [nat_beq_false_of_ne (by omega)]
    simp only [polyCoeff_cons_succ, polyCoeff_add, polyCoeff_scale, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
    have hz : polyCoeff (0 :: polyMul [] Q) k' = 0 := by cases k' <;> rfl
    rw [hz, Int.add_zero]

theorem polyCoeff_mul_quad_zero (b c : Int) (Q : IntPoly) (k : Nat) :
    polyCoeff (polyMul [0, b, c] Q) k =
      b * (if k == 0 then 0 else polyCoeff Q (k - 1)) +
      c * (if k ≤ 1 then 0 else polyCoeff Q (k - 2)) := by
  rw [polyMul_cons, polyMul_cons, polyMul_cons, polyCoeff_add, polyCoeff_scale, Int.zero_mul, Int.zero_add]
  cases k with
  | zero => simp
  | succ k1 =>
    cases k1 with
    | zero =>
      have h10 : (1 == 0) = false := rfl
      rw [h10]
      simp
    | succ k2 =>
      rw [nat_beq_false_of_ne (by omega)]
      have hnot1 : ¬ (k2 + 2 ≤ 1) := by omega
      simp only [polyCoeff_cons_succ, polyCoeff_add, polyCoeff_scale, Bool.false_eq_true, ↓reduceIte, hnot1, Nat.add_sub_cancel]
      have hz : polyCoeff (0 :: polyMul [] Q) k2 = 0 := by cases k2 <;> rfl
      have hsub : k2 + 2 - 2 = k2 := by omega
      rw [hz, Int.add_zero, hsub]

theorem polyCoeff_mul_one_minus_2X (Q : IntPoly) (k : Nat) :
    polyCoeff (polyMul [1, -2] Q) k =
      polyCoeff Q k - 2 * (if k == 0 then 0 else polyCoeff Q (k - 1)) := by
  rw [polyCoeff_mul_linear 1 (-2) Q k]
  omega

theorem polyCoeff_mul_X_minus_X2 (Q : IntPoly) (k : Nat) :
    polyCoeff (polyMul [0, 1, -1] Q) k =
      (if k == 0 then 0 else polyCoeff Q (k - 1)) -
      (if k ≤ 1 then 0 else polyCoeff Q (k - 2)) := by
  rw [polyCoeff_mul_quad_zero 1 (-1) Q k]
  omega

theorem corePoly_coeff_surj : ∀ (n : Nat), 1 ≤ n → ∀ k : Nat,
    polyCoeff (corePoly n) k = altSign k * Int.ofNat (surjCount n (k + 1))
  | 0, h => by omega
  | 1, _ => by
    intro k
    cases k with
    | zero => rfl
    | succ k' => simp [corePoly, surjCount]
  | n + 2, _ => by
    have ih := corePoly_coeff_surj (n + 1) (by omega)
    intro k
    rw [corePoly_succ_succ n, polyCoeff_add, polyCoeff_mul_one_minus_2X, polyCoeff_mul_X_minus_X2]
    cases k with
    | zero =>
      simp [ih 0, altSign, surjCount]
    | succ k1 =>
      cases k1 with
      | zero =>
        have h10 : (1 == 0) = false := rfl
        rw [h10]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
          Nat.le_refl, polyCoeff_deriv, ih 1, ih 0]
        change (altSign 1 * Int.ofNat (surjCount (n + 1) 2) - 2 * (altSign 0 * Int.ofNat (surjCount (n + 1) 1))) +
          (Int.ofNat 1 * (altSign 1 * Int.ofNat (surjCount (n + 1) 2)) - 0) =
          altSign 1 * Int.ofNat (2 * (surjCount (n + 1) 2 + surjCount (n + 1) 1))
        simp only [altSign]
        have hm0 : (0 % 2 == 0) = true := rfl
        have hm1 : (1 % 2 == 0) = false := rfl
        rw [hm0, hm1]
        simp only [↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast]
        push_cast
        omega
      | succ k2 =>
        have hnot1 : ¬ (k2 + 2 ≤ 1) := by omega
        rw [nat_beq_false_of_ne (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte, hnot1, Nat.add_sub_cancel, polyCoeff_deriv]
        have hsub2 : k2 + 2 - 2 = k2 := by omega
        rw [hsub2, ih (k2 + 2), ih (k2 + 1)]
        have has : altSign (k2 + 2) = - altSign (k2 + 1) := altSign_succ (k2 + 1)
        change (altSign (k2 + 2) * Int.ofNat (surjCount (n + 1) (k2 + 3)) -
                2 * (altSign (k2 + 1) * Int.ofNat (surjCount (n + 1) (k2 + 2)))) +
               (Int.ofNat (k2 + 2) * (altSign (k2 + 2) * Int.ofNat (surjCount (n + 1) (k2 + 3))) -
                Int.ofNat (k2 + 1) * (altSign (k2 + 1) * Int.ofNat (surjCount (n + 1) (k2 + 2)))) =
               altSign (k2 + 2) * Int.ofNat ((k2 + 3) * (surjCount (n + 1) (k2 + 3) + surjCount (n + 1) (k2 + 2)))
        rw [has]
        simp only [Int.ofNat_eq_natCast]
        push_cast
        grind

theorem surjCount_one : ∀ n : Nat, 1 ≤ n → surjCount n 1 = 1
  | 0, h => by omega
  | 1, _ => rfl
  | n + 2, _ => by
    unfold surjCount
    rw [surjCount_one (n + 1) (by omega)]
    rfl

theorem surjCount_gt : ∀ n k : Nat, n < k → surjCount n k = 0
  | 0, 0, h => by omega
  | 0, k + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    unfold surjCount
    rw [surjCount_gt n (k + 1) (by omega), surjCount_gt n k (by omega)]
    rfl

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem surjCount_diag : ∀ n : Nat, surjCount n n = natFact n
  | 0 => rfl
  | n + 1 => by
    unfold surjCount natFact
    rw [surjCount_gt n (n + 1) (by omega), Nat.zero_add, surjCount_diag n]

theorem corePoly_zero_coeff (n : Nat) (hn : 1 ≤ n) : polyCoeff (corePoly n) 0 = 1 := by
  rw [corePoly_coeff_surj n hn 0, surjCount_one n hn]
  rfl

theorem corePoly_top_coeff (n : Nat) (hn : 1 ≤ n) :
    polyCoeff (corePoly n) (n - 1) = altSign (n - 1) * Int.ofNat (natFact n) := by
  rw [corePoly_coeff_surj n hn (n - 1)]
  have h1 : n - 1 + 1 = n := by omega
  rw [h1, surjCount_diag n]

theorem corePoly_gt_coeff (n k : Nat) (hn : 1 ≤ n) (hk : n - 1 < k) :
    polyCoeff (corePoly n) k = 0 := by
  rw [corePoly_coeff_surj n hn k, surjCount_gt n (k + 1) (by omega)]
  simp

/-! ### Reflection Symmetry `P_n(1 - X) = (-1)^{n-1} P_n(X)` and `Q_n(1 - X) = (-1)^{n-1} Q_n(X)` -/

theorem polyComp_scale (c : Int) (P Q : IntPoly) :
    PolyEq (polyComp (polyScale c P) Q) (polyScale c (polyComp P Q)) := by
  induction P with
  | nil => intro k; rfl
  | cons p ps ih =>
    intro k
    simp only [polyScale]
    rw [polyComp_cons, polyComp_cons, polyCoeff_add, polyCoeff_scale, polyCoeff_add]
    have hm := PolyEq.trans (PolyEq.mul_right Q ih) (polyMul_scale Q c (polyComp ps Q)) k
    rw [hm, polyCoeff_scale]
    cases k <;> simp [Int.mul_add]

theorem polyComp_mul (A B Q : IntPoly) :
    PolyEq (polyComp (polyMul A B) Q) (polyMul (polyComp A Q) (polyComp B Q)) := by
  induction A with
  | nil => intro k; rfl
  | cons a as ih =>
    rw [polyMul_cons, polyComp_cons]
    apply PolyEq.trans (polyComp_add (polyScale a B) (0 :: polyMul as B) Q)
    rw [polyComp_cons]
    have hz : PolyEq (polyAdd [0] (polyMul Q (polyComp (polyMul as B) Q)))
        (polyMul Q (polyMul (polyComp as Q) (polyComp B Q))) := by
      intro k
      rw [polyCoeff_add]
      have h0 : polyCoeff ([0] : IntPoly) k = 0 := by cases k <;> rfl
      rw [h0, Int.zero_add]
      exact PolyEq.mul_right Q ih k
    apply PolyEq.trans (PolyEq.add_congr (polyComp_scale a B Q) hz)
    have hrhs : PolyEq (polyMul (polyAdd [a] (polyMul Q (polyComp as Q))) (polyComp B Q))
        (polyAdd (polyScale a (polyComp B Q))
                 (polyMul Q (polyMul (polyComp as Q) (polyComp B Q)))) := by
      apply PolyEq.trans (polyAdd_mul [a] (polyMul Q (polyComp as Q)) (polyComp B Q))
      exact PolyEq.add_congr (polyMul_const_left a (polyComp B Q))
                             (polyMul_assoc Q (polyComp as Q) (polyComp B Q))
    exact PolyEq.symm hrhs

theorem sigmoidDerivPoly_reflect : ∀ n : Nat, 1 ≤ n →
    PolyEq (polyComp (sigmoidDerivPoly n) [1, -1])
           (polyScale (altSign (n - 1)) (sigmoidDerivPoly n))
  | 0, h => by omega
  | 1, _ => polyEq_of_trim_eq rfl
  | n + 2, _ => by
    have ih := sigmoidDerivPoly_reflect (n + 1) (by omega)
    have hderiv_lhs := polyDeriv_comp (sigmoidDerivPoly (n + 1)) [1, -1]
    have hderiv_rhs : PolyEq (polyDeriv (polyComp (sigmoidDerivPoly (n + 1)) [1, -1]))
        (polyScale (altSign n) (polyDeriv (sigmoidDerivPoly (n + 1)))) := by
      apply PolyEq.trans (PolyEq.deriv_congr ih)
      exact polyDeriv_scale (altSign n) (sigmoidDerivPoly (n + 1))
    have hdm1 : ∀ A : IntPoly, PolyEq (polyMul (polyDeriv [1, -1]) A) (polyScale (-1) A) := by
      intro A
      have hd : PolyEq (polyDeriv [1, -1]) [-1] := polyEq_of_trim_eq rfl
      exact PolyEq.trans (PolyEq.mul_left A hd) (polyMul_const_left (-1) A)
    have hcomp_d : PolyEq (polyComp (polyDeriv (sigmoidDerivPoly (n + 1))) [1, -1])
        (polyScale (altSign (n + 1)) (polyDeriv (sigmoidDerivPoly (n + 1)))) := by
      intro k
      have h1 := (PolyEq.trans (PolyEq.symm (hdm1 _)) (PolyEq.trans (PolyEq.symm hderiv_lhs) hderiv_rhs)) k
      simp only [polyCoeff_scale, altSign_succ] at h1 ⊢
      grind
    rw [sigmoidDerivPoly_succ (n + 1)]
    apply PolyEq.trans (polyComp_mul [0, 1, -1] (polyDeriv (sigmoidDerivPoly (n + 1))) [1, -1])
    have hbase : PolyEq (polyComp [0, 1, -1] [1, -1]) [0, 1, -1] := polyEq_of_trim_eq rfl
    apply PolyEq.trans (PolyEq.trans (PolyEq.mul_left _ hbase) (PolyEq.mul_right [0, 1, -1] hcomp_d))
    exact polyMul_scale [0, 1, -1] (altSign (n + 1)) _

/-! ### Half-Degree Symmetric Reduction `W_n(X(1 - X))` -/

theorem corePoly_half_reduction : ∀ n : Nat, 1 ≤ n →
    if n % 2 == 1 then
      PolyEq (corePoly n) (polyComp (halfSigmoidPoly n) [0, 1, -1])
    else
      PolyEq (corePoly n) (polyMul [1, -2] (polyComp (halfSigmoidPoly n) [0, 1, -1]))
  | 0, h => by omega
  | 1, _ => by
    have h1 : (1 % 2 == 1) = true := rfl
    rw [h1]
    simp only [↓reduceIte]
    exact polyEq_of_trim_eq rfl
  | n + 2, _ => by
    have ih := corePoly_half_reduction (n + 1) (by omega)
    have hds : PolyEq (polyDeriv [0, 1, -1]) [1, -2] := by
      intro k
      cases k with
      | zero => rfl
      | succ k1 => cases k1 <;> rfl
    by_cases hodd : (n + 1) % 2 = 1
    · have hb_odd : ((n + 1) % 2 == 1) = true := beq_iff_eq.mpr hodd
      have hb_even : ((n + 2) % 2 == 1) = false := nat_beq_false_of_ne (by omega)
      rw [hb_odd] at ih
      simp only [↓reduceIte] at ih
      rw [hb_even]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hw : halfSigmoidPoly (n + 2) = polyDeriv (0 :: halfSigmoidPoly (n + 1)) := by
        rw [halfSigmoidPoly_succ_succ n, hb_odd]; rfl
      rw [hw, corePoly_succ_succ n]
      have hdW : PolyEq (polyComp (polyDeriv (0 :: halfSigmoidPoly (n + 1))) [0, 1, -1])
          (polyAdd (polyComp (halfSigmoidPoly (n + 1)) [0, 1, -1])
                   (polyMul [0, 1, -1] (polyComp (polyDeriv (halfSigmoidPoly (n + 1))) [0, 1, -1]))) := by
        apply PolyEq.trans (polyComp_congr_left [0, 1, -1] (polyDeriv_cons 0 (halfSigmoidPoly (n + 1))))
        apply PolyEq.trans (polyComp_add _ _ [0, 1, -1])
        apply PolyEq.add_congr (PolyEq.refl _)
        intro idx
        rw [polyComp_cons, polyCoeff_add]
        cases idx <;> simp
      have hQd : PolyEq (polyDeriv (corePoly (n + 1)))
          (polyMul [1, -2] (polyComp (polyDeriv (halfSigmoidPoly (n + 1))) [0, 1, -1])) := by
        apply PolyEq.trans (PolyEq.deriv_congr ih)
        apply PolyEq.trans (polyDeriv_comp (halfSigmoidPoly (n + 1)) [0, 1, -1])
        exact PolyEq.mul_left _ hds
      apply PolyEq.trans (PolyEq.add_congr (PolyEq.mul_right [1, -2] ih) (PolyEq.mul_right [0, 1, -1] hQd))
      have hswap : PolyEq (polyMul [0, 1, -1] (polyMul [1, -2] (polyComp (polyDeriv (halfSigmoidPoly (n + 1))) [0, 1, -1])))
          (polyMul [1, -2] (polyMul [0, 1, -1] (polyComp (polyDeriv (halfSigmoidPoly (n + 1))) [0, 1, -1]))) := by
        apply PolyEq.trans (PolyEq.symm (polyMul_assoc _ _ _))
        apply PolyEq.trans (PolyEq.mul_left _ (polyMul_comm [0, 1, -1] [1, -2]))
        exact polyMul_assoc _ _ _
      apply PolyEq.trans (PolyEq.add_congr (PolyEq.refl _) hswap)
      apply PolyEq.trans (PolyEq.symm (polyMul_add [1, -2] _ _))
      exact PolyEq.mul_right [1, -2] (PolyEq.symm hdW)
    · have hodd2 : (n + 2) % 2 = 1 := by omega
      have hb_even : ((n + 1) % 2 == 1) = false := nat_beq_false_of_ne hodd
      have hb_odd2 : ((n + 2) % 2 == 1) = true := beq_iff_eq.mpr hodd2
      rw [hb_even] at ih
      simp only [Bool.false_eq_true, ↓reduceIte] at ih
      rw [hb_odd2]
      simp only [↓reduceIte]
      have hw : halfSigmoidPoly (n + 2) =
          polyAdd (polyMul [1, -6] (halfSigmoidPoly (n + 1)))
                  (polyMul [0, 1, -4] (polyDeriv (halfSigmoidPoly (n + 1)))) := by
        rw [halfSigmoidPoly_succ_succ n, hb_even]; rfl
      rw [hw, corePoly_succ_succ n]
      let S_poly : IntPoly := [0, 1, -1]
      let Z_poly : IntPoly := [1, -2]
      let W_comp : IntPoly := polyComp (halfSigmoidPoly (n + 1)) S_poly
      let Wd_comp : IntPoly := polyComp (polyDeriv (halfSigmoidPoly (n + 1))) S_poly
      have hdZ : PolyEq (polyDeriv Z_poly) [-2] := by
        intro k; cases k <;> rfl
      have hQd : PolyEq (polyDeriv (corePoly (n + 1)))
          (polyAdd (polyScale (-2) W_comp)
                   (polyMul (polyMul Z_poly Z_poly) Wd_comp)) := by
        apply PolyEq.trans (PolyEq.deriv_congr ih)
        apply PolyEq.trans (polyDeriv_mul Z_poly W_comp)
        have hleft : PolyEq (polyMul (polyDeriv Z_poly) W_comp) (polyScale (-2) W_comp) :=
          PolyEq.trans (PolyEq.mul_left W_comp hdZ) (polyMul_const_left (-2) W_comp)
        have hright : PolyEq (polyMul Z_poly (polyDeriv W_comp))
            (polyMul (polyMul Z_poly Z_poly) Wd_comp) := by
          apply PolyEq.trans (PolyEq.mul_right Z_poly (polyDeriv_comp _ _))
          apply PolyEq.trans (PolyEq.mul_right Z_poly (PolyEq.mul_left _ hds))
          exact PolyEq.symm (polyMul_assoc Z_poly Z_poly Wd_comp)
        exact PolyEq.add_congr hleft hright
      have h16 : PolyEq (polyComp [1, -6] S_poly) [1, -6, 6] := polyEq_of_trim_eq rfl
      have h014 : PolyEq (polyComp [0, 1, -4] S_poly) (polyMul S_poly (polyMul Z_poly Z_poly)) := polyEq_of_trim_eq rfl
      have hZ2_sub_2S : PolyEq (polyAdd (polyMul Z_poly Z_poly) (polyMul S_poly [-2])) [1, -6, 6] := polyEq_of_trim_eq rfl
      apply PolyEq.trans (PolyEq.add_congr (PolyEq.mul_right Z_poly ih) (PolyEq.mul_right S_poly hQd))
      have hA : PolyEq (polyMul Z_poly (polyMul Z_poly W_comp)) (polyMul (polyMul Z_poly Z_poly) W_comp) :=
        PolyEq.symm (polyMul_assoc Z_poly Z_poly W_comp)
      have hB : PolyEq (polyMul S_poly (polyAdd (polyScale (-2) W_comp) (polyMul (polyMul Z_poly Z_poly) Wd_comp)))
          (polyAdd (polyMul (polyMul S_poly [-2]) W_comp)
                   (polyMul (polyMul S_poly (polyMul Z_poly Z_poly)) Wd_comp)) := by
        apply PolyEq.trans (polyMul_add S_poly _ _)
        have hb1 : PolyEq (polyMul S_poly (polyScale (-2) W_comp)) (polyMul (polyMul S_poly [-2]) W_comp) := by
          apply PolyEq.trans (PolyEq.mul_right S_poly (PolyEq.symm (polyMul_const_left (-2) W_comp)))
          exact PolyEq.symm (polyMul_assoc S_poly [-2] W_comp)
        have hb2 : PolyEq (polyMul S_poly (polyMul (polyMul Z_poly Z_poly) Wd_comp))
            (polyMul (polyMul S_poly (polyMul Z_poly Z_poly)) Wd_comp) :=
          PolyEq.symm (polyMul_assoc S_poly _ Wd_comp)
        exact PolyEq.add_congr hb1 hb2
      apply PolyEq.trans (PolyEq.add_congr hA hB)
      apply PolyEq.trans (PolyEq.symm (polyAdd_assoc _ _ _))
      have hcomb : PolyEq (polyAdd (polyMul (polyMul Z_poly Z_poly) W_comp)
                                   (polyMul (polyMul S_poly [-2]) W_comp))
          (polyMul (polyComp [1, -6] S_poly) W_comp) := by
        apply PolyEq.trans (PolyEq.symm (polyAdd_mul _ _ W_comp))
        exact PolyEq.mul_left W_comp (PolyEq.trans hZ2_sub_2S (PolyEq.symm h16))
      apply PolyEq.trans (PolyEq.add_congr hcomb (PolyEq.mul_left Wd_comp (PolyEq.symm h014)))
      apply PolyEq.symm
      apply PolyEq.trans (polyComp_add _ _ S_poly)
      exact PolyEq.add_congr (polyComp_mul [1, -6] _ S_poly) (polyComp_mul [0, 1, -4] _ S_poly)

/-! ### Classical Eulerian Polynomial Bridge -/

def eulerianTransformAux (A : IntPoly) : Nat → Nat → IntPoly
  | _, 0 => []
  | j, r + 1 =>
    polyAdd (polyScale (altSign j * polyCoeff A j)
              (polyMul (polyPow [0, 1] j) (polyPow [1, -1] r)))
            (eulerianTransformAux A (j + 1) r)

/-- Transforms `A_n(u)` into `∑_{j=0}^{n-1} (-1)^j A_{n, j} X^j (1 - X)^{n - 1 - j}`. -/
def eulerianTransform (n : Nat) : IntPoly :=
  eulerianTransformAux (eulerianPoly n) 0 n

theorem polyCoeff_eulerian_gt : ∀ t : Nat, 1 ≤ t → ∀ idx : Nat, t ≤ idx →
    polyCoeff (eulerianPoly t) idx = 0 := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t' iht =>
    intro _ idx hidx
    cases t' with
    | zero =>
      cases idx with
      | zero => omega
      | succ _ => rfl
    | succ t'' =>
      change polyCoeff (polyAdd (polyMul [1, Int.ofNat (t'' + 1)] (eulerianPoly (t'' + 1)))
        (polyMul [0, 1, -1] (polyDeriv (eulerianPoly (t'' + 1))))) idx = 0
      rw [polyCoeff_add, polyCoeff_mul_linear, polyCoeff_mul_X_minus_X2]
      have h0 : (idx == 0) = false := nat_beq_false_of_ne (by omega)
      have hnot1 : ¬ (idx ≤ 1) := by omega
      rw [h0]
      simp only [Bool.false_eq_true, ↓reduceIte, hnot1, polyCoeff_deriv]
      have hs1 : idx - 1 + 1 = idx := by omega
      have hs2 : idx - 2 + 1 = idx - 1 := by omega
      rw [hs1, hs2, iht (by omega) idx (by omega), iht (by omega) (idx - 1) (by omega)]
      omega

theorem polyCoeff_eulerian_rec (n j : Nat) (hn : 1 ≤ n) :
    polyCoeff (eulerianPoly (n + 1)) j =
      Int.ofNat (j + 1) * polyCoeff (eulerianPoly n) j +
      (if j == 0 then 0 else Int.ofNat (n + 1 - j) * polyCoeff (eulerianPoly n) (j - 1)) := by
  cases n with
  | zero => omega
  | succ m =>
    change polyCoeff (polyAdd (polyMul [1, Int.ofNat (m + 1)] (eulerianPoly (m + 1)))
      (polyMul [0, 1, -1] (polyDeriv (eulerianPoly (m + 1))))) j = _
    rw [polyCoeff_add, polyCoeff_mul_linear, polyCoeff_mul_X_minus_X2]
    cases j with
    | zero =>
      simp
    | succ j1 =>
      cases j1 with
      | zero =>
        have h10 : (1 == 0) = false := rfl
        rw [h10]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, Nat.le_refl, polyCoeff_deriv, Int.ofNat_eq_natCast]
        push_cast
        grind
      | succ j2 =>
        rw [nat_beq_false_of_ne (by omega)]
        have hnot1 : ¬ (j2 + 2 ≤ 1) := by omega
        simp only [Bool.false_eq_true, ↓reduceIte, hnot1, Nat.add_sub_cancel, polyCoeff_deriv]
        have hsub2 : j2 + 2 - 2 = j2 := by omega
        rw [hsub2]
        by_cases hle : j2 + 2 ≤ m + 2
        · rw [int_ofNat_sub hle]
          simp only [Int.ofNat_eq_natCast]
          push_cast
          grind
        · rw [polyCoeff_eulerian_gt (m + 1) (by omega) (j2 + 1) (by omega),
              polyCoeff_eulerian_gt (m + 1) (by omega) (j2 + 2) (by omega)]
          simp

theorem polyDeriv_X_pow_one_sub_X_pow (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    PolyEq (polyDeriv (polyMul (polyPow [0, 1] a) (polyPow [1, -1] b)))
      (polyAdd (polyScale (Int.ofNat a) (polyMul (polyPow [0, 1] (a - 1)) (polyPow [1, -1] b)))
               (polyScale (- Int.ofNat b) (polyMul (polyPow [0, 1] a) (polyPow [1, -1] (b - 1))))) := by
  have hdX : ∀ m : Nat, 1 ≤ m →
      PolyEq (polyDeriv (polyPow [0, 1] m)) (polyScale (Int.ofNat m) (polyPow [0, 1] (m - 1))) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m' ihm =>
      intro _
      cases m' with
      | zero =>
        intro k; cases k <;> rfl
      | succ m'' =>
        rw [polyPow_succ [0, 1] (m'' + 1)]
        apply PolyEq.trans (polyDeriv_mul [0, 1] (polyPow [0, 1] (m'' + 1)))
        have hd1 : PolyEq (polyDeriv [0, 1]) [1] := by intro k; cases k <;> rfl
        have hleft : PolyEq (polyMul (polyDeriv [0, 1]) (polyPow [0, 1] (m'' + 1)))
            (polyPow [0, 1] (m'' + 1)) := by
          apply PolyEq.trans (PolyEq.mul_left _ hd1)
          intro k; rw [polyMul_const_left 1 _ k, polyCoeff_scale, Int.one_mul]
        have hright : PolyEq (polyMul [0, 1] (polyDeriv (polyPow [0, 1] (m'' + 1))))
            (polyScale (Int.ofNat (m'' + 1)) (polyPow [0, 1] (m'' + 1))) := by
          apply PolyEq.trans (PolyEq.mul_right [0, 1] (ihm (by omega)))
          simp only [Nat.add_sub_cancel]
          exact polyMul_scale [0, 1] (Int.ofNat (m'' + 1)) (polyPow [0, 1] m'')
        apply PolyEq.trans (PolyEq.add_congr hleft hright)
        intro k
        simp only [Nat.add_sub_cancel, polyCoeff_add, polyCoeff_scale]
        have hm2 : Int.ofNat (m'' + 2) = 1 + Int.ofNat (m'' + 1) := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [hm2, Int.add_mul, Int.one_mul]
  have hd1X : ∀ m : Nat, 1 ≤ m →
      PolyEq (polyDeriv (polyPow [1, -1] m)) (polyScale (- Int.ofNat m) (polyPow [1, -1] (m - 1))) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m' ihm =>
      intro _
      cases m' with
      | zero =>
        intro k; cases k <;> rfl
      | succ m'' =>
        rw [polyPow_succ [1, -1] (m'' + 1)]
        apply PolyEq.trans (polyDeriv_mul [1, -1] (polyPow [1, -1] (m'' + 1)))
        have hd1 : PolyEq (polyDeriv [1, -1]) [-1] := by intro k; cases k <;> rfl
        have hleft : PolyEq (polyMul (polyDeriv [1, -1]) (polyPow [1, -1] (m'' + 1)))
            (polyScale (-1) (polyPow [1, -1] (m'' + 1))) :=
          PolyEq.trans (PolyEq.mul_left _ hd1) (polyMul_const_left (-1) _)
        have hright : PolyEq (polyMul [1, -1] (polyDeriv (polyPow [1, -1] (m'' + 1))))
            (polyScale (- Int.ofNat (m'' + 1)) (polyPow [1, -1] (m'' + 1))) := by
          apply PolyEq.trans (PolyEq.mul_right [1, -1] (ihm (by omega)))
          simp only [Nat.add_sub_cancel]
          exact polyMul_scale [1, -1] (- Int.ofNat (m'' + 1)) (polyPow [1, -1] m'')
        apply PolyEq.trans (PolyEq.add_congr hleft hright)
        intro k
        simp only [Nat.add_sub_cancel, polyCoeff_add, polyCoeff_scale]
        have hm2 : - Int.ofNat (m'' + 2) = (-1) + (- Int.ofNat (m'' + 1)) := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [hm2, Int.add_mul]
  apply PolyEq.trans (polyDeriv_mul (polyPow [0, 1] a) (polyPow [1, -1] b))
  have hl : PolyEq (polyMul (polyDeriv (polyPow [0, 1] a)) (polyPow [1, -1] b))
      (polyScale (Int.ofNat a) (polyMul (polyPow [0, 1] (a - 1)) (polyPow [1, -1] b))) := by
    apply PolyEq.trans (PolyEq.mul_left _ (hdX a ha))
    exact polyScale_mul (Int.ofNat a) _ _
  have hr : PolyEq (polyMul (polyPow [0, 1] a) (polyDeriv (polyPow [1, -1] b)))
      (polyScale (- Int.ofNat b) (polyMul (polyPow [0, 1] a) (polyPow [1, -1] (b - 1)))) := by
    apply PolyEq.trans (PolyEq.mul_right _ (hd1X b hb))
    exact polyMul_scale _ (- Int.ofNat b) _
  exact PolyEq.add_congr hl hr

theorem eulerianTransform_eq_core : ∀ n : Nat, 1 ≤ n →
    PolyEq (eulerianTransform n) (corePoly n)
  | 0, h => by omega
  | 1, _ => by
    intro k; cases k <;> rfl
  | n + 2, _ => by
    have ih := eulerianTransform_eq_core (n + 1) (by omega)
    have hcore_d : PolyEq (polyDeriv (polyMul [0, 1, -1] (corePoly (n + 1)))) (corePoly (n + 2)) := by
      rw [corePoly_succ_succ n]
      apply PolyEq.trans (polyDeriv_mul [0, 1, -1] (corePoly (n + 1)))
      have hd : PolyEq (polyDeriv [0, 1, -1]) [1, -2] := by
        intro k; cases k with | zero => rfl | succ k1 => cases k1 <;> rfl
      exact PolyEq.add_congr (PolyEq.mul_left _ hd) (PolyEq.refl _)
    apply PolyEq.trans _ (PolyEq.trans (PolyEq.deriv_congr (PolyEq.mul_right [0, 1, -1] ih)) hcore_d)
    let term (m j : Nat) : IntPoly := polyMul (polyPow [0, 1] j) (polyPow [1, -1] m)
    have haux_sum : ∀ (A : IntPoly) (j r : Nat) (k : Nat),
        polyCoeff (eulerianTransformAux A j r) k =
          finSumInt r (fun i => altSign (j + i) * polyCoeff A (j + i) * polyCoeff (term (r - 1 - i) (j + i)) k) := by
      intro A j r
      induction r generalizing j with
      | zero => intro k; rfl
      | succ r' ihr =>
        intro k
        unfold eulerianTransformAux
        rw [polyCoeff_add, polyCoeff_scale, ihr (j + 1) k, finSumInt_succ_first]
        simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero]
        congr 1
        apply finSumInt_congr
        intro i hi
        have hj : j + 1 + i = j + (i + 1) := by omega
        have hr : r' - 1 - i = r' - (i + 1) := by omega
        rw [hj, hr]
    have hmul_s : ∀ (a b : Nat),
        PolyEq (polyMul [0, 1, -1] (term b a)) (term (b + 1) (a + 1)) := by
      intro a b
      have hs : PolyEq [0, 1, -1] (polyMul [0, 1] [1, -1]) := by
        intro k
        cases k with
        | zero => rfl
        | succ k1 => cases k1 with | zero => rfl | succ k2 => cases k2 <;> rfl
      dsimp only [term]
      apply PolyEq.trans (PolyEq.mul_left _ hs)
      apply PolyEq.trans (polyMul_assoc [0, 1] [1, -1] _)
      apply PolyEq.trans (PolyEq.mul_right [0, 1] (PolyEq.symm (polyMul_assoc [1, -1] _ _)))
      apply PolyEq.trans (PolyEq.mul_right [0, 1] (PolyEq.mul_left _ (polyMul_comm [1, -1] (polyPow [0, 1] a))))
      apply PolyEq.trans (PolyEq.mul_right [0, 1] (polyMul_assoc (polyPow [0, 1] a) [1, -1] _))
      exact PolyEq.symm (polyMul_assoc [0, 1] (polyPow [0, 1] a) _)
    intro k
    unfold eulerianTransform
    have haux_d : ∀ (A : IntPoly) (j r : Nat) (idx : Nat),
        polyCoeff (polyDeriv (polyMul [0, 1, -1] (eulerianTransformAux A j r))) idx =
          finSumInt r (fun i =>
            altSign (j + i) * polyCoeff A (j + i) *
              (Int.ofNat (j + i + 1) * polyCoeff (term (r - i) (j + i)) idx -
               Int.ofNat (r - i) * polyCoeff (term (r - 1 - i) (j + i + 1)) idx)) := by
      intro A j r
      induction r generalizing j with
      | zero =>
        intro idx
        dsimp only [eulerianTransformAux, finSumInt]
        exact PolyEq.deriv_congr (polyMul_nil_right [0, 1, -1]) idx
      | succ r' ihr =>
        intro idx
        unfold eulerianTransformAux
        rw [PolyEq.deriv_congr (polyMul_add [0, 1, -1] _ _) idx,
            polyDeriv_add _ _ idx, polyCoeff_add, ihr (j + 1) idx, finSumInt_succ_first]
        congr 1
        · rw [PolyEq.deriv_congr (polyMul_scale [0, 1, -1] _ _) idx,
              polyDeriv_scale _ _ idx, polyCoeff_scale,
              PolyEq.deriv_congr (hmul_s j r') idx,
              polyDeriv_X_pow_one_sub_X_pow (j + 1) (r' + 1) (by omega) (by omega) idx,
              polyCoeff_add, polyCoeff_scale, polyCoeff_scale]
          simp only [Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel, Int.ofNat_eq_natCast]
          push_cast
          grind
        · apply finSumInt_congr
          intro i hi
          have hj : j + 1 + i = j + (i + 1) := by omega
          have hr1 : r' - i = r' + 1 - (i + 1) := by omega
          have hr2 : r' - 1 - i = r' + 1 - 1 - (i + 1) := by omega
          rw [hj, hr1, hr2]
    rw [haux_sum (eulerianPoly (n + 2)) 0 (n + 2) k,
        haux_d (eulerianPoly (n + 1)) 0 (n + 1) k]
    simp only [Nat.zero_add]
    have hsub_sum : ∀ L (f g : Nat → Int), finSumInt L (fun i => f i - g i) = finSumInt L f - finSumInt L g := by
      intro L f g
      induction L with
      | zero => rfl
      | succ L' ihL => rw [finSumInt_succ, finSumInt_succ, finSumInt_succ, ihL]; omega
    let A_fn (i : Nat) : Int :=
      altSign i * polyCoeff (eulerianPoly (n + 1)) i * Int.ofNat (i + 1) * polyCoeff (term (n + 1 - i) i) k
    let B_fn (i : Nat) : Int :=
      altSign i * polyCoeff (eulerianPoly (n + 1)) i * Int.ofNat (n + 1 - i) * polyCoeff (term (n - i) (i + 1)) k
    have hrhs_rw : finSumInt (n + 1) (fun i =>
        altSign i * polyCoeff (eulerianPoly (n + 1)) i *
          (Int.ofNat (i + 1) * polyCoeff (term (n + 1 - i) i) k -
           Int.ofNat (n + 1 - i) * polyCoeff (term (n + 1 - 1 - i) (i + 1)) k)) =
        finSumInt (n + 1) (fun i => A_fn i - B_fn i) := by
      apply finSumInt_congr
      intro i _
      dsimp only [A_fn, B_fn]
      simp only [Nat.add_sub_cancel]
      grind
    rw [hrhs_rw, hsub_sum (n + 1) A_fn B_fn]
    have hA_ext : finSumInt (n + 1) A_fn =
        finSumInt (n + 2) (fun i => if i < n + 1 then A_fn i else 0) := by
      symm
      rw [finSumInt_succ (n + 1)]
      simp only [Nat.lt_irrefl, ↓reduceIte, Int.add_zero]
      apply finSumInt_congr
      intro i hi; simp [hi]
    have hB_ext : finSumInt (n + 1) B_fn =
        finSumInt (n + 2) (fun i => if i == 0 then 0 else B_fn (i - 1)) := by
      symm
      rw [finSumInt_succ_first (n + 1)]
      simp only [beq_self_eq_true, ↓reduceIte, Int.zero_add]
      apply finSumInt_congr
      intro i _
      rw [nat_beq_false_of_ne (by omega)]
      simp
    rw [hA_ext, hB_ext, ← hsub_sum (n + 2)]
    apply finSumInt_congr
    intro i hi
    rw [polyCoeff_eulerian_rec (n + 1) i (by omega)]
    by_cases hi0 : i = 0
    · subst hi0
      have hlt : 0 < n + 1 := by omega
      simp only [hlt, ↓reduceIte, beq_self_eq_true, Int.add_zero, Int.sub_zero, Nat.sub_zero, A_fn]
      grind
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      rw [nat_beq_false_of_ne (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have has : altSign (j + 1) = - altSign j := altSign_succ j
      have hsub_j : j + 1 - 1 = j := by omega
      rw [hsub_j]
      by_cases hlt : j + 1 < n + 1
      · simp only [hlt, ↓reduceIte, A_fn, B_fn, has]
        have hterm_shift : n - j = n + 1 - (j + 1) := by omega
        have hsub_n : n + 2 - (j + 1) = n + 1 - j := by omega
        rw [hterm_shift, hsub_n]
        grind
      · have hj_eq : j = n := by omega
        rw [hj_eq]
        simp only [Nat.lt_irrefl, ↓reduceIte, B_fn]
        rw [altSign_succ n, polyCoeff_eulerian_gt (n + 1) (by omega) (n + 1) (Nat.le_refl _)]
        have hsub1 : n + 2 - (n + 1) = 1 := by omega
        have hsub2 : n + 1 - n = 1 := by omega
        rw [hsub1, hsub2]
        grind

/-! ### Complete Rational Root Non-Vanishing Theorem -/

/-- Homogeneous integer evaluation `b^L * P(a / b) = ∑_{i=0}^{|P|-1} P_i * a^i * b^{L - i}` (for `L ≥ |P| - 1`). -/
def homogEvalAux : Nat → IntPoly → Int → Int → Int
  | _, [], _, _ => 0
  | 0, c :: _, _, _ => c
  | L + 1, c :: cs, a, b => c * (b ^ (L + 1)) + a * homogEvalAux L cs a b

theorem homogEvalAux_ring {R : Type} (S : OrderedCommRingSpec R) :
    ∀ (P : IntPoly) (L : Nat), P.length ≤ L + 1 →
    ∀ (a b : Int) (x : R), S.mul (S.ofInt b) x = S.ofInt a →
      S.mul (S.ofInt (b ^ L)) (S.polyEval P x) = S.ofInt (homogEvalAux L P a b)
  | [], L, _, a, b, x, _ => by
    simp [homogEvalAux, OrderedCommRingSpec.polyEval, S.mul_zero, S.ofInt_zero]
  | c :: cs, 0, hlen, a, b, x, _ => by
    have hcs_nil : cs = [] := by
      cases cs with
      | nil => rfl
      | cons _ _ => simp at hlen
    subst hcs_nil
    simp [homogEvalAux, OrderedCommRingSpec.polyEval, S.mul_zero, S.add_zero,
          Int.pow_zero, S.ofInt_one, S.one_mul]
  | c :: cs, L + 1, hlen, a, b, x, hbx => by
    have hcs : cs.length ≤ L + 1 := by simp at hlen; omega
    have ih := homogEvalAux_ring S cs L hcs a b x hbx
    unfold homogEvalAux OrderedCommRingSpec.polyEval
    rw [S.ofInt_add, S.ofInt_mul, S.ofInt_mul, S.left_distrib]
    congr 1
    · exact S.mul_comm _ _
    · have hpow : b ^ (L + 1) = b * (b ^ L) := by rw [Int.pow_succ, Int.mul_comm]
      rw [hpow, S.ofInt_mul, S.mul_assoc (S.ofInt b),
          ← S.mul_assoc (S.ofInt (b ^ L)) x, S.mul_comm (S.ofInt (b ^ L)) x,
          S.mul_assoc x (S.ofInt (b ^ L)), ← S.mul_assoc (S.ofInt b) x, hbx, ← ih]

theorem homogEvalAux_dvd_first (L : Nat) (c : Int) (cs : IntPoly) (a b : Int) :
    a ∣ (homogEvalAux (L + 1) (c :: cs) a b - c * (b ^ (L + 1))) := by
  unfold homogEvalAux
  refine ⟨homogEvalAux L cs a b, ?_⟩
  omega

theorem nat_coprime_pow_right {a b : Nat} (hcop : Nat.Coprime a b) :
    ∀ k : Nat, Nat.Coprime a (b ^ k)
  | 0 => Nat.coprime_one_right a
  | k + 1 => by
    rw [Nat.pow_succ]
    exact Nat.Coprime.mul_right (nat_coprime_pow_right hcop k) hcop

theorem nat_eq_one_of_coprime_dvd_pow {a b k : Nat}
    (hcop : Nat.Coprime a b) (hdvd : (a : Int) ∣ ((b : Int) ^ k)) : a = 1 := by
  have hcast : ∀ m : Nat, ((b : Int) ^ m).natAbs = b ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m' ih => rw [Int.pow_succ, Int.natAbs_mul, ih, Int.natAbs_natCast, Nat.pow_succ]
  have hnat_dvd : a ∣ (b ^ k) := by
    obtain ⟨q, hq⟩ := hdvd
    have habs := congrArg Int.natAbs hq
    rw [hcast k, Int.natAbs_mul, Int.natAbs_natCast] at habs
    exact ⟨q.natAbs, habs⟩
  have hcp := nat_coprime_pow_right hcop k
  have hg : a ∣ Nat.gcd a (b ^ k) := Nat.dvd_gcd (Nat.dvd_refl a) hnat_dvd
  rw [hcp] at hg
  exact Nat.eq_one_of_dvd_one hg

/-- **Theorem 2 (Complete Rational Root Non-Vanishing)**:
    For every `n ≥ 1`, every strictly linearly ordered commutative ring `R`, every `x ∈ R`,
    and every coprime pair `1 ≤ a < b` with `2a ≠ b` and `b * x = a`, `P_n(x) ≠ 0`. -/
theorem sigmoidDerivPoly_no_rational_zeros {R : Type} (S : OrderedCommRingSpec R)
    (n a b : Nat) (hn : 1 ≤ n) (ha : 1 ≤ a) (hab : a < b) (hne_half : 2 * a ≠ b)
    (hcop : Nat.Coprime a b) (x : R)
    (hbx : S.mul (S.ofInt (Int.ofNat b)) x = S.ofInt (Int.ofNat a)) :
    S.polyEval (sigmoidDerivPoly n) x ≠ S.zero := by
  intro hzero
  have hb_pos : S.lt S.zero (S.ofInt (Int.ofNat b)) := S.ofInt_pos_of_nat_pos b (by omega)
  have ha_pos : S.lt S.zero (S.ofInt (Int.ofNat a)) := S.ofInt_pos_of_nat_pos a ha
  have hx_ne : x ≠ S.zero := by
    intro hx0; rw [hx0, S.mul_zero] at hbx; rw [← hbx] at ha_pos; exact S.lt_irrefl _ ha_pos
  let y : R := S.add S.one (S.neg x)
  have hby : S.mul (S.ofInt (Int.ofNat b)) y = S.ofInt (Int.ofNat (b - a)) := by
    dsimp only [y]
    rw [S.left_distrib, S.mul_one, S.mul_neg, hbx, ← S.ofInt_neg, ← S.ofInt_add]
    congr 1
    rw [int_ofNat_sub (by omega)]
    omega
  have hy_ne : y ≠ S.zero := by
    intro hy0
    have hba_pos := S.ofInt_pos_of_nat_pos (b - a) (by omega)
    rw [hy0, S.mul_zero] at hby
    rw [← hby] at hba_pos
    exact S.lt_irrefl _ hba_pos
  have hs_eval : S.polyEval [0, 1, -1] x = S.mul x y := by
    simp only [OrderedCommRingSpec.polyEval, S.ofInt_zero, S.zero_add, S.ofInt_one,
               S.mul_zero, S.add_zero]
    have hm1 : S.ofInt (-1) = S.neg S.one := by rw [S.ofInt_neg, S.ofInt_one]
    rw [hm1, S.left_distrib, S.mul_neg, S.mul_one, S.left_distrib, S.mul_one]
  have hnum_eq_one : ∀ (c : Nat) (z : R), 1 ≤ c → c < b → Nat.Coprime c b →
      S.mul (S.ofInt (Int.ofNat b)) z = S.ofInt (Int.ofNat c) →
      S.polyEval (corePoly n) z = S.zero → c = 1 := by
    intro c z _ _ hcz hbz hQz
    cases hQ : corePoly n with
    | nil =>
      have hc0 := corePoly_zero_coeff n hn
      rw [hQ] at hc0
      simp at hc0
    | cons q0 qs =>
      have hq0 : q0 = 1 := by
        have hc0 := corePoly_zero_coeff n hn
        rwa [hQ, polyCoeff_cons_zero] at hc0
      subst hq0
      let L := qs.length + 1
      have hlen : (1 :: qs).length ≤ L + 1 := by dsimp [L]; simp
      rw [hQ] at hQz
      have hhom := homogEvalAux_ring S (1 :: qs) L hlen (Int.ofNat c) (Int.ofNat b) z hbz
      rw [hQz, S.mul_zero] at hhom
      have hint0 : homogEvalAux L (1 :: qs) (Int.ofNat c) (Int.ofNat b) = 0 := by
        by_contra hnz
        exact S.ofInt_ne_zero hnz hhom.symm
      have hdvd := homogEvalAux_dvd_first qs.length 1 qs (Int.ofNat c) (Int.ofNat b)
      change (Int.ofNat c) ∣ (homogEvalAux L (1 :: qs) (Int.ofNat c) (Int.ofNat b) - 1 * ((Int.ofNat b) ^ L)) at hdvd
      rw [hint0, Int.one_mul, Int.zero_sub] at hdvd
      obtain ⟨u, hu⟩ := hdvd
      have hdvd' : (c : Int) ∣ ((b : Int) ^ L) := ⟨-u, by
        rw [Int.mul_neg]
        simp only [Int.ofNat_eq_natCast] at hu ⊢
        omega⟩
      exact nat_eq_one_of_coprime_dvd_pow hcz hdvd'
  have hPx_eq := S.polyEval_eq_of_PolyEq (sigmoidDerivPoly_eq_mul_core n hn) x
  rw [hzero, S.polyEval_mul, hs_eval] at hPx_eq
  have hQx : S.polyEval (corePoly n) x = S.zero := by
    rcases S.mul_eq_zero hPx_eq.symm with hxy0 | hQ0
    · rcases S.mul_eq_zero hxy0 with hx0 | hy0
      · exact False.elim (hx_ne hx0)
      · exact False.elim (hy_ne hy0)
    · exact hQ0
  have hy_eval : S.polyEval [1, -1] x = y := by
    simp only [OrderedCommRingSpec.polyEval, S.ofInt_one, S.mul_zero, S.add_zero]
    have hm1 : S.ofInt (-1) = S.neg S.one := by rw [S.ofInt_neg, S.ofInt_one]
    rw [hm1, S.mul_neg, S.mul_one]
  have hrefl := S.polyEval_eq_of_PolyEq (sigmoidDerivPoly_reflect n hn) x
  rw [S.polyEval_comp, hy_eval, S.polyEval_scale, hzero, S.mul_zero] at hrefl
  have hPy_eq := S.polyEval_eq_of_PolyEq (sigmoidDerivPoly_eq_mul_core n hn) y
  have hsy_ne : S.polyEval [0, 1, -1] y ≠ S.zero := by
    have h1my : S.add S.one (S.neg y) = x := by
      apply S.add_left_cancel (a := y)
      rw [S.add_comm S.one (S.neg y), ← S.add_assoc, S.add_right_neg y, S.zero_add]
      dsimp only [y]
      rw [S.add_assoc, S.add_left_neg, S.add_zero]
    have hsy : S.polyEval [0, 1, -1] y = S.mul y x := by
      have hgen : ∀ t : R, S.polyEval [0, 1, -1] t = S.mul t (S.add S.one (S.neg t)) := by
        intro t
        simp only [OrderedCommRingSpec.polyEval, S.ofInt_zero, S.zero_add, S.ofInt_one,
                   S.mul_zero, S.add_zero]
        have hm1 : S.ofInt (-1) = S.neg S.one := by rw [S.ofInt_neg, S.ofInt_one]
        rw [hm1, S.left_distrib, S.mul_neg, S.mul_one, S.left_distrib, S.mul_one]
      rw [hgen y, h1my]
    rw [hsy]
    intro hyx0
    rcases S.mul_eq_zero hyx0 with hy0 | hx0
    · exact hy_ne hy0
    · exact hx_ne hx0
  rw [hrefl, S.polyEval_mul] at hPy_eq
  have hQy : S.polyEval (corePoly n) y = S.zero := by
    rcases S.mul_eq_zero hPy_eq.symm with hsy0 | hQ0
    · exact False.elim (hsy_ne hsy0)
    · exact hQ0
  have hcop_ba : Nat.Coprime (b - a) b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd : ∀ d : Nat, d ∣ (b - a) → d ∣ b → d = 1 := by
      intro d hd1 hd2
      have hda : d ∣ a := by
        have hsum : (b - a) + a = b := by omega
        rw [← hsum] at hd2
        exact (Nat.dvd_add_iff_right hd1).mpr hd2
      have hdg : d ∣ Nat.gcd a b := Nat.dvd_gcd hda hd2
      rw [hcop] at hdg
      exact Nat.eq_one_of_dvd_one hdg
    exact hd (Nat.gcd (b - a) b) (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have ha1 : a = 1 := hnum_eq_one a x ha hab hcop hbx hQx
  have hba1 : b - a = 1 := hnum_eq_one (b - a) y (by omega) (by omega) hcop_ba hby hQy
  omega

end SigmoidVanishing
