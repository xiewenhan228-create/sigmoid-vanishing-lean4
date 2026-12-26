module

public import SigmoidVanishing.TwoPower
public import SigmoidVanishing.RabinCerts

@[expose] public section

/-!
# Rolle Interlacing, Finite-Field Rabin Irreducibility (`n <= 40`) & Global Conditional Theorem
(`SigmoidVanishing/RolleAndBounded.lean`)

Establishes:
1. **Theorem 3 (`consecutive_order_non_coincidence`)**: Under `PolyRolleSpec S` (which holds over
   `Real` and every real closed field), `P_m` has `m + 1` simple roots `0 = r_0 < r_1 < ... < r_m = 1`,
   forcing `P_{m+1}(x) = x(1 - x) P_m'(x) != 0` at every root `x in (0, 1)` of `P_m` across all `m >= 1`;
2. **Theorem 8 (`bounded_order_non_coincidence_le_40`)**: Complete, zero-`decide` (`rfl`-only over
   native `Nat` polynomials `FpPoly := List Nat`) finite-field Rabin-Bézout irreducibility proof and
   certification for all 15 composite orders `n <= 40`, proving `IsIrreducibleQPoly (halfSigmoidPoly n)`
   for every `3 <= n <= 40` and root non-coincidence `P_m(x) = 0 -> P_n(x) = 0 -> m = n` on `(0, 1/2)`
   for all `1 <= m, n <= 40` in every `OrderedCommRingSpec R`;
3. **Theorem 9 (`global_conditional_unique_vanishing_order`)**: Exact reduction of the full
   Mixed-Logit Vanishing-Derivatives Conjecture across all `m, n >= 1` to `EulerianHalfIrredSpec`.
-/

namespace SigmoidVanishing

private theorem ite_pos' {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact False.elim (hn h)

private theorem ite_neg' {α : Type} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · next hp => exact False.elim (h hp)
  · rfl

private theorem polyNeg_eq_scale_neg_one : ∀ P : IntPoly, polyNeg P = polyScale (-1) P
  | [] => rfl
  | q :: qs => by
    simp only [polyNeg, polyScale, polyNeg_eq_scale_neg_one qs]
    congr 1
    omega

/-! ## Part 1: Rolle Root-Simplicity & Consecutive-Order Non-Coincidence (Theorem 3) -/

def InOpenZeroOne {R : Type} (S : OrderedCommRingSpec R) (x : R) : Prop :=
  S.lt S.zero x ∧ S.lt x S.one

theorem inOpenZeroOne_of_inOpenZeroHalf {R : Type} (S : OrderedCommRingSpec R)
    {x : R} (hx : InOpenZeroHalf S x) : InOpenZeroOne S x := by
  refine ⟨hx.1, ?_⟩
  have h1 := S.add_lt_add_left S.zero x x hx.1
  rw [S.add_zero] at h1
  exact S.lt_trans x (S.add x x) S.one h1 hx.2

/-- Polynomial Rolle property over an ordered commutative ring `R`: between any two roots `a < b`
    of an integer polynomial `P`, its formal derivative `polyDeriv P` vanishes at some `c in (a, b)`. -/
def PolyRolleSpec {R : Type} (S : OrderedCommRingSpec R) : Prop :=
  ∀ (P : IntPoly) (a b : R),
    S.lt a b →
    S.polyEval P a = S.zero →
    S.polyEval P b = S.zero →
    ∃ c : R, S.lt a c ∧ S.lt c b ∧ S.polyEval (polyDeriv P) c = S.zero

/-! ### Degree and Boundary Roots of `sigmoidDerivPoly` -/

theorem natFact_pos : ∀ n : Nat, 1 ≤ natFact n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    unfold natFact
    exact Nat.le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul (by omega) (natFact_pos n))

theorem sigmoidDerivPoly_deg_and_endpoints {R : Type} (S : OrderedCommRingSpec R)
    {n : Nat} (hn : 1 ≤ n) :
    polyTrim (sigmoidDerivPoly n) ≠ [] ∧
    polyDeg (sigmoidDerivPoly n) = n + 1 ∧
    S.polyEval (sigmoidDerivPoly n) S.zero = S.zero ∧
    S.polyEval (sigmoidDerivPoly n) S.one = S.zero := by
  have hfac := sigmoidDerivPoly_eq_mul_core n hn
  have hQ_top : polyCoeff (corePoly n) (n - 1) ≠ 0 := by
    rw [corePoly_coeff_surj n hn (n - 1)]
    have h1 : n - 1 + 1 = n := by omega
    rw [h1, surjCount_diag n]
    have has : altSign (n - 1) ≠ 0 := by
      unfold altSign; by_cases h : (n - 1) % 2 = 0 <;> simp [h]
    exact Int.mul_ne_zero has (int_ofNat_ne_zero (natFact_pos n))
  have hQ_gt : ∀ k : Nat, n - 1 < k → polyCoeff (corePoly n) k = 0 := by
    intro k hk
    rw [corePoly_coeff_surj n hn k, surjCount_gt n (k + 1) (by omega)]
    exact Int.mul_zero _
  obtain ⟨hdegQ, _⟩ := polyDeg_eq_of_lead hQ_top hQ_gt
  have hQ_ne : polyTrim (corePoly n) ≠ [] := polyTrim_ne_nil_of_coeff_ne_zero hQ_top
  have hbase_ne : polyTrim ([0, 1, -1] : IntPoly) ≠ [] := by intro h; cases h
  have hbase_deg : polyDeg ([0, 1, -1] : IntPoly) = 2 := rfl
  obtain ⟨hmul_ne, hmul_deg, _⟩ := polyDeg_mul hbase_ne hQ_ne
  have htrim_eq := polyTrim_eq_of_PolyEq hfac
  have hP_ne : polyTrim (sigmoidDerivPoly n) ≠ [] := by rw [htrim_eq]; exact hmul_ne
  have hP_deg : polyDeg (sigmoidDerivPoly n) = n + 1 := by
    rw [polyDeg_eq_of_PolyEq hfac, hmul_deg, hbase_deg, hdegQ]
    omega
  have hev0 : S.polyEval (sigmoidDerivPoly n) S.zero = S.zero := by
    rw [S.polyEval_eq_of_PolyEq hfac S.zero, S.polyEval_mul]
    have hs0 : S.polyEval [0, 1, -1] S.zero = S.zero := by
      simp [OrderedCommRingSpec.polyEval, S.ofInt_zero, S.zero_mul, S.add_zero]
    rw [hs0, S.zero_mul]
  have hev1 : S.polyEval (sigmoidDerivPoly n) S.one = S.zero := by
    rw [S.polyEval_eq_of_PolyEq hfac S.one, S.polyEval_mul]
    have hs1 : S.polyEval [0, 1, -1] S.one = S.zero := by
      simp only [OrderedCommRingSpec.polyEval, S.ofInt_zero, S.zero_add, S.ofInt_one,
                 S.mul_zero, S.add_zero, S.one_mul]
      rw [S.ofInt_neg, S.ofInt_one, S.add_right_neg]
    rw [hs1, S.zero_mul]
  exact ⟨hP_ne, hP_deg, hev0, hev1⟩

/-! ### Formal Polynomial Algebra over `R` (`List R`) for Monic Linear Factor Splitting -/

def rCoeff {R : Type} (S : OrderedCommRingSpec R) : List R → Nat → R
  | [], _ => S.zero
  | c :: _, 0 => c
  | _ :: cs, k + 1 => rCoeff S cs k

def RPolyEq {R : Type} (S : OrderedCommRingSpec R) (A B : List R) : Prop :=
  ∀ k : Nat, rCoeff S A k = rCoeff S B k

def rEval {R : Type} (S : OrderedCommRingSpec R) : List R → R → R
  | [], _ => S.zero
  | c :: cs, x => S.add c (S.mul x (rEval S cs x))

def rAdd {R : Type} (S : OrderedCommRingSpec R) : List R → List R → List R
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => S.add p q :: rAdd S ps qs

def rMulLinear {R : Type} (S : OrderedCommRingSpec R) (a : R) (Q : List R) : List R :=
  rAdd S (Q.map (S.mul a)) (S.zero :: Q)

def rDerivAux {R : Type} (S : OrderedCommRingSpec R) : Nat → List R → List R
  | _, [] => []
  | k, c :: cs => S.mul (S.ofInt (Int.ofNat k)) c :: rDerivAux S (k + 1) cs

def rDeriv {R : Type} (S : OrderedCommRingSpec R) : List R → List R
  | [] => []
  | _ :: cs => rDerivAux S 1 cs

def rDivLinear {R : Type} (S : OrderedCommRingSpec R) (r : R) : List R → List R × R
  | [] => ([], S.zero)
  | c :: cs =>
    let qr := rDivLinear S r cs
    (qr.2 :: qr.1, S.add c (S.mul r qr.2))

theorem rCoeff_map_ofInt {R : Type} (S : OrderedCommRingSpec R) :
    ∀ (P : IntPoly) (k : Nat), rCoeff S (P.map S.ofInt) k = S.ofInt (polyCoeff P k)
  | [], _ => S.ofInt_zero.symm
  | _ :: _, 0 => rfl
  | _ :: cs, k + 1 => rCoeff_map_ofInt S cs k

theorem rEval_map_ofInt {R : Type} (S : OrderedCommRingSpec R) :
    ∀ (P : IntPoly) (x : R), rEval S (P.map S.ofInt) x = S.polyEval P x
  | [], _ => rfl
  | c :: cs, x => by
    simp only [List.map, rEval, OrderedCommRingSpec.polyEval, rEval_map_ofInt S cs x]

theorem rCoeff_add {R : Type} (S : OrderedCommRingSpec R) :
    ∀ (A B : List R) (k : Nat), rCoeff S (rAdd S A B) k = S.add (rCoeff S A k) (rCoeff S B k)
  | [], B, k => by simp [rAdd, rCoeff, S.zero_add]
  | A, [], k => by cases A <;> simp [rAdd, rCoeff, S.add_zero]
  | a :: _, b :: _, 0 => rfl
  | _ :: as, _ :: bs, k + 1 => rCoeff_add S as bs k

theorem rEval_add {R : Type} (S : OrderedCommRingSpec R) :
    ∀ (A B : List R) (x : R), rEval S (rAdd S A B) x = S.add (rEval S A x) (rEval S B x)
  | [], B, x => by simp [rAdd, rEval, S.zero_add]
  | a :: as, [], x => by simp [rAdd, rEval, S.add_zero]
  | a :: as, b :: bs, x => by
    simp only [rAdd, rEval, rEval_add S as bs x, S.left_distrib]
    rw [S.add_assoc a b,
        ← S.add_assoc b (S.mul x (rEval S as x)),
        S.add_comm b (S.mul x (rEval S as x)),
        S.add_assoc (S.mul x (rEval S as x)) b,
        ← S.add_assoc a]

theorem rCoeff_map_mul {R : Type} (S : OrderedCommRingSpec R) (a : R) :
    ∀ (Q : List R) (k : Nat), rCoeff S (Q.map (S.mul a)) k = S.mul a (rCoeff S Q k)
  | [], _ => (S.mul_zero a).symm
  | _ :: _, 0 => rfl
  | _ :: qs, k + 1 => rCoeff_map_mul S a qs k

theorem rEval_map_mul {R : Type} (S : OrderedCommRingSpec R) (a : R) :
    ∀ (Q : List R) (x : R), rEval S (Q.map (S.mul a)) x = S.mul a (rEval S Q x)
  | [], _ => (S.mul_zero a).symm
  | q :: qs, x => by
    simp only [List.map, rEval, rEval_map_mul S a qs x]
    rw [S.left_distrib, ← S.mul_assoc, S.mul_comm x a, S.mul_assoc]

theorem rCoeff_mulLinear {R : Type} (S : OrderedCommRingSpec R) (a : R) (Q : List R) :
    ∀ k : Nat,
      rCoeff S (rMulLinear S a Q) k =
        if k == 0 then S.mul a (rCoeff S Q 0)
        else S.add (S.mul a (rCoeff S Q k)) (rCoeff S Q (k - 1))
  | 0 => by
    unfold rMulLinear
    rw [rCoeff_add, rCoeff_map_mul]
    simp [rCoeff, S.add_zero]
  | k + 1 => by
    unfold rMulLinear
    rw [rCoeff_add, rCoeff_map_mul, nat_beq_false_of_ne (by omega)]
    simp [rCoeff]

theorem rEval_mulLinear {R : Type} (S : OrderedCommRingSpec R) (a : R) (Q : List R) (x : R) :
    rEval S (rMulLinear S a Q) x = S.mul (S.add a x) (rEval S Q x) := by
  unfold rMulLinear
  rw [rEval_add, rEval_map_mul]
  change S.add (S.mul a (rEval S Q x)) (S.add S.zero (S.mul x (rEval S Q x))) = _
  rw [S.zero_add, ← S.right_distrib]

theorem rEval_eq_of_RPolyEq {R : Type} (S : OrderedCommRingSpec R) :
    ∀ {A B : List R}, RPolyEq S A B → ∀ x : R, rEval S A x = rEval S B x := by
  have hzero : ∀ (L : List R) (x : R), (∀ k, rCoeff S L k = S.zero) → rEval S L x = S.zero := by
    intro L x hz
    induction L with
    | nil => rfl
    | cons c cs ih =>
      simp only [rEval]
      have hc0 : c = S.zero := hz 0
      rw [hc0, S.zero_add, ih (fun k => hz (k + 1)), S.mul_zero]
  intro A
  induction A with
  | nil =>
    intro B heq x
    symm
    exact hzero B x (fun k => (heq k).symm)
  | cons a as iha =>
    intro B heq x
    cases B with
    | nil =>
      exact hzero (a :: as) x (fun k => heq k)
    | cons b bs =>
      have hab : a = b := heq 0
      simp only [rEval, hab, iha (fun k => heq (k + 1)) x]

theorem rCoeff_derivAux {R : Type} (S : OrderedCommRingSpec R) :
    ∀ (m : Nat) (A : List R) (k : Nat),
      rCoeff S (rDerivAux S m A) k = S.mul (S.ofInt (Int.ofNat (m + k))) (rCoeff S A k)
  | _, [], _ => by simp [rDerivAux, rCoeff, S.mul_zero]
  | _, _ :: _, 0 => by simp [rDerivAux, rCoeff]
  | m, _ :: cs, k + 1 => by
    simp only [rDerivAux, rCoeff, rCoeff_derivAux S (m + 1) cs k]
    have hm : m + 1 + k = m + (k + 1) := by omega
    rw [hm]

theorem rCoeff_deriv {R : Type} (S : OrderedCommRingSpec R) (A : List R) (k : Nat) :
    rCoeff S (rDeriv S A) k = S.mul (S.ofInt (Int.ofNat (k + 1))) (rCoeff S A (k + 1)) := by
  cases A with
  | nil => simp [rDeriv, rCoeff, S.mul_zero]
  | cons _ cs =>
    unfold rDeriv
    rw [rCoeff_derivAux S 1 cs k]
    have hk : 1 + k = k + 1 := by omega
    rw [hk]; rfl

theorem RPolyEq.deriv_congr {R : Type} (S : OrderedCommRingSpec R) {A B : List R}
    (h : RPolyEq S A B) : RPolyEq S (rDeriv S A) (rDeriv S B) := by
  intro k
  rw [rCoeff_deriv, rCoeff_deriv, h (k + 1)]

theorem rDeriv_map_ofInt {R : Type} (S : OrderedCommRingSpec R) (P : IntPoly) :
    RPolyEq S ((polyDeriv P).map S.ofInt) (rDeriv S (P.map S.ofInt)) := by
  intro k
  rw [rCoeff_map_ofInt, polyCoeff_deriv, S.ofInt_mul, rCoeff_deriv, rCoeff_map_ofInt]

theorem rDeriv_mulLinear {R : Type} (S : OrderedCommRingSpec R) (a : R) (Q : List R) :
    RPolyEq S (rDeriv S (rMulLinear S a Q)) (rAdd S Q (rMulLinear S a (rDeriv S Q))) := by
  intro k
  rw [rCoeff_deriv, rCoeff_mulLinear, nat_beq_false_of_ne (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
  rw [rCoeff_add, rCoeff_mulLinear]
  cases k with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte, rCoeff_deriv]
    change S.mul (S.ofInt 1) (S.add (S.mul a (rCoeff S Q 1)) (rCoeff S Q 0)) =
           S.add (rCoeff S Q 0) (S.mul a (S.mul (S.ofInt 1) (rCoeff S Q 1)))
    rw [S.ofInt_one, S.one_mul, S.one_mul, S.add_comm]
  | succ k' =>
    rw [nat_beq_false_of_ne (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, rCoeff_deriv]
    have hcast : S.ofInt (Int.ofNat (k' + 1 + 1)) =
        S.add S.one (S.ofInt (Int.ofNat (k' + 1))) := by
      have : Int.ofNat (k' + 1 + 1) = 1 + Int.ofNat (k' + 1) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [this, S.ofInt_add, S.ofInt_one]
    rw [S.left_distrib]
    have ht1 : S.mul (S.ofInt (Int.ofNat (k' + 1 + 1))) (S.mul a (rCoeff S Q (k' + 1 + 1))) =
        S.mul a (S.mul (S.ofInt (Int.ofNat (k' + 1 + 1))) (rCoeff S Q (k' + 1 + 1))) := by
      rw [← S.mul_assoc, S.mul_comm (S.ofInt _) a, S.mul_assoc]
    have ht2 : S.mul (S.ofInt (Int.ofNat (k' + 1 + 1))) (rCoeff S Q (k' + 1)) =
        S.add (rCoeff S Q (k' + 1)) (S.mul (S.ofInt (Int.ofNat (k' + 1))) (rCoeff S Q (k' + 1))) := by
      rw [hcast, S.right_distrib, S.one_mul]
    rw [ht1, ht2, ← S.add_assoc, S.add_comm (S.mul a _) (rCoeff S Q (k' + 1)), S.add_assoc]

theorem rDivLinear_snd {R : Type} (S : OrderedCommRingSpec R) (r : R) :
    ∀ F : List R, (rDivLinear S r F).2 = rEval S F r
  | [] => rfl
  | c :: cs => by
    unfold rDivLinear rEval
    simp only [rDivLinear_snd S r cs]

theorem rDivLinear_spec {R : Type} (S : OrderedCommRingSpec R) (r : R) :
    ∀ F : List R,
      RPolyEq S F (rAdd S (rMulLinear S (S.neg r) (rDivLinear S r F).1) [(rDivLinear S r F).2])
  | [] => by
    intro k
    simp only [rDivLinear, rMulLinear, List.map, rAdd, S.zero_add]
    cases k <;> rfl
  | c :: cs => by
    intro k
    have ih := rDivLinear_spec S r cs
    unfold rDivLinear
    rw [rCoeff_add, rCoeff_mulLinear]
    cases k with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte, rCoeff]
      rw [S.neg_mul, S.add_comm c (S.mul r _), ← S.add_assoc, S.add_left_neg, S.zero_add]
    | succ k' =>
      rw [nat_beq_false_of_ne (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      have hrem_zero : rCoeff S [S.add c (S.mul r (rDivLinear S r cs).2)] (k' + 1) = S.zero := rfl
      rw [hrem_zero, S.add_zero]
      cases k' with
      | zero =>
        have ih0 := ih 0
        rw [rCoeff_add, rCoeff_mulLinear] at ih0
        simp only [beq_self_eq_true, ↓reduceIte, rCoeff] at ih0 ⊢
        exact ih0
      | succ k'' =>
        have ihk := ih (k'' + 1)
        rw [rCoeff_add, rCoeff_mulLinear, nat_beq_false_of_ne (by omega)] at ihk
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, rCoeff, S.add_zero] at ihk ⊢
        exact ihk

theorem rDivLinear_zero {R : Type} (S : OrderedCommRingSpec R) (r : R) :
    ∀ F : List R, (∀ k : Nat, rCoeff S F k = S.zero) →
      (∀ k : Nat, rCoeff S (rDivLinear S r F).1 k = S.zero) ∧ (rDivLinear S r F).2 = S.zero
  | [], _ => ⟨fun _ => rfl, rfl⟩
  | c :: cs, hz => by
    have hc0 : c = S.zero := hz 0
    obtain ⟨ih1, ih2⟩ := rDivLinear_zero S r cs (fun k => hz (k + 1))
    unfold rDivLinear
    refine ⟨?_, ?_⟩
    · intro k
      cases k with
      | zero => exact ih2
      | succ k' => exact ih1 k'
    · simp only [hc0, ih2, S.mul_zero, S.add_zero]

theorem rDivLinear_deg {R : Type} (S : OrderedCommRingSpec R) (r : R) :
    ∀ (F : List R) (d : Nat),
      (∀ k : Nat, d + 1 < k → rCoeff S F k = S.zero) →
      (∀ k : Nat, d < k → rCoeff S (rDivLinear S r F).1 k = S.zero) ∧
      rCoeff S (rDivLinear S r F).1 d = rCoeff S F (d + 1)
  | [], _ => fun _ => ⟨fun _ _ => rfl, rfl⟩
  | c :: cs, 0 => fun hgt => by
    unfold rDivLinear
    cases cs with
    | nil =>
      exact ⟨fun k hk => by cases k with | zero => omega | succ _ => rfl, rfl⟩
    | cons c1 cs' =>
      have hcs'_zero : ∀ k : Nat, rCoeff S cs' k = S.zero := fun k => hgt (k + 2) (by omega)
      obtain ⟨hz1, hz2⟩ := rDivLinear_zero S r cs' hcs'_zero
      unfold rDivLinear
      refine ⟨?_, ?_⟩
      · intro k hk
        cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero => exact hz2
          | succ k'' => exact hz1 k''
      · simp only [rCoeff, hz2, S.mul_zero, S.add_zero]
  | c :: cs, d' + 1 => fun hgt => by
    obtain ⟨ih1, ih2⟩ := rDivLinear_deg S r cs d' (fun k hk => hgt (k + 1) (by omega))
    unfold rDivLinear
    refine ⟨?_, ih2⟩
    intro k hk
    cases k with
    | zero => omega
    | succ k' => exact ih1 k' (by omega)

/-! ### Strictly Sorted Lists & Simple Root Theorem -/

def AllLt {R : Type} (S : OrderedCommRingSpec R) (a : R) : List R → Prop
  | [] => True
  | b :: bs => S.lt a b ∧ AllLt S a bs

def StrictlySorted {R : Type} (S : OrderedCommRingSpec R) : List R → Prop
  | [] => True
  | a :: as => AllLt S a as ∧ StrictlySorted S as

theorem allLt_mem {R : Type} (S : OrderedCommRingSpec R) {a : R} :
    ∀ {L : List R}, AllLt S a L → ∀ x, x ∈ L → S.lt a x
  | [], _, _, hmem => by cases hmem
  | _ :: _, ⟨hab, hrest⟩, x, hmem => by
    cases hmem with
    | head => exact hab
    | tail _ hm => exact allLt_mem S hrest x hm

theorem allLt_of_forall {R : Type} (S : OrderedCommRingSpec R) {a : R} :
    ∀ {L : List R}, (∀ x, x ∈ L → S.lt a x) → AllLt S a L
  | [], _ => trivial
  | b :: bs, h => ⟨h b (.head bs), allLt_of_forall S (fun x hx => h x (.tail b hx))⟩

theorem sub_ne_zero_of_lt {R : Type} (S : OrderedCommRingSpec R) {a b : R}
    (hab : S.lt a b) : S.add (S.neg a) b ≠ S.zero := by
  intro h0
  have h1 := S.add_lt_add_left a b (S.neg a) hab
  rw [S.add_left_neg, h0] at h1
  exact S.lt_irrefl _ h1

theorem simple_roots_of_full_root_list {R : Type} (S : OrderedCommRingSpec R) :
    ∀ (rs : List R) (F : List R),
      StrictlySorted S rs →
      rCoeff S F rs.length ≠ S.zero →
      (∀ k : Nat, rs.length < k → rCoeff S F k = S.zero) →
      (∀ r : R, r ∈ rs → rEval S F r = S.zero) →
      (∀ x : R, rEval S F x = S.zero → x ∈ rs) ∧
      (∀ r : R, r ∈ rs → rEval S (rDeriv S F) r ≠ S.zero)
  | [], F, _, hlead, hgt, _ => by
    have hconst : RPolyEq S F [rCoeff S F 0] := by
      intro k
      cases k with
      | zero => rfl
      | succ k' => exact hgt (k' + 1) (Nat.zero_lt_succ k')
    refine ⟨?_, fun _ hm => by cases hm⟩
    intro x hx0
    rw [rEval_eq_of_RPolyEq S hconst x] at hx0
    simp only [rEval, S.mul_zero, S.add_zero] at hx0
    exact False.elim (hlead hx0)
  | r :: rs', F, ⟨hall, hsort'⟩, hlead, hgt, hroots => by
    have hFr : rEval S F r = S.zero := hroots r (.head rs')
    let Q := (rDivLinear S r F).1
    have hrem0 : (rDivLinear S r F).2 = S.zero := by rw [rDivLinear_snd]; exact hFr
    have hF_eq : RPolyEq S F (rMulLinear S (S.neg r) Q) := by
      intro k
      have hs := rDivLinear_spec S r F k
      rw [hrem0, rCoeff_add] at hs
      have hz : rCoeff S [S.zero] k = S.zero := by cases k <;> rfl
      rw [hz, S.add_zero] at hs
      exact hs
    obtain ⟨hQ_gt, hQ_lead_eq⟩ := rDivLinear_deg S r F rs'.length hgt
    have hQ_lead : rCoeff S Q rs'.length ≠ S.zero := by
      dsimp only [Q]; rw [hQ_lead_eq]; exact hlead
    have hQ_roots : ∀ r' : R, r' ∈ rs' → rEval S Q r' = S.zero := by
      intro r' hr'
      have hFr' : rEval S F r' = S.zero := hroots r' (.tail r hr')
      rw [rEval_eq_of_RPolyEq S hF_eq r', rEval_mulLinear] at hFr'
      have hne : S.add (S.neg r) r' ≠ S.zero := sub_ne_zero_of_lt S (allLt_mem S hall r' hr')
      rcases S.mul_eq_zero hFr' with h0 | hQ0
      · exact False.elim (hne h0)
      · exact hQ0
    obtain ⟨ih_all, ih_simple⟩ :=
      simple_roots_of_full_root_list S rs' Q hsort' hQ_lead hQ_gt hQ_roots
    have hF'_eval : ∀ x : R,
        rEval S (rDeriv S F) x =
          S.add (rEval S Q x) (S.mul (S.add (S.neg r) x) (rEval S (rDeriv S Q) x)) := by
      intro x
      rw [rEval_eq_of_RPolyEq S (RPolyEq.deriv_congr S hF_eq) x,
          rEval_eq_of_RPolyEq S (rDeriv_mulLinear S (S.neg r) Q) x,
          rEval_add, rEval_mulLinear]
    refine ⟨?_, ?_⟩
    · intro x hx0
      rw [rEval_eq_of_RPolyEq S hF_eq x, rEval_mulLinear] at hx0
      rcases S.mul_eq_zero hx0 with hxr | hQx
      · have hxeq : x = r := by
          have h1 := congrArg (S.add r) hxr
          rw [← S.add_assoc, S.add_right_neg, S.zero_add, S.add_zero] at h1
          exact h1
        rw [hxeq]; exact .head rs'
      · exact .tail r (ih_all x hQx)
    · intro y hy
      rw [hF'_eval y]
      cases hy with
      | head =>
        rw [S.add_left_neg, S.zero_mul, S.add_zero]
        intro hQr0
        have hrmem := ih_all r hQr0
        exact S.lt_irrefl r (allLt_mem S hall r hrmem)
      | tail _ hy' =>
        rw [hQ_roots y hy', S.zero_add]
        have hne1 : S.add (S.neg r) y ≠ S.zero := sub_ne_zero_of_lt S (allLt_mem S hall y hy')
        have hne2 : rEval S (rDeriv S Q) y ≠ S.zero := ih_simple y hy'
        intro hmul0
        rcases S.mul_eq_zero hmul0 with h1 | h2
        · exact hne1 h1
        · exact hne2 h2

/-! ### Inductive Rolle Root Chain for `sigmoidDerivPoly n` -/

def listLastR {R : Type} (dflt : R) : List R → R
  | [] => dflt
  | [x] => x
  | _ :: y :: ys => listLastR dflt (y :: ys)

theorem listLastR_mem {R : Type} (dflt : R) : ∀ (L : List R), L ≠ [] → listLastR dflt L ∈ L
  | [], h => False.elim (h rfl)
  | [_], _ => .head []
  | _ :: y :: ys, _ => .tail _ (listLastR_mem dflt (y :: ys) (List.cons_ne_nil y ys))

theorem exists_rolle_between_adjacent {R : Type} (S : OrderedCommRingSpec R)
    (hRolle : PolyRolleSpec S) (P : IntPoly) :
    ∀ (a : R) (rest : List R),
      StrictlySorted S (a :: rest) →
      S.polyEval P a = S.zero →
      (∀ r : R, r ∈ rest → S.polyEval P r = S.zero) →
      ∃ cs : List R,
        cs.length = rest.length ∧
        StrictlySorted S cs ∧
        (∀ c : R, c ∈ cs → S.lt a c ∧ S.polyEval (polyDeriv P) c = S.zero) ∧
        (∀ _ : rest ≠ [], ∀ c : R, c ∈ cs → S.lt c (listLastR S.zero rest))
  | _, [], _, _, _ =>
    ⟨[], rfl, trivial, fun _ hm => (by cases hm), fun hne => False.elim (hne rfl)⟩
  | a, b :: bs, ⟨⟨hab, _⟩, hsort_b⟩, hPa, hPrest => by
    have hPb : S.polyEval P b = S.zero := hPrest b (.head bs)
    obtain ⟨c0, hac0, hc0b, hP'c0⟩ := hRolle P a b hab hPa hPb
    obtain ⟨cs', hlen', hsort', hgt_b, hlt_last⟩ :=
      exists_rolle_between_adjacent S hRolle P b bs hsort_b hPb (fun r hr => hPrest r (.tail b hr))
    have hall_c0 : AllLt S c0 cs' :=
      allLt_of_forall S (fun c' hc' => S.lt_trans c0 b c' hc0b (hgt_b c' hc').1)
    refine ⟨c0 :: cs', by simp [hlen'], ⟨hall_c0, hsort'⟩, ?_, ?_⟩
    · intro c hc
      cases hc with
      | head => exact ⟨hac0, hP'c0⟩
      | tail _ hc' =>
        obtain ⟨hbc', hp'⟩ := hgt_b c hc'
        exact ⟨S.lt_trans a b c hab hbc', hp'⟩
    · intro _ c hc
      cases bs with
      | nil =>
        have hlen0 : cs' = [] := List.eq_nil_of_length_eq_zero hlen'
        subst hlen0
        cases hc with
        | head => exact hc0b
        | tail _ hm => cases hm
      | cons b2 bs2 =>
        have hne_bs : b2 :: bs2 ≠ [] := List.cons_ne_nil b2 bs2
        have hlast_eq : listLastR S.zero (b :: b2 :: bs2) = listLastR S.zero (b2 :: bs2) := rfl
        rw [hlast_eq]
        cases hc with
        | head =>
          have hmem_l : listLastR S.zero (b2 :: bs2) ∈ (b2 :: bs2) := listLastR_mem S.zero _ hne_bs
          have hb_lt_l : S.lt b (listLastR S.zero (b2 :: bs2)) := allLt_mem S hsort_b.1 _ hmem_l
          exact S.lt_trans c0 b _ hc0b hb_lt_l
        | tail _ hc' => exact hlt_last hne_bs c hc'

theorem strictlySorted_append_last {R : Type} (S : OrderedCommRingSpec R) (hi : R) :
    ∀ (L : List R),
      StrictlySorted S L →
      (∀ x, x ∈ L → S.lt x hi) →
      StrictlySorted S (L ++ [hi])
  | [], _, _ => ⟨trivial, trivial⟩
  | a :: as, ⟨hall, hsort⟩, hlt => by
    simp only [List.cons_append]
    refine ⟨?_, strictlySorted_append_last S hi as hsort (fun x hx => hlt x (.tail a hx))⟩
    apply allLt_of_forall S
    intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact allLt_mem S hall x hx1
    · cases hx2 with
      | head => exact hlt a (.head as)
      | tail _ hm => cases hm

theorem sigmoidDerivPoly_full_roots {R : Type} (S : OrderedCommRingSpec R)
    (hRolle : PolyRolleSpec S) :
    ∀ n : Nat, 1 ≤ n →
      ∃ interior : List R,
        interior.length = n - 1 ∧
        StrictlySorted S (S.zero :: (interior ++ [S.one])) ∧
        (∀ r : R, r ∈ (S.zero :: (interior ++ [S.one])) →
          S.polyEval (sigmoidDerivPoly n) r = S.zero)
  | 0, hn => by omega
  | 1, _ => by
    obtain ⟨_, _, hev0, hev1⟩ := sigmoidDerivPoly_deg_and_endpoints S (Nat.le_refl 1)
    refine ⟨[], rfl, ⟨⟨S.zero_lt_one, trivial⟩, ⟨trivial, trivial⟩⟩, ?_⟩
    intro r hr
    cases hr with
    | head => exact hev0
    | tail _ hr1 =>
      cases hr1 with
      | head => exact hev1
      | tail _ hm => cases hm
  | n' + 2, _ => by
    obtain ⟨int_prev, hlen_prev, hsort_prev, hroots_prev⟩ :=
      sigmoidDerivPoly_full_roots S hRolle (n' + 1) (by omega)
    let rest := int_prev ++ [S.one]
    have hrest_ne : rest ≠ [] := by
      dsimp only [rest]
      cases int_prev <;> simp
    have hlast_one : listLastR S.zero rest = S.one := by
      dsimp only [rest]
      have haux : ∀ L : List R, listLastR S.zero (L ++ [S.one]) = S.one := by
        intro L
        induction L with
        | nil => rfl
        | cons _ as iha =>
          cases as with
          | nil => rfl
          | cons _ _ => exact iha
      exact haux int_prev
    obtain ⟨cs, hcs_len, hcs_sort, hcs_zero_deriv, hcs_lt_last⟩ :=
      exists_rolle_between_adjacent S hRolle (sigmoidDerivPoly (n' + 1)) S.zero rest
        hsort_prev
        (hroots_prev S.zero (.head rest))
        (fun r hr => hroots_prev r (.tail S.zero hr))
    rw [hlast_one] at hcs_lt_last
    have hlen_cs : cs.length = n' + 1 := by
      rw [hcs_len]; dsimp only [rest]; rw [List.length_append]; simp [hlen_prev]
    obtain ⟨_, _, hev0, hev1⟩ := sigmoidDerivPoly_deg_and_endpoints S (n := n' + 2) (by omega)
    have hsort_app : StrictlySorted S (cs ++ [S.one]) :=
      strictlySorted_append_last S S.one cs hcs_sort (hcs_lt_last hrest_ne)
    have hall_zero : AllLt S S.zero (cs ++ [S.one]) := by
      apply allLt_of_forall S
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact (hcs_zero_deriv x hx1).1
      · cases hx2 with
        | head => exact S.zero_lt_one
        | tail _ hm => cases hm
    refine ⟨cs, by simp [hlen_cs], ⟨hall_zero, hsort_app⟩, ?_⟩
    intro r hr
    cases hr with
    | head => exact hev0
    | tail _ hr' =>
      rcases List.mem_append.mp hr' with hrc | hr1
      · rw [sigmoidDerivPoly_succ (n' + 1), S.polyEval_mul, (hcs_zero_deriv r hrc).2, S.mul_zero]
      · cases hr1 with
        | head => exact hev1
        | tail _ hm => cases hm

/-- **Theorem 3 (Consecutive-Order Non-Coincidence via Rolle Root Simplicity)**:
    In every ordered commutative ring `R` satisfying `PolyRolleSpec S` (including `Real`),
    for EVERY `m >= 1` and every `x in (0, 1)` (hence a fortiori `x in (0, 1/2)`),
    `P_m(x) = 0 -> P_{m+1}(x) != 0`. -/
theorem consecutive_order_non_coincidence_open_unit {R : Type} (S : OrderedCommRingSpec R)
    (hRolle : PolyRolleSpec S)
    {m : Nat} (hm : 1 ≤ m) {x : R} (hx : InOpenZeroOne S x)
    (hPm : S.polyEval (sigmoidDerivPoly m) x = S.zero) :
    S.polyEval (sigmoidDerivPoly (m + 1)) x ≠ S.zero := by
  obtain ⟨hP_ne, hP_deg, _, _⟩ := sigmoidDerivPoly_deg_and_endpoints S hm
  obtain ⟨interior, hlen_int, hsort, hroots⟩ := sigmoidDerivPoly_full_roots S hRolle m hm
  let rs := S.zero :: (interior ++ [S.one])
  have hrs_len : rs.length = m + 1 := by
    dsimp only [rs]; rw [List.length_cons, List.length_append, hlen_int]; simp; omega
  let F := (sigmoidDerivPoly m).map S.ofInt
  have hF_lead : rCoeff S F rs.length ≠ S.zero := by
    dsimp only [F]
    rw [rCoeff_map_ofInt, hrs_len, ← hP_deg, polyCoeff_deg_eq_lead _ hP_ne]
    exact S.ofInt_ne_zero (polyLead_ne_zero hP_ne)
  have hF_gt : ∀ k : Nat, rs.length < k → rCoeff S F k = S.zero := by
    intro k hk
    dsimp only [F]
    rw [rCoeff_map_ofInt, polyCoeff_gt_deg _ k (by rw [hP_deg, ← hrs_len]; exact hk), S.ofInt_zero]
  have hF_roots : ∀ r : R, r ∈ rs → rEval S F r = S.zero := by
    intro r hr; dsimp only [F]; rw [rEval_map_ofInt]; exact hroots r hr
  obtain ⟨hall_roots, hsimple⟩ :=
    simple_roots_of_full_root_list S rs F hsort hF_lead hF_gt hF_roots
  have hx_mem : x ∈ rs := hall_roots x (by dsimp only [F]; rw [rEval_map_ofInt]; exact hPm)
  have hP'x_ne : S.polyEval (polyDeriv (sigmoidDerivPoly m)) x ≠ S.zero := by
    have hr' := hsimple x hx_mem
    have heq_d : S.polyEval (polyDeriv (sigmoidDerivPoly m)) x = rEval S (rDeriv S F) x := by
      rw [← rEval_map_ofInt S (polyDeriv (sigmoidDerivPoly m)) x]
      exact rEval_eq_of_RPolyEq S (rDeriv_map_ofInt S (sigmoidDerivPoly m)) x
    rw [heq_d]; exact hr'
  rw [sigmoidDerivPoly_succ m, S.polyEval_mul]
  have hs_pos : S.lt S.zero (S.polyEval [0, 1, -1] x) := by
    have hs_eq : S.polyEval [0, 1, -1] x = S.mul x (S.add S.one (S.neg x)) := by
      simp only [OrderedCommRingSpec.polyEval, S.ofInt_zero, S.zero_add, S.ofInt_one,
                 S.mul_zero, S.add_zero]
      rw [S.ofInt_neg, S.ofInt_one, S.left_distrib, S.mul_neg, S.mul_one, S.left_distrib, S.mul_one]
    have h1mx_pos : S.lt S.zero (S.add S.one (S.neg x)) := by
      have h1 := S.add_lt_add_left x S.one (S.neg x) hx.2
      rwa [S.add_left_neg, S.add_comm] at h1
    rw [hs_eq]
    exact S.mul_pos x _ hx.1 h1mx_pos
  have hs_ne : S.polyEval [0, 1, -1] x ≠ S.zero := by
    intro h0; rw [h0] at hs_pos; exact S.lt_irrefl _ hs_pos
  intro hmul0
  rcases S.mul_eq_zero hmul0 with h1 | h2
  · exact hs_ne h1
  · exact hP'x_ne h2

theorem consecutive_order_non_coincidence {R : Type} (S : OrderedCommRingSpec R)
    (hRolle : PolyRolleSpec S)
    {m : Nat} (hm : 1 ≤ m) {x : R} (hx : InOpenZeroHalf S x)
    (hPm : S.polyEval (sigmoidDerivPoly m) x = S.zero) :
    S.polyEval (sigmoidDerivPoly (m + 1)) x ≠ S.zero :=
  consecutive_order_non_coincidence_open_unit S hRolle hm
    (inOpenZeroOne_of_inOpenZeroHalf S hx) hPm

/-! ## Part 2: Finite-Field Fermat Lemma, Rabin-Bézout Certificate Soundness & `n <= 40` (Theorem 8) -/

/-! ### Certified `Nat` Primality Checker Soundness -/

theorem noDivisorUpTo_sound (p : Nat) : ∀ (rem d : Nat),
    noDivisorUpTo p rem d = true → ∀ k : Nat, d ≤ k → k < d + rem → k < p → p % k ≠ 0
  | 0, _, _, _, h1, h2, _ => by omega
  | rem' + 1, d, h, k, h1, h2, hkp => by
    unfold noDivisorUpTo at h
    by_cases hble : Nat.ble p d = true
    · have hple : p ≤ d := Nat.le_of_ble_eq_true hble
      omega
    · rw [ite_neg' hble, Bool.and_eq_true] at h
      by_cases hkd : k = d
      · subst hkd
        intro hmod0
        rw [hmod0] at h
        cases h.1
      · exact noDivisorUpTo_sound p rem' (d + 1) h.2 k (by omega) (by omega) hkp

theorem isNatPrime_of_checkSmallPrime {p : Nat} (h : checkSmallPrime p = true) : IsNatPrime p := by
  unfold checkSmallPrime at h
  simp only [Bool.and_eq_true] at h
  have hp2 : 2 ≤ p := Nat.le_of_ble_eq_true h.1.1
  have hp400 : p ≤ 400 := Nat.le_of_ble_eq_true h.1.2
  have hnd := noDivisorUpTo_sound p 20 2 h.2
  refine ⟨hp2, ?_⟩
  intro d hdp
  obtain ⟨q, hq⟩ := hdp
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, Nat.zero_mul] at hq
    omega
  have hq_pos : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, Nat.mul_zero] at hq
    omega
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdp_eq : d = p
    · exact Or.inr hdp_eq
    · exfalso
      have hd2 : 2 ≤ d := by omega
      have hq2 : 2 ≤ q := by
        by_cases hq1 : q = 1
        · rw [hq1, Nat.mul_one] at hq; exact False.elim (hdp_eq hq.symm)
        · omega
      have hdl : d < p := by
        calc d = d * 1 := (Nat.mul_one d).symm
          _ < d * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          _ = p := hq.symm
      have hql : q < p := by
        calc q = 1 * q := (Nat.one_mul q).symm
          _ < d * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          _ = p := hq.symm
      by_cases hdq : d ≤ q
      · have hdd : d * d ≤ 400 := by
          have : d * d ≤ d * q := Nat.mul_le_mul_left d hdq
          omega
        have hd22 : d < 22 := by
          by_contra hge
          have : 22 * 22 ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
          omega
        exact hnd d hd2 hd22 hdl (Nat.mod_eq_zero_of_dvd ⟨q, hq⟩)
      · have hqq : q * q ≤ 400 := by
          have : q * q ≤ d * q := Nat.mul_le_mul_right q (by omega)
          omega
        have hq22 : q < 22 := by
          by_contra hge
          have : 22 * 22 ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
          omega
        exact hnd q hq2 hq22 hql (Nat.mod_eq_zero_of_dvd ⟨d, by rw [Nat.mul_comm]; exact hq⟩)

/-! ### `FpPoly := List Nat` Polynomial Algebra Modulo `p` -/

def fpCoeff : FpPoly → Nat → Nat
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => fpCoeff cs k

def intOfFp (A : FpPoly) : IntPoly :=
  A.map Int.ofNat

theorem polyCoeff_intOfFp : ∀ (A : FpPoly) (k : Nat),
    polyCoeff (intOfFp A) k = Int.ofNat (fpCoeff A k)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: cs, k + 1 => polyCoeff_intOfFp cs k

def fpTrim : FpPoly → FpPoly
  | [] => []
  | c :: cs =>
    match fpTrim cs with
    | [] => if c == 0 then [] else [c]
    | ts => c :: ts

theorem fpCoeff_trim : ∀ (A : FpPoly) (k : Nat), fpCoeff (fpTrim A) k = fpCoeff A k
  | [], _ => rfl
  | c :: cs, k => by
    unfold fpTrim
    have ih := fpCoeff_trim cs
    cases ht : fpTrim cs with
    | nil =>
      rw [ht] at ih
      by_cases hc : (c == 0) = true
      · have hc0 : c = 0 := eq_of_beq hc
        rw [ite_pos' hc]
        cases k with
        | zero => exact hc0.symm
        | succ k' => exact ih k'
      · rw [ite_neg' hc]
        cases k with
        | zero => rfl
        | succ k' => exact ih k'
    | cons t ts =>
      rw [ht] at ih
      cases k with
      | zero => rfl
      | succ k' => exact ih k'

theorem fpTrim_idem : ∀ A : FpPoly, fpTrim (fpTrim A) = fpTrim A
  | [] => rfl
  | c :: cs => by
    have ih := fpTrim_idem cs
    cases ht : fpTrim cs with
    | nil =>
      rw [ht] at ih
      by_cases hc : (c == 0) = true
      · simp only [fpTrim, ht, hc, ↓reduceIte]
      · simp only [fpTrim, ht, hc, Bool.false_eq_true, ↓reduceIte]
    | cons t ts =>
      rw [ht] at ih
      have hstep : fpTrim (c :: cs) = c :: t :: ts := by simp only [fpTrim, ht]
      rw [hstep]
      unfold fpTrim
      rw [ih]

theorem fpTrim_length_le : ∀ X : FpPoly, (fpTrim X).length ≤ X.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := fpTrim_length_le xs
    cases ht : fpTrim xs with
    | nil =>
      by_cases hx : (x == 0) = true
      · simp only [fpTrim, ht, hx, ↓reduceIte, List.length_nil]; omega
      · simp only [fpTrim, ht, hx, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]; omega
    | cons t ts =>
      rw [ht] at ih
      simp only [fpTrim, ht, List.length_cons] at ih ⊢
      omega

theorem intOfFp_trim_eq (A : FpPoly) : PolyEq (intOfFp (fpTrim A)) (intOfFp A) := by
  intro k
  rw [polyCoeff_intOfFp, polyCoeff_intOfFp, fpCoeff_trim]

def fpLast : FpPoly → Nat
  | [] => 0
  | [x] => x
  | _ :: y :: ys => fpLast (y :: ys)

theorem fpLast_cons_ne_nil (a : Nat) : ∀ (L : FpPoly), L ≠ [] → fpLast (a :: L) = fpLast L
  | [], h => False.elim (h rfl)
  | _ :: _, _ => rfl

theorem fpCoeff_len_sub_one : ∀ (L : FpPoly), L ≠ [] → fpCoeff L (L.length - 1) = fpLast L
  | [], h => False.elim (h rfl)
  | [_], _ => rfl
  | _ :: y :: ys, _ => by
    simp only [List.length_cons, Nat.add_sub_cancel]
    exact fpCoeff_len_sub_one (y :: ys) (List.cons_ne_nil y ys)

theorem fpCoeff_gt_length : ∀ (L : FpPoly) (k : Nat), L.length ≤ k → fpCoeff L k = 0
  | [], _, _ => rfl
  | _ :: cs, k + 1, h => fpCoeff_gt_length cs k (Nat.le_of_succ_le_succ h)

theorem fpTrim_last_nonzero : ∀ A : FpPoly, fpTrim A ≠ [] → fpLast (fpTrim A) ≠ 0
  | [], h => False.elim (h rfl)
  | c :: cs, h => by
    unfold fpTrim at h ⊢
    have ih := fpTrim_last_nonzero cs
    cases ht : fpTrim cs with
    | nil =>
      rw [ht] at h
      by_cases hc : (c == 0) = true
      · rw [ite_pos' hc] at h; exact False.elim (h rfl)
      · rw [ite_neg' hc]
        intro hc0; exact hc (beq_iff_eq.mpr hc0)
    | cons t ts =>
      rw [ht] at ih
      rw [fpLast_cons_ne_nil c (t :: ts) (List.cons_ne_nil t ts)]
      exact ih (List.cons_ne_nil t ts)

def FpValid (p : Nat) (A : FpPoly) : Prop :=
  (∀ k : Nat, fpCoeff A k < p) ∧ fpTrim A = A

theorem fpValid_nil {p : Nat} (hp : 1 ≤ p) : FpValid p [] :=
  ⟨fun _ => hp, rfl⟩

theorem fpValid_trim_mod {p : Nat} (_ : 1 ≤ p) (A : FpPoly)
    (hbound : ∀ k : Nat, fpCoeff A k < p) : FpValid p (fpTrim A) :=
  ⟨fun k => by rw [fpCoeff_trim]; exact hbound k, fpTrim_idem A⟩

theorem int_mod_dvd_sub (p a : Nat) : Int.ofNat p ∣ (Int.ofNat (a % p) - Int.ofNat a) := by
  refine ⟨- Int.ofNat (a / p), ?_⟩
  have hdiv : p * (a / p) + a % p = a := Nat.div_add_mod a p
  have hcast := congrArg Int.ofNat hdiv
  simp only [Int.ofNat_eq_natCast] at hcast ⊢
  push_cast at hcast
  grind

theorem eq_zero_of_lt_and_int_dvd {p r : Nat} (hr : r < p) (hd : Int.ofNat p ∣ Int.ofNat r) :
    r = 0 := by
  obtain ⟨u, hu⟩ := hd
  have hnat : p ∣ r := by
    have habs := congrArg Int.natAbs hu
    rw [Int.natAbs_mul] at habs
    exact ⟨u.natAbs, habs⟩
  by_contra hne
  have := Nat.le_of_dvd (by omega) hnat
  omega

def fpNorm (p : Nat) (A : FpPoly) : FpPoly :=
  fpTrim (A.map (· % p))

theorem fpCoeff_map_mod (p : Nat) : ∀ (A : FpPoly) (k : Nat),
    fpCoeff (A.map (· % p)) k = (fpCoeff A k) % p
  | [], _ => by simp [fpCoeff]
  | _ :: _, 0 => rfl
  | _ :: cs, k + 1 => fpCoeff_map_mod p cs k

theorem fpNorm_valid {p : Nat} (hp : 1 ≤ p) (A : FpPoly) : FpValid p (fpNorm p A) := by
  apply fpValid_trim_mod hp
  intro k; rw [fpCoeff_map_mod]; exact Nat.mod_lt _ (by omega)

theorem fpNorm_modEq (p : Nat) (A : FpPoly) : PolyModEq p (intOfFp (fpNorm p A)) (intOfFp A) := by
  intro k
  unfold fpNorm
  rw [polyCoeff_intOfFp, fpCoeff_trim, fpCoeff_map_mod, polyCoeff_intOfFp]
  exact int_mod_dvd_sub p (fpCoeff A k)

theorem fpNorm_eq_self_of_valid {p : Nat} {A : FpPoly} (h : FpValid p A) : fpNorm p A = A := by
  have hmap : ∀ X : FpPoly, (∀ k, fpCoeff X k < p) → X.map (· % p) = X := by
    intro X
    induction X with
    | nil => intro _; rfl
    | cons a as ih =>
      intro hb
      have ha : a < p := hb 0
      simp only [List.map, Nat.mod_eq_of_lt ha]
      congr 1
      exact ih (fun k => hb (k + 1))
  unfold fpNorm
  rw [hmap A h.1, h.2]

theorem fpNorm_length_le (p : Nat) (A : FpPoly) : (fpNorm p A).length ≤ A.length := by
  unfold fpNorm
  exact Nat.le_trans (fpTrim_length_le _) (by simp)

theorem fpValid_eq_of_modEq {p : Nat} {A B : FpPoly}
    (hA : FpValid p A) (hB : FpValid p B)
    (hmod : PolyModEq p (intOfFp A) (intOfFp B)) : A = B := by
  have hcoeff : ∀ k : Nat, fpCoeff A k = fpCoeff B k := by
    intro k
    have hd := hmod k
    rw [polyCoeff_intOfFp, polyCoeff_intOfFp] at hd
    have ha := hA.1 k
    have hb := hB.1 k
    by_cases hle : fpCoeff B k ≤ fpCoeff A k
    · have hsub : Int.ofNat (fpCoeff A k) - Int.ofNat (fpCoeff B k) =
          Int.ofNat (fpCoeff A k - fpCoeff B k) := (int_ofNat_sub hle).symm
      rw [hsub] at hd
      have hz := eq_zero_of_lt_and_int_dvd (by omega) hd
      omega
    · obtain ⟨u, hu⟩ := hd
      have hd' : Int.ofNat p ∣ Int.ofNat (fpCoeff B k - fpCoeff A k) := by
        refine ⟨-u, ?_⟩
        rw [int_ofNat_sub (by omega)]
        grind
      have hz := eq_zero_of_lt_and_int_dvd (by omega) hd'
      omega
  have htrim_eq : ∀ X Y : FpPoly, (∀ k, fpCoeff X k = fpCoeff Y k) →
      (fpTrim X = X) → (fpTrim Y = Y) → X = Y := by
    intro X
    induction X with
    | nil =>
      intro Y hxy _ hyT
      cases Y with
      | nil => rfl
      | cons b bs =>
        exfalso
        have hlast := fpTrim_last_nonzero (b :: bs) (by rw [hyT]; exact List.cons_ne_nil b bs)
        rw [hyT] at hlast
        have hlen := fpCoeff_len_sub_one (b :: bs) (List.cons_ne_nil b bs)
        rw [← hxy ((b :: bs).length - 1)] at hlen
        exact hlast hlen.symm
    | cons a as iha =>
      intro Y hxy hxT hyT
      cases Y with
      | nil =>
        exfalso
        have hlast := fpTrim_last_nonzero (a :: as) (by rw [hxT]; exact List.cons_ne_nil a as)
        rw [hxT] at hlast
        have hlen := fpCoeff_len_sub_one (a :: as) (List.cons_ne_nil a as)
        rw [hxy ((a :: as).length - 1)] at hlen
        exact hlast hlen.symm
      | cons b bs =>
        have hab : a = b := hxy 0
        subst hab
        congr 1
        have hasT : fpTrim as = as := by
          unfold fpTrim at hxT
          cases ht : fpTrim as with
          | nil =>
            rw [ht] at hxT
            by_cases ha0 : (a == 0) = true
            · rw [ite_pos' ha0] at hxT; cases hxT
            · rw [ite_neg' ha0] at hxT
              injection hxT
          | cons t ts =>
            rw [ht] at hxT
            injection hxT
        have hbsT : fpTrim bs = bs := by
          unfold fpTrim at hyT
          cases ht : fpTrim bs with
          | nil =>
            rw [ht] at hyT
            by_cases ha0 : (a == 0) = true
            · rw [ite_pos' ha0] at hyT; cases hyT
            · rw [ite_neg' ha0] at hyT
              injection hyT
          | cons t ts =>
            rw [ht] at hyT
            injection hyT
        exact iha bs (fun k => hxy (k + 1)) hasT hbsT
  exact htrim_eq A B hcoeff hA.2 hB.2

/-- Canonical reduction of any `IntPoly` modulo `p` into a valid `FpPoly`. -/
def intModNat (p : Nat) : Int → Nat
  | Int.ofNat n => n % p
  | Int.negSucc n => (p - ((n + 1) % p)) % p

def intPolyToFp (p : Nat) (Q : IntPoly) : FpPoly :=
  fpTrim (Q.map (intModNat p))

theorem intPolyToFp_valid_and_modEq {p : Nat} (hp : 1 ≤ p) (Q : IntPoly) :
    FpValid p (intPolyToFp p Q) ∧
    PolyModEq p (intOfFp (intPolyToFp p Q)) Q := by
  have him_lt : ∀ c : Int, intModNat p c < p := by
    intro c; cases c <;> exact Nat.mod_lt _ (by omega)
  have him_mod : ∀ c : Int, Int.ofNat p ∣ (Int.ofNat (intModNat p c) - c) := by
    intro c
    cases c with
    | ofNat n => exact int_mod_dvd_sub p n
    | negSucc n =>
      dsimp only [intModNat]
      obtain ⟨u1, hu1⟩ := int_mod_dvd_sub p (p - ((n + 1) % p))
      obtain ⟨u2, hu2⟩ := int_mod_dvd_sub p (n + 1)
      have hlt_m : (n + 1) % p < p := Nat.mod_lt _ (by omega)
      rw [int_ofNat_sub (by omega)] at hu1
      have hneg : Int.negSucc n = - Int.ofNat (n + 1) := rfl
      rw [hneg]
      refine ⟨u1 - u2 + 1, ?_⟩
      rw [Int.mul_add, Int.mul_sub, Int.mul_one, ← hu1, ← hu2]
      omega
  have hmap_lt : ∀ (L : IntPoly) (idx : Nat), fpCoeff (L.map (intModNat p)) idx < p := by
    intro L
    induction L with
    | nil => intro _; exact hp
    | cons x xs ih =>
      intro idx
      cases idx with
      | zero => exact him_lt x
      | succ idx' => exact ih idx'
  have hmap_mod : ∀ (L : IntPoly) (idx : Nat),
      Int.ofNat p ∣ (Int.ofNat (fpCoeff (L.map (intModNat p)) idx) - polyCoeff L idx) := by
    intro L
    induction L with
    | nil => intro _; exact ⟨0, by simp [fpCoeff]⟩
    | cons x xs ih =>
      intro idx
      cases idx with
      | zero => exact him_mod x
      | succ idx' => exact ih idx'
  refine ⟨fpValid_trim_mod hp _ (hmap_lt Q), ?_⟩
  intro k
  unfold intPolyToFp
  rw [polyCoeff_intOfFp, fpCoeff_trim]
  exact hmap_mod Q k

def fpAdd (p : Nat) (A B : FpPoly) : FpPoly :=
  fpNorm p (fpAddFast p A B)

theorem fpAddFast_modEq (p : Nat) : ∀ (A B : FpPoly),
    PolyModEq p (intOfFp (fpAddFast p A B)) (polyAdd (intOfFp A) (intOfFp B))
  | [], B => by
    intro k
    rw [fpAddFast, polyCoeff_add, show intOfFp [] = [] from rfl, polyCoeff_nil, Int.zero_add, Int.sub_self]
    exact ⟨0, by simp⟩
  | a :: as, [] => by
    intro k
    rw [fpAddFast, polyCoeff_add, show intOfFp [] = [] from rfl, polyCoeff_nil, Int.add_zero, Int.sub_self]
    exact ⟨0, by simp⟩
  | a :: as, b :: bs => by
    intro k
    cases k with
    | zero =>
      simp only [fpAddFast, polyCoeff_intOfFp, fpCoeff, polyCoeff_add, ← int_ofNat_add]
      exact int_mod_dvd_sub p (a + b)
    | succ k' =>
      exact fpAddFast_modEq p as bs k'

theorem fpAdd_valid_and_modEq {p : Nat} (hp : 1 ≤ p) (A B : FpPoly) :
    FpValid p (fpAdd p A B) ∧
    PolyModEq p (intOfFp (fpAdd p A B)) (polyAdd (intOfFp A) (intOfFp B)) :=
  ⟨fpNorm_valid hp _, PolyModEq.trans (fpNorm_modEq p _) (fpAddFast_modEq p A B)⟩

theorem fpNegFast_modEq {p : Nat} (hp : 1 ≤ p) : ∀ B : FpPoly,
    PolyModEq p (intOfFp (fpNegFast p B)) (polyNeg (intOfFp B))
  | [] => fun _ => ⟨0, by simp [fpNegFast, intOfFp, polyNeg]⟩
  | b :: bs => by
    intro k
    cases k with
    | zero =>
      simp only [fpNegFast, polyCoeff_intOfFp, fpCoeff, polyCoeff_neg]
      obtain ⟨u1, hu1⟩ := int_mod_dvd_sub p (p - (b % p))
      obtain ⟨u2, hu2⟩ := int_mod_dvd_sub p b
      have hlt : b % p < p := Nat.mod_lt b (by omega)
      rw [int_ofNat_sub (by omega)] at hu1
      exact ⟨u1 - u2 + 1, by simp only [Int.ofNat_eq_natCast] at hu1 hu2 ⊢; grind⟩
    | succ k' => exact fpNegFast_modEq hp bs k'

theorem fpSubFast_modEq {p : Nat} (hp : 1 ≤ p) : ∀ (A B : FpPoly),
    PolyModEq p (intOfFp (fpSubFast p A B)) (polySub (intOfFp A) (intOfFp B))
  | [], B => by
    intro k
    unfold fpSubFast
    rw [polyCoeff_sub, show intOfFp [] = [] from rfl, polyCoeff_nil, Int.zero_sub, ← polyCoeff_neg]
    exact fpNegFast_modEq hp B k
  | a :: as, [] => by
    intro k
    unfold fpSubFast
    rw [polyCoeff_sub, show intOfFp [] = [] from rfl, polyCoeff_nil, Int.sub_zero, Int.sub_self]
    exact ⟨0, by simp⟩
  | a :: as, b :: bs => by
    intro k
    cases k with
    | zero =>
      simp only [fpSubFast, polyCoeff_intOfFp, fpCoeff, polyCoeff_sub]
      obtain ⟨u1, hu1⟩ := int_mod_dvd_sub p ((a % p) + p - (b % p))
      obtain ⟨ua, hua⟩ := int_mod_dvd_sub p a
      obtain ⟨ub, hub⟩ := int_mod_dvd_sub p b
      have hlt_b : b % p < p := Nat.mod_lt b (by omega)
      rw [int_ofNat_sub (by omega), int_ofNat_add] at hu1
      exact ⟨u1 + ua - ub + 1, by simp only [Int.ofNat_eq_natCast] at hu1 hua hub ⊢; grind⟩
    | succ k' => exact fpSubFast_modEq hp as bs k'

def fpSub (p : Nat) (A B : FpPoly) : FpPoly :=
  fpNorm p (fpSubFast p A B)

theorem fpSub_valid_and_modEq {p : Nat} (hp : 1 ≤ p) (A B : FpPoly) :
    FpValid p (fpSub p A B) ∧
    PolyModEq p (intOfFp (fpSub p A B)) (polySub (intOfFp A) (intOfFp B)) :=
  ⟨fpNorm_valid hp _, PolyModEq.trans (fpNorm_modEq p _) (fpSubFast_modEq hp A B)⟩

theorem fpScaleFast_modEq (p c : Nat) : ∀ A : FpPoly,
    PolyModEq p (intOfFp (fpScaleFast p c A)) (polyScale (Int.ofNat c) (intOfFp A))
  | [] => fun _ => ⟨0, by simp [fpScaleFast, intOfFp, polyScale]⟩
  | a :: as => by
    intro k
    cases k with
    | zero =>
      simp only [fpScaleFast, polyCoeff_intOfFp, fpCoeff, polyCoeff_scale, ← int_ofNat_mul]
      exact int_mod_dvd_sub p (c * a)
    | succ k' => exact fpScaleFast_modEq p c as k'

def fpScale (p c : Nat) (A : FpPoly) : FpPoly :=
  fpTrim (fpScaleFast p c A)

theorem fpScale_valid_and_modEq {p : Nat} (hp : 1 ≤ p) (c : Nat) (A : FpPoly) :
    FpValid p (fpScale p c A) ∧
    PolyModEq p (intOfFp (fpScale p c A)) (polyScale (Int.ofNat c) (intOfFp A)) := by
  have hlt : ∀ (X : FpPoly) (k : Nat), fpCoeff (fpScaleFast p c X) k < p := by
    intro X; induction X with
    | nil => intro _; exact hp
    | cons a as ih =>
      intro k; cases k with
      | zero => exact Nat.mod_lt _ (by omega)
      | succ k' => exact ih k'
  refine ⟨fpValid_trim_mod hp _ (hlt A), ?_⟩
  unfold fpScale
  exact PolyModEq.trans (fun k => by rw [intOfFp_trim_eq _ k, Int.sub_self]; exact ⟨0, by simp⟩)
                        (fpScaleFast_modEq p c A)

theorem fpMulFast_modEq (p : Nat) : ∀ (A B : FpPoly),
    PolyModEq p (intOfFp (fpMulFast p A B)) (polyMul (intOfFp A) (intOfFp B))
  | [], _ => PolyModEq.refl p []
  | a :: as, B => by
    unfold fpMulFast
    apply PolyModEq.trans (fpAddFast_modEq p _ _)
    have hs := fpScaleFast_modEq p a B
    have hshift : PolyModEq p (intOfFp (0 :: fpMulFast p as B)) (0 :: polyMul (intOfFp as) (intOfFp B)) := by
      intro k
      cases k with
      | zero => exact ⟨0, by simp [intOfFp]⟩
      | succ k' => exact fpMulFast_modEq p as B k'
    exact PolyModEq.add hs hshift

def fpMul (p : Nat) (A B : FpPoly) : FpPoly :=
  fpNorm p (fpMulFast p A B)

theorem fpMul_valid_and_modEq {p : Nat} (hp : 1 ≤ p) (A B : FpPoly) :
    FpValid p (fpMul p A B) ∧
    PolyModEq p (intOfFp (fpMul p A B)) (polyMul (intOfFp A) (intOfFp B)) :=
  ⟨fpNorm_valid hp _, PolyModEq.trans (fpNorm_modEq p _) (fpMulFast_modEq p A B)⟩

def fpShift (s : Nat) (B : FpPoly) : FpPoly :=
  List.replicate s 0 ++ B

theorem intOfFp_shift : ∀ (s : Nat) (B : FpPoly),
    PolyEq (intOfFp (fpShift s B)) (polyMul (polyMonom 1 s) (intOfFp B))
  | 0, B => by
    intro k
    change polyCoeff (intOfFp B) k = polyCoeff (polyMul [1] (intOfFp B)) k
    rw [polyMul_const_left 1 _ k, polyCoeff_scale, Int.one_mul]
  | s' + 1, B => by
    intro k
    have ih := intOfFp_shift s' B
    unfold fpShift
    simp only [List.replicate_succ, List.cons_append, intOfFp, List.map]
    rw [polyMul_monom_coeff 1 (s' + 1) _ k]
    cases k with
    | zero =>
      rw [ite_neg' (by omega : ¬ (s' + 1 ≤ 0))]
      rfl
    | succ k' =>
      simp only [polyCoeff_cons_succ]
      change polyCoeff (intOfFp (fpShift s' B)) k' = _
      rw [ih k', polyMul_monom_coeff 1 s' _ k']
      by_cases hle : s' ≤ k'
      · rw [ite_pos' hle, ite_pos' (by omega : s' + 1 ≤ k' + 1), Nat.succ_sub_succ_eq_sub]; rfl
      · rw [ite_neg' hle, ite_neg' (by omega : ¬ (s' + 1 ≤ k' + 1))]

theorem fpCoeff_shift : ∀ (s : Nat) (B : FpPoly) (k : Nat),
    fpCoeff (fpShift s B) k = if s ≤ k then fpCoeff B (k - s) else 0
  | 0, B, k => by simp [fpShift]
  | _ + 1, _, 0 => rfl
  | s' + 1, B, k' + 1 => by
    unfold fpShift
    simp only [List.replicate_succ, List.cons_append, fpCoeff]
    change fpCoeff (fpShift s' B) k' = _
    rw [fpCoeff_shift s' B k']
    by_cases h : s' ≤ k'
    · rw [ite_pos' h, ite_pos' (by omega : s' + 1 ≤ k' + 1), Nat.succ_sub_succ_eq_sub]
    · rw [ite_neg' h, ite_neg' (by omega : ¬ (s' + 1 ≤ k' + 1))]

/-! ### Multiplicative Inverse in `F_p` & Euclidean Division -/

def fpInv (p a : Nat) : Nat :=
  (a ^ (p - 2)) % p

theorem fpInv_mul_mod {p a : Nat} (hp : IsNatPrime p) (ha_pos : 1 ≤ a) (ha_lt : a < p) :
    (a * fpInv p a) % p = 1 := by
  have hp2 := hp.1
  have hnd : ¬ (p ∣ a) := by
    intro hd; have := Nat.le_of_dvd (by omega) hd; omega
  have hflt := fermat_little_unit hp hnd
  have hexp : p - 1 = (p - 2) + 1 := by omega
  have hpow_int : ∀ k : Nat, (Int.ofNat a) ^ k = Int.ofNat (a ^ k) := by
    intro k; induction k with
    | zero => rfl
    | succ k' ih => rw [Int.pow_succ, ih, Nat.pow_succ]; rfl
  rw [hpow_int (p - 1), hexp, Nat.pow_succ, Nat.mul_comm _ a] at hflt
  obtain ⟨u1, hu1⟩ := hflt
  unfold fpInv
  obtain ⟨u2, hu2⟩ := int_mod_dvd_sub p (a ^ (p - 2))
  obtain ⟨v1, hv1⟩ := int_mod_dvd_sub p (a * ((a ^ (p - 2)) % p))
  let rem := (a * ((a ^ (p - 2)) % p)) % p
  have hrem_lt : rem < p := Nat.mod_lt _ (by omega)
  have hrem_dvd : Int.ofNat p ∣ (Int.ofNat rem - 1) := by
    dsimp only [rem]
    refine ⟨v1 + Int.ofNat a * u2 + u1, ?_⟩
    simp only [Int.ofNat_eq_natCast] at hv1 hu2 hu1 ⊢
    push_cast at hu1 ⊢
    grind
  by_cases hle : 1 ≤ rem
  · have hsub : Int.ofNat rem - 1 = Int.ofNat (rem - 1) := (int_ofNat_sub hle).symm
    rw [hsub] at hrem_dvd
    have hz := eq_zero_of_lt_and_int_dvd (by omega) hrem_dvd
    omega
  · have hrem0 : rem = 0 := by omega
    rw [hrem0] at hrem_dvd
    obtain ⟨w, hw⟩ := hrem_dvd
    have hd1 : Int.ofNat p ∣ Int.ofNat 1 := ⟨-w, by grind⟩
    have hz := eq_zero_of_lt_and_int_dvd (by omega) hd1
    omega

def fpDivStep (p : Nat) (A B : FpPoly) : Nat × Nat × FpPoly :=
  let s := A.length - B.length
  let c := (fpLast A * fpInv p (fpLast B)) % p
  let R' := fpSub p A (fpScale p c (fpShift s B))
  (c, s, R')

def fpDivModAux : Nat → Nat → FpPoly → FpPoly → FpPoly × FpPoly
  | 0, p, A, _ => ([], fpNorm p A)
  | fuel + 1, p, A, B =>
    let At := fpNorm p A
    if B.isEmpty || !(B.length <= At.length) then
      ([], At)
    else
      let step := fpDivStep p At B
      let qr := fpDivModAux fuel p step.2.2 B
      (fpAdd p (fpShift step.2.1 [step.1]) qr.1, qr.2)

def fpDivMod (p : Nat) (A B : FpPoly) : FpPoly × FpPoly :=
  fpDivModAux (A.length + 1) p A B

def fpMod (p : Nat) (A B : FpPoly) : FpPoly :=
  (fpDivMod p A B).2

theorem fpDivMod_sound {p : Nat} (hp : IsNatPrime p) (A B : FpPoly)
    (hB : FpValid p B) (hBne : B ≠ []) :
    let qr := fpDivMod p A B
    FpValid p qr.1 ∧
    FpValid p qr.2 ∧
    qr.2.length < B.length ∧
    PolyModEq p (intOfFp A) (polyAdd (polyMul (intOfFp qr.1) (intOfFp B)) (intOfFp qr.2)) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hB_len_pos : 1 ≤ B.length := by cases B with | nil => exact False.elim (hBne rfl) | cons _ _ => simp
  have hleadB_nz : fpLast B ≠ 0 := by
    have h := fpTrim_last_nonzero B (by rw [hB.2]; exact hBne)
    rwa [hB.2] at h
  have hleadB_pos : 1 ≤ fpLast B := Nat.pos_of_ne_zero hleadB_nz
  have hleadB_lt : fpLast B < p := by
    rw [← fpCoeff_len_sub_one B hBne]
    exact hB.1 (B.length - 1)
  have haux : ∀ (fuel : Nat) (X : FpPoly), (fpNorm p X).length ≤ fuel →
      let qr := fpDivModAux fuel p X B
      FpValid p qr.1 ∧
      FpValid p qr.2 ∧
      qr.2.length < B.length ∧
      PolyModEq p (intOfFp X) (polyAdd (polyMul (intOfFp qr.1) (intOfFp B)) (intOfFp qr.2)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro X hlen0
      have hnil : fpNorm p X = [] := List.eq_nil_of_length_eq_zero (by omega)
      unfold fpDivModAux
      dsimp only
      rw [hnil]
      refine ⟨fpValid_nil hp1, fpValid_nil hp1, hB_len_pos, ?_⟩
      have hm := fpNorm_modEq p X
      rw [hnil] at hm
      intro k
      rw [polyCoeff_add, show polyMul (intOfFp []) (intOfFp B) = [] from rfl,
          polyCoeff_nil, Int.zero_add]
      exact (PolyModEq.symm hm) k
    | succ fuel' ih =>
      intro X hlen
      unfold fpDivModAux
      let At := fpNorm p X
      have hAt_fuel : At.length ≤ fuel' + 1 := hlen
      change (let qr :=
        if B.isEmpty || !(B.length <= At.length) then ([], At)
        else
          let step := fpDivStep p At B
          let qr := fpDivModAux fuel' p step.2.2 B
          (fpAdd p (fpShift step.2.1 [step.1]) qr.1, qr.2)
        FpValid p qr.1 ∧ FpValid p qr.2 ∧ qr.2.length < B.length ∧
        PolyModEq p (intOfFp X) (polyAdd (polyMul (intOfFp qr.1) (intOfFp B)) (intOfFp qr.2)))
      have hAt_v : FpValid p At := fpNorm_valid hp1 X
      have hAt_m : PolyModEq p (intOfFp At) (intOfFp X) := fpNorm_modEq p X
      have hB_emp : B.isEmpty = false := by cases B with | nil => exact False.elim (hBne rfl) | cons _ _ => rfl
      rw [hB_emp, Bool.false_or]
      by_cases hle : B.length ≤ At.length
      · have hcond : (!(decide (B.length ≤ At.length))) = false := by simp [hle]
        rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hAt_ne : At ≠ [] := by
          intro h0
          have hlen0 : At.length = 0 := by rw [h0]; rfl
          omega
        let s := At.length - B.length
        let c := (fpLast At * fpInv p (fpLast B)) % p
        let R' := fpSub p At (fpScale p c (fpShift s B))
        have hR'_v : FpValid p R' := (fpSub_valid_and_modEq hp1 At _).1
        have hR'_coeff_top : ∀ k : Nat, At.length - 1 ≤ k → fpCoeff R' k = 0 := by
          intro k hk
          by_cases hgt : At.length ≤ k
          · have h1 : fpCoeff At k = 0 := fpCoeff_gt_length At k hgt
            have h2 : fpCoeff (fpShift s B) k = 0 := by
              rw [fpCoeff_shift]
              by_cases hs : s ≤ k
              · rw [ite_pos' hs]
                have hs_add : s + B.length = At.length := Nat.sub_add_cancel hle
                exact fpCoeff_gt_length B (k - s) (by omega)
              · rw [ite_neg' hs]
            obtain ⟨_, hsub_m⟩ := fpSub_valid_and_modEq hp1 At (fpScale p c (fpShift s B))
            obtain ⟨_, hsc_m⟩ := fpScale_valid_and_modEq hp1 c (fpShift s B)
            have hmod0 : Int.ofNat p ∣ polyCoeff (intOfFp R') k := by
              have hm1 := hsub_m k
              have hm2 := hsc_m k
              rw [polyCoeff_sub, polyCoeff_intOfFp At, h1,
                  show Int.ofNat 0 = (0 : Int) from rfl] at hm1
              rw [polyCoeff_scale, polyCoeff_intOfFp (fpShift s B), h2,
                  show Int.ofNat 0 = (0 : Int) from rfl, Int.mul_zero] at hm2
              obtain ⟨u1, hu1⟩ := hm1
              obtain ⟨u2, hu2⟩ := hm2
              exact ⟨u1 - u2, by rw [Int.mul_sub, ← hu1, ← hu2]; dsimp only [R']; omega⟩
            rw [polyCoeff_intOfFp] at hmod0
            exact eq_zero_of_lt_and_int_dvd (hR'_v.1 k) hmod0
          · have hk_eq : k = At.length - 1 := by omega
            subst hk_eq
            have h1 : fpCoeff At (At.length - 1) = fpLast At := fpCoeff_len_sub_one At hAt_ne
            have h2 : fpCoeff (fpShift s B) (At.length - 1) = fpLast B := by
              have hs_add : s + B.length = At.length := Nat.sub_add_cancel hle
              rw [fpCoeff_shift, ite_pos' (by omega)]
              have hsub_len : At.length - 1 - s = B.length - 1 := by omega
              rw [hsub_len, fpCoeff_len_sub_one B hBne]
            obtain ⟨_, hsub_m⟩ := fpSub_valid_and_modEq hp1 At (fpScale p c (fpShift s B))
            obtain ⟨_, hsc_m⟩ := fpScale_valid_and_modEq hp1 c (fpShift s B)
            have hc_cancel : (c * fpLast B) % p = fpLast At := by
              dsimp only [c]
              have hinv := fpInv_mul_mod hp hleadB_pos hleadB_lt
              have hm_assoc : (((fpLast At * fpInv p (fpLast B)) % p) * fpLast B) % p =
                  (fpLast At * ((fpLast B * fpInv p (fpLast B)) % p)) % p := by
                rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm (fpInv p (fpLast B)) (fpLast B),
                    ← Nat.mul_mod_mod]
              rw [hm_assoc, hinv, Nat.mul_one]
              exact Nat.mod_eq_of_lt (by rw [← h1]; exact hAt_v.1 _)
            have hmod0 : Int.ofNat p ∣ polyCoeff (intOfFp R') (At.length - 1) := by
              have hm1 := hsub_m (At.length - 1)
              have hm2 := hsc_m (At.length - 1)
              rw [polyCoeff_sub, polyCoeff_intOfFp At, h1] at hm1
              rw [polyCoeff_scale, polyCoeff_intOfFp (fpShift s B), h2, ← int_ofNat_mul] at hm2
              obtain ⟨u3, hu3⟩ := int_mod_dvd_sub p (c * fpLast B)
              rw [hc_cancel] at hu3
              obtain ⟨u1, hu1⟩ := hm1
              obtain ⟨u2, hu2⟩ := hm2
              exact ⟨u1 - u2 + u3, by rw [Int.mul_add, Int.mul_sub, ← hu1, ← hu2, ← hu3]; dsimp only [R']; omega⟩
            rw [polyCoeff_intOfFp] at hmod0
            exact eq_zero_of_lt_and_int_dvd (hR'_v.1 _) hmod0
        have hR'_len_lt : R'.length < At.length := by
          by_cases hRnil : R' = []
          · rw [hRnil]; simp; omega
          · by_contra hge
            have hlast_nz : fpLast R' ≠ 0 := by
              have h := fpTrim_last_nonzero R' (by rw [hR'_v.2]; exact hRnil)
              rwa [hR'_v.2] at h
            have hc_top := fpCoeff_len_sub_one R' hRnil
            rw [hR'_coeff_top (R'.length - 1) (by omega)] at hc_top
            exact hlast_nz hc_top.symm
        have hR'_norm_eq : fpNorm p R' = R' := fpNorm_eq_self_of_valid hR'_v
        have hR'_fuel : (fpNorm p R').length ≤ fuel' := by rw [hR'_norm_eq]; omega
        obtain ⟨hq_v, hr_v, hr_len, hqr_m⟩ := ih R' hR'_fuel
        obtain ⟨hQadd_v, hQadd_m⟩ := fpAdd_valid_and_modEq hp1 (fpShift s [c]) (fpDivModAux fuel' p R' B).1
        dsimp only [fpDivStep]
        refine ⟨hQadd_v, hr_v, hr_len, ?_⟩
        apply PolyModEq.trans (PolyModEq.symm hAt_m)
        have hsub_m := (fpSub_valid_and_modEq hp1 At (fpScale p c (fpShift s B))).2
        have hsc_m := (fpScale_valid_and_modEq hp1 c (fpShift s B)).2
        have hterm_eq : PolyEq (polyScale (Int.ofNat c) (intOfFp (fpShift s B)))
            (polyMul (intOfFp (fpShift s [c])) (intOfFp B)) := by
          intro k
          have hsc_sh : polyCoeff (polyScale (Int.ofNat c) (intOfFp (fpShift s B))) k =
              polyCoeff (polyScale (Int.ofNat c) (polyMul (polyMonom 1 s) (intOfFp B))) k := by
            rw [polyCoeff_scale, polyCoeff_scale, intOfFp_shift s B k]
          rw [hsc_sh,
              PolyEq.mul_left (intOfFp B) (intOfFp_shift s [c]) k,
              ← polyScale_mul (Int.ofNat c) (polyMonom 1 s) (intOfFp B) k]
          apply PolyEq.mul_left (intOfFp B)
          intro j
          change polyCoeff (polyScale (Int.ofNat c) (polyMonom 1 s)) j =
                 polyCoeff (polyMul (polyMonom 1 s) [Int.ofNat c]) j
          rw [polyCoeff_scale, polyMul_monom_coeff 1 s [Int.ofNat c] j, polyCoeff_monom]
          by_cases hsj : s ≤ j
          · rw [ite_pos' hsj]
            by_cases heq : j = s
            · subst heq; simp [Nat.sub_self]
            · have hne : j - s ≠ 0 := by omega
              rw [ite_neg' heq, polyCoeff_singleton, ite_neg' hne, Int.mul_zero, Int.mul_zero]
          · have hne : j ≠ s := by omega
            rw [ite_neg' hsj, ite_neg' hne, Int.mul_zero]
        intro k
        obtain ⟨u1, hu1⟩ := hsub_m k
        obtain ⟨u2, hu2⟩ := hsc_m k
        obtain ⟨u3, hu3⟩ := hqr_m k
        obtain ⟨u4, hu4⟩ := (PolyModEq.mul hQadd_m (PolyModEq.refl p (intOfFp B))) k
        rw [polyAdd_mul _ _ (intOfFp B) k, polyCoeff_add] at hu4
        rw [hterm_eq k] at hu2
        rw [polyCoeff_sub] at hu1
        rw [polyCoeff_add] at hu3 ⊢
        refine ⟨-u1 + u2 + u3 - u4, ?_⟩
        dsimp only [s, c, R'] at hu1 hu2 hu3 hu4 ⊢
        rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_neg, ← hu1, ← hu2, ← hu3, ← hu4]
        omega
      · have hcond : (!(decide (B.length ≤ At.length))) = true := by simp [hle]
        rw [hcond]; simp only [↓reduceIte]
        refine ⟨fpValid_nil hp1, hAt_v, by omega, ?_⟩
        intro k
        rw [polyCoeff_add, show polyMul (intOfFp []) (intOfFp B) = [] from rfl,
            polyCoeff_nil, Int.zero_add]
        exact (PolyModEq.symm hAt_m) k
  exact haux (A.length + 1) A (Nat.le_trans (fpNorm_length_le p A) (by omega))

/-! ### Polynomial Congruence Modulo `(p, M)` & Divisibility in `F_p[X]` -/

def PolyModPM (p : Nat) (M X Y : IntPoly) : Prop :=
  ∃ Q : IntPoly, PolyModEq p (polySub X Y) (polyMul Q M)

theorem PolyModPM.refl (p : Nat) (M X : IntPoly) : PolyModPM p M X X :=
  ⟨[], fun k => by
    rw [polyCoeff_sub, Int.sub_self, show polyMul [] M = [] from rfl, polyCoeff_nil]
    exact ⟨0, by simp⟩⟩

theorem PolyModPM.symm {p : Nat} {M X Y : IntPoly} (h : PolyModPM p M X Y) : PolyModPM p M Y X := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨polyNeg Q, fun k => ?_⟩
  obtain ⟨u, hu⟩ := hQ k
  rw [polyNeg_eq_scale_neg_one Q, polyScale_mul (-1) Q M k, polyCoeff_scale]
  rw [polyCoeff_sub] at hu ⊢
  exact ⟨-u, by grind⟩

theorem PolyModPM.trans {p : Nat} {M X Y Z : IntPoly}
    (h1 : PolyModPM p M X Y) (h2 : PolyModPM p M Y Z) : PolyModPM p M X Z := by
  obtain ⟨Q1, hQ1⟩ := h1
  obtain ⟨Q2, hQ2⟩ := h2
  refine ⟨polyAdd Q1 Q2, fun k => ?_⟩
  rw [polyAdd_mul Q1 Q2 M k, polyCoeff_add, polyCoeff_sub]
  obtain ⟨u1, hu1⟩ := hQ1 k
  obtain ⟨u2, hu2⟩ := hQ2 k
  rw [polyCoeff_sub] at hu1 hu2
  exact ⟨u1 + u2, by grind⟩

theorem PolyModPM.of_PolyModEq {p : Nat} {X Y : IntPoly} (M : IntPoly)
    (h : PolyModEq p X Y) : PolyModPM p M X Y :=
  ⟨[], fun k => by
    rw [polyCoeff_sub, show polyMul [] M = [] from rfl, polyCoeff_nil, Int.sub_zero]
    exact h k⟩

theorem PolyModPM.of_PolyEq {p : Nat} {X Y : IntPoly} (M : IntPoly)
    (h : PolyEq X Y) : PolyModPM p M X Y :=
  PolyModPM.of_PolyModEq M (fun k => by rw [h k, Int.sub_self]; exact ⟨0, by simp⟩)

theorem PolyModPM.mul {p : Nat} {M A1 A2 B1 B2 : IntPoly}
    (h1 : PolyModPM p M A1 A2) (h2 : PolyModPM p M B1 B2) :
    PolyModPM p M (polyMul A1 B1) (polyMul A2 B2) := by
  obtain ⟨Q1, hQ1⟩ := h1
  obtain ⟨Q2, hQ2⟩ := h2
  refine ⟨polyAdd (polyMul B1 Q1) (polyMul A2 Q2), fun k => ?_⟩
  have hm1 := PolyModEq.mul (PolyModEq.refl p B1) hQ1
  have hm2 := PolyModEq.mul (PolyModEq.refl p A2) hQ2
  have hcomb := (PolyModEq.add hm1 hm2) k
  have hlhs : PolyEq (polyAdd (polyMul B1 (polySub A1 A2)) (polyMul A2 (polySub B1 B2)))
      (polySub (polyMul A1 B1) (polyMul A2 B2)) := by
    intro idx
    unfold polySub
    rw [polyNeg_eq_scale_neg_one A2, polyNeg_eq_scale_neg_one B2,
        polyNeg_eq_scale_neg_one (polyMul A2 B2),
        polyCoeff_add, polyMul_add B1 A1 _ idx, polyCoeff_add,
        polyMul_scale B1 (-1) A2 idx, polyCoeff_scale,
        polyMul_add A2 B1 _ idx, polyCoeff_add,
        polyMul_scale A2 (-1) B2 idx, polyCoeff_scale,
        polyCoeff_add, polyCoeff_scale,
        polyMul_comm B1 A1 idx, polyMul_comm B1 A2 idx]
    omega
  have hrhs : PolyEq (polyAdd (polyMul B1 (polyMul Q1 M)) (polyMul A2 (polyMul Q2 M)))
      (polyMul (polyAdd (polyMul B1 Q1) (polyMul A2 Q2)) M) := by
    intro idx
    rw [polyAdd_mul _ _ M idx, polyCoeff_add,
        ← polyMul_assoc B1 Q1 M idx, ← polyMul_assoc A2 Q2 M idx, polyCoeff_add]
  rw [hlhs k, hrhs k] at hcomb
  exact hcomb

theorem PolyModPM.pow {p : Nat} {M A B : IntPoly} (h : PolyModPM p M A B) :
    ∀ e : Nat, PolyModPM p M (polyPow A e) (polyPow B e)
  | 0 => PolyModPM.refl p M [1]
  | e' + 1 => PolyModPM.mul h (PolyModPM.pow h e')

theorem fpMod_modPM {p : Nat} (hp : IsNatPrime p) (A M : FpPoly)
    (hM : FpValid p M) (hMne : M ≠ []) :
    FpValid p (fpMod p A M) ∧
    (fpMod p A M).length < M.length ∧
    PolyModPM p (intOfFp M) (intOfFp (fpMod p A M)) (intOfFp A) := by
  obtain ⟨_, hr_v, hr_len, hdiv_m⟩ := fpDivMod_sound hp A M hM hMne
  refine ⟨hr_v, hr_len, ?_⟩
  apply PolyModPM.symm
  refine ⟨intOfFp (fpDivMod p A M).1, fun k => ?_⟩
  obtain ⟨u, hu⟩ := hdiv_m k
  rw [polyCoeff_add] at hu
  rw [polyCoeff_sub]
  dsimp only [fpMod]
  exact ⟨u, by grind⟩

theorem polyPow_add_exp (P : IntPoly) :
    ∀ a b : Nat, PolyEq (polyPow P (a + b)) (polyMul (polyPow P a) (polyPow P b))
  | 0, b => by
    rw [Nat.zero_add]
    intro k
    change polyCoeff (polyPow P b) k = polyCoeff (polyMul [1] (polyPow P b)) k
    rw [polyMul_const_left 1 _ k, polyCoeff_scale, Int.one_mul]
  | a' + 1, b => by
    rw [Nat.succ_add, polyPow_succ, polyPow_succ]
    exact PolyEq.trans (PolyEq.mul_right P (polyPow_add_exp P a' b))
                       (PolyEq.symm (polyMul_assoc P _ _))

theorem polyPow_mul_exp (P : IntPoly) (a : Nat) :
    ∀ b : Nat, PolyEq (polyPow (polyPow P a) b) (polyPow P (a * b))
  | 0 => by rw [Nat.mul_zero]; exact PolyEq.refl [1]
  | b' + 1 => by
    rw [polyPow_succ, Nat.mul_succ, Nat.add_comm (a * b') a]
    exact PolyEq.trans (PolyEq.mul_right (polyPow P a) (polyPow_mul_exp P a b'))
                       (PolyEq.symm (polyPow_add_exp P a (a * b')))

def FpDvd (p : Nat) (G A : IntPoly) : Prop :=
  ∃ Q : IntPoly, PolyModEq p A (polyMul Q G)

theorem fpDvd_of_modPM {p : Nat} {G M X : IntPoly}
    (hdM : FpDvd p G M) (hdX : FpDvd p G X) {Y : IntPoly}
    (hpm : PolyModPM p M Y X) : FpDvd p G Y := by
  obtain ⟨Q1, hQ1⟩ := hdM
  obtain ⟨Q2, hQ2⟩ := hdX
  obtain ⟨Q3, hQ3⟩ := hpm
  refine ⟨polyAdd Q2 (polyMul Q3 Q1), fun k => ?_⟩
  have hm := (PolyModEq.mul (PolyModEq.refl p Q3) hQ1) k
  rw [← polyMul_assoc Q3 Q1 G k] at hm
  rw [polyAdd_mul Q2 _ G k, polyCoeff_add]
  obtain ⟨u2, hu2⟩ := hQ2 k
  obtain ⟨u3, hu3⟩ := hQ3 k
  obtain ⟨um, hum⟩ := hm
  rw [polyCoeff_sub] at hu3
  exact ⟨u2 + u3 + um, by grind⟩

/-! ### Finite-Field Fermat Divisibility Lemma -/

def IsFpMonicIrred (p : Nat) (G : FpPoly) : Prop :=
  FpValid p G ∧
  2 ≤ G.length ∧
  fpLast G = 1 ∧
  ∀ A B : FpPoly, FpValid p A → FpValid p B →
    2 ≤ A.length → 2 ≤ B.length →
    PolyModEq p (intOfFp G) (polyMul (intOfFp A) (intOfFp B)) → False

theorem fp_deg_mul {p : Nat} (hp : IsNatPrime p) {A B : FpPoly}
    (hA : FpValid p A) (hB : FpValid p B) (hAne : A ≠ []) (hBne : B ≠ []) :
    (fpMul p A B) ≠ [] ∧
    (fpMul p A B).length + 1 = A.length + B.length ∧
    fpLast (fpMul p A B) = (fpLast A * fpLast B) % p := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  obtain ⟨hm_v, hm_mod⟩ := fpMul_valid_and_modEq hp1 A B
  let dA := A.length - 1
  let dB := B.length - 1
  have hA_last_nz : fpLast A ≠ 0 := by
    have h := fpTrim_last_nonzero A (by rw [hA.2]; exact hAne); rwa [hA.2] at h
  have hB_last_nz : fpLast B ≠ 0 := by
    have h := fpTrim_last_nonzero B (by rw [hB.2]; exact hBne); rwa [hB.2] at h
  have hprod_nz : (fpLast A * fpLast B) % p ≠ 0 := by
    intro hmod0
    have hdvd : p ∣ fpLast A * fpLast B := Nat.dvd_of_mod_eq_zero hmod0
    rcases prime_dvd_mul hp hdvd with h1 | h2
    · have hlt : fpLast A < p := by rw [← fpCoeff_len_sub_one A hAne]; exact hA.1 dA
      have := Nat.le_of_dvd (by omega) h1; omega
    · have hlt : fpLast B < p := by rw [← fpCoeff_len_sub_one B hBne]; exact hB.1 dB
      have := Nat.le_of_dvd (by omega) h2; omega
  have htop_int : polyCoeff (polyMul (intOfFp A) (intOfFp B)) (dA + dB) =
      Int.ofNat (fpLast A * fpLast B) := by
    rw [polyCoeff_mul, finSumInt_eq_single dA (by omega)]
    · simp only [Nat.add_sub_cancel_left, polyCoeff_intOfFp, ← int_ofNat_mul]
      dsimp only [dA, dB]
      rw [fpCoeff_len_sub_one A hAne, fpCoeff_len_sub_one B hBne]
    · intro i _ hne
      by_cases h1 : dA < i
      · rw [polyCoeff_intOfFp, fpCoeff_gt_length A i (by dsimp only [dA] at h1; omega)]
        exact Int.zero_mul _
      · have h2 : B.length ≤ dA + dB - i := by dsimp only [dA, dB] at *; omega
        rw [polyCoeff_intOfFp B, fpCoeff_gt_length B _ h2]
        exact Int.mul_zero _
  have htop_fp : fpCoeff (fpMul p A B) (dA + dB) = (fpLast A * fpLast B) % p := by
    obtain ⟨u1, hu1⟩ := hm_mod (dA + dB)
    rw [polyCoeff_intOfFp, htop_int] at hu1
    obtain ⟨u2, hu2⟩ := int_mod_dvd_sub p (fpLast A * fpLast B)
    have hdiff : Int.ofNat p ∣ (Int.ofNat (fpCoeff (fpMul p A B) (dA + dB)) - Int.ofNat ((fpLast A * fpLast B) % p)) :=
      ⟨u1 - u2, by grind⟩
    have hlt1 : fpCoeff (fpMul p A B) (dA + dB) < p := hm_v.1 _
    have hlt2 : (fpLast A * fpLast B) % p < p := Nat.mod_lt _ (by omega)
    by_cases hle : (fpLast A * fpLast B) % p ≤ fpCoeff (fpMul p A B) (dA + dB)
    · rw [← int_ofNat_sub hle] at hdiff
      have hz := eq_zero_of_lt_and_int_dvd (by omega) hdiff
      omega
    · obtain ⟨w, hw⟩ := hdiff
      have hdiff' : Int.ofNat p ∣ Int.ofNat ((fpLast A * fpLast B) % p - fpCoeff (fpMul p A B) (dA + dB)) :=
        ⟨-w, by rw [int_ofNat_sub (by omega)]; grind⟩
      have hz := eq_zero_of_lt_and_int_dvd (by omega) hdiff'
      omega
  have hgt_fp : ∀ k : Nat, dA + dB < k → fpCoeff (fpMul p A B) k = 0 := by
    intro k hk
    have h0_int : polyCoeff (polyMul (intOfFp A) (intOfFp B)) k = 0 := by
      rw [polyCoeff_mul, finSumInt_congr (g := fun _ => 0)]
      · exact finSumInt_zero_fn (k + 1)
      · intro i _
        by_cases h1 : A.length ≤ i
        · rw [polyCoeff_intOfFp, fpCoeff_gt_length A i h1]; exact Int.zero_mul _
        · have h2 : B.length ≤ k - i := by dsimp only [dA, dB] at hk; omega
          rw [polyCoeff_intOfFp B, fpCoeff_gt_length B _ h2]; exact Int.mul_zero _
    have hm_k := hm_mod k
    rw [polyCoeff_intOfFp, h0_int, Int.sub_zero] at hm_k
    exact eq_zero_of_lt_and_int_dvd (hm_v.1 k) hm_k
  have hm_ne : fpMul p A B ≠ [] := by
    intro hnil; rw [hnil] at htop_fp; exact hprod_nz htop_fp.symm
  have hm_len : (fpMul p A B).length = dA + dB + 1 := by
    have hge : dA + dB + 1 ≤ (fpMul p A B).length := by
      by_contra hlt
      have hz := fpCoeff_gt_length (fpMul p A B) (dA + dB) (by omega)
      rw [htop_fp] at hz; exact hprod_nz hz
    have hle : (fpMul p A B).length ≤ dA + dB + 1 := by
      by_contra hgt
      have hlast_nz : fpLast (fpMul p A B) ≠ 0 := by
        have h := fpTrim_last_nonzero (fpMul p A B) (by rw [hm_v.2]; exact hm_ne)
        rwa [hm_v.2] at h
      have hc := fpCoeff_len_sub_one (fpMul p A B) hm_ne
      rw [hgt_fp ((fpMul p A B).length - 1) (by omega)] at hc
      exact hlast_nz hc.symm
    omega
  have hlen_A : 1 ≤ A.length := by cases A with | nil => exact False.elim (hAne rfl) | cons _ _ => simp
  have hlen_B : 1 ≤ B.length := by cases B with | nil => exact False.elim (hBne rfl) | cons _ _ => simp
  refine ⟨hm_ne, by dsimp only [dA, dB] at hm_len; omega, ?_⟩
  rw [← fpCoeff_len_sub_one (fpMul p A B) hm_ne]
  have hidx : (fpMul p A B).length - 1 = dA + dB := by omega
  rw [hidx, htop_fp]

def fpMonic (p : Nat) (A : FpPoly) : FpPoly :=
  fpScale p (fpInv p (fpLast A)) A

theorem fpMonic_props {p : Nat} (hp : IsNatPrime p) {A : FpPoly}
    (hA : FpValid p A) (hAne : A ≠ []) :
    FpValid p (fpMonic p A) ∧
    (fpMonic p A).length = A.length ∧
    fpLast (fpMonic p A) = 1 ∧
    FpDvd p (intOfFp (fpMonic p A)) (intOfFp A) ∧
    FpDvd p (intOfFp A) (intOfFp (fpMonic p A)) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hlast_nz : fpLast A ≠ 0 := by
    have h := fpTrim_last_nonzero A (by rw [hA.2]; exact hAne); rwa [hA.2] at h
  have hlast_pos : 1 ≤ fpLast A := Nat.pos_of_ne_zero hlast_nz
  have hlast_lt : fpLast A < p := by
    rw [← fpCoeff_len_sub_one A hAne]; exact hA.1 (A.length - 1)
  let inv := fpInv p (fpLast A)
  have hinv_mod : (fpLast A * inv) % p = 1 := fpInv_mul_mod hp hlast_pos hlast_lt
  have hinv_nz : inv ≠ 0 := by
    intro h0; rw [h0, Nat.mul_zero, Nat.zero_mod] at hinv_mod; omega
  have hinv_lt : inv < p := Nat.mod_lt _ (by omega)
  have hinv_v : FpValid p [inv] := by
    refine ⟨fun k => by cases k with | zero => exact hinv_lt | succ _ => exact hp1, ?_⟩
    have hb : ¬ ((inv == 0) = true) := fun h => hinv_nz (eq_of_beq h)
    simp only [fpTrim, hb, Bool.false_eq_true, ↓reduceIte]
  have hmul_eq : fpMonic p A = fpMul p [inv] A := by
    apply fpValid_eq_of_modEq (fpScale_valid_and_modEq hp1 inv A).1 (fpMul_valid_and_modEq hp1 [inv] A).1
    apply PolyModEq.trans (fpScale_valid_and_modEq hp1 inv A).2
    apply PolyModEq.trans _ (PolyModEq.symm (fpMul_valid_and_modEq hp1 [inv] A).2)
    intro k
    change Int.ofNat p ∣ (polyCoeff (polyScale (Int.ofNat inv) (intOfFp A)) k -
      polyCoeff (polyMul [Int.ofNat inv] (intOfFp A)) k)
    rw [polyMul_const_left (Int.ofNat inv) _ k, Int.sub_self]
    exact ⟨0, by simp⟩
  obtain ⟨hm_ne, hm_len, hm_last⟩ := fp_deg_mul hp hinv_v hA (List.cons_ne_nil inv []) hAne
  rw [← hmul_eq] at hm_ne hm_len hm_last
  simp only [List.length_cons, List.length_nil] at hm_len
  have hlast1 : fpLast (fpMonic p A) = 1 := by
    rw [hm_last]; change (inv * fpLast A) % p = 1; rw [Nat.mul_comm]; exact hinv_mod
  refine ⟨(fpScale_valid_and_modEq hp1 inv A).1, by omega, hlast1, ?_, ?_⟩
  · refine ⟨[Int.ofNat (fpLast A)], ?_⟩
    have hm1 := PolyModEq.scale (Int.ofNat (fpLast A)) (fpScale_valid_and_modEq hp1 inv A).2
    intro k
    obtain ⟨u1, hu1⟩ := hm1 k
    rw [polyCoeff_scale, polyCoeff_scale, polyCoeff_scale, ← Int.mul_assoc, ← int_ofNat_mul] at hu1
    obtain ⟨u2, hu2⟩ := int_mod_dvd_sub p (fpLast A * inv)
    rw [hinv_mod] at hu2
    rw [polyMul_const_left _ _ k, polyCoeff_scale]
    exact ⟨-u1 + u2 * polyCoeff (intOfFp A) k, by dsimp only [fpMonic]; grind⟩
  · refine ⟨[Int.ofNat inv], ?_⟩
    apply PolyModEq.trans (fpScale_valid_and_modEq hp1 inv A).2
    intro k
    rw [polyMul_const_left _ _ k, Int.sub_self]
    exact ⟨0, by simp⟩

theorem exists_fp_monic_irred_factor {p : Nat} (hp : IsNatPrime p) :
    ∀ (H : FpPoly), FpValid p H → 2 ≤ H.length →
      ∃ G : FpPoly, IsFpMonicIrred p G ∧ G.length ≤ H.length ∧ FpDvd p (intOfFp G) (intOfFp H) := by
  intro H hH hH2
  generalize hlen_eq : H.length = L
  induction L using Nat.strongRecOn generalizing H with
  | ind L ih =>
    have hHne : H ≠ [] := by intro h0; rw [h0] at hH2; simp at hH2
    obtain ⟨hHm_v, hHm_len, hHm_last, hd_Hm_H, _⟩ := fpMonic_props hp hH hHne
    let Hm := fpMonic p H
    by_cases hred : ∃ A B : FpPoly, FpValid p A ∧ FpValid p B ∧ 2 ≤ A.length ∧ 2 ≤ B.length ∧
        PolyModEq p (intOfFp Hm) (polyMul (intOfFp A) (intOfFp B))
    · obtain ⟨A, B, hA, hB, hA2, hB2, hAB⟩ := hred
      have hAne : A ≠ [] := by intro h0; rw [h0] at hA2; simp at hA2
      have hBne : B ≠ [] := by intro h0; rw [h0] at hB2; simp at hB2
      have hp1 : 1 ≤ p := by have := hp.1; omega
      have hHm_eq_mul : Hm = fpMul p A B :=
        fpValid_eq_of_modEq hHm_v (fpMul_valid_and_modEq hp1 A B).1
          (PolyModEq.trans hAB (PolyModEq.symm (fpMul_valid_and_modEq hp1 A B).2))
      obtain ⟨_, hdeg_sum, _⟩ := fp_deg_mul hp hA hB hAne hBne
      rw [← hHm_eq_mul, hHm_len, hlen_eq] at hdeg_sum
      have hAlt : A.length < L := by omega
      obtain ⟨G, hGirr, hGleA, hdGA⟩ := ih A.length hAlt A hA hA2 rfl
      refine ⟨G, hGirr, by omega, ?_⟩
      obtain ⟨Q1, hQ1⟩ := hdGA
      obtain ⟨Q2, hQ2⟩ := hd_Hm_H
      refine ⟨polyMul Q2 (polyMul (intOfFp B) Q1), ?_⟩
      apply PolyModEq.trans hQ2
      apply PolyModEq.trans (PolyModEq.mul (PolyModEq.refl p Q2) hAB)
      apply PolyModEq.trans (PolyModEq.mul (PolyModEq.refl p Q2) (PolyModEq.mul hQ1 (PolyModEq.refl p (intOfFp B))))
      intro k
      have hassoc : PolyEq (polyMul Q2 (polyMul (polyMul Q1 (intOfFp G)) (intOfFp B)))
          (polyMul (polyMul Q2 (polyMul (intOfFp B) Q1)) (intOfFp G)) := by
        apply PolyEq.trans (PolyEq.mul_right Q2 (PolyEq.trans (polyMul_comm _ (intOfFp B))
          (PolyEq.symm (polyMul_assoc (intOfFp B) Q1 (intOfFp G)))))
        exact PolyEq.symm (polyMul_assoc Q2 _ (intOfFp G))
      rw [hassoc k, Int.sub_self]
      exact ⟨0, by simp⟩
    · refine ⟨Hm, ⟨hHm_v, by rw [hHm_len]; exact hH2, hHm_last, ?_⟩, by rw [hHm_len, hlen_eq]; exact Nat.le_refl L, hd_Hm_H⟩
      intro A B hA hB hA2 hB2 hAB
      exact hred ⟨A, B, hA, hB, hA2, hB2, hAB⟩

theorem fp_dvd_length_le {p : Nat} (hp : IsNatPrime p) {D A : FpPoly}
    (hD : FpValid p D) (hA : FpValid p A) (hDne : D ≠ []) (hAne : A ≠ [])
    (hdvd : FpDvd p (intOfFp D) (intOfFp A)) : D.length ≤ A.length := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  obtain ⟨Qa, hQa⟩ := hdvd
  obtain ⟨hQ_v, hQ_mod⟩ := intPolyToFp_valid_and_modEq hp1 Qa
  let Qfp := intPolyToFp p Qa
  have hA_mul : A = fpMul p Qfp D :=
    fpValid_eq_of_modEq hA (fpMul_valid_and_modEq hp1 Qfp D).1
      (PolyModEq.trans hQa (PolyModEq.trans (PolyModEq.mul (PolyModEq.symm hQ_mod) (PolyModEq.refl p _))
        (PolyModEq.symm (fpMul_valid_and_modEq hp1 Qfp D).2)))
  have hQ_ne : Qfp ≠ [] := by
    intro h0; rw [h0] at hA_mul; unfold fpMul fpMulFast at hA_mul; exact hAne hA_mul
  obtain ⟨_, hlen_sum, _⟩ := fp_deg_mul hp hQ_v hD hQ_ne hDne
  rw [← hA_mul] at hlen_sum
  have hQ_pos : 1 ≤ Qfp.length :=
    Nat.pos_of_ne_zero (fun h0 => hQ_ne (List.eq_nil_of_length_eq_zero h0))
  have hQ_len_eq : Qfp.length = (intPolyToFp p Qa).length := rfl
  omega

theorem exists_fp_inv_mod_irred {p : Nat} (hp : IsNatPrime p) {G : FpPoly}
    (hG : IsFpMonicIrred p G) {A : FpPoly}
    (hA : FpValid p A) (hAne : A ≠ []) (hAlt : A.length < G.length) :
    ∃ U : FpPoly, PolyModPM p (intOfFp G) (polyMul (intOfFp U) (intOfFp A)) [1] := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hext : ∀ (L : Nat) (X B : FpPoly), FpValid p X → FpValid p B → B.length = L →
      ∃ D : FpPoly, FpValid p D ∧
        FpDvd p (intOfFp D) (intOfFp X) ∧
        FpDvd p (intOfFp D) (intOfFp B) ∧
        ∃ U V : IntPoly, PolyModEq p (intOfFp D) (polyAdd (polyMul U (intOfFp X)) (polyMul V (intOfFp B))) := by
    intro L
    induction L using Nat.strongRecOn with
    | ind L ih =>
      intro X B hX hB hBlen
      by_cases hB0 : B = []
      · subst hB0
        refine ⟨X, hX, ⟨[1], fun k => by rw [polyMul_const_left 1 _ k, polyCoeff_scale, Int.one_mul, Int.sub_self]; exact ⟨0, by simp⟩⟩,
          ⟨[], fun k => by rw [show intOfFp [] = [] from rfl, show polyMul [] (intOfFp X) = [] from rfl, Int.sub_self]; exact ⟨0, by simp⟩⟩,
          [1], [], fun k => ?_⟩
        rw [polyCoeff_add, polyMul_const_left 1 _ k, polyCoeff_scale, Int.one_mul,
            show polyMul [] (intOfFp []) = [] from rfl, polyCoeff_nil, Int.add_zero, Int.sub_self]
        exact ⟨0, by simp⟩
      · obtain ⟨_, hr_v, hr_lt, hdiv⟩ := fpDivMod_sound hp X B hB hB0
        let Q := (fpDivMod p X B).1
        let R := (fpDivMod p X B).2
        rw [hBlen] at hr_lt
        obtain ⟨D, hD_v, hdDB, hdDR, U1, V1, hbez1⟩ := ih R.length hr_lt B R hB hr_v rfl
        have hdDX : FpDvd p (intOfFp D) (intOfFp X) := by
          obtain ⟨Qb, hQb⟩ := hdDB
          obtain ⟨Qr, hQr⟩ := hdDR
          refine ⟨polyAdd (polyMul (intOfFp Q) Qb) Qr, ?_⟩
          apply PolyModEq.trans hdiv
          apply PolyModEq.trans (PolyModEq.add (PolyModEq.mul (PolyModEq.refl p (intOfFp Q)) hQb) hQr)
          intro k
          rw [polyAdd_mul _ Qr (intOfFp D) k, polyCoeff_add,
              ← polyMul_assoc (intOfFp Q) Qb (intOfFp D) k, polyCoeff_add, Int.sub_self]
          exact ⟨0, by simp⟩
        refine ⟨D, hD_v, hdDX, hdDB, V1, polySub U1 (polyMul V1 (intOfFp Q)), ?_⟩
        apply PolyModEq.trans hbez1
        have hR_sub : PolyModEq p (intOfFp R) (polySub (intOfFp X) (polyMul (intOfFp Q) (intOfFp B))) := by
          intro k
          obtain ⟨u, hu⟩ := hdiv k
          rw [polyCoeff_add] at hu
          rw [polyCoeff_sub]
          dsimp only [Q, R]
          exact ⟨-u, by grind⟩
        apply PolyModEq.trans (PolyModEq.add (PolyModEq.refl p _) (PolyModEq.mul (PolyModEq.refl p V1) hR_sub))
        intro k
        unfold polySub
        rw [polyCoeff_add, polyCoeff_add,
            polyNeg_eq_scale_neg_one (polyMul (intOfFp Q) (intOfFp B)),
            polyNeg_eq_scale_neg_one (polyMul V1 (intOfFp Q)),
            polyMul_add V1 (intOfFp X) _ k, polyCoeff_add,
            polyMul_scale V1 (-1) _ k, polyCoeff_scale,
            polyAdd_mul U1 _ (intOfFp B) k, polyCoeff_add,
            polyScale_mul (-1) (polyMul V1 (intOfFp Q)) (intOfFp B) k, polyCoeff_scale,
            polyMul_assoc V1 (intOfFp Q) (intOfFp B) k]
        exact ⟨0, by grind⟩
  obtain ⟨D, hD_v, hdDG, hdDA, U, V, hbez⟩ := hext A.length G A hG.1 hA rfl
  have hDne : D ≠ [] := by
    intro h0; rw [h0] at hdDA
    obtain ⟨Qa, hQa⟩ := hdDA
    have hA_eq0 : A = [] := fpValid_eq_of_modEq hA (fpValid_nil hp1) (by
      intro k
      obtain ⟨u, hu⟩ := hQa k
      rw [show intOfFp [] = [] from rfl, polyMul_nil_right Qa k, polyCoeff_nil] at hu
      exact ⟨u, hu⟩)
    exact hAne hA_eq0
  have hD_le_A : D.length ≤ A.length := fp_dvd_length_le hp hD_v hA hDne hAne hdDA
  have hD_len1 : D.length = 1 := by
    have hD_ge1 : 1 ≤ D.length := by cases D with | nil => exact False.elim (hDne rfl) | cons _ _ => simp
    by_contra hne1
    have hD2 : 2 ≤ D.length := by omega
    obtain ⟨Qg, hQg⟩ := hdDG
    obtain ⟨hQg_v, hQg_mod⟩ := intPolyToFp_valid_and_modEq hp1 Qg
    let Qg_fp := intPolyToFp p Qg
    have hG_mod : PolyModEq p (intOfFp G) (polyMul (intOfFp Qg_fp) (intOfFp D)) :=
      PolyModEq.trans hQg (PolyModEq.mul (PolyModEq.symm hQg_mod) (PolyModEq.refl p _))
    have hG_mul : G = fpMul p Qg_fp D :=
      fpValid_eq_of_modEq hG.1 (fpMul_valid_and_modEq hp1 Qg_fp D).1
        (PolyModEq.trans hG_mod (PolyModEq.symm (fpMul_valid_and_modEq hp1 Qg_fp D).2))
    have hGne : G ≠ [] := by intro h0; have := hG.2.1; rw [h0] at this; simp at this
    have hQg_ne : Qg_fp ≠ [] := by intro h0; rw [h0] at hG_mul; unfold fpMul fpMulFast at hG_mul; exact hGne hG_mul
    obtain ⟨_, hlen_sum, _⟩ := fp_deg_mul hp hQg_v hD_v hQg_ne hDne
    rw [← hG_mul] at hlen_sum
    have hQg_len_eq : Qg_fp.length = (intPolyToFp p Qg).length := rfl
    have hQg2 : 2 ≤ Qg_fp.length := by omega
    exact hG.2.2.2 Qg_fp D hQg_v hD_v hQg2 hD2 hG_mod
  cases D with
  | nil => exact False.elim (hDne rfl)
  | cons d0 ds =>
    have hds_nil : ds = [] := by simp at hD_len1; exact hD_len1
    subst hds_nil
    have hd0_nz : d0 ≠ 0 := by
      have h := fpTrim_last_nonzero [d0] (by rw [hD_v.2]; exact List.cons_ne_nil d0 [])
      rwa [hD_v.2] at h
    have hd0_lt : d0 < p := hD_v.1 0
    let inv_d0 := fpInv p d0
    have hinv_d0 : (d0 * inv_d0) % p = 1 := fpInv_mul_mod hp (Nat.pos_of_ne_zero hd0_nz) hd0_lt
    obtain ⟨_, hV_mod⟩ := intPolyToFp_valid_and_modEq hp1 V
    let V_fp := intPolyToFp p V
    let U_out := fpScale p inv_d0 V_fp
    refine ⟨U_out, ⟨polyScale (- Int.ofNat inv_d0) U, ?_⟩⟩
    have hU_mod : PolyModEq p (intOfFp U_out) (polyScale (Int.ofNat inv_d0) V) :=
      PolyModEq.trans (fpScale_valid_and_modEq hp1 inv_d0 V_fp).2
                      (PolyModEq.scale (Int.ofNat inv_d0) hV_mod)
    have hmulA := PolyModEq.mul hU_mod (PolyModEq.refl p (intOfFp A))
    have hbez_scaled := PolyModEq.scale (Int.ofNat inv_d0) hbez
    obtain ⟨u_d0, hu_d0⟩ := int_mod_dvd_sub p (d0 * inv_d0)
    rw [hinv_d0] at hu_d0
    intro k
    obtain ⟨u1, hu1⟩ := hmulA k
    obtain ⟨u2, hu2⟩ := hbez_scaled k
    rw [polyScale_mul (Int.ofNat inv_d0) V (intOfFp A) k, polyCoeff_scale] at hu1
    rw [polyCoeff_scale, polyCoeff_scale, polyCoeff_add] at hu2
    rw [polyScale_mul (- Int.ofNat inv_d0) U (intOfFp G) k, polyCoeff_scale, polyCoeff_sub]
    have hd0_k : Int.ofNat p ∣ (Int.ofNat inv_d0 * polyCoeff (intOfFp [d0]) k - polyCoeff ([1] : IntPoly) k) := by
      cases k with
      | zero =>
        change Int.ofNat p ∣ (Int.ofNat inv_d0 * Int.ofNat d0 - 1)
        exact ⟨-u_d0, by simp only [Int.ofNat_eq_natCast] at hu_d0 ⊢; grind⟩
      | succ _ =>
        change Int.ofNat p ∣ (Int.ofNat inv_d0 * 0 - 0)
        exact ⟨0, by simp⟩
    obtain ⟨u3, hu3⟩ := hd0_k
    exact ⟨u1 - u2 + u3, by grind⟩

/-! ### Nonzero Residues in `F_p[X]/(G)` & Permutation Product Proof -/

def allFixedVecs (p : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 => (List.range p).flatMap (fun c => (allFixedVecs p m).map (c :: ·))

def NoDupList {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (x ∉ xs) ∧ NoDupList xs

theorem noDup_map {α β : Type} {f : α → β} {L : List α}
    (hinj : ∀ x y, x ∈ L → y ∈ L → f x = f y → x = y) (hnd : NoDupList L) :
    NoDupList (L.map f) := by
  induction L with
  | nil => trivial
  | cons a as ih =>
    simp only [List.map]
    refine ⟨?_, ih (fun x y hx hy hxy => hinj x y (.tail a hx) (.tail a hy) hxy) hnd.2⟩
    intro hmem
    obtain ⟨b, hb_mem, hfb⟩ := List.mem_map.mp hmem
    have hab := hinj b a (.tail a hb_mem) (.head as) hfb
    subst hab
    exact hnd.1 hb_mem

theorem noDup_filter {α : Type} (pred : α → Bool) :
    ∀ {L : List α}, NoDupList L → NoDupList (L.filter pred)
  | [], _ => trivial
  | a :: _, ⟨hna, hnd⟩ => by
    unfold List.filter
    cases pred a with
    | false => exact noDup_filter pred hnd
    | true =>
      refine ⟨?_, noDup_filter pred hnd⟩
      intro hm
      exact hna (List.mem_filter.mp hm).1

theorem noDup_append {α : Type} : ∀ {L1 L2 : List α},
    NoDupList L1 → NoDupList L2 → (∀ x, x ∈ L1 → x ∉ L2) → NoDupList (L1 ++ L2)
  | [], _, _, h2, _ => h2
  | a :: _, _, ⟨hna, h1⟩, h2, hdisj => by
    simp only [List.cons_append]
    refine ⟨?_, noDup_append h1 h2 (fun x hx => hdisj x (.tail a hx))⟩
    intro hm
    rcases List.mem_append.mp hm with hm1 | hm2
    · exact hna hm1
    · exact hdisj a (.head _) hm2

theorem noDup_range : ∀ n : Nat, NoDupList (List.range n)
  | 0 => trivial
  | n' + 1 => by
    rw [List.range_succ]
    refine noDup_append (noDup_range n') ⟨fun h => (by cases h), trivial⟩ ?_
    intro x hx hmem
    have hlt : x < n' := List.mem_range.mp hx
    cases hmem with
    | head => omega
    | tail _ h => cases h

theorem allFixedVecs_props {p : Nat} (hp : 1 ≤ p) :
    ∀ k : Nat,
      (allFixedVecs p k).length = p ^ k ∧
      NoDupList (allFixedVecs p k) ∧
      ∀ v : List Nat,
        v ∈ allFixedVecs p k ↔ (v.length = k ∧ ∀ i, fpCoeff v i < p)
  | 0 => by
    refine ⟨rfl, ⟨fun h => (by cases h), trivial⟩, ?_⟩
    intro v
    constructor
    · intro hm
      cases hm with
      | head => exact ⟨rfl, fun _ => hp⟩
      | tail _ h => cases h
    · rintro ⟨hlen, _⟩
      have hv : v = [] := List.eq_nil_of_length_eq_zero hlen
      subst hv; exact .head []
  | m + 1 => by
    obtain ⟨ih_len, ih_nd, ih_mem⟩ := allFixedVecs_props hp m
    have hflat : ∀ R : List Nat, NoDupList R →
        let FM := R.flatMap (fun c => (allFixedVecs p m).map (c :: ·))
        FM.length = R.length * (p ^ m) ∧
        NoDupList FM ∧
        (∀ v : List Nat, v ∈ FM ↔ (∃ c vs, v = c :: vs ∧ c ∈ R ∧ vs ∈ allFixedVecs p m)) := by
      intro R
      induction R with
      | nil =>
        intro _
        exact ⟨by simp, trivial, fun _ => ⟨fun h => (by cases h), fun ⟨_, _, _, hc, _⟩ => (by cases hc)⟩⟩
      | cons r rs ihr =>
        intro ⟨hnr, hnd_rs⟩
        obtain ⟨hl_rs, hnd_fm, hmem_fm⟩ := ihr hnd_rs
        simp only [List.flatMap_cons, List.length_append, List.length_map, ih_len, hl_rs]
        refine ⟨by rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, ?_, ?_⟩
        · apply noDup_append
          · exact noDup_map (fun _ _ _ _ hxy => by injection hxy) ih_nd
          · exact hnd_fm
          · intro v hv1 hv2
            obtain ⟨vs1, _, rfl⟩ := List.mem_map.mp hv1
            obtain ⟨c2, _, heq, hc2, _⟩ := (hmem_fm (r :: vs1)).mp hv2
            injection heq with hrc _
            subst hrc
            exact hnr hc2
        · intro v
          rw [List.mem_append]
          constructor
          · intro hv
            rcases hv with hv1 | hv2
            · obtain ⟨vs, hvs, rfl⟩ := List.mem_map.mp hv1
              exact ⟨r, vs, rfl, .head rs, hvs⟩
            · obtain ⟨c, vs, heq, hc, hvs⟩ := (hmem_fm v).mp hv2
              exact ⟨c, vs, heq, .tail r hc, hvs⟩
          · rintro ⟨c, vs, rfl, hc, hvs⟩
            cases hc with
            | head => exact Or.inl (List.mem_map.mpr ⟨vs, hvs, rfl⟩)
            | tail _ hc' => exact Or.inr ((hmem_fm (c :: vs)).mpr ⟨c, vs, rfl, hc', hvs⟩)
    obtain ⟨hl, hnd, hmem⟩ := hflat (List.range p) (noDup_range p)
    rw [List.length_range, Nat.mul_comm p (p ^ m), ← Nat.pow_succ] at hl
    refine ⟨hl, hnd, ?_⟩
    intro v
    unfold allFixedVecs
    rw [hmem v]
    constructor
    · rintro ⟨c, vs, rfl, hc, hvs⟩
      obtain ⟨hl_vs, hb_vs⟩ := (ih_mem vs).mp hvs
      refine ⟨by simp [hl_vs], ?_⟩
      intro i
      cases i with
      | zero => exact List.mem_range.mp hc
      | succ i' => exact hb_vs i'
    · rintro ⟨hlen_v, hb_v⟩
      cases v with
      | nil => simp at hlen_v
      | cons c vs =>
        exact ⟨c, vs, rfl, List.mem_range.mpr (hb_v 0),
               (ih_mem vs).mpr ⟨by simp at hlen_v; exact hlen_v, fun i => hb_v (i + 1)⟩⟩

def fpPad : Nat → FpPoly → List Nat
  | 0, _ => []
  | k + 1, A => fpCoeff A 0 :: fpPad k A.tail

theorem fpCoeff_tail (A : FpPoly) (i : Nat) : fpCoeff A.tail i = fpCoeff A (i + 1) := by
  cases A <;> rfl

theorem fpPad_props (k : Nat) (A : FpPoly) :
    (fpPad k A).length = k ∧
    ∀ i : Nat, i < k → fpCoeff (fpPad k A) i = fpCoeff A i := by
  induction k generalizing A with
  | zero => exact ⟨rfl, fun _ h => by omega⟩
  | succ k' ih =>
    unfold fpPad
    obtain ⟨hl, hc⟩ := ih A.tail
    refine ⟨by simp [hl], ?_⟩
    intro i hi
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [fpCoeff]
      rw [hc i' (by omega), fpCoeff_tail]

theorem fpTrim_fpPad {p : Nat} (hp : 1 ≤ p) (k : Nat) {A : FpPoly}
    (hA : FpValid p A) (hlen : A.length ≤ k) :
    fpTrim (fpPad k A) = A := by
  apply fpValid_eq_of_modEq (fpValid_trim_mod hp _ ?_) hA
  · intro i
    rw [polyCoeff_intOfFp, fpCoeff_trim, polyCoeff_intOfFp]
    by_cases hlt : i < k
    · rw [(fpPad_props k A).2 i hlt, Int.sub_self]; exact ⟨0, by simp⟩
    · rw [fpCoeff_gt_length (fpPad k A) i (by rw [(fpPad_props k A).1]; omega),
          fpCoeff_gt_length A i (by omega), Int.sub_self]
      exact ⟨0, by simp⟩
  · intro i
    by_cases hlt : i < k
    · rw [(fpPad_props k A).2 i hlt]; exact hA.1 i
    · rw [fpCoeff_gt_length (fpPad k A) i (by rw [(fpPad_props k A).1]; omega)]; exact hp

theorem fpPad_fpTrim (v : List Nat) : fpPad v.length (fpTrim v) = v := by
  have heq_c : ∀ i, i < v.length → fpCoeff (fpPad v.length (fpTrim v)) i = fpCoeff v i := by
    intro i hi
    rw [(fpPad_props v.length (fpTrim v)).2 i hi, fpCoeff_trim]
  have hlen : (fpPad v.length (fpTrim v)).length = v.length := (fpPad_props v.length _).1
  generalize fpPad v.length (fpTrim v) = w at heq_c hlen
  induction w generalizing v with
  | nil => symm; exact List.eq_nil_of_length_eq_zero hlen.symm
  | cons a as iha =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      have hab : a = b := heq_c 0 (by simp)
      subst hab
      congr 1
      exact iha bs (fun i hi => heq_c (i + 1) (by simp; omega)) (by simp at hlen; exact hlen)

def nzResidues (p k : Nat) : List FpPoly :=
  ((allFixedVecs p k).map fpTrim).filter (fun u => !u.isEmpty)

theorem nzResidues_props {p : Nat} (hp : 1 ≤ p) (k : Nat) :
    (nzResidues p k).length + 1 = p ^ k ∧
    NoDupList (nzResidues p k) ∧
    ∀ A : FpPoly, A ∈ nzResidues p k ↔ (FpValid p A ∧ A ≠ [] ∧ A.length ≤ k) := by
  obtain ⟨hvec_len, hvec_nd, hvec_mem⟩ := allFixedVecs_props hp k
  let mapped := (allFixedVecs p k).map fpTrim
  have hmapped_len : mapped.length = p ^ k := by dsimp only [mapped]; rw [List.length_map, hvec_len]
  have hmapped_nd : NoDupList mapped := by
    apply noDup_map _ hvec_nd
    intro x y hx hy htxy
    have hx_len : x.length = k := ((hvec_mem x).mp hx).1
    have hy_len : y.length = k := ((hvec_mem y).mp hy).1
    have h1 := fpPad_fpTrim x
    have h2 := fpPad_fpTrim y
    rw [hx_len] at h1
    rw [hy_len, ← htxy] at h2
    exact h1.symm.trans h2
  have hzero_in_mapped : ([] : FpPoly) ∈ mapped := by
    let zvec := List.replicate k 0
    have hz_len : zvec.length = k := List.length_replicate
    have hz_b : ∀ i, fpCoeff zvec i < p := by
      intro i
      have hz0 : ∀ (m idx : Nat), fpCoeff (List.replicate m 0) idx = 0 := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m' ih => intro idx; cases idx with | zero => rfl | succ idx' => exact ih idx'
      rw [hz0]; exact hp
    have hz_mem : zvec ∈ allFixedVecs p k := (hvec_mem zvec).mpr ⟨hz_len, hz_b⟩
    have hz_trim : fpTrim zvec = [] := by
      dsimp only [zvec]
      have htr : ∀ m : Nat, fpTrim (List.replicate m 0) = [] := by
        intro m; induction m with
        | zero => rfl
        | succ m' ih => simp only [List.replicate_succ, fpTrim, ih]; rfl
      exact htr k
    exact List.mem_map.mpr ⟨zvec, hz_mem, hz_trim⟩
  have hfilter_len : ∀ L : List FpPoly, NoDupList L → ([] : FpPoly) ∈ L →
      (L.filter (fun u => !u.isEmpty)).length + 1 = L.length := by
    intro L
    induction L with
    | nil => intro _ hm; cases hm
    | cons a as ih =>
      intro ⟨hna, hnd⟩ hm
      cases hm with
      | head =>
        unfold List.filter
        have hall_ne : as.filter (fun u => !u.isEmpty) = as := by
          have hf : ∀ M : List FpPoly, ([] : FpPoly) ∉ M → M.filter (fun u => !u.isEmpty) = M := by
            intro M
            induction M with
            | nil => intro _; rfl
            | cons b bs ihM =>
              intro hnb
              have hb_ne : (!b.isEmpty) = true := by
                cases b with
                | nil => exact False.elim (hnb (.head bs))
                | cons _ _ => rfl
              unfold List.filter
              rw [hb_ne, ihM (fun h => hnb (.tail b h))]
          exact hf as hna
        simp [hall_ne]
      | tail _ hm' =>
        have ha_ne : (!a.isEmpty) = true := by
          cases a with
          | nil => exact False.elim (hna hm')
          | cons _ _ => rfl
        unfold List.filter
        rw [ha_ne]
        simp only [List.length_cons]
        have := ih hnd hm'
        omega
  refine ⟨by unfold nzResidues; rw [hfilter_len mapped hmapped_nd hzero_in_mapped, hmapped_len],
          noDup_filter _ hmapped_nd, ?_⟩
  intro A
  unfold nzResidues
  rw [List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨v, hv_mem, rfl⟩, hne_b⟩
    obtain ⟨hv_len, hv_b⟩ := (hvec_mem v).mp hv_mem
    have hne : fpTrim v ≠ [] := by intro h0; rw [h0] at hne_b; cases hne_b
    exact ⟨fpValid_trim_mod hp v hv_b, hne, by have := fpTrim_length_le v; omega⟩
  · rintro ⟨hA_v, hAne, hAle⟩
    have hne_b : (!A.isEmpty) = true := by cases A with | nil => exact False.elim (hAne rfl) | cons _ _ => rfl
    refine ⟨⟨fpPad k A, (hvec_mem (fpPad k A)).mpr ⟨(fpPad_props k A).1, ?_⟩, fpTrim_fpPad hp k hA_v hAle⟩, hne_b⟩
    intro i
    by_cases hlt : i < k
    · rw [(fpPad_props k A).2 i hlt]; exact hA_v.1 i
    · rw [fpCoeff_gt_length (fpPad k A) i (by rw [(fpPad_props k A).1]; omega)]; exact hp

def fpListProd : List FpPoly → IntPoly
  | [] => [1]
  | A :: As => polyMul (intOfFp A) (fpListProd As)

def eraseFirstFp : FpPoly → List FpPoly → List FpPoly
  | _, [] => []
  | x, y :: ys => if x == y then ys else y :: eraseFirstFp x ys

theorem eraseFirstFp_props (x : FpPoly) :
    ∀ {L : List FpPoly}, NoDupList L → x ∈ L →
      (eraseFirstFp x L).length + 1 = L.length ∧
      NoDupList (eraseFirstFp x L) ∧
      (∀ z, z ∈ eraseFirstFp x L ↔ (z ∈ L ∧ z ≠ x)) ∧
      PolyEq (fpListProd L) (polyMul (intOfFp x) (fpListProd (eraseFirstFp x L)))
  | [], _, hm => by cases hm
  | y :: ys, ⟨hny, hnd⟩, hm => by
    unfold eraseFirstFp
    by_cases hxy : x = y
    · subst hxy
      rw [ite_pos' (beq_self_eq_true x)]
      refine ⟨rfl, hnd, ?_, PolyEq.refl _⟩
      intro z
      constructor
      · intro hz; exact ⟨.tail x hz, fun hzx => by subst hzx; exact hny hz⟩
      · rintro ⟨hz, hne⟩
        cases hz with
        | head => exact False.elim (hne rfl)
        | tail _ hz' => exact hz'
    · have hbeq_f : ¬ ((x == y) = true) := by intro hb; exact hxy (eq_of_beq hb)
      rw [ite_neg' hbeq_f]
      have hm_ys : x ∈ ys := by
        cases hm with
        | head => exact False.elim (hxy rfl)
        | tail _ h => exact h
      obtain ⟨hlen, hnd', hmem', hprod⟩ := eraseFirstFp_props x hnd hm_ys
      refine ⟨by simp [hlen], ⟨fun hy_in => hny ((hmem' y).mp hy_in).1, hnd'⟩, ?_, ?_⟩
      · intro z
        constructor
        · intro hz
          cases hz with
          | head => exact ⟨.head ys, Ne.symm hxy⟩
          | tail _ hz' =>
            obtain ⟨h1, h2⟩ := (hmem' z).mp hz'
            exact ⟨.tail y h1, h2⟩
        · rintro ⟨hz, hne⟩
          cases hz with
          | head => exact .head _
          | tail _ hz' => exact .tail y ((hmem' z).mpr ⟨hz', hne⟩)
      · unfold fpListProd
        apply PolyEq.trans (PolyEq.mul_right (intOfFp y) hprod)
        apply PolyEq.trans (PolyEq.symm (polyMul_assoc (intOfFp y) (intOfFp x) _))
        apply PolyEq.trans (PolyEq.mul_left _ (polyMul_comm (intOfFp y) (intOfFp x)))
        exact polyMul_assoc (intOfFp x) (intOfFp y) _

theorem fpListProd_eq_of_nodup_subset :
    ∀ (L1 L2 : List FpPoly),
      NoDupList L1 → NoDupList L2 → L1.length = L2.length →
      (∀ x, x ∈ L1 → x ∈ L2) →
      PolyEq (fpListProd L1) (fpListProd L2)
  | [], L2, _, _, hlen, _ => by
    have h2 : L2 = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst h2
    exact PolyEq.refl [1]
  | x :: xs, L2, ⟨hnx, hnd1⟩, hnd2, hlen, hsub => by
    obtain ⟨hlen_e, hnd_e, hmem_e, hprod_e⟩ := eraseFirstFp_props x hnd2 (hsub x (.head xs))
    have ih := fpListProd_eq_of_nodup_subset xs (eraseFirstFp x L2) hnd1 hnd_e
      (by simp at hlen; omega)
      (fun z hz => (hmem_e z).mpr ⟨hsub z (.tail x hz), fun hzx => by subst hzx; exact hnx hz⟩)
    change PolyEq (polyMul (intOfFp x) (fpListProd xs)) (fpListProd L2)
    exact PolyEq.trans (PolyEq.mul_right (intOfFp x) ih) (PolyEq.symm hprod_e)

/-- **Finite-Field Fermat Divisibility Lemma**:
    For every prime `p` and every monic irreducible `G in F_p[X]` of degree `k >= 1` (`G.length = k + 1`),
    `G` divides `X^{p^k} - X` in `F_p[X]`. -/
theorem fp_irred_dvd_X_pow_sub_X {p : Nat} (hp : IsNatPrime p) {G : FpPoly}
    (hG : IsFpMonicIrred p G) :
    let k := G.length - 1
    FpDvd p (intOfFp G) (polySub (polyPow [0, 1] (p ^ k)) [0, 1]) := by
  intro k
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hGne : G ≠ [] := by intro h0; have := hG.2.1; rw [h0] at this; simp at this
  have hGk : G.length = k + 1 := by dsimp only [k]; have := hG.2.1; omega
  let A := fpMod p [0, 1] G
  obtain ⟨hA_v, hA_lt, hA_pm⟩ := fpMod_modPM hp [0, 1] G hG.1 hGne
  have hint_X : intOfFp [0, 1] = ([0, 1] : IntPoly) := rfl
  rw [hint_X] at hA_pm
  suffices hA_fermat : PolyModPM p (intOfFp G) (polyPow (intOfFp A) (p ^ k)) (intOfFp A) by
    have hX_fermat : PolyModPM p (intOfFp G) (polyPow [0, 1] (p ^ k)) [0, 1] :=
      PolyModPM.trans (PolyModPM.pow (PolyModPM.symm hA_pm) (p ^ k))
                      (PolyModPM.trans hA_fermat hA_pm)
    obtain ⟨Q, hQ⟩ := hX_fermat
    exact ⟨Q, hQ⟩
  by_cases hA0 : A = []
  · rw [hA0]
    have h0_pow : ∀ m : Nat, 1 ≤ m → polyPow ([] : IntPoly) m = [] := by
      intro m hm; cases m with | zero => omega | succ _ => rfl
    have hpk1 : 1 ≤ p ^ k := by
      induction k with
      | zero => exact Nat.le_refl 1
      | succ _ ih => rw [Nat.pow_succ]; exact Nat.le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul ih hp1)
    change PolyModPM p (intOfFp G) (polyPow [] (p ^ k)) []
    rw [h0_pow (p ^ k) hpk1]
    exact PolyModPM.refl p _ []
  · obtain ⟨hnz_len, hnz_nd, hnz_mem⟩ := nzResidues_props hp1 k
    let L := nzResidues p k
    obtain ⟨A_inv, hA_inv⟩ := exists_fp_inv_mod_irred hp hG hA_v hA0 hA_lt
    let mulA (U : FpPoly) : FpPoly := fpMod p (fpMul p A U) G
    have heq_nil_of_pm0 : ∀ W : FpPoly, FpValid p W → W.length < G.length →
        PolyModPM p (intOfFp G) [] (intOfFp W) → W = [] := by
      intro W hW hWlt ⟨Q0, hQ0⟩
      by_contra hWne
      have hdvd : FpDvd p (intOfFp G) (intOfFp W) := by
        refine ⟨polyNeg Q0, fun idx => ?_⟩
        obtain ⟨u, hu⟩ := hQ0 idx
        rw [polyCoeff_sub, polyCoeff_nil] at hu
        rw [polyNeg_eq_scale_neg_one Q0, polyScale_mul (-1) Q0 (intOfFp G) idx, polyCoeff_scale]
        exact ⟨-u, by grind⟩
      have hle := fp_dvd_length_le hp hG.1 hW hGne hWne hdvd
      omega
    have hmulA_in : ∀ U, U ∈ L → mulA U ∈ L := by
      intro U hU
      obtain ⟨hU_v, hUne, hUle⟩ := (hnz_mem U).mp hU
      obtain ⟨hm_v, hm_lt, hm_pm⟩ := fpMod_modPM hp (fpMul p A U) G hG.1 hGne
      refine (hnz_mem (mulA U)).mpr ⟨hm_v, ?_, by dsimp only [mulA]; omega⟩
      intro h0
      have hAU_0 : PolyModPM p (intOfFp G) [0] (polyMul (intOfFp A) (intOfFp U)) := by
        have h1 : PolyModPM p (intOfFp G) (intOfFp (mulA U)) (polyMul (intOfFp A) (intOfFp U)) :=
          PolyModPM.trans hm_pm (PolyModPM.of_PolyModEq _ (fpMul_valid_and_modEq hp1 A U).2)
        rw [h0] at h1
        have h0_eq : PolyEq [0] (intOfFp []) := fun idx => by cases idx <;> rfl
        exact PolyModPM.trans (PolyModPM.of_PolyEq _ h0_eq) h1
      have hU_0 : PolyModPM p (intOfFp G) [] (intOfFp U) := by
        have h2 := PolyModPM.mul (PolyModPM.refl p (intOfFp G) (intOfFp A_inv)) hAU_0
        have hz_l : PolyEq [] (polyMul (intOfFp A_inv) [0]) := fun idx => by
          rw [polyMul_comm (intOfFp A_inv) [0] idx, polyMul_const_left 0 _ idx,
              polyCoeff_scale, Int.zero_mul, polyCoeff_nil]
        have hassoc_U : PolyEq (polyMul (intOfFp A_inv) (polyMul (intOfFp A) (intOfFp U)))
            (polyMul (polyMul (intOfFp A_inv) (intOfFp A)) (intOfFp U)) :=
          PolyEq.symm (polyMul_assoc (intOfFp A_inv) (intOfFp A) (intOfFp U))
        have hone_U : PolyEq (polyMul [1] (intOfFp U)) (intOfFp U) := fun idx => by
          rw [polyMul_const_left 1 _ idx, polyCoeff_scale, Int.one_mul]
        exact PolyModPM.trans (PolyModPM.of_PolyEq _ hz_l)
          (PolyModPM.trans h2
            (PolyModPM.trans (PolyModPM.of_PolyEq _ hassoc_U)
              (PolyModPM.trans (PolyModPM.mul hA_inv (PolyModPM.refl p _ (intOfFp U)))
                (PolyModPM.of_PolyEq _ hone_U))))
      exact hUne (heq_nil_of_pm0 U hU_v (by omega) hU_0)
    have hmulA_inj : ∀ U1 U2, U1 ∈ L → U2 ∈ L → mulA U1 = mulA U2 → U1 = U2 := by
      intro U1 U2 hU1 hU2 heq_m
      obtain ⟨hU1_v, _, hU1_le⟩ := (hnz_mem U1).mp hU1
      obtain ⟨hU2_v, _, hU2_le⟩ := (hnz_mem U2).mp hU2
      let Diff := fpSub p U1 U2
      obtain ⟨hD_v, hD_mod⟩ := fpSub_valid_and_modEq hp1 U1 U2
      have hD_lt : Diff.length < G.length := by
        have hraw_len : ∀ X Y : FpPoly, (fpSubFast p X Y).length ≤ max X.length Y.length := by
          intro X; induction X with
          | nil =>
            intro Y
            have hneg_len : ∀ Z : FpPoly, (fpNegFast p Z).length = Z.length := by
              intro Z; induction Z with | nil => rfl | cons _ zs ihz => simp [fpNegFast, ihz]
            simp [fpSubFast, hneg_len]
          | cons _ xs ihx =>
            intro Y; cases Y with
            | nil => simp [fpSubFast]
            | cons _ ys => simp only [fpSubFast, List.length_cons]; have := ihx ys; omega
        have h1 := Nat.le_trans (fpNorm_length_le p (fpSubFast p U1 U2)) (hraw_len U1 U2)
        dsimp only [Diff, fpSub]
        omega
      have hm1 : PolyModPM p (intOfFp G) (polyMul (intOfFp A) (intOfFp U1)) (intOfFp (mulA U1)) :=
        PolyModPM.symm (PolyModPM.trans (fpMod_modPM hp (fpMul p A U1) G hG.1 hGne).2.2
                                        (PolyModPM.of_PolyModEq _ (fpMul_valid_and_modEq hp1 A U1).2))
      have hm2 : PolyModPM p (intOfFp G) (intOfFp (mulA U2)) (polyMul (intOfFp A) (intOfFp U2)) :=
        PolyModPM.trans (fpMod_modPM hp (fpMul p A U2) G hG.1 hGne).2.2
                        (PolyModPM.of_PolyModEq _ (fpMul_valid_and_modEq hp1 A U2).2)
      rw [← heq_m] at hm2
      have hAU_eq := PolyModPM.trans hm1 hm2
      have hAD_0 : PolyModPM p (intOfFp G) [] (polyMul (intOfFp A) (intOfFp Diff)) := by
        obtain ⟨Q1, hQ1⟩ := hAU_eq
        refine ⟨polyNeg Q1, ?_⟩
        have hmulD := PolyModEq.mul (PolyModEq.refl p (intOfFp A)) hD_mod
        intro idx
        obtain ⟨u1, hu1⟩ := hmulD idx
        obtain ⟨u2, hu2⟩ := hQ1 idx
        have hsub_mul : polyCoeff (polyMul (intOfFp A) (polySub (intOfFp U1) (intOfFp U2))) idx =
            polyCoeff (polySub (polyMul (intOfFp A) (intOfFp U1)) (polyMul (intOfFp A) (intOfFp U2))) idx := by
          unfold polySub
          rw [polyNeg_eq_scale_neg_one (intOfFp U2),
              polyNeg_eq_scale_neg_one (polyMul (intOfFp A) (intOfFp U2)),
              polyMul_add (intOfFp A) _ _ idx, polyCoeff_add, polyCoeff_add,
              polyMul_scale (intOfFp A) (-1) _ idx]
        rw [hsub_mul] at hu1
        rw [polyCoeff_sub, polyCoeff_nil, polyNeg_eq_scale_neg_one Q1,
            polyScale_mul (-1) Q1 _ idx, polyCoeff_scale]
        exact ⟨-u1 - u2, by dsimp only [Diff]; grind⟩
      have hD_0 : PolyModPM p (intOfFp G) [] (intOfFp Diff) := by
        have h2 := PolyModPM.mul (PolyModPM.refl p (intOfFp G) (intOfFp A_inv)) hAD_0
        have hz_l : PolyEq [] (polyMul (intOfFp A_inv) []) :=
          PolyEq.symm (polyMul_nil_right (intOfFp A_inv))
        have hassoc_D : PolyEq (polyMul (intOfFp A_inv) (polyMul (intOfFp A) (intOfFp Diff)))
            (polyMul (polyMul (intOfFp A_inv) (intOfFp A)) (intOfFp Diff)) :=
          PolyEq.symm (polyMul_assoc (intOfFp A_inv) (intOfFp A) (intOfFp Diff))
        have hone_D : PolyEq (polyMul [1] (intOfFp Diff)) (intOfFp Diff) := fun idx => by
          rw [polyMul_const_left 1 _ idx, polyCoeff_scale, Int.one_mul]
        exact PolyModPM.trans (PolyModPM.of_PolyEq _ hz_l)
          (PolyModPM.trans h2
            (PolyModPM.trans (PolyModPM.of_PolyEq _ hassoc_D)
              (PolyModPM.trans (PolyModPM.mul hA_inv (PolyModPM.refl p _ (intOfFp Diff)))
                (PolyModPM.of_PolyEq _ hone_D))))
      have hDiff_nil : Diff = [] := heq_nil_of_pm0 Diff hD_v hD_lt hD_0
      exact fpValid_eq_of_modEq hU1_v hU2_v (fun idx => by
        obtain ⟨u, hu⟩ := hD_mod idx
        dsimp only [Diff] at hDiff_nil
        rw [hDiff_nil, show intOfFp [] = [] from rfl, polyCoeff_nil, polyCoeff_sub] at hu
        exact ⟨-u, by grind⟩)
    have hprod_perm : PolyEq (fpListProd (L.map mulA)) (fpListProd L) :=
      fpListProd_eq_of_nodup_subset (L.map mulA) L
        (noDup_map hmulA_inj hnz_nd) hnz_nd (List.length_map ..)
        (fun y hy => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; exact hmulA_in u hu)
    have hprod_factor : ∀ M : List FpPoly,
        PolyModPM p (intOfFp G) (fpListProd (M.map mulA))
          (polyMul (polyPow (intOfFp A) M.length) (fpListProd M)) := by
      intro M
      induction M with
      | nil =>
        simp only [List.map, List.length_nil, fpListProd, polyPow]
        exact PolyModPM.of_PolyModEq _ (fun idx => by
          rw [polyMul_const_left 1 [1] idx, polyCoeff_scale, Int.one_mul, Int.sub_self]; exact ⟨0, by simp⟩)
      | cons U Us ih =>
        simp only [List.map, List.length_cons, fpListProd, polyPow_succ]
        have hU_pm : PolyModPM p (intOfFp G) (intOfFp (mulA U)) (polyMul (intOfFp A) (intOfFp U)) :=
          PolyModPM.trans (fpMod_modPM hp (fpMul p A U) G hG.1 hGne).2.2
                          (PolyModPM.of_PolyModEq _ (fpMul_valid_and_modEq hp1 A U).2)
        apply PolyModPM.trans (PolyModPM.mul hU_pm ih)
        apply PolyModPM.of_PolyModEq
        intro idx
        have hrearrange : PolyEq
            (polyMul (polyMul (intOfFp A) (intOfFp U)) (polyMul (polyPow (intOfFp A) Us.length) (fpListProd Us)))
            (polyMul (polyMul (intOfFp A) (polyPow (intOfFp A) Us.length)) (polyMul (intOfFp U) (fpListProd Us))) := by
          apply PolyEq.trans (polyMul_assoc (intOfFp A) (intOfFp U) _)
          apply PolyEq.trans _ (PolyEq.symm (polyMul_assoc (intOfFp A) (polyPow (intOfFp A) Us.length) _))
          apply PolyEq.mul_right (intOfFp A)
          apply PolyEq.trans (PolyEq.symm (polyMul_assoc (intOfFp U) _ _))
          apply PolyEq.trans (PolyEq.mul_left _ (polyMul_comm (intOfFp U) _))
          exact polyMul_assoc _ (intOfFp U) _
        rw [hrearrange idx, Int.sub_self]
        exact ⟨0, by simp⟩
    have hprod_inv : ∀ M : List FpPoly, (∀ U, U ∈ M → U ∈ L) →
        ∃ P_inv : IntPoly, PolyModPM p (intOfFp G) (polyMul P_inv (fpListProd M)) [1] := by
      intro M
      induction M with
      | nil =>
        intro _
        exact ⟨[1], PolyModPM.of_PolyEq _ (fun idx => by
          dsimp only [fpListProd]
          rw [polyMul_const_left 1 [1] idx, polyCoeff_scale, Int.one_mul])⟩
      | cons U Us ih =>
        intro hsub
        obtain ⟨hU_v, hUne, hUle⟩ := (hnz_mem U).mp (hsub U (.head Us))
        obtain ⟨U_inv, hU_inv⟩ := exists_fp_inv_mod_irred hp hG hU_v hUne (by omega)
        obtain ⟨Ps_inv, hPs_inv⟩ := ih (fun V hV => hsub V (.tail U hV))
        refine ⟨polyMul Ps_inv (intOfFp U_inv), ?_⟩
        unfold fpListProd
        have hassoc : PolyEq (polyMul (polyMul Ps_inv (intOfFp U_inv)) (polyMul (intOfFp U) (fpListProd Us)))
            (polyMul Ps_inv (polyMul (polyMul (intOfFp U_inv) (intOfFp U)) (fpListProd Us))) := by
          apply PolyEq.trans (polyMul_assoc Ps_inv (intOfFp U_inv) _)
          exact PolyEq.mul_right Ps_inv (PolyEq.symm (polyMul_assoc (intOfFp U_inv) (intOfFp U) _))
        have hmid_one : PolyEq (polyMul Ps_inv (polyMul [1] (fpListProd Us)))
            (polyMul Ps_inv (fpListProd Us)) :=
          PolyEq.mul_right Ps_inv (fun j => by rw [polyMul_const_left 1 _ j, polyCoeff_scale, Int.one_mul])
        exact PolyModPM.trans (PolyModPM.of_PolyEq _ hassoc)
          (PolyModPM.trans (PolyModPM.mul (PolyModPM.refl p _ Ps_inv)
              (PolyModPM.mul hU_inv (PolyModPM.refl p _ (fpListProd Us))))
            (PolyModPM.trans (PolyModPM.of_PolyEq _ hmid_one) hPs_inv))
    obtain ⟨Pi_inv, hPi_inv⟩ := hprod_inv L (fun _ h => h)
    have heq_prod : PolyModPM p (intOfFp G)
        (polyMul (polyPow (intOfFp A) L.length) (fpListProd L)) (fpListProd L) :=
      PolyModPM.trans (PolyModPM.symm (hprod_factor L))
        (PolyModPM.of_PolyModEq _ (fun idx => by rw [hprod_perm idx, Int.sub_self]; exact ⟨0, by simp⟩))
    have hA_len_1 : PolyModPM p (intOfFp G) (polyPow (intOfFp A) L.length) [1] := by
      have hm := PolyModPM.mul heq_prod (PolyModPM.refl p _ Pi_inv)
      have hcomm_inv : PolyModPM p (intOfFp G) (polyMul (fpListProd L) Pi_inv) [1] :=
        PolyModPM.trans (PolyModPM.of_PolyModEq _ (fun idx => by
          rw [polyMul_comm (fpListProd L) Pi_inv idx, Int.sub_self]; exact ⟨0, by simp⟩)) hPi_inv
      refine PolyModPM.trans ?_ (PolyModPM.trans hm hcomm_inv)
      apply PolyModPM.trans (PolyModPM.of_PolyModEq _ (fun idx => by
        change Int.ofNat p ∣ (polyCoeff (polyPow (intOfFp A) L.length) idx -
          polyCoeff (polyMul (polyPow (intOfFp A) L.length) [1]) idx)
        rw [polyMul_comm _ [1] idx, polyMul_const_left 1 _ idx, polyCoeff_scale, Int.one_mul, Int.sub_self]
        exact ⟨0, by simp⟩))
      apply PolyModPM.trans (PolyModPM.mul (PolyModPM.refl p _ _) (PolyModPM.symm hcomm_inv))
      exact PolyModPM.of_PolyModEq _ (fun idx => by
        rw [← polyMul_assoc (polyPow (intOfFp A) L.length) (fpListProd L) Pi_inv idx, Int.sub_self]
        exact ⟨0, by simp⟩)
    have hmul_left_A := PolyModPM.mul (PolyModPM.refl p _ (intOfFp A)) hA_len_1
    have hlen_pk : L.length + 1 = p ^ k := hnz_len
    rw [← hlen_pk, polyPow_succ]
    apply PolyModPM.trans hmul_left_A
    exact PolyModPM.of_PolyModEq _ (fun idx => by
      rw [polyMul_comm (intOfFp A) [1] idx, polyMul_const_left 1 _ idx, polyCoeff_scale, Int.one_mul, Int.sub_self]
      exact ⟨0, by simp⟩)

/-! ### Soundness of Fast Pure-Kernel Rabin-Bézout Certificates (`checkRabinCertFast`) -/

theorem fpAllZero_sound : ∀ (A : FpPoly), fpAllZero A = true → ∀ k : Nat, fpCoeff A k = 0
  | [], _, _ => rfl
  | c :: cs, h, k => by
    unfold fpAllZero at h
    rw [Bool.and_eq_true] at h
    cases k with
    | zero => exact Nat.eq_of_beq_eq_true h.1
    | succ k' => exact fpAllZero_sound cs h.2 k'

theorem fpPolyBeq_sound : ∀ (A B : FpPoly), fpPolyBeq A B = true → PolyEq (intOfFp A) (intOfFp B)
  | [], B, h => by
    intro k
    rw [polyCoeff_intOfFp, polyCoeff_intOfFp, fpAllZero_sound B h k]; rfl
  | a :: as, [], h => by
    unfold fpPolyBeq at h
    rw [Bool.and_eq_true] at h
    intro k
    rw [polyCoeff_intOfFp, polyCoeff_intOfFp]
    cases k with
    | zero => simp [fpCoeff, Nat.eq_of_beq_eq_true h.1]
    | succ k' => simp [fpCoeff, fpAllZero_sound as h.2 k']
  | a :: as, b :: bs, h => by
    unfold fpPolyBeq at h
    rw [Bool.and_eq_true] at h
    intro k
    cases k with
    | zero =>
      simp only [polyCoeff_intOfFp, fpCoeff, Nat.eq_of_beq_eq_true h.1]
    | succ k' =>
      simpa only [polyCoeff_intOfFp, fpCoeff] using fpPolyBeq_sound as bs h.2 k'

theorem fpValid_of_ltAll_lastNz {p : Nat} (hp : 1 ≤ p) :
    ∀ (A : FpPoly), fpLtAll p A = true → fpLastNz A = true → FpValid p A ∧ A ≠ []
  | [], _, hnz => by cases hnz
  | [x], hlt, hnz => by
    unfold fpLtAll at hlt
    rw [Bool.and_eq_true] at hlt
    have hx_lt : x < p := Nat.le_of_ble_eq_true hlt.1
    have hx_nz : x ≠ 0 := by
      intro h0; subst h0; cases hnz
    have hb : ¬ ((x == 0) = true) := fun h => hx_nz (eq_of_beq h)
    refine ⟨⟨?_, by simp only [fpTrim, hb, Bool.false_eq_true, ↓reduceIte]⟩, List.cons_ne_nil x []⟩
    intro k; cases k with | zero => exact hx_lt | succ _ => exact hp
  | a :: y :: ys, hlt, hnz => by
    unfold fpLtAll at hlt
    rw [Bool.and_eq_true] at hlt
    have ha_lt : a < p := Nat.le_of_ble_eq_true hlt.1
    obtain ⟨ih_v, _⟩ := fpValid_of_ltAll_lastNz hp (y :: ys) hlt.2 hnz
    refine ⟨⟨?_, ?_⟩, List.cons_ne_nil a (y :: ys)⟩
    · intro k; cases k with | zero => exact ha_lt | succ k' => exact ih_v.1 k'
    · unfold fpTrim
      rw [ih_v.2]

theorem fpDerivFast_modEq (p : Nat) (A : FpPoly) :
    PolyModEq p (intOfFp (fpDerivFast p A)) (polyDeriv (intOfFp A)) := by
  have haux : ∀ (X : FpPoly) (m k : Nat),
      fpCoeff (fpDerivFastAux p X m) k = ((m + k) * fpCoeff X k) % p := by
    intro X
    induction X with
    | nil => intro _ _; simp [fpDerivFastAux, fpCoeff]
    | cons _ xs ih =>
      intro m k
      cases k with
      | zero => simp [fpDerivFastAux, fpCoeff]
      | succ k' =>
        simp only [fpDerivFastAux, fpCoeff, ih (m + 1) k']
        have hm : m + 1 + k' = m + (k' + 1) := by omega
        rw [hm]
  cases A with
  | nil => exact PolyModEq.refl p []
  | cons a as =>
    intro k
    unfold fpDerivFast
    rw [polyCoeff_intOfFp, haux as 1 k, polyCoeff_deriv, polyCoeff_intOfFp]
    have hcons : fpCoeff (a :: as) (k + 1) = fpCoeff as k := rfl
    have hk : 1 + k = k + 1 := by omega
    rw [hcons, hk, ← int_ofNat_mul]
    exact int_mod_dvd_sub p _

theorem fpStepWFast_modEq {p : Nat} (hp : 2 ≤ p) (idx : Nat) (hidx : 1 ≤ idx)
    (prev : FpPoly) (hprev : PolyModEq p (intOfFp prev) (halfSigmoidPoly idx)) :
    PolyModEq p (intOfFp (fpStepWFast p idx prev)) (halfSigmoidPoly (idx + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : idx ≠ 0)
  rw [halfSigmoidPoly_succ_succ m]
  unfold fpStepWFast
  by_cases hodd : ((m + 1) % 2 == 1) = true
  · have hbeq : Nat.beq ((m + 1) % 2) 1 = true := hodd
    rw [ite_pos' hbeq, ite_pos' hodd]
    apply PolyModEq.trans (fpDerivFast_modEq p (0 :: prev))
    intro k
    rw [polyCoeff_deriv, polyCoeff_deriv]
    have hc1 : polyCoeff (intOfFp (0 :: prev)) (k + 1) = polyCoeff (intOfFp prev) k := rfl
    have hc2 : polyCoeff (0 :: halfSigmoidPoly (m + 1)) (k + 1) = polyCoeff (halfSigmoidPoly (m + 1)) k := rfl
    rw [hc1, hc2]
    obtain ⟨u, hu⟩ := hprev k
    exact ⟨Int.ofNat (k + 1) * u, by grind⟩
  · have hbeq : ¬ (Nat.beq ((m + 1) % 2) 1 = true) := hodd
    rw [ite_neg' hbeq, ite_neg' hodd]
    apply PolyModEq.trans (fpAddFast_modEq p _ _)
    have hneg_c : ∀ a : Nat, Int.ofNat p ∣ (Int.ofNat ((p - (a % p)) % p) - (- Int.ofNat a)) := by
      intro a
      obtain ⟨u1, hu1⟩ := int_mod_dvd_sub p (p - (a % p))
      obtain ⟨u2, hu2⟩ := int_mod_dvd_sub p a
      have hlt : a % p < p := Nat.mod_lt a (by omega)
      rw [int_ofNat_sub (by omega)] at hu1
      exact ⟨u1 - u2 + 1, by simp only [Int.ofNat_eq_natCast] at hu1 hu2 ⊢; grind⟩
    have h16_m : PolyModEq p (intOfFp [1 % p, (p - (6 % p)) % p]) [1, -6] := by
      intro k
      cases k with
      | zero => exact int_mod_dvd_sub p 1
      | succ k1 => cases k1 with | zero => exact hneg_c 6 | succ _ => exact ⟨0, by simp [intOfFp]⟩
    have h014_m : PolyModEq p (intOfFp [0, 1 % p, (p - (4 % p)) % p]) [0, 1, -4] := by
      intro k
      cases k with
      | zero => exact ⟨0, by simp [intOfFp]⟩
      | succ k1 =>
        cases k1 with
        | zero => exact int_mod_dvd_sub p 1
        | succ k2 => cases k2 with | zero => exact hneg_c 4 | succ _ => exact ⟨0, by simp [intOfFp]⟩
    have hm_left := PolyModEq.trans (fpMulFast_modEq p _ prev) (PolyModEq.mul h16_m hprev)
    have hd_m : PolyModEq p (intOfFp (fpDerivFast p prev)) (polyDeriv (halfSigmoidPoly (m + 1))) := by
      apply PolyModEq.trans (fpDerivFast_modEq p prev)
      intro k
      rw [polyCoeff_deriv, polyCoeff_deriv]
      obtain ⟨u, hu⟩ := hprev (k + 1)
      exact ⟨Int.ofNat (k + 1) * u, by grind⟩
    have hm_right := PolyModEq.trans (fpMulFast_modEq p _ _) (PolyModEq.mul h014_m hd_m)
    exact PolyModEq.add hm_left hm_right

theorem checkWChainFast_sound {p targetN : Nat} (hp : 2 ≤ p) {targetFp : FpPoly} :
    ∀ (chain : List FpPoly) (idx : Nat) (cur : FpPoly),
      1 ≤ idx →
      PolyModEq p (intOfFp cur) (halfSigmoidPoly idx) →
      checkWChainFast p targetN targetFp chain idx cur = true →
      PolyModEq p (intOfFp targetFp) (halfSigmoidPoly targetN)
  | [], idx, cur, _, hcur, h => by
    unfold checkWChainFast at h
    rw [Bool.and_eq_true] at h
    have hidx : idx = targetN := Nat.eq_of_beq_eq_true h.1
    subst hidx
    have heq := fpPolyBeq_sound cur targetFp h.2
    exact PolyModEq.trans (fun k => by rw [heq k, Int.sub_self]; exact ⟨0, by simp⟩) hcur
  | nxt :: rest, idx, cur, h1, hcur, h => by
    unfold checkWChainFast at h
    rw [Bool.and_eq_true] at h
    have heq := fpPolyBeq_sound nxt (fpStepWFast p idx cur) h.1
    have hnxt : PolyModEq p (intOfFp nxt) (halfSigmoidPoly (idx + 1)) :=
      PolyModEq.trans (fun k => by rw [heq k, Int.sub_self]; exact ⟨0, by simp⟩)
                      (fpStepWFast_modEq hp idx h1 cur hcur)
    exact checkWChainFast_sound hp rest (idx + 1) nxt (by omega) hnxt h.2

theorem checkPowStepsFast_sound (p targetE : Nat) (Fp base targetAcc : FpPoly) :
    ∀ (steps : List PowStepCert) (e : Nat) (acc : FpPoly),
      PolyModPM p (intOfFp Fp) (intOfFp acc) (polyPow (intOfFp base) e) →
      checkPowStepsFast p targetE Fp base targetAcc steps e acc = true →
      PolyModPM p (intOfFp Fp) (intOfFp targetAcc) (polyPow (intOfFp base) targetE)
  | [], e, acc, hacc, h => by
    unfold checkPowStepsFast at h
    rw [Bool.and_eq_true] at h
    have he : e = targetE := Nat.eq_of_beq_eq_true h.1
    subst he
    have heq := fpPolyBeq_sound acc targetAcc h.2
    exact PolyModPM.trans (PolyModPM.of_PolyModEq _ (fun k => by rw [heq k, Int.sub_self]; exact ⟨0, by simp⟩)) hacc
  | st :: rest, e, acc, hacc, h => by
    unfold checkPowStepsFast at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    let bit := st.1
    let q := st.2.1
    let r := st.2.2
    let sq := fpMulFast p acc acc
    let lhs := if bit then fpMulFast p base sq else sq
    let rhs := fpAddFast p (fpMulFast p q Fp) r
    have hlhs_rhs : PolyEq (intOfFp lhs) (intOfFp rhs) := fpPolyBeq_sound lhs rhs h.1
    -- Show r ≡ lhs (mod p, Fp):
    have hr_lhs : PolyModPM p (intOfFp Fp) (intOfFp r) (intOfFp lhs) := by
      refine ⟨polyNeg (intOfFp q), ?_⟩
      have hadd_m := fpAddFast_modEq p (fpMulFast p q Fp) r
      have hmul_m := fpMulFast_modEq p q Fp
      intro idx
      obtain ⟨u1, hu1⟩ := hadd_m idx
      obtain ⟨u2, hu2⟩ := hmul_m idx
      have heq_idx := hlhs_rhs idx
      dsimp only [rhs] at heq_idx
      rw [← heq_idx, polyCoeff_add] at hu1
      rw [polyNeg_eq_scale_neg_one (intOfFp q), polyScale_mul (-1) (intOfFp q) (intOfFp Fp) idx,
          polyCoeff_scale, polyCoeff_sub]
      exact ⟨-u1 - u2, by grind⟩
    -- Show sq ≡ base^(2 * e) (mod p, Fp):
    have hsq_pm : PolyModPM p (intOfFp Fp) (intOfFp sq) (polyPow (intOfFp base) (2 * e)) := by
      have h1 : PolyModPM p (intOfFp Fp) (intOfFp sq) (polyMul (intOfFp acc) (intOfFp acc)) :=
        PolyModPM.of_PolyModEq _ (fpMulFast_modEq p acc acc)
      have h2 := PolyModPM.mul hacc hacc
      have h2e : 2 * e = e + e := by omega
      rw [h2e]
      exact PolyModPM.trans h1 (PolyModPM.trans h2
        (PolyModPM.of_PolyModEq _ (fun idx => by rw [polyPow_add_exp _ e e idx, Int.sub_self]; exact ⟨0, by simp⟩)))
    by_cases hb : bit = true
    · have hlhs_eq : lhs = fpMulFast p base sq := by dsimp only [lhs]; rw [hb]; rfl
      have he' : (if st.1 then 2 * e + 1 else 2 * e) = 2 * e + 1 := by change (if bit then _ else _) = _; rw [hb]; rfl
      rw [he'] at h
      have hlhs_pm : PolyModPM p (intOfFp Fp) (intOfFp lhs) (polyPow (intOfFp base) (2 * e + 1)) := by
        rw [hlhs_eq]
        have hm1 : PolyModPM p (intOfFp Fp) (intOfFp (fpMulFast p base sq)) (polyMul (intOfFp base) (intOfFp sq)) :=
          PolyModPM.of_PolyModEq _ (fpMulFast_modEq p base sq)
        have hexp1 : 2 * e + 1 = (2 * e) + 1 := rfl
        rw [hexp1, polyPow_succ]
        exact PolyModPM.trans hm1 (PolyModPM.mul (PolyModPM.refl p _ _) hsq_pm)
      exact checkPowStepsFast_sound p targetE Fp base targetAcc rest (2 * e + 1) r
        (PolyModPM.trans hr_lhs hlhs_pm) h.2
    · have hbf : bit = false := by cases hbit : bit with | false => rfl | true => exact False.elim (hb hbit)
      have hlhs_eq : lhs = sq := by dsimp only [lhs]; rw [hbf]; rfl
      have he' : (if st.1 then 2 * e + 1 else 2 * e) = 2 * e := by change (if bit then _ else _) = _; rw [hbf]; rfl
      rw [he'] at h
      have hlhs_pm : PolyModPM p (intOfFp Fp) (intOfFp lhs) (polyPow (intOfFp base) (2 * e)) := by
        rw [hlhs_eq]; exact hsq_pm
      exact checkPowStepsFast_sound p targetE Fp base targetAcc rest (2 * e) r
        (PolyModPM.trans hr_lhs hlhs_pm) h.2

theorem checkRabinKFast_extract {p : Nat} (hp : 1 ≤ p) (Fp : FpPoly) :
    ∀ (kcs : List RabinStepCert) (j : Nat) (cur : FpPoly),
      PolyModPM p (intOfFp Fp) (intOfFp cur) (polyPow [0, 1] (p ^ j)) →
      checkRabinKFast p Fp kcs cur = true →
      ∀ m : Nat, 1 ≤ m → m ≤ kcs.length →
        ∃ (nxt u v : FpPoly),
          PolyModPM p (intOfFp Fp) (intOfFp nxt) (polyPow [0, 1] (p ^ (j + m))) ∧
          PolyModEq p (polyAdd (polyMul (intOfFp u) (polySub (intOfFp nxt) [0, 1]))
                               (polyMul (intOfFp v) (intOfFp Fp))) [1]
  | [], _, _, _, _, _, hm1, hmle => by simp at hmle; omega
  | kc :: rest, j, cur, hcur, h, m, hm1, hmle => by
    unfold checkRabinKFast at h
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    let nxt := kc.1
    let steps := kc.2.1
    let u := kc.2.2.1
    let v := kc.2.2.2
    have hnxt_cur : PolyModPM p (intOfFp Fp) (intOfFp nxt) (polyPow (intOfFp cur) p) :=
      checkPowStepsFast_sound p p Fp cur nxt steps 0 [1] (PolyModPM.refl p _ [1]) h.1.1
    have hcur_p : PolyModPM p (intOfFp Fp) (polyPow (intOfFp cur) p) (polyPow [0, 1] (p ^ (j + 1))) := by
      apply PolyModPM.trans (PolyModPM.pow hcur p)
      apply PolyModPM.of_PolyModEq
      intro idx
      rw [polyPow_mul_exp [0, 1] (p ^ j) p idx, ← Nat.pow_succ, Int.sub_self]
      exact ⟨0, by simp⟩
    have hnxt_j1 : PolyModPM p (intOfFp Fp) (intOfFp nxt) (polyPow [0, 1] (p ^ (j + 1))) :=
      PolyModPM.trans hnxt_cur hcur_p
    by_cases hm_eq1 : m = 1
    · subst hm_eq1
      refine ⟨nxt, u, v, hnxt_j1, ?_⟩
      have hbeq := fpPolyBeq_sound _ [1] h.1.2
      -- Lift fpAddFast (fpMulFast u (fpSubFast nxt [0, 1])) (fpMulFast v Fp) == [1]:
      have hadd := fpAddFast_modEq p (fpMulFast p u (fpSubFast p nxt [0, 1])) (fpMulFast p v Fp)
      have hm_u := PolyModEq.trans (fpMulFast_modEq p u (fpSubFast p nxt [0, 1]))
        (PolyModEq.mul (PolyModEq.refl p (intOfFp u)) (fpSubFast_modEq hp nxt [0, 1]))
      have hm_v := fpMulFast_modEq p v Fp
      have hcomb := PolyModEq.trans hadd (PolyModEq.add hm_u hm_v)
      intro idx
      obtain ⟨w, hw⟩ := hcomb idx
      have he1 : polyCoeff (intOfFp [1]) idx = polyCoeff ([1] : IntPoly) idx := rfl
      have hintX : intOfFp [0, 1] = ([0, 1] : IntPoly) := rfl
      rw [hintX] at hw
      rw [hbeq idx, he1] at hw
      exact ⟨-w, by grind⟩
    · have hex : ∃ m', m = m' + 1 ∧ 1 ≤ m' := ⟨m - 1, by omega, by omega⟩
      obtain ⟨m', rfl, hm'1⟩ := hex
      have hlen_rest : m' ≤ rest.length := by simp at hmle; omega
      obtain ⟨nxt_f, u_f, v_f, hpm_f, hbez_f⟩ :=
        checkRabinKFast_extract hp Fp rest (j + 1) nxt hnxt_j1 h.2 m' hm'1 hlen_rest
      have hj_eq : j + 1 + m' = j + (m' + 1) := by omega
      rw [hj_eq] at hpm_f
      exact ⟨nxt_f, u_f, v_f, hpm_f, hbez_f⟩

/-- **Master Soundness of `checkRabinCertFast`**:
    Whenever `checkRabinCertFast p n Fp wTail kcs = true` (proved by `rfl`),
    `halfSigmoidPoly n` is unconditionally `Q`-irreducible (`IsIrreducibleQPoly (halfSigmoidPoly n)`). -/
theorem halfSigmoidPoly_irreducible_of_cert {p n : Nat} {Fp : FpPoly}
    {wTail : List FpPoly} {kcs : List RabinStepCert}
    (h : checkRabinCertFast p n Fp wTail kcs = true) :
    IsIrreducibleQPoly (halfSigmoidPoly n) := by
  unfold checkRabinCertFast at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hc_prime, hc_d1⟩, hc_lt⟩, hc_nz⟩, hc_lenFp⟩, hc_lenK⟩, hc_wchain⟩, hc_rabin⟩
  let d := (n - 1) / 2
  have hp : IsNatPrime p := isNatPrime_of_checkSmallPrime hc_prime
  have hp2 : 2 ≤ p := hp.1
  have hp1 : 1 ≤ p := by omega
  have hd1 : 1 ≤ d := Nat.le_of_ble_eq_true hc_d1
  obtain ⟨hFp_v, hFp_ne⟩ := fpValid_of_ltAll_lastNz hp1 Fp hc_lt hc_nz
  have hFp_len : Fp.length = d + 1 := Nat.eq_of_beq_eq_true hc_lenFp
  have hkcs_len : kcs.length = d / 2 := Nat.eq_of_beq_eq_true hc_lenK
  have hFp_mod : PolyModEq p (intOfFp Fp) (halfSigmoidPoly n) :=
    checkWChainFast_sound hp2 wTail 1 [1] (Nat.le_refl 1) (PolyModEq.refl p [1]) hc_wchain
  have hn3 : 3 ≤ n := by dsimp only [d] at hd1; omega
  obtain ⟨hW_ne, hdegW, _⟩ := halfSigmoidPoly_deg_and_lead n (by omega)
  change polyDeg (halfSigmoidPoly n) = d at hdegW
  refine ⟨by rw [hdegW]; exact hd1, ?_⟩
  intro m A B hm hdA hdB heq
  have hAne : polyTrim A ≠ [] := by intro h0; simp [polyDeg, h0] at hdA
  have hBne : polyTrim B ≠ [] := by intro h0; simp [polyDeg, h0] at hdB
  obtain ⟨A', B', hA'_ne, hB'_ne, hdA', hdB', hW_fac⟩ :=
    gauss_int_factorization hm hAne hBne heq
  have hd_sum : polyDeg A' + polyDeg B' = d := by
    have hm_deg := (polyDeg_mul hA'_ne hB'_ne).2.1
    rw [← polyDeg_eq_of_PolyEq hW_fac, hdegW] at hm_deg
    exact hm_deg.symm
  have hex_half : ∃ H_int Q_int : IntPoly,
      polyTrim H_int ≠ [] ∧ polyTrim Q_int ≠ [] ∧
      1 ≤ polyDeg H_int ∧ polyDeg H_int ≤ d / 2 ∧
      PolyEq (halfSigmoidPoly n) (polyMul H_int Q_int) := by
    by_cases hle : polyDeg A' ≤ d / 2
    · exact ⟨A', B', hA'_ne, hB'_ne, by rw [hdA']; exact hdA, hle, hW_fac⟩
    · exact ⟨B', A', hB'_ne, hA'_ne, by rw [hdB']; exact hdB, by omega,
             PolyEq.trans hW_fac (polyMul_comm A' B')⟩
  obtain ⟨H_int, Q_int, hH_ne, hQ_ne, hdH_ge1, hdH_le, hHQ⟩ := hex_half
  have hp_not_leadW : ¬ (Int.ofNat p ∣ polyLead (halfSigmoidPoly n)) := by
    rw [← polyCoeff_deg_eq_lead _ hW_ne, hdegW]
    intro hdvd
    have htop_m := hFp_mod d
    have hd_idx : Fp.length - 1 = d := by omega
    rw [polyCoeff_intOfFp, ← hd_idx, fpCoeff_len_sub_one Fp hFp_ne] at htop_m
    have hlast_nz : fpLast Fp ≠ 0 := by
      have ht := fpTrim_last_nonzero Fp (by rw [hFp_v.2]; exact hFp_ne)
      rwa [hFp_v.2] at ht
    have hlast_lt : fpLast Fp < p := by
      rw [← fpCoeff_len_sub_one Fp hFp_ne]; exact hFp_v.1 _
    obtain ⟨u1, hu1⟩ := hdvd
    obtain ⟨u2, hu2⟩ := htop_m
    have hd_last : Int.ofNat p ∣ Int.ofNat (fpLast Fp) := ⟨u1 + u2, by grind⟩
    exact hlast_nz (eq_zero_of_lt_and_int_dvd hlast_lt hd_last)
  have hp_not_leadH : ¬ (Int.ofNat p ∣ polyLead H_int) := by
    intro hdH
    apply hp_not_leadW
    rw [polyLead_eq_of_PolyEq hHQ, (polyDeg_mul hH_ne hQ_ne).2.2]
    obtain ⟨u, hu⟩ := hdH
    exact ⟨u * polyLead Q_int, by rw [hu]; grind⟩
  obtain ⟨hHfp_v, hHfp_mod⟩ := intPolyToFp_valid_and_modEq hp1 H_int
  let H_fp := intPolyToFp p H_int
  let dH := polyDeg H_int
  have hHfp_top_nz : fpCoeff H_fp dH ≠ 0 := by
    intro h0
    have hm_top := hHfp_mod dH
    change Int.ofNat p ∣ (polyCoeff (intOfFp H_fp) dH - polyCoeff H_int dH) at hm_top
    rw [polyCoeff_intOfFp, h0, polyCoeff_deg_eq_lead H_int hH_ne] at hm_top
    obtain ⟨u, hu⟩ := hm_top
    exact hp_not_leadH ⟨-u, by grind⟩
  have hHfp_gt0 : ∀ idx : Nat, dH < idx → fpCoeff H_fp idx = 0 := by
    intro idx hidx
    have hm_gt := hHfp_mod idx
    change Int.ofNat p ∣ (polyCoeff (intOfFp H_fp) idx - polyCoeff H_int idx) at hm_gt
    rw [polyCoeff_intOfFp, polyCoeff_gt_deg H_int idx hidx, Int.sub_zero] at hm_gt
    exact eq_zero_of_lt_and_int_dvd (hHfp_v.1 idx) hm_gt
  have hHfp_ne : H_fp ≠ [] := by intro h0; rw [h0] at hHfp_top_nz; exact hHfp_top_nz rfl
  have hHfp_len : H_fp.length = dH + 1 := by
    have hge : dH + 1 ≤ H_fp.length := by
      by_contra hlt; exact hHfp_top_nz (fpCoeff_gt_length H_fp dH (by omega))
    have hle : H_fp.length ≤ dH + 1 := by
      by_contra hgt
      have hlast_nz : fpLast H_fp ≠ 0 := by
        have ht := fpTrim_last_nonzero H_fp (by rw [hHfp_v.2]; exact hHfp_ne); rwa [hHfp_v.2] at ht
      have hc := fpCoeff_len_sub_one H_fp hHfp_ne
      rw [hHfp_gt0 (H_fp.length - 1) (by omega)] at hc
      exact hlast_nz hc.symm
    omega
  obtain ⟨G, hG_irr, hG_le, hdGH⟩ :=
    exists_fp_monic_irred_factor hp H_fp hHfp_v (by omega)
  let k := G.length - 1
  have hk_ge1 : 1 ≤ k := by dsimp only [k]; have := hG_irr.2.1; omega
  have hk_le : k ≤ kcs.length := by rw [hkcs_len]; dsimp only [k]; omega
  -- G divides Fp:
  have hdG_Fp : FpDvd p (intOfFp G) (intOfFp Fp) := by
    obtain ⟨Q1, hQ1⟩ := hdGH
    refine ⟨polyMul Q_int Q1, ?_⟩
    apply PolyModEq.trans hFp_mod
    have hHQ_mod : PolyModEq p (halfSigmoidPoly n) (polyMul (intOfFp H_fp) Q_int) :=
      PolyModEq.trans (fun idx => by rw [hHQ idx, Int.sub_self]; exact ⟨0, by simp⟩)
        (PolyModEq.mul (PolyModEq.symm hHfp_mod) (PolyModEq.refl p Q_int))
    apply PolyModEq.trans hHQ_mod
    apply PolyModEq.trans (PolyModEq.mul hQ1 (PolyModEq.refl p Q_int))
    intro idx
    have hassoc : PolyEq (polyMul (polyMul Q1 (intOfFp G)) Q_int)
        (polyMul (polyMul Q_int Q1) (intOfFp G)) :=
      PolyEq.trans (polyMul_comm _ Q_int) (PolyEq.symm (polyMul_assoc Q_int Q1 (intOfFp G)))
    rw [hassoc idx, Int.sub_self]
    exact ⟨0, by simp⟩
  -- G divides X^(p^k) - X:
  have hdG_fermat : FpDvd p (intOfFp G) (polySub (polyPow [0, 1] (p ^ k)) [0, 1]) :=
    fp_irred_dvd_X_pow_sub_X hp hG_irr
  -- Extract step k from checkRabinKFast:
  have hcur0 : PolyModPM p (intOfFp Fp) (intOfFp [0, 1]) (polyPow [0, 1] (p ^ 0)) := by
    apply PolyModPM.of_PolyModEq
    intro idx
    change Int.ofNat p ∣ (polyCoeff [0, 1] idx - polyCoeff (polyMul [0, 1] [1]) idx)
    rw [polyMul_comm [0, 1] [1] idx, polyMul_const_left 1 [0, 1] idx, polyCoeff_scale, Int.one_mul, Int.sub_self]
    exact ⟨0, by simp⟩
  obtain ⟨nxt_k, u_k, v_k, hpm_k, hbez_k⟩ :=
    checkRabinKFast_extract hp1 Fp kcs 0 [0, 1] hcur0 hc_rabin k hk_ge1 hk_le
  rw [Nat.zero_add] at hpm_k
  -- G divides (intOfFp nxt_k - [0, 1]):
  have hdG_diff : FpDvd p (intOfFp G) (polySub (intOfFp nxt_k) [0, 1]) := by
    have hpm_sub : PolyModPM p (intOfFp Fp) (polySub (intOfFp nxt_k) [0, 1])
        (polySub (polyPow [0, 1] (p ^ k)) [0, 1]) := by
      obtain ⟨Qm, hQm⟩ := hpm_k
      refine ⟨Qm, fun idx => ?_⟩
      obtain ⟨u, hu⟩ := hQm idx
      rw [polyCoeff_sub] at hu
      rw [polyCoeff_sub, polyCoeff_sub, polyCoeff_sub]
      exact ⟨u, by grind⟩
    exact fpDvd_of_modPM hdG_Fp hdG_fermat hpm_sub
  -- Combine with Bézout identity `u_k * (nxt_k - X) + v_k * Fp ≡ [1] (mod p)` to get `G ∣ [1]`!
  obtain ⟨Qd, hQd⟩ := hdG_diff
  obtain ⟨Qf, hQf⟩ := hdG_Fp
  have hdG_one : FpDvd p (intOfFp G) (intOfFp [1]) := by
    refine ⟨polyAdd (polyMul (intOfFp u_k) Qd) (polyMul (intOfFp v_k) Qf), ?_⟩
    have hm1 := PolyModEq.mul (PolyModEq.refl p (intOfFp u_k)) hQd
    have hm2 := PolyModEq.mul (PolyModEq.refl p (intOfFp v_k)) hQf
    have hm12 := PolyModEq.add hm1 hm2
    intro idx
    obtain ⟨w1, hw1⟩ := hbez_k idx
    obtain ⟨w2, hw2⟩ := hm12 idx
    rw [polyCoeff_add] at hw1
    rw [polyCoeff_add, polyCoeff_add,
        ← polyMul_assoc (intOfFp u_k) Qd (intOfFp G) idx,
        ← polyMul_assoc (intOfFp v_k) Qf (intOfFp G) idx] at hw2
    rw [polyAdd_mul _ _ (intOfFp G) idx, polyCoeff_add]
    have he1 : polyCoeff (intOfFp [1]) idx = polyCoeff ([1] : IntPoly) idx := rfl
    rw [he1]
    refine ⟨w2 - w1, ?_⟩
    rw [Int.mul_sub, ← hw2, ← hw1]
    omega
  have h1_v : FpValid p [1] := by
    refine ⟨fun idx => by cases idx with | zero => exact hp2 | succ _ => exact hp1, ?_⟩
    unfold fpTrim
    rfl
  have hGne : G ≠ [] := by intro h0; have := hG_irr.2.1; rw [h0] at this; simp at this
  have hG_le_1 : G.length ≤ ([1] : FpPoly).length :=
    fp_dvd_length_le hp hG_irr.1 h1_v hGne (List.cons_ne_nil 1 []) hdG_one
  have := hG_irr.2.1
  simp at hG_le_1
  omega

/-! ### Complete Irreducibility Across All `3 <= n <= 40` & Theorem 8 -/

theorem halfSigmoidPoly_irreducible_le_40 (n : Nat) (hn3 : 3 ≤ n) (hn40 : n ≤ 40) :
    IsIrreducibleQPoly (halfSigmoidPoly n) := by
  have hcases :
      n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨
      n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨
      n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨
      n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨
      n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 := by omega
  rcases hcases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact halfSigmoidPoly_irreducible_of_odd_prime (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_two_pow (r := 2) (by omega)
  · exact halfSigmoidPoly_irreducible_of_odd_prime (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_odd_prime_succ (p := 5) (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_odd_prime (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_two_pow (r := 3) (by omega)
  · exact halfSigmoidPoly_irreducible_of_cert certValid_9
  · exact halfSigmoidPoly_irreducible_of_cert certValid_10
  · exact halfSigmoidPoly_irreducible_of_odd_prime (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_odd_prime_succ (p := 11) (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_odd_prime (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_odd_prime_succ (p := 13) (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_cert certValid_15
  · exact halfSigmoidPoly_irreducible_of_two_pow (r := 4) (by omega)
  · exact halfSigmoidPoly_irreducible_of_odd_prime (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_odd_prime_succ (p := 17) (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_odd_prime (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_odd_prime_succ (p := 19) (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_cert certValid_21
  · exact halfSigmoidPoly_irreducible_of_cert certValid_22
  · exact halfSigmoidPoly_irreducible_of_odd_prime (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_odd_prime_succ (p := 23) (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_cert certValid_25
  · exact halfSigmoidPoly_irreducible_of_cert certValid_26
  · exact halfSigmoidPoly_irreducible_of_cert certValid_27
  · exact halfSigmoidPoly_irreducible_of_cert certValid_28
  · exact halfSigmoidPoly_irreducible_of_odd_prime (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_odd_prime_succ (p := 29) (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_odd_prime (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_two_pow (r := 5) (by omega)
  · exact halfSigmoidPoly_irreducible_of_cert certValid_33
  · exact halfSigmoidPoly_irreducible_of_cert certValid_34
  · exact halfSigmoidPoly_irreducible_of_cert certValid_35
  · exact halfSigmoidPoly_irreducible_of_cert certValid_36
  · exact halfSigmoidPoly_irreducible_of_odd_prime (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_odd_prime_succ (p := 37) (isNatPrime_of_checkSmallPrime rfl) rfl
  · exact halfSigmoidPoly_irreducible_of_cert certValid_39
  · exact halfSigmoidPoly_irreducible_of_cert certValid_40

/-- **Theorem 8 (Complete Unconditional Verification for All Orders `1 <= m, n <= 40`)**:
    In every strictly linearly ordered commutative ring `R`, for all `1 <= m, n <= 40` and
    every `x in (0, 1/2)`, if `P_m(x) = 0` and `P_n(x) = 0`, then `m = n`. -/
theorem bounded_order_non_coincidence_le_40 {R : Type} (S : OrderedCommRingSpec R)
    {m n : Nat} (hm1 : 1 ≤ m) (hm40 : m ≤ 40) (hn1 : 1 ≤ n) (hn40 : n ≤ 40)
    {x : R} (hx : InOpenZeroHalf S x)
    (hPm : S.polyEval (sigmoidDerivPoly m) x = S.zero)
    (hPn : S.polyEval (sigmoidDerivPoly n) x = S.zero) :
    m = n := by
  obtain ⟨hm3, _⟩ := eval_halfSigmoid_zero_of_eval_sigmoid_zero S hx hPm hm1
  obtain ⟨hn3, _⟩ := eval_halfSigmoid_zero_of_eval_sigmoid_zero S hx hPn hn1
  by_cases hlt : m < n
  · exfalso
    exact non_coincidence_of_half_irreducible S hm1 hlt
      (halfSigmoidPoly_irreducible_le_40 n hn3 hn40) hx hPm hPn
  · by_cases hgt : n < m
    · exfalso
      exact non_coincidence_of_half_irreducible S hn1 hgt
        (halfSigmoidPoly_irreducible_le_40 m hm3 hm40) hx hPn hPm
    · omega

/-! ## Part 3: Global Conditional Reduction to `EulerianHalfIrredSpec` (Theorem 9) -/

def EulerianHalfIrredSpec : Prop :=
  ∀ n : Nat, 3 ≤ n → IsIrreducibleQPoly (halfSigmoidPoly n)

/-- **Theorem 9 (Global Conditional Unique Vanishing-Order Theorem)**:
    Under `EulerianHalfIrredSpec`, for EVERY `m, n >= 1` and every `x in (0, 1/2)` in any
    `OrderedCommRingSpec R`, `P_m(x) = 0 -> P_n(x) = 0 -> m = n`. -/
theorem global_conditional_unique_vanishing_order {R : Type} (S : OrderedCommRingSpec R)
    (hIrred : EulerianHalfIrredSpec)
    {m n : Nat} (hm1 : 1 ≤ m) (hn1 : 1 ≤ n)
    {x : R} (hx : InOpenZeroHalf S x)
    (hPm : S.polyEval (sigmoidDerivPoly m) x = S.zero)
    (hPn : S.polyEval (sigmoidDerivPoly n) x = S.zero) :
    m = n := by
  obtain ⟨hm3, _⟩ := eval_halfSigmoid_zero_of_eval_sigmoid_zero S hx hPm hm1
  obtain ⟨hn3, _⟩ := eval_halfSigmoid_zero_of_eval_sigmoid_zero S hx hPn hn1
  by_cases hlt : m < n
  · exfalso
    exact non_coincidence_of_half_irreducible S hm1 hlt (hIrred n hn3) hx hPm hPn
  · by_cases hgt : n < m
    · exfalso
      exact non_coincidence_of_half_irreducible S hn1 hgt (hIrred m hm3) hx hPn hPm
    · omega

end SigmoidVanishing
