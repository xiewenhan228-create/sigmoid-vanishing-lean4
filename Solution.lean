module

public import SigmoidVanishing

@[expose] public section

/-!
# Solution Module (`Solution.lean`)

Supplies pure-kernel (`propext`, `Quot.sound`, `Classical.choice` only; zero `sorry`,
zero `Lean.ofReduceBool`) proofs of all 9 declarations in `Challenge.lean`.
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

def chSigmoidDerivPoly : Nat → ChPoly
  | 0 => [0, 1]
  | n + 1 => chMul [0, 1, -1] (chDeriv (chSigmoidDerivPoly n))

def chCorePoly : Nat → ChPoly
  | 0 => []
  | 1 => [1]
  | n + 2 =>
    chAdd (chMul [1, -2] (chCorePoly (n + 1)))
          (chMul [0, 1, -1] (chDeriv (chCorePoly (n + 1))))

def chHalfSigmoidPoly : Nat → ChPoly
  | 0 => []
  | 1 => [1]
  | n + 1 =>
    if chIsOddBool n then
      chDeriv (0 :: chHalfSigmoidPoly n)
    else
      chAdd (chMul [1, -6] (chHalfSigmoidPoly n))
            (chMul [0, 1, -4] (chDeriv (chHalfSigmoidPoly n)))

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

def ChInOpenZeroHalf {R : Type} (S : ChOrderedRingSpec R) (x : R) : Prop :=
  S.lt S.zero x ∧ S.lt (S.add x x) S.one

def ChPolyRolleSpec {R : Type} (S : ChOrderedRingSpec R) : Prop :=
  ∀ (P : ChPoly) (a b : R),
    S.lt a b →
    chEval S P a = S.zero →
    chEval S P b = S.zero →
    ∃ c : R, S.lt a c ∧ S.lt c b ∧ chEval S (chDeriv P) c = S.zero

def ChEulerianHalfIrredSpec : Prop :=
  ∀ n : Nat, 3 ≤ n → ChIrreducibleQ (chHalfSigmoidPoly n)

/-! ### Structural Equivalence Bridges to `SigmoidVanishing` -/

private theorem chCoeff_eq : ∀ (P : ChPoly) (k : Nat),
    chCoeff P k = SigmoidVanishing.polyCoeff P k
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: cs, k + 1 => chCoeff_eq cs k

private theorem chPolyEq_iff {P Q : ChPoly} :
    ChPolyEq P Q ↔ SigmoidVanishing.PolyEq P Q := by
  constructor
  · intro h k; rw [← chCoeff_eq P k, ← chCoeff_eq Q k]; exact h k
  · intro h k; rw [chCoeff_eq P k, chCoeff_eq Q k]; exact h k

private theorem chTrim_eq : ∀ P : ChPoly, chTrim P = SigmoidVanishing.polyTrim P
  | [] => rfl
  | c :: cs => by
    unfold chTrim SigmoidVanishing.polyTrim
    rw [chTrim_eq cs]
    rfl

private theorem chDegAux_eq : ∀ L : ChPoly, chDegAux L = L.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: y :: ys => by
    simp only [chDegAux, List.length_cons, Nat.add_sub_cancel, chDegAux_eq (y :: ys)]

private theorem chDeg_eq (P : ChPoly) : chDeg P = SigmoidVanishing.polyDeg P := by
  unfold chDeg SigmoidVanishing.polyDeg
  rw [chTrim_eq, chDegAux_eq]

private theorem chAdd_eq : ∀ A B : ChPoly, chAdd A B = SigmoidVanishing.polyAdd A B
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by simp only [chAdd, SigmoidVanishing.polyAdd, chAdd_eq as bs]

private theorem chScale_eq (a : Int) : ∀ P : ChPoly,
    chScale a P = SigmoidVanishing.polyScale a P
  | [] => rfl
  | p :: ps => by simp only [chScale, SigmoidVanishing.polyScale, chScale_eq a ps]

private theorem chMul_eq : ∀ A B : ChPoly, chMul A B = SigmoidVanishing.polyMul A B
  | [], _ => rfl
  | a :: as, B => by
    simp only [chMul, SigmoidVanishing.polyMul, chAdd_eq, chScale_eq, chMul_eq as B]

private theorem chDerivAux_eq : ∀ (k : Nat) (P : ChPoly),
    chDerivAux k P = SigmoidVanishing.polyDerivAux k P
  | _, [] => rfl
  | k, c :: cs => by
    simp only [chDerivAux, SigmoidVanishing.polyDerivAux, chDerivAux_eq (k + 1) cs]

private theorem chDeriv_eq : ∀ P : ChPoly, chDeriv P = SigmoidVanishing.polyDeriv P
  | [] => rfl
  | _ :: cs => chDerivAux_eq 1 cs

private theorem chComp_eq : ∀ P Q : ChPoly, chComp P Q = SigmoidVanishing.polyComp P Q
  | [], _ => rfl
  | c :: cs, Q => by
    simp only [chComp, SigmoidVanishing.polyComp, chAdd_eq, chMul_eq, chComp_eq cs Q]

private theorem chIrred_iff {P : ChPoly} :
    ChIrreducibleQ P ↔ SigmoidVanishing.IsIrreducibleQPoly P := by
  unfold ChIrreducibleQ SigmoidVanishing.IsIrreducibleQPoly
  rw [chDeg_eq]
  constructor
  · rintro ⟨hd, hno⟩
    refine ⟨hd, fun m A B hm hdA hdB heq => hno m A B hm ?_ ?_ ?_⟩
    · rwa [chDeg_eq]
    · rwa [chDeg_eq]
    · rw [chScale_eq, chMul_eq]; exact chPolyEq_iff.mpr heq
  · rintro ⟨hd, hno⟩
    refine ⟨hd, fun m A B hm hdA hdB heq => hno m A B hm ?_ ?_ ?_⟩
    · rwa [← chDeg_eq]
    · rwa [← chDeg_eq]
    · rw [chScale_eq, chMul_eq] at heq; exact chPolyEq_iff.mp heq

private theorem chIsOddBool_eq : ∀ n : Nat, chIsOddBool n = (n % 2 == 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    simp only [chIsOddBool, chIsOddBool_eq n]
    have hmod : (n + 2) % 2 = n % 2 := Nat.add_mod_right n 2
    rw [hmod]

private theorem chPow2_eq : ∀ r : Nat, chPow2 r = 2 ^ r
  | 0 => rfl
  | r + 1 => by
    rw [chPow2, chPow2_eq r, Nat.pow_succ, Nat.mul_comm]

private theorem chSigmoidDerivPoly_eq : ∀ n : Nat,
    chSigmoidDerivPoly n = SigmoidVanishing.sigmoidDerivPoly n
  | 0 => rfl
  | n + 1 => by
    simp only [chSigmoidDerivPoly, SigmoidVanishing.sigmoidDerivPoly,
               chMul_eq, chDeriv_eq, chSigmoidDerivPoly_eq n]

private theorem chCorePoly_eq : ∀ n : Nat,
    chCorePoly n = SigmoidVanishing.corePoly n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    simp only [chCorePoly, SigmoidVanishing.corePoly, chAdd_eq, chMul_eq,
               chDeriv_eq, chCorePoly_eq (n + 1)]

private theorem chHalfSigmoidPoly_eq : ∀ n : Nat,
    chHalfSigmoidPoly n = SigmoidVanishing.halfSigmoidPoly n
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    change (if chIsOddBool (m + 1) then chDeriv (0 :: chHalfSigmoidPoly (m + 1))
            else chAdd (chMul [1, -6] (chHalfSigmoidPoly (m + 1)))
                       (chMul [0, 1, -4] (chDeriv (chHalfSigmoidPoly (m + 1))))) =
           (if (m + 1) % 2 == 1 then SigmoidVanishing.polyDeriv (0 :: SigmoidVanishing.halfSigmoidPoly (m + 1))
            else SigmoidVanishing.polyAdd (SigmoidVanishing.polyMul [1, -6] (SigmoidVanishing.halfSigmoidPoly (m + 1)))
                       (SigmoidVanishing.polyMul [0, 1, -4] (SigmoidVanishing.polyDeriv (SigmoidVanishing.halfSigmoidPoly (m + 1)))))
    rw [chIsOddBool_eq (m + 1), chHalfSigmoidPoly_eq (m + 1), chAdd_eq, chMul_eq, chMul_eq,
        chDeriv_eq, chDeriv_eq]

private def toInternalRing {R : Type} (S : ChOrderedRingSpec R) :
    SigmoidVanishing.OrderedCommRingSpec R where
  zero := S.zero
  one := S.one
  add := S.add
  neg := S.neg
  mul := S.mul
  lt := S.lt
  ofInt := S.ofInt
  add_assoc := S.add_assoc
  add_comm := S.add_comm
  zero_add := S.zero_add
  add_left_neg := S.add_left_neg
  mul_assoc := S.mul_assoc
  mul_comm := S.mul_comm
  one_mul := S.one_mul
  left_distrib := S.left_distrib
  lt_irrefl := S.lt_irrefl
  lt_trans := S.lt_trans
  lt_trichotomy := S.lt_trichotomy
  zero_lt_one := S.zero_lt_one
  add_lt_add_left := S.add_lt_add_left
  mul_pos := S.mul_pos
  ofInt_zero := S.ofInt_zero
  ofInt_one := S.ofInt_one
  ofInt_add := S.ofInt_add
  ofInt_neg := S.ofInt_neg
  ofInt_mul := S.ofInt_mul

private theorem chEval_eq {R : Type} (S : ChOrderedRingSpec R) :
    ∀ (P : ChPoly) (x : R), chEval S P x = (toInternalRing S).polyEval P x
  | [], _ => rfl
  | c :: cs, x => by
    simp only [chEval, SigmoidVanishing.OrderedCommRingSpec.polyEval,
               toInternalRing, chEval_eq S cs x]

private theorem to_nat_coprime {a b : Nat} (h : ChIsCoprime a b) : Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  exact h (Nat.gcd a b) (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

private theorem to_odd_mod2 {n : Nat} (h : ChIsOdd n) : n % 2 = 1 := by
  rcases h with ⟨k, rfl⟩; omega

/-! ### Proofs of All 9 Challenge Theorems -/

theorem chal_thm1_half_degree_reduction {n : Nat} (hn : 1 ≤ n) :
    ChPolyEq (chSigmoidDerivPoly n) (chMul [0, 1, -1] (chCorePoly n)) ∧
    ((ChIsOdd n → ChPolyEq (chCorePoly n) (chComp (chHalfSigmoidPoly n) [0, 1, -1])) ∧
     (¬ ChIsOdd n → ChPolyEq (chCorePoly n)
        (chMul [1, -2] (chComp (chHalfSigmoidPoly n) [0, 1, -1])))) := by
  rw [chSigmoidDerivPoly_eq, chCorePoly_eq, chHalfSigmoidPoly_eq,
      chMul_eq, chMul_eq, chComp_eq, chPolyEq_iff, chPolyEq_iff, chPolyEq_iff]
  have hred := SigmoidVanishing.corePoly_half_reduction n hn
  refine ⟨SigmoidVanishing.sigmoidDerivPoly_eq_mul_core n hn, ?_, ?_⟩
  · intro hodd
    have hb : (n % 2 == 1) = true := beq_iff_eq.mpr (to_odd_mod2 hodd)
    rw [hb] at hred
    simpa using hred
  · intro hnot
    have hmod0 : n % 2 ≠ 1 := by
      intro hm1
      exact hnot ⟨n / 2, by omega⟩
    have hb : (n % 2 == 1) = false := by
      cases h : (n % 2 == 1)
      · rfl
      · exact False.elim (hmod0 (eq_of_beq h))
    rw [hb] at hred
    simpa using hred

theorem chal_thm2_no_rational_zeros {R : Type} (S : ChOrderedRingSpec R)
    {n a b : Nat} (hn : 1 ≤ n) (ha : 1 ≤ a) (hab : a < b) (hne_half : 2 * a ≠ b)
    (hcop : ChIsCoprime a b) {x : R}
    (hbx : S.mul (S.ofInt (Int.ofNat b)) x = S.ofInt (Int.ofNat a)) :
    chEval S (chSigmoidDerivPoly n) x ≠ S.zero := by
  rw [chEval_eq, chSigmoidDerivPoly_eq]
  exact SigmoidVanishing.sigmoidDerivPoly_no_rational_zeros
    (toInternalRing S) n a b hn ha hab hne_half (to_nat_coprime hcop) x hbx

theorem chal_thm3_consecutive_order_non_coincidence {R : Type} (S : ChOrderedRingSpec R)
    (hRolle : ChPolyRolleSpec S)
    {m : Nat} (hm : 1 ≤ m) {x : R} (hx : ChInOpenZeroHalf S x)
    (hPm : chEval S (chSigmoidDerivPoly m) x = S.zero) :
    chEval S (chSigmoidDerivPoly (m + 1)) x ≠ S.zero := by
  rw [chEval_eq, chSigmoidDerivPoly_eq] at hPm ⊢
  have hRolle' : SigmoidVanishing.PolyRolleSpec (toInternalRing S) := by
    intro P a b hab hPa hPb
    rw [← chEval_eq S P a] at hPa
    rw [← chEval_eq S P b] at hPb
    obtain ⟨c, hac, hcb, hP'c⟩ := hRolle P a b hab hPa hPb
    rw [chEval_eq, chDeriv_eq] at hP'c
    exact ⟨c, hac, hcb, hP'c⟩
  exact SigmoidVanishing.consecutive_order_non_coincidence
    (toInternalRing S) hRolle' hm hx hPm

theorem chal_thm4_fermat_periodicity_non_coincidence {R : Type} (S : ChOrderedRingSpec R)
    {m n p p1 q : Nat} (hm1 : 1 ≤ m) (hmn : m < n)
    (hp : ChIsPrime p) (hp_odd : ChIsOdd p) (hpm : m < p) (hp1 : p1 + 1 = p) (hq : 1 ≤ q)
    (hper : n = 1 + q * p1 ∨ n = 2 + q * p1)
    {x : R} (hx : ChInOpenZeroHalf S x)
    (hPm : chEval S (chSigmoidDerivPoly m) x = S.zero) :
    chEval S (chSigmoidDerivPoly n) x ≠ S.zero := by
  rw [chEval_eq, chSigmoidDerivPoly_eq] at hPm ⊢
  have hp_sub : p1 = p - 1 := by omega
  rw [hp_sub] at hper
  exact SigmoidVanishing.fermat_periodicity_non_coincidence
    (toInternalRing S) hm1 hmn hp (to_odd_mod2 hp_odd) hpm hq hper hx hPm

theorem chal_thm5_prime_order_non_coincidence {R : Type} (S : ChOrderedRingSpec R)
    {m p : Nat} (hm1 : 1 ≤ m) (hmp : m < p) (hp : ChIsPrime p)
    {x : R} (hx : ChInOpenZeroHalf S x)
    (hPm : chEval S (chSigmoidDerivPoly m) x = S.zero) :
    chEval S (chSigmoidDerivPoly p) x ≠ S.zero := by
  rw [chEval_eq, chSigmoidDerivPoly_eq] at hPm ⊢
  exact SigmoidVanishing.prime_order_non_coincidence
    (toInternalRing S) hm1 hmp hp hx hPm

theorem chal_thm6_prime_plus_one_order_non_coincidence {R : Type} (S : ChOrderedRingSpec R)
    {m p : Nat} (hm1 : 1 ≤ m) (hmp : m < p + 1) (hp : ChIsPrime p) (hp_odd : ChIsOdd p)
    {x : R} (hx : ChInOpenZeroHalf S x)
    (hPm : chEval S (chSigmoidDerivPoly m) x = S.zero) :
    chEval S (chSigmoidDerivPoly (p + 1)) x ≠ S.zero := by
  rw [chEval_eq, chSigmoidDerivPoly_eq] at hPm ⊢
  exact SigmoidVanishing.prime_plus_one_order_non_coincidence
    (toInternalRing S) hm1 hmp hp (to_odd_mod2 hp_odd) hx hPm

theorem chal_thm7_power_of_two_order_non_coincidence {R : Type} (S : ChOrderedRingSpec R)
    {m r : Nat} (hr1 : 1 ≤ r) (hm1 : 1 ≤ m) (hmr : m < chPow2 r)
    {x : R} (hx : ChInOpenZeroHalf S x)
    (hPm : chEval S (chSigmoidDerivPoly m) x = S.zero) :
    chEval S (chSigmoidDerivPoly (chPow2 r)) x ≠ S.zero := by
  rw [chEval_eq, chSigmoidDerivPoly_eq] at hPm ⊢
  rw [chPow2_eq] at hmr ⊢
  exact SigmoidVanishing.power_of_two_order_non_coincidence
    (toInternalRing S) hr1 hm1 hmr hx hPm

theorem chal_thm8_bounded_order_non_coincidence_le_40 {R : Type} (S : ChOrderedRingSpec R)
    {m n : Nat} (hm1 : 1 ≤ m) (hm40 : m ≤ 40) (hn1 : 1 ≤ n) (hn40 : n ≤ 40)
    {x : R} (hx : ChInOpenZeroHalf S x)
    (hPm : chEval S (chSigmoidDerivPoly m) x = S.zero)
    (hPn : chEval S (chSigmoidDerivPoly n) x = S.zero) :
    m = n := by
  rw [chEval_eq, chSigmoidDerivPoly_eq] at hPm hPn
  exact SigmoidVanishing.bounded_order_non_coincidence_le_40
    (toInternalRing S) hm1 hm40 hn1 hn40 hx hPm hPn

theorem chal_thm9_global_conditional_unique_vanishing_order
    (hIrred : ChEulerianHalfIrredSpec)
    {R : Type} (S : ChOrderedRingSpec R)
    {m n : Nat} (hm1 : 1 ≤ m) (hn1 : 1 ≤ n)
    {x : R} (hx : ChInOpenZeroHalf S x)
    (hPm : chEval S (chSigmoidDerivPoly m) x = S.zero)
    (hPn : chEval S (chSigmoidDerivPoly n) x = S.zero) :
    m = n := by
  rw [chEval_eq, chSigmoidDerivPoly_eq] at hPm hPn
  have hIrred' : SigmoidVanishing.EulerianHalfIrredSpec := by
    intro k hk3
    rw [← chHalfSigmoidPoly_eq]
    exact chIrred_iff.mp (hIrred k hk3)
  exact SigmoidVanishing.global_conditional_unique_vanishing_order
    (toInternalRing S) hIrred' hm1 hn1 hx hPm hPn

end SigmoidVanishingChallenge
