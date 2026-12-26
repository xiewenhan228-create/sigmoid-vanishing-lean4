module

@[expose] public section

/-!
# Integer Polynomial Algebra & Ordered Ring Evaluation (`SigmoidVanishing/Poly.lean`)

Self-contained polynomial algebra over `Int` (`IntPoly := List Int`) in pure Lean 4 `Init`:
- Coefficient access, degree, trimming, semantic equality (`PolyEq`), and modular congruence (`PolyModEq`);
- Addition, negation, subtraction, scalar multiplication, Cauchy product, formal derivative, and composition;
- Generic evaluation in `Int` and in any strictly linearly ordered commutative ring (`OrderedCommRingSpec R`).
-/

namespace SigmoidVanishing

abbrev IntPoly := List Int

def polyCoeff : IntPoly → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => polyCoeff cs k

@[simp] theorem polyCoeff_nil (k : Nat) : polyCoeff [] k = 0 := rfl
@[simp] theorem polyCoeff_cons_zero (c : Int) (cs : IntPoly) : polyCoeff (c :: cs) 0 = c := rfl
@[simp] theorem polyCoeff_cons_succ (c : Int) (cs : IntPoly) (k : Nat) :
    polyCoeff (c :: cs) (k + 1) = polyCoeff cs k := rfl

/-- Semantic polynomial equality (identical coefficients at every degree, invariant to trailing zeros). -/
def PolyEq (P Q : IntPoly) : Prop :=
  ∀ k : Nat, polyCoeff P k = polyCoeff Q k

theorem PolyEq.refl (P : IntPoly) : PolyEq P P := fun _ => rfl
theorem PolyEq.symm {P Q : IntPoly} (h : PolyEq P Q) : PolyEq Q P := fun k => (h k).symm
theorem PolyEq.trans {P Q R : IntPoly} (h1 : PolyEq P Q) (h2 : PolyEq Q R) : PolyEq P R :=
  fun k => (h1 k).trans (h2 k)

def polyTrim : IntPoly → IntPoly
  | [] => []
  | c :: cs =>
    match polyTrim cs with
    | [] => if c == 0 then [] else [c]
    | ts => c :: ts

theorem polyCoeff_trim (P : IntPoly) : ∀ k : Nat, polyCoeff (polyTrim P) k = polyCoeff P k := by
  induction P with
  | nil => intro k; rfl
  | cons c cs ih =>
    intro k
    unfold polyTrim
    generalize ht : polyTrim cs = ts
    rw [ht] at ih
    cases ts with
    | nil =>
      by_cases hc : (c == 0) = true
      · have hc0 : c = 0 := eq_of_beq hc
        simp only [hc, ↓reduceIte]
        cases k with
        | zero => simp [hc0]
        | succ k' =>
          have h0 := ih k'
          simp only [polyCoeff_nil] at h0 ⊢
          simp only [polyCoeff_cons_succ]
          exact h0
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        cases k with
        | zero => rfl
        | succ k' =>
          have h0 := ih k'
          simp only [polyCoeff_nil] at h0
          simp only [polyCoeff_cons_succ, polyCoeff_nil]
          exact h0
    | cons t ts' =>
      cases k with
      | zero => rfl
      | succ k' => exact ih k'

def listLastZero : IntPoly → Int
  | [] => 0
  | [x] => x
  | _ :: y :: ys => listLastZero (y :: ys)

theorem listLastZero_cons_ne_nil (a : Int) : ∀ (L : IntPoly), L ≠ [] →
    listLastZero (a :: L) = listLastZero L
  | [], h => False.elim (h rfl)
  | _ :: _, _ => rfl

theorem polyCoeff_len_sub_one : ∀ (L : IntPoly), L ≠ [] →
    polyCoeff L (L.length - 1) = listLastZero L
  | [], h => False.elim (h rfl)
  | [_], _ => rfl
  | _ :: y :: ys, _ => by
    simp only [List.length_cons, Nat.add_sub_cancel]
    exact polyCoeff_len_sub_one (y :: ys) (List.cons_ne_nil y ys)

theorem polyTrim_last_nonzero : ∀ P : IntPoly,
    polyTrim P ≠ [] → listLastZero (polyTrim P) ≠ 0 := by
  intro P
  induction P with
  | nil => intro h; exact False.elim (h rfl)
  | cons c cs ih =>
    unfold polyTrim
    cases ht : polyTrim cs with
    | nil =>
      by_cases hc : (c == 0) = true
      · simp [hc]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        intro _ h0
        exact hc (beq_iff_eq.mpr h0)
    | cons t ts' =>
      intro _
      rw [listLastZero_cons_ne_nil c (t :: ts') (List.cons_ne_nil t ts')]
      rw [ht] at ih
      exact ih (List.cons_ne_nil t ts')

theorem polyTrim_eq_nil_iff (P : IntPoly) : polyTrim P = [] ↔ ∀ k : Nat, polyCoeff P k = 0 := by
  constructor
  · intro h k
    rw [← polyCoeff_trim P k, h]
    rfl
  · induction P with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro hall
      have hc0 : c = 0 := hall 0
      have hcs : ∀ k, polyCoeff cs k = 0 := fun k => hall (k + 1)
      have htrim := ih hcs
      simp [polyTrim, htrim, hc0]

theorem polyTrim_eq_of_PolyEq {P Q : IntPoly} (h : PolyEq P Q) : polyTrim P = polyTrim Q := by
  have h' : ∀ k, polyCoeff (polyTrim P) k = polyCoeff (polyTrim Q) k := by
    intro k; rw [polyCoeff_trim, polyCoeff_trim]; exact h k
  have hlastP : polyTrim P ≠ [] → listLastZero (polyTrim P) ≠ 0 := polyTrim_last_nonzero P
  have hlastQ : polyTrim Q ≠ [] → listLastZero (polyTrim Q) ≠ 0 := polyTrim_last_nonzero Q
  generalize polyTrim P = A at h' hlastP
  generalize polyTrim Q = B at h' hlastQ
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b bs =>
      exfalso
      have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
      have hc := h' ((b :: bs).length - 1)
      rw [polyCoeff_nil, polyCoeff_len_sub_one (b :: bs) hne] at hc
      exact hlastQ hne hc.symm
  | cons a as iha =>
    cases B with
    | nil =>
      exfalso
      have hne : a :: as ≠ [] := List.cons_ne_nil a as
      have hc := h' ((a :: as).length - 1)
      rw [polyCoeff_nil, polyCoeff_len_sub_one (a :: as) hne] at hc
      exact hlastP hne hc
    | cons b bs =>
      have hab : a = b := h' 0
      subst hab
      congr 1
      apply iha
      · intro hne
        have h1 := hlastP (List.cons_ne_nil a as)
        rwa [listLastZero_cons_ne_nil a as hne] at h1
      · intro k; exact h' (k + 1)
      · intro hne
        have h1 := hlastQ (List.cons_ne_nil a bs)
        rwa [listLastZero_cons_ne_nil a bs hne] at h1

/-- Degree of a polynomial (`0` for empty or constant polynomials, `(polyTrim P).length - 1` otherwise). -/
def polyDeg (P : IntPoly) : Nat :=
  (polyTrim P).length - 1

/-- Leading coefficient (`0` for the zero polynomial). -/
def polyLead (P : IntPoly) : Int :=
  listLastZero (polyTrim P)

theorem polyCoeff_eq_zero_of_gt_length : ∀ (P : IntPoly) (k : Nat),
    P.length ≤ k → polyCoeff P k = 0
  | [], _, _ => rfl
  | _ :: cs, k + 1, h => polyCoeff_eq_zero_of_gt_length cs k (Nat.le_of_succ_le_succ h)

theorem polyCoeff_gt_deg (P : IntPoly) (k : Nat) (hk : polyDeg P < k) : polyCoeff P k = 0 := by
  rw [← polyCoeff_trim P k]
  unfold polyDeg at hk
  cases ht : polyTrim P with
  | nil => rfl
  | cons c cs =>
    rw [ht] at hk
    simp only [List.length_cons, Nat.add_sub_cancel] at hk
    apply polyCoeff_eq_zero_of_gt_length (c :: cs) k
    simp only [List.length_cons]
    omega

theorem polyCoeff_deg_eq_lead (P : IntPoly) (hne : polyTrim P ≠ []) :
    polyCoeff P (polyDeg P) = polyLead P := by
  rw [← polyCoeff_trim P (polyDeg P)]
  unfold polyDeg polyLead
  exact polyCoeff_len_sub_one (polyTrim P) hne

theorem polyLead_ne_zero {P : IntPoly} (hne : polyTrim P ≠ []) : polyLead P ≠ 0 :=
  polyTrim_last_nonzero P hne

/-! ### Polynomial Operations (`polyAdd`, `polyNeg`, `polySub`, `polyScale`, `polyMul`, `polyDeriv`, `polyComp`) -/

def polyAdd : IntPoly → IntPoly → IntPoly
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (p + q) :: polyAdd ps qs

def polyNeg : IntPoly → IntPoly
  | [] => []
  | p :: ps => (-p) :: polyNeg ps

def polySub (P Q : IntPoly) : IntPoly :=
  polyAdd P (polyNeg Q)

def polyScale (a : Int) : IntPoly → IntPoly
  | [] => []
  | p :: ps => (a * p) :: polyScale a ps

def polyMul : IntPoly → IntPoly → IntPoly
  | [], _ => []
  | p :: ps, qs => polyAdd (polyScale p qs) (0 :: polyMul ps qs)

def polyPow (P : IntPoly) : Nat → IntPoly
  | 0 => [1]
  | n + 1 => polyMul P (polyPow P n)

def polyDerivAux : Nat → IntPoly → IntPoly
  | _, [] => []
  | k, c :: cs => (Int.ofNat k * c) :: polyDerivAux (k + 1) cs

def polyDeriv : IntPoly → IntPoly
  | [] => []
  | _ :: cs => polyDerivAux 1 cs

/-- Polynomial composition `P(Q(X))`. -/
def polyComp : IntPoly → IntPoly → IntPoly
  | [], _ => []
  | c :: cs, Q => polyAdd [c] (polyMul Q (polyComp cs Q))

@[simp] theorem polyCoeff_add (P Q : IntPoly) (k : Nat) :
    polyCoeff (polyAdd P Q) k = polyCoeff P k + polyCoeff Q k := by
  induction P generalizing Q k with
  | nil => simp [polyAdd]
  | cons p ps ih =>
    cases Q with
    | nil => simp [polyAdd]
    | cons q qs =>
      cases k with
      | zero => simp [polyAdd]
      | succ k' => simp [polyAdd, ih]

@[simp] theorem polyCoeff_neg (P : IntPoly) (k : Nat) :
    polyCoeff (polyNeg P) k = - polyCoeff P k := by
  induction P generalizing k with
  | nil => simp [polyNeg]
  | cons p ps ih =>
    cases k <;> simp [polyNeg, ih]

@[simp] theorem polyCoeff_sub (P Q : IntPoly) (k : Nat) :
    polyCoeff (polySub P Q) k = polyCoeff P k - polyCoeff Q k := by
  unfold polySub
  rw [polyCoeff_add, polyCoeff_neg]
  omega

@[simp] theorem polyCoeff_scale (a : Int) (P : IntPoly) (k : Nat) :
    polyCoeff (polyScale a P) k = a * polyCoeff P k := by
  induction P generalizing k with
  | nil => simp [polyScale]
  | cons p ps ih =>
    cases k <;> simp [polyScale, ih]

def finSumInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | m + 1 => finSumInt m f + f m

theorem finSumInt_zero_fn (n : Nat) : finSumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [finSumInt, ih]

theorem finSumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    finSumInt n f = finSumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold finSumInt
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem finSumInt_add (n : Nat) (f g : Nat → Int) :
    finSumInt n (fun i => f i + g i) = finSumInt n f + finSumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold finSumInt
    rw [ih]
    omega

theorem finSumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    finSumInt n (fun i => c * f i) = c * finSumInt n f := by
  induction n with
  | zero => simp [finSumInt]
  | succ m ih =>
    unfold finSumInt
    rw [ih, Int.mul_add]

theorem finSumInt_succ_first (n : Nat) (f : Nat → Int) :
    finSumInt (n + 1) f = f 0 + finSumInt n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [finSumInt]
  | succ m ih =>
    change finSumInt (m + 1) f + f (m + 1) = f 0 + (finSumInt m (fun i => f (i + 1)) + f (m + 1))
    rw [ih]
    omega

theorem polyCoeff_mul (P Q : IntPoly) (k : Nat) :
    polyCoeff (polyMul P Q) k =
      finSumInt (k + 1) (fun i => polyCoeff P i * polyCoeff Q (k - i)) := by
  induction P generalizing k with
  | nil =>
    simp only [polyMul, polyCoeff_nil, Int.zero_mul]
    exact (finSumInt_zero_fn (k + 1)).symm
  | cons p ps ih =>
    unfold polyMul
    rw [polyCoeff_add, polyCoeff_scale]
    cases k with
    | zero =>
      simp [finSumInt]
    | succ k' =>
      simp only [polyCoeff_cons_succ]
      rw [ih k', finSumInt_succ_first (k' + 1)]
      simp only [polyCoeff_cons_zero, Nat.sub_zero]
      congr 1
      apply finSumInt_congr
      intro i _
      simp only [polyCoeff_cons_succ, Nat.succ_sub_succ_eq_sub]

theorem polyDerivAux_coeff (m : Nat) (P : IntPoly) (k : Nat) :
    polyCoeff (polyDerivAux m P) k = Int.ofNat (m + k) * polyCoeff P k := by
  induction P generalizing m k with
  | nil => simp [polyDerivAux]
  | cons c cs ih =>
    cases k with
    | zero => simp [polyDerivAux]
    | succ k' =>
      simp only [polyDerivAux, polyCoeff_cons_succ, ih (m + 1) k']
      have hm : m + 1 + k' = m + (k' + 1) := by omega
      rw [hm]

@[simp] theorem polyCoeff_deriv (P : IntPoly) (k : Nat) :
    polyCoeff (polyDeriv P) k = Int.ofNat (k + 1) * polyCoeff P (k + 1) := by
  cases P with
  | nil => simp [polyDeriv]
  | cons c cs =>
    unfold polyDeriv
    rw [polyDerivAux_coeff 1 cs k]
    have hk : 1 + k = k + 1 := by omega
    rw [hk]
    rfl

/-! ### Modular Congruence of Integer Polynomials -/

def PolyModEq (p : Nat) (P Q : IntPoly) : Prop :=
  ∀ k : Nat, (Int.ofNat p) ∣ (polyCoeff P k - polyCoeff Q k)

theorem PolyModEq.refl (p : Nat) (P : IntPoly) : PolyModEq p P P := by
  intro k; simp

theorem PolyModEq.symm {p : Nat} {P Q : IntPoly} (h : PolyModEq p P Q) : PolyModEq p Q P := by
  intro k
  obtain ⟨u, hu⟩ := h k
  refine ⟨-u, ?_⟩
  rw [Int.mul_neg]
  omega

theorem PolyModEq.trans {p : Nat} {P Q R : IntPoly}
    (h1 : PolyModEq p P Q) (h2 : PolyModEq p Q R) : PolyModEq p P R := by
  intro k
  obtain ⟨u, hu⟩ := h1 k
  obtain ⟨v, hv⟩ := h2 k
  refine ⟨u + v, ?_⟩
  have : polyCoeff P k - polyCoeff R k =
      (polyCoeff P k - polyCoeff Q k) + (polyCoeff Q k - polyCoeff R k) := by omega
  rw [this, hu, hv, ← Int.mul_add]

theorem PolyModEq.add {p : Nat} {A1 A2 B1 B2 : IntPoly}
    (h1 : PolyModEq p A1 A2) (h2 : PolyModEq p B1 B2) :
    PolyModEq p (polyAdd A1 B1) (polyAdd A2 B2) := by
  intro k
  rw [polyCoeff_add, polyCoeff_add]
  obtain ⟨u, hu⟩ := h1 k
  obtain ⟨v, hv⟩ := h2 k
  refine ⟨u + v, ?_⟩
  have : (polyCoeff A1 k + polyCoeff B1 k) - (polyCoeff A2 k + polyCoeff B2 k) =
      (polyCoeff A1 k - polyCoeff A2 k) + (polyCoeff B1 k - polyCoeff B2 k) := by omega
  rw [this, hu, hv, ← Int.mul_add]

theorem PolyModEq.scale {p : Nat} (c : Int) {A B : IntPoly}
    (h : PolyModEq p A B) : PolyModEq p (polyScale c A) (polyScale c B) := by
  intro k
  rw [polyCoeff_scale, polyCoeff_scale]
  obtain ⟨u, hu⟩ := h k
  refine ⟨c * u, ?_⟩
  have : c * polyCoeff A k - c * polyCoeff B k = c * (polyCoeff A k - polyCoeff B k) := by
    rw [Int.mul_sub]
  rw [this, hu]
  grind

theorem finSumInt_dvd {n : Nat} {d : Int} {f : Nat → Int}
    (h : ∀ i, i < n → d ∣ f i) : d ∣ finSumInt n f := by
  induction n with
  | zero => exact ⟨0, by simp [finSumInt]⟩
  | succ m ih =>
    unfold finSumInt
    obtain ⟨u, hu⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨v, hv⟩ := h m (Nat.lt_succ_self m)
    exact ⟨u + v, by rw [hu, hv, Int.mul_add]⟩

theorem PolyModEq.mul {p : Nat} {A1 A2 B1 B2 : IntPoly}
    (h1 : PolyModEq p A1 A2) (h2 : PolyModEq p B1 B2) :
    PolyModEq p (polyMul A1 B1) (polyMul A2 B2) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_mul]
  have hdiff : polyCoeff (polyMul A1 B1) k - polyCoeff (polyMul A2 B2) k =
      finSumInt (k + 1) (fun i =>
        (polyCoeff A1 i - polyCoeff A2 i) * polyCoeff B1 (k - i) +
        polyCoeff A2 i * (polyCoeff B1 (k - i) - polyCoeff B2 (k - i))) := by
    rw [polyCoeff_mul, polyCoeff_mul]
    have hsub : ∀ n (f g : Nat → Int), finSumInt n f - finSumInt n g =
        finSumInt n (fun i => f i - g i) := by
      intro n f g
      induction n with
      | zero => rfl
      | succ m ih => unfold finSumInt; rw [← ih]; omega
    rw [hsub]
    apply finSumInt_congr
    intro i _
    grind
  rw [← polyCoeff_mul, ← polyCoeff_mul, hdiff]
  apply finSumInt_dvd
  intro i _
  obtain ⟨u, hu⟩ := h1 i
  obtain ⟨v, hv⟩ := h2 (k - i)
  refine ⟨u * polyCoeff B1 (k - i) + polyCoeff A2 i * v, ?_⟩
  rw [hu, hv]
  grind

/-! ### Strictly Linearly Ordered Commutative Ring Specification & Evaluation -/

structure OrderedCommRingSpec (R : Type) where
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

namespace OrderedCommRingSpec

variable {R : Type} (S : OrderedCommRingSpec R)

def sub (a b : R) : R := S.add a (S.neg b)

def pow (x : R) : Nat → R
  | 0 => S.one
  | n + 1 => S.mul x (pow x n)

def polyEval : IntPoly → R → R
  | [], _ => S.zero
  | c :: cs, x => S.add (S.ofInt c) (S.mul x (polyEval cs x))

theorem add_zero (a : R) : S.add a S.zero = a := by
  rw [S.add_comm, S.zero_add]

theorem add_right_neg (a : R) : S.add a (S.neg a) = S.zero := by
  rw [S.add_comm, S.add_left_neg]

theorem mul_one (a : R) : S.mul a S.one = a := by
  rw [S.mul_comm, S.one_mul]

theorem right_distrib (a b c : R) : S.mul (S.add a b) c = S.add (S.mul a c) (S.mul b c) := by
  rw [S.mul_comm, S.left_distrib, S.mul_comm c a, S.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : S.add a b = S.add a c) : b = c := by
  have h1 := congrArg (S.add (S.neg a)) h
  rw [← S.add_assoc, ← S.add_assoc, S.add_left_neg, S.zero_add, S.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : S.mul a S.zero = S.zero := by
  have h : S.add (S.mul a S.zero) (S.mul a S.zero) = S.add (S.mul a S.zero) S.zero := by
    rw [← S.left_distrib, S.add_zero, S.add_zero]
  exact S.add_left_cancel h

theorem zero_mul (a : R) : S.mul S.zero a = S.zero := by
  rw [S.mul_comm, S.mul_zero]

theorem neg_zero : S.neg S.zero = S.zero := by
  have h : S.add S.zero (S.neg S.zero) = S.add S.zero S.zero := by
    rw [S.add_right_neg, S.zero_add]
  exact S.add_left_cancel h

theorem mul_neg (a b : R) : S.mul a (S.neg b) = S.neg (S.mul a b) := by
  apply S.add_left_cancel (a := S.mul a b)
  rw [← S.left_distrib, S.add_right_neg, S.mul_zero, S.add_right_neg]

theorem neg_mul (a b : R) : S.mul (S.neg a) b = S.neg (S.mul a b) := by
  rw [S.mul_comm, S.mul_neg, S.mul_comm]

theorem neg_neg (a : R) : S.neg (S.neg a) = a := by
  apply S.add_left_cancel (a := S.neg a)
  rw [S.add_right_neg, S.add_left_neg]

theorem neg_pos_of_neg {a : R} (h : S.lt a S.zero) : S.lt S.zero (S.neg a) := by
  have h1 := S.add_lt_add_left a S.zero (S.neg a) h
  rwa [S.add_left_neg, S.add_zero] at h1

theorem neg_lt_zero_of_pos {a : R} (h : S.lt S.zero a) : S.lt (S.neg a) S.zero := by
  have h1 := S.add_lt_add_left S.zero a (S.neg a) h
  rwa [S.add_zero, S.add_left_neg] at h1

theorem mul_eq_zero {a b : R} (h : S.mul a b = S.zero) : a = S.zero ∨ b = S.zero := by
  rcases S.lt_trichotomy S.zero a with ha_pos | rfl | ha_neg
  · rcases S.lt_trichotomy S.zero b with hb_pos | rfl | hb_neg
    · exfalso; have hp := S.mul_pos a b ha_pos hb_pos; rw [h] at hp; exact S.lt_irrefl _ hp
    · exact Or.inr rfl
    · exfalso
      have hp := S.mul_pos a (S.neg b) ha_pos (S.neg_pos_of_neg hb_neg)
      rw [S.mul_neg, h, S.neg_zero] at hp
      exact S.lt_irrefl _ hp
  · exact Or.inl rfl
  · rcases S.lt_trichotomy S.zero b with hb_pos | rfl | hb_neg
    · exfalso
      have hp := S.mul_pos (S.neg a) b (S.neg_pos_of_neg ha_neg) hb_pos
      rw [S.neg_mul, h, S.neg_zero] at hp
      exact S.lt_irrefl _ hp
    · exact Or.inr rfl
    · exfalso
      have hp := S.mul_pos (S.neg a) (S.neg b) (S.neg_pos_of_neg ha_neg) (S.neg_pos_of_neg hb_neg)
      rw [S.neg_mul, S.mul_neg, S.neg_neg, h] at hp
      exact S.lt_irrefl _ hp

theorem ofInt_pos_of_nat_pos : ∀ n : Nat, 1 ≤ n → S.lt S.zero (S.ofInt (Int.ofNat n))
  | 0, h => by omega
  | 1, _ => by rw [show Int.ofNat 1 = (1 : Int) from rfl, S.ofInt_one]; exact S.zero_lt_one
  | n + 2, _ => by
    have ih := ofInt_pos_of_nat_pos (n + 1) (by omega)
    have heq : Int.ofNat (n + 2) = Int.ofNat (n + 1) + 1 := rfl
    rw [heq, S.ofInt_add, S.ofInt_one]
    have h1 := S.add_lt_add_left S.zero S.one (S.ofInt (Int.ofNat (n + 1))) S.zero_lt_one
    rw [S.add_zero] at h1
    exact S.lt_trans S.zero (S.ofInt (Int.ofNat (n + 1))) _ ih h1

theorem ofInt_ne_zero {z : Int} (hz : z ≠ 0) : S.ofInt z ≠ S.zero := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hz rfl)
    | succ m =>
      have hp := S.ofInt_pos_of_nat_pos (m + 1) (by omega)
      intro heq
      rw [heq] at hp
      exact S.lt_irrefl _ hp
  | negSucc m =>
    have hp := S.ofInt_pos_of_nat_pos (m + 1) (by omega)
    have hneg : Int.negSucc m = - Int.ofNat (m + 1) := rfl
    rw [hneg, S.ofInt_neg]
    intro heq
    have h0 := congrArg S.neg heq
    rw [S.neg_neg, S.neg_zero] at h0
    rw [h0] at hp
    exact S.lt_irrefl _ hp

theorem polyEval_add (P Q : IntPoly) (x : R) :
    S.polyEval (polyAdd P Q) x = S.add (S.polyEval P x) (S.polyEval Q x) := by
  induction P generalizing Q with
  | nil => simp [polyAdd, polyEval, S.zero_add]
  | cons p ps ih =>
    cases Q with
    | nil => simp [polyAdd, polyEval, S.add_zero]
    | cons q qs =>
      simp only [polyAdd, polyEval, S.ofInt_add, ih qs]
      rw [S.left_distrib]
      -- Rearrange (p + q) + (x*ps + x*qs) = (p + x*ps) + (q + x*qs)
      rw [S.add_assoc (S.ofInt p) (S.ofInt q),
          ← S.add_assoc (S.ofInt q) (S.mul x (S.polyEval ps x)),
          S.add_comm (S.ofInt q) (S.mul x (S.polyEval ps x)),
          S.add_assoc (S.mul x (S.polyEval ps x)) (S.ofInt q),
          ← S.add_assoc (S.ofInt p)]

theorem polyEval_scale (a : Int) (P : IntPoly) (x : R) :
    S.polyEval (polyScale a P) x = S.mul (S.ofInt a) (S.polyEval P x) := by
  induction P with
  | nil => simp [polyScale, polyEval, S.mul_zero]
  | cons p ps ih =>
    simp only [polyScale, polyEval, S.ofInt_mul, ih]
    rw [S.left_distrib, ← S.mul_assoc, S.mul_comm x (S.ofInt a), S.mul_assoc]

theorem polyEval_neg (P : IntPoly) (x : R) :
    S.polyEval (polyNeg P) x = S.neg (S.polyEval P x) := by
  have h : polyNeg P = polyScale (-1) P := by
    induction P with
    | nil => rfl
    | cons p ps ih => simp [polyNeg, polyScale, ih]
  rw [h, S.polyEval_scale, S.ofInt_neg, S.ofInt_one, S.neg_mul, S.one_mul]

theorem polyEval_sub (P Q : IntPoly) (x : R) :
    S.polyEval (polySub P Q) x = S.sub (S.polyEval P x) (S.polyEval Q x) := by
  unfold polySub sub
  rw [S.polyEval_add, S.polyEval_neg]

theorem polyEval_mul (P Q : IntPoly) (x : R) :
    S.polyEval (polyMul P Q) x = S.mul (S.polyEval P x) (S.polyEval Q x) := by
  induction P with
  | nil => simp [polyMul, polyEval, S.zero_mul]
  | cons p ps ih =>
    simp only [polyMul, S.polyEval_add, S.polyEval_scale, polyEval, S.ofInt_zero, S.zero_add, ih]
    rw [S.right_distrib, S.mul_assoc]

theorem polyEval_comp (P Q : IntPoly) (x : R) :
    S.polyEval (polyComp P Q) x = S.polyEval P (S.polyEval Q x) := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    simp only [polyComp, S.polyEval_add, S.polyEval_mul, ih, polyEval, S.mul_zero, S.add_zero]

theorem polyEval_eq_of_PolyEq {P Q : IntPoly} (h : PolyEq P Q) (x : R) :
    S.polyEval P x = S.polyEval Q x := by
  have htrim : ∀ A : IntPoly, S.polyEval (polyTrim A) x = S.polyEval A x := by
    intro A
    induction A with
    | nil => rfl
    | cons a as iha =>
      unfold polyTrim
      generalize ht : polyTrim as = ts
      rw [ht] at iha
      cases ts with
      | nil =>
        by_cases ha : (a == 0) = true
        · have ha0 : a = 0 := eq_of_beq ha
          simp only [ha, ↓reduceIte]
          simp [polyEval, ← iha, ha0, S.ofInt_zero, S.mul_zero, S.add_zero]
        · simp only [ha, Bool.false_eq_true, ↓reduceIte]
          simp [polyEval, ← iha]
      | cons t ts' =>
        change S.add (S.ofInt a) (S.mul x (S.polyEval (t :: ts') x)) =
               S.add (S.ofInt a) (S.mul x (S.polyEval as x))
        rw [iha]
  rw [← htrim P, ← htrim Q, polyTrim_eq_of_PolyEq h]

end OrderedCommRingSpec

/-- Concrete instance showing `Int` satisfies `OrderedCommRingSpec` (non-vacuity witness). -/
def intOrderedCommRing : OrderedCommRingSpec Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  lt := (· < ·)
  ofInt := id
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  lt_irrefl := fun _ h => by omega
  lt_trans := fun _ _ _ h1 h2 => by omega
  lt_trichotomy := fun a b => by omega
  zero_lt_one := by omega
  add_lt_add_left := fun _ _ _ h => by omega
  mul_pos := fun _ _ h1 h2 => Int.mul_pos h1 h2
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := fun _ _ => rfl
  ofInt_neg := fun _ => rfl
  ofInt_mul := fun _ _ => rfl

def polyEvalInt (P : IntPoly) (x : Int) : Int :=
  intOrderedCommRing.polyEval P x

end SigmoidVanishing
