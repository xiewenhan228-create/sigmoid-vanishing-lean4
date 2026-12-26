module

public import SigmoidVanishing.FermatPeriodicity

@[expose] public section

/-!
# Power-of-Two Orders: De Wannemacker 2-Adic Valuation & Standard Eisenstein Irreducibility
(`SigmoidVanishing/TwoPower.lean`)

Establishes **Theorem 7**:
For every `r ≥ 2`, `halfSigmoidPoly (2 ^ r)` is `ℚ`-irreducible, and consequently for every
`r ≥ 1` and all `1 ≤ m < 2 ^ r`, `P_m` and `P_{2^r}` share zero roots on `(0, 1/2)` in
every `OrderedCommRingSpec R`.

Proof Architecture:
1. Ordered surjection addition formula
   `F(a + b, m) = ∑_{i=0}^m C(m, i) ∑_{j=0}^{m-i} C(m - i, j) F(a, m - j) F(b, m - i)`;
2. Polynomial Freshman's Dream congruences `(1 + X)^{2^r} ≡ 1 + X^{2^r} (mod 2)` and
   `(1 + X)^{2^r} ≡ 1 + 2 X^{2^{r-1}} + X^{2^r} (mod 4)`;
3. Exact 2-adic valuation `v_2(F(2^r, m)) = m - 1` (`1 ≤ m ≤ 2^r`) and mod-4 sign law
   for `c_r(m) = (-1)^{m-1} F(2^r, m) / 2^{m-1}`;
4. Integer polynomial `E_r(w)` with `W_{2^r}(s) = E_r(1 - 4s)`, `E_r(w) ≡ w^{2^{r-1}-1} (mod 2)`,
   and `E_r(0) ≡ 2 (mod 4)`, proved `ℚ`-irreducible via `irreducible_of_standard_eisenstein` at `p = 2`.
-/

namespace SigmoidVanishing

private theorem ite_true {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact False.elim (hn h)

private theorem ite_false {α : Type} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · next hp => exact False.elim (h hp)
  · rfl

theorem int_ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

def geom1SubZ : Nat → IntPoly
  | 0 => []
  | m + 1 => polyAdd (geom1SubZ m) (polyPow [1, -1] m)

/-! ### Finite Natural Sums & Binomial Identities -/

def finSumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSumNat n f + f n

theorem finSumNat_succ (n : Nat) (f : Nat → Nat) :
    finSumNat (n + 1) f = finSumNat n f + f n := rfl

theorem finSumNat_zero_fn (n : Nat) : finSumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => rw [finSumNat_succ, ih]

theorem finSumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    finSumNat n f = finSumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [finSumNat_succ, finSumNat_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h m (Nat.lt_succ_self m)]

theorem finSumNat_add (n : Nat) (f g : Nat → Nat) :
    finSumNat n (fun i => f i + g i) = finSumNat n f + finSumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih => rw [finSumNat_succ, finSumNat_succ, finSumNat_succ, ih]; omega

theorem finSumNat_mul_left (n c : Nat) (f : Nat → Nat) :
    finSumNat n (fun i => c * f i) = c * finSumNat n f := by
  induction n with
  | zero => simp [finSumNat]
  | succ m ih => rw [finSumNat_succ, finSumNat_succ, ih, Nat.mul_add]

theorem finSumNat_succ_first (n : Nat) (f : Nat → Nat) :
    finSumNat (n + 1) f = f 0 + finSumNat n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [finSumNat]
  | succ m ih =>
    rw [finSumNat_succ (m + 1), ih, finSumNat_succ m]
    omega

theorem finSumNat_rev (n : Nat) (f : Nat → Nat) :
    finSumNat n f = finSumNat n (fun i => f (n - 1 - i)) := by
  induction n generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [finSumNat_succ_first, finSumNat_succ]
    simp only [Nat.succ_sub_one, Nat.sub_self]
    rw [Nat.add_comm (f 0), ih (fun i => f (i + 1))]
    congr 1
    apply finSumNat_congr
    intro i hi
    have hidx : m - 1 - i + 1 = m - i := by omega
    rw [hidx]

theorem ofNat_finSumNat (n : Nat) (f : Nat → Nat) :
    Int.ofNat (finSumNat n f) = finSumInt n (fun i => Int.ofNat (f i)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [finSumNat_succ, finSumInt_succ, int_ofNat_add, ih]

theorem finSumInt_rev (n : Nat) (f : Nat → Int) :
    finSumInt n f = finSumInt n (fun i => f (n - 1 - i)) := by
  induction n generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [finSumInt_succ_first, finSumInt_succ]
    simp only [Nat.succ_sub_one, Nat.sub_self]
    rw [Int.add_comm (f 0), ih (fun i => f (i + 1))]
    congr 1
    apply finSumInt_congr
    intro i hi
    have hidx : m - 1 - i + 1 = m - i := by omega
    rw [hidx]

theorem finSumInt_swap_tri (M : Nat) (g : Nat → Nat → Int) :
    finSumInt (M + 1) (fun v => finSumInt (v + 1) (fun k => g v k)) =
      finSumInt (M + 1) (fun k => finSumInt (M + 1) (fun v => if k ≤ v then g v k else 0)) := by
  induction M with
  | zero => simp [finSumInt]
  | succ m ih =>
    rw [finSumInt_succ (m + 1), ih]
    conv => rhs; rw [finSumInt_succ (m + 1)]
    have htop : finSumInt (m + 2) (fun v => if m + 1 ≤ v then g v (m + 1) else 0) = g (m + 1) (m + 1) := by
      rw [finSumInt_succ (m + 1)]
      simp only [Nat.le_refl, ↓reduceIte]
      have hz : finSumInt (m + 1) (fun v => if m + 1 ≤ v then g v (m + 1) else 0) = 0 := by
        rw [finSumInt_congr (g := fun _ => 0)]
        · exact finSumInt_zero_fn (m + 1)
        · intro v hv
          have hnot : ¬ (m + 1 ≤ v) := by omega
          exact ite_false hnot
      rw [hz, Int.zero_add]
    rw [htop]
    conv => lhs; arg 2; rw [finSumInt_succ (m + 1)]
    rw [← Int.add_assoc, ← finSumInt_add (m + 1)]
    congr 1
    apply finSumInt_congr
    intro k hk
    rw [finSumInt_succ (m + 1)]
    have hle : k ≤ m + 1 := by omega
    simp only [hle, ↓reduceIte]

theorem natChoose_symm : ∀ (m v : Nat), v ≤ m → natChoose m (m - v) = natChoose m v
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by omega
  | m + 1, 0, _ => by
    simp only [Nat.sub_zero, natChoose_self, natChoose_zero_right]
  | m + 1, v + 1, h => by
    by_cases heq : v = m
    · subst heq
      simp only [Nat.sub_self, natChoose_zero_right, natChoose_self]
    · have hle1 : v ≤ m := by omega
      have hle2 : v + 1 ≤ m := by omega
      have hsub : (m + 1) - (v + 1) = (m - (v + 1)) + 1 := by omega
      rw [hsub]
      change natChoose m (m - (v + 1)) + natChoose m ((m - (v + 1)) + 1) =
             natChoose m v + natChoose m (v + 1)
      have hs2 : (m - (v + 1)) + 1 = m - v := by omega
      rw [hs2, natChoose_symm m (v + 1) hle2, natChoose_symm m v hle1, Nat.add_comm]

theorem natChoose_sub_mul (m i : Nat) (hi : i ≤ m) :
    (m + 1 - i) * natChoose (m + 1) i = (m + 1) * natChoose m i := by
  cases i with
  | zero => simp only [Nat.sub_zero, natChoose_zero_right, Nat.mul_one]
  | succ i' =>
    have habs := natChoose_mul_succ m i'
    have hsum : (m + 1 - (i' + 1)) * natChoose (m + 1) (i' + 1) +
        (i' + 1) * natChoose (m + 1) (i' + 1) =
        (m + 1) * (natChoose m i' + natChoose m (i' + 1)) := by
      rw [← Nat.add_mul, show m + 1 - (i' + 1) + (i' + 1) = m + 1 by omega]
      rfl
    rw [habs, Nat.mul_add] at hsum
    grind

theorem natChoose_one_right : ∀ m : Nat, natChoose m 1 = m
  | 0 => rfl
  | m + 1 => by
    unfold natChoose
    rw [natChoose_zero_right, natChoose_one_right m]
    omega

theorem natChoose_mul_choose_two {m v : Nat} (hv2 : 2 ≤ v) (hvm : v ≤ m) :
    natChoose m v * natChoose v 2 = natChoose m 2 * natChoose (m - 2) (v - 2) := by
  cases m with
  | zero => omega
  | succ m1 =>
    cases m1 with
    | zero => omega
    | succ m2 =>
      cases v with
      | zero => omega
      | succ v1 =>
        cases v1 with
        | zero => omega
        | succ v2 =>
          have h1 := natChoose_mul_succ (m2 + 1) (v2 + 1)
          have h2 := natChoose_mul_succ m2 v2
          have hv_c2 := natChoose_mul_succ (v2 + 1) 1
          rw [natChoose_one_right (v2 + 1)] at hv_c2
          have hm_c2 := natChoose_mul_succ (m2 + 1) 1
          rw [natChoose_one_right (m2 + 1)] at hm_c2
          -- Multiply LHS by 2: 2 * C(v2+2, 2) * C(m2+2, v2+2) = (v2+2)*(v2+1)*C(m2+2, v2+2)
          --   = (v2+1)*(m2+2)*C(m2+1, v2+1) = (m2+2)*(m2+1)*C(m2, v2) = 2 * C(m2+2, 2) * C(m2, v2)
          have h2eq : 2 * (natChoose (m2 + 2) (v2 + 2) * natChoose (v2 + 2) 2) =
              2 * (natChoose (m2 + 2) 2 * natChoose m2 v2) := by
            calc 2 * (natChoose (m2 + 2) (v2 + 2) * natChoose (v2 + 2) 2)
                = natChoose (m2 + 2) (v2 + 2) * (2 * natChoose (v2 + 2) 2) := by grind
              _ = natChoose (m2 + 2) (v2 + 2) * ((v2 + 2) * (v2 + 1)) := by rw [hv_c2]
              _ = (v2 + 1) * ((v2 + 2) * natChoose (m2 + 2) (v2 + 2)) := by grind
              _ = (v2 + 1) * ((m2 + 2) * natChoose (m2 + 1) (v2 + 1)) := by rw [h1]
              _ = (m2 + 2) * ((v2 + 1) * natChoose (m2 + 1) (v2 + 1)) := by grind
              _ = (m2 + 2) * ((m2 + 1) * natChoose m2 v2) := by rw [h2]
              _ = ((m2 + 2) * (m2 + 1)) * natChoose m2 v2 := by grind
              _ = (2 * natChoose (m2 + 2) 2) * natChoose m2 v2 := by rw [← hm_c2]
              _ = 2 * (natChoose (m2 + 2) 2 * natChoose m2 v2) := by grind
          exact Nat.eq_of_mul_eq_mul_left (by omega) h2eq

theorem natChoose_sum_pow2 : ∀ m : Nat, finSumNat (m + 1) (fun v => natChoose m v) = 2 ^ m
  | 0 => rfl
  | m + 1 => by
    have hb := int_binom_expand 1 (m + 1)
    have h1pow : ∀ k : Nat, (1 : Int) ^ k = 1 := by
      intro k; induction k with | zero => rfl | succ k' ih => rw [Int.pow_succ, ih]; rfl
    have hlhs : ((1 : Int) + 1) ^ (m + 1) = Int.ofNat (2 ^ (m + 1)) := by
      have h2 : (1 : Int) + 1 = Int.ofNat 2 := rfl
      rw [h2]
      have hp : ∀ k : Nat, (Int.ofNat 2) ^ k = Int.ofNat (2 ^ k) := by
        intro k; induction k with
        | zero => rfl
        | succ k' ih => rw [Int.pow_succ, ih, Nat.pow_succ]; rfl
      exact hp (m + 1)
    rw [hlhs] at hb
    have hrhs : finSumInt (m + 2) (fun k => Int.ofNat (natChoose (m + 1) k) * (1 : Int) ^ k) =
        Int.ofNat (finSumNat (m + 2) (fun k => natChoose (m + 1) k)) := by
      rw [ofNat_finSumNat]
      apply finSumInt_congr
      intro k _; rw [h1pow k, Int.mul_one]
    rw [hrhs] at hb
    exact Int.ofNat.inj hb.symm

/-! ### Surjection Addition Formula (`surjCount_add`) -/

def surjAddConv (a b m : Nat) : Nat :=
  finSumNat (m + 1) (fun i =>
    natChoose m i * finSumNat (m - i + 1) (fun j =>
      natChoose (m - i) j * surjCount a (m - j) * surjCount b (m - i)))

theorem surjCount_add (a : Nat) : ∀ (b m : Nat), surjCount (a + b) m = surjAddConv a b m
  | 0, m => by
    unfold surjAddConv
    rw [Nat.add_zero, finSumNat_succ m]
    have htop_m : natChoose m m * finSumNat (m - m + 1) (fun j =>
        natChoose (m - m) j * surjCount a (m - j) * surjCount 0 (m - m)) = surjCount a m * 1 := by
      simp [Nat.sub_self, natChoose_self, finSumNat, surjCount]
    rw [htop_m]
    have hz : finSumNat m (fun i =>
        natChoose m i * finSumNat (m - i + 1) (fun j =>
          natChoose (m - i) j * surjCount a (m - j) * surjCount 0 (m - i))) = 0 := by
      rw [finSumNat_congr (g := fun _ => 0)]
      · exact finSumNat_zero_fn m
      · intro i hi
        have hpos : ∃ t, m - i = t + 1 := ⟨m - i - 1, by omega⟩
        obtain ⟨t, ht⟩ := hpos
        rw [ht]
        have hs0 : surjCount 0 (t + 1) = 0 := rfl
        have hinner : finSumNat (t + 1 + 1) (fun j =>
            natChoose (t + 1) j * surjCount a (m - j) * surjCount 0 (t + 1)) = 0 := by
          rw [finSumNat_congr (g := fun _ => 0)]
          · exact finSumNat_zero_fn _
          · intro j _; rw [hs0, Nat.mul_zero]
        rw [hinner, Nat.mul_zero]
    rw [hz, Nat.zero_add, Nat.mul_one]
  | b + 1, 0 => by
    unfold surjAddConv
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp [finSumNat, surjCount]
  | b + 1, m' + 1 => by
    have ih1 := surjCount_add a b (m' + 1)
    have ih0 := surjCount_add a b m'
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    change (m' + 1) * (surjCount (a + b) (m' + 1) + surjCount (a + b) m') = surjAddConv a (b + 1) (m' + 1)
    rw [ih1, ih0]
    unfold surjAddConv
    -- Peel top term i = m' + 1 of RHS (vanishes because surjCount (b + 1) 0 = 0):
    conv => rhs; rw [finSumNat_succ (m' + 1)]
    have htop0 : natChoose (m' + 1) (m' + 1) *
        finSumNat (m' + 1 - (m' + 1) + 1) (fun j =>
          natChoose (m' + 1 - (m' + 1)) j * surjCount a (m' + 1 - j) * surjCount (b + 1) (m' + 1 - (m' + 1))) = 0 := by
      simp [Nat.sub_self, finSumNat, surjCount]
    rw [htop0, Nat.add_zero]
    -- Rewrite each i < m' + 1 on RHS using F(b + 1, (m' - i) + 1) and (m' + 1 - i)*C(m'+1, i) = (m'+1)*C(m', i):
    have hrhs_step : finSumNat (m' + 1) (fun i =>
        natChoose (m' + 1) i * finSumNat (m' + 1 - i + 1) (fun j =>
          natChoose (m' + 1 - i) j * surjCount a (m' + 1 - j) * surjCount (b + 1) (m' + 1 - i))) =
        (m' + 1) * finSumNat (m' + 1) (fun i =>
          natChoose m' i * finSumNat (m' + 1 - i + 1) (fun j =>
            natChoose (m' + 1 - i) j * surjCount a (m' + 1 - j) *
              (surjCount b (m' + 1 - i) + surjCount b (m' - i)))) := by
      rw [← finSumNat_mul_left]
      apply finSumNat_congr
      intro i hi
      have hmi : m' + 1 - i = (m' - i) + 1 := by omega
      have hfb : surjCount (b + 1) (m' + 1 - i) =
          (m' + 1 - i) * (surjCount b (m' + 1 - i) + surjCount b (m' - i)) := by
        conv => lhs; rw [hmi]; unfold surjCount
        rw [← hmi]
      have hpull : finSumNat (m' + 1 - i + 1) (fun j =>
          natChoose (m' + 1 - i) j * surjCount a (m' + 1 - j) * surjCount (b + 1) (m' + 1 - i)) =
          (m' + 1 - i) * finSumNat (m' + 1 - i + 1) (fun j =>
            natChoose (m' + 1 - i) j * surjCount a (m' + 1 - j) *
              (surjCount b (m' + 1 - i) + surjCount b (m' - i))) := by
        rw [← finSumNat_mul_left]
        apply finSumNat_congr
        intro j _
        rw [hfb]
        grind
      rw [hpull, ← Nat.mul_assoc, Nat.mul_comm (natChoose (m' + 1) i) (m' + 1 - i),
          natChoose_sub_mul m' i (by omega), Nat.mul_assoc]
    rw [hrhs_step]
    congr 1
    -- Split RHS inner sum into T1 (with F(b, m' + 1 - i)) and T2 (with F(b, m' - i)):
    let T1 : Nat := finSumNat (m' + 1) (fun i =>
      natChoose m' i * finSumNat (m' + 1 - i + 1) (fun j =>
        natChoose (m' + 1 - i) j * surjCount a (m' + 1 - j) * surjCount b (m' + 1 - i)))
    let T2 : Nat := finSumNat (m' + 1) (fun i =>
      natChoose m' i * finSumNat (m' + 1 - i + 1) (fun j =>
        natChoose (m' + 1 - i) j * surjCount a (m' + 1 - j) * surjCount b (m' - i)))
    have hsplit12 : finSumNat (m' + 1) (fun i =>
        natChoose m' i * finSumNat (m' + 1 - i + 1) (fun j =>
          natChoose (m' + 1 - i) j * surjCount a (m' + 1 - j) *
            (surjCount b (m' + 1 - i) + surjCount b (m' - i)))) = T1 + T2 := by
      dsimp only [T1, T2]
      rw [← finSumNat_add]
      apply finSumNat_congr
      intro i _
      rw [← Nat.mul_add, ← finSumNat_add]
      congr 1
      apply finSumNat_congr
      intro j _; grind
    rw [hsplit12]
    -- Split T2 via Pascal C((m' - i) + 1, j) into T2A (with F(a, m' + 1 - j)) + T2B (= S(a, b, m'))!
    let T2A : Nat := finSumNat (m' + 1) (fun i =>
      natChoose m' i * finSumNat (m' - i + 1) (fun j =>
        natChoose (m' - i) j * surjCount a (m' + 1 - j) * surjCount b (m' - i)))
    let T2B : Nat := finSumNat (m' + 1) (fun i =>
      natChoose m' i * finSumNat (m' - i + 1) (fun j =>
        natChoose (m' - i) j * surjCount a (m' - j) * surjCount b (m' - i)))
    have hT2_split : T2 = T2A + T2B := by
      dsimp only [T2, T2A, T2B]
      rw [← finSumNat_add]
      apply finSumNat_congr
      intro i hi
      rw [← Nat.mul_add]
      congr 1
      -- Inner sum of length (m' - i + 2):
      have hlen_eq : m' + 1 - i + 1 = (m' - i + 1) + 1 := by omega
      rw [hlen_eq]
      -- Peel j = 0 on LHS vs extend T2A (j in 0..m'-i) and T2B (shifted j' = j - 1 in 1..m'-i+1):
      have hA_pad : finSumNat (m' - i + 1) (fun j =>
          natChoose (m' - i) j * surjCount a (m' + 1 - j) * surjCount b (m' - i)) =
          finSumNat ((m' - i + 1) + 1) (fun j =>
            natChoose (m' - i) j * surjCount a (m' + 1 - j) * surjCount b (m' - i)) := by
        symm; rw [finSumNat_succ (m' - i + 1)]
        rw [natChoose_gt (m' - i) (m' - i + 1) (by omega), Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
      have hB_pad : finSumNat (m' - i + 1) (fun j' =>
          natChoose (m' - i) j' * surjCount a (m' - j') * surjCount b (m' - i)) =
          finSumNat ((m' - i + 1) + 1) (fun j =>
            if j == 0 then 0 else natChoose (m' - i) (j - 1) * surjCount a (m' + 1 - j) * surjCount b (m' - i)) := by
        symm; rw [finSumNat_succ_first (m' - i + 1)]
        simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add]
        apply finSumNat_congr
        intro j' _
        rw [nat_beq_false_of_ne (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
        have hs : m' + 1 - (j' + 1) = m' - j' := by omega
        rw [hs]
      rw [hA_pad, hB_pad, ← finSumNat_add]
      apply finSumNat_congr
      intro j _
      have hmi : m' + 1 - i = (m' - i) + 1 := by omega
      cases j with
      | zero =>
        simp [hmi, natChoose_zero_right]
      | succ j' =>
        rw [nat_beq_false_of_ne (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
        rw [hmi]
        change (natChoose (m' - i) j' + natChoose (m' - i) (j' + 1)) * surjCount a (m' + 1 - (j' + 1)) * surjCount b (m' - i) = _
        grind
    rw [hT2_split, ← Nat.add_assoc]
    congr 1
    -- Finally prove S(a, b, m' + 1) = T1 + T2A via Pascal C(m' + 1, i) = C(m', i) + C(m', i - 1)!
    dsimp only [T1, T2A]
    have hT1_pad : finSumNat (m' + 1) (fun i =>
        natChoose m' i * finSumNat (m' + 1 - i + 1) (fun j =>
          natChoose (m' + 1 - i) j * surjCount a (m' + 1 - j) * surjCount b (m' + 1 - i))) =
        finSumNat (m' + 2) (fun i =>
          natChoose m' i * finSumNat (m' + 1 - i + 1) (fun j =>
            natChoose (m' + 1 - i) j * surjCount a (m' + 1 - j) * surjCount b (m' + 1 - i))) := by
      symm; rw [finSumNat_succ (m' + 1)]
      rw [natChoose_gt m' (m' + 1) (by omega), Nat.zero_mul, Nat.add_zero]
    have hT2A_pad : finSumNat (m' + 1) (fun i =>
        natChoose m' i * finSumNat (m' - i + 1) (fun j =>
          natChoose (m' - i) j * surjCount a (m' + 1 - j) * surjCount b (m' - i))) =
        finSumNat (m' + 2) (fun i =>
          if i == 0 then 0 else
            natChoose m' (i - 1) * finSumNat (m' + 1 - i + 1) (fun j =>
              natChoose (m' + 1 - i) j * surjCount a (m' + 1 - j) * surjCount b (m' + 1 - i))) := by
      symm; rw [finSumNat_succ_first (m' + 1)]
      simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add]
      apply finSumNat_congr
      intro i _
      rw [nat_beq_false_of_ne (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      have hs : m' + 1 - (i + 1) = m' - i := by omega
      rw [hs]
    rw [hT1_pad, hT2A_pad, ← finSumNat_add]
    apply finSumNat_congr
    intro i _
    cases i with
    | zero =>
      simp [natChoose_zero_right]
    | succ i' =>
      rw [nat_beq_false_of_ne (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      change (natChoose m' i' + natChoose m' (i' + 1)) * _ = _
      grind

/-! ### Freshman's Dream Binomial Congruences Modulo 2 and Modulo 4 -/

theorem polyCoeff_one_plus_X_pow : ∀ (m k : Nat),
    polyCoeff (polyPow [1, 1] m) k = Int.ofNat (natChoose m k)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | m + 1, k => by
    rw [polyPow_succ [1, 1] m, polyCoeff_mul_linear 1 1 _ k, Int.one_mul, Int.one_mul]
    cases k with
    | zero =>
      simp [polyCoeff_one_plus_X_pow m 0, natChoose_zero_right]
    | succ k' =>
      rw [nat_beq_false_of_ne (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
                 polyCoeff_one_plus_X_pow m (k' + 1), polyCoeff_one_plus_X_pow m k']
      change Int.ofNat (natChoose m (k' + 1)) + Int.ofNat (natChoose m k') =
             Int.ofNat (natChoose m k' + natChoose m (k' + 1))
      rw [← int_ofNat_add]
      congr 1
      omega

theorem polyMul_monom (c1 c2 : Int) (m1 m2 : Nat) :
    PolyEq (polyMul (polyMonom c1 m1) (polyMonom c2 m2)) (polyMonom (c1 * c2) (m1 + m2)) := by
  intro k
  rw [polyMul_monom_coeff, polyCoeff_monom, polyCoeff_monom]
  by_cases hle : m1 ≤ k
  · simp only [hle, ↓reduceIte]
    by_cases heq : k - m1 = m2
    · have hk : k = m1 + m2 := by omega
      rw [ite_true heq, ite_true hk]
    · have hk : k ≠ m1 + m2 := by omega
      rw [ite_false heq, Int.mul_zero, ite_false hk]
  · have hk : k ≠ m1 + m2 := by omega
    simp [hle, hk]

theorem one_plus_X_pow_two_pow_mod2 : ∀ r : Nat,
    PolyModEq 2 (polyPow [1, 1] (2 ^ r)) (polyAdd [1] (polyMonom 1 (2 ^ r)))
  | 0 => by
    intro k
    have h1 : polyPow [1, 1] 1 = polyMul [1, 1] [1] := rfl
    have heq : PolyEq (polyPow [1, 1] 1) (polyAdd [1] (polyMonom 1 1)) := polyEq_of_trim_eq rfl
    change Int.ofNat 2 ∣ (polyCoeff (polyPow [1, 1] 1) k - polyCoeff (polyAdd [1] (polyMonom 1 1)) k)
    rw [heq k, Int.sub_self]
    exact ⟨0, rfl⟩
  | r + 1 => by
    have ih := one_plus_X_pow_two_pow_mod2 r
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
    have hmul_pow : ∀ (P : IntPoly) (a b : Nat), PolyEq (polyPow P (a + b)) (polyMul (polyPow P a) (polyPow P b)) := by
      intro P a b
      induction a with
      | zero =>
        rw [Nat.zero_add]
        intro k
        change polyCoeff (polyPow P b) k = polyCoeff (polyMul [1] (polyPow P b)) k
        rw [polyMul_const_left 1 _ k, polyCoeff_scale, Int.one_mul]
      | succ a' iha =>
        rw [Nat.succ_add, polyPow_succ, polyPow_succ]
        apply PolyEq.trans (PolyEq.mul_right P iha)
        exact PolyEq.symm (polyMul_assoc P _ _)
    have h1 : PolyModEq 2 (polyPow [1, 1] (2 ^ (r + 1)))
        (polyMul (polyAdd [1] (polyMonom 1 (2 ^ r))) (polyAdd [1] (polyMonom 1 (2 ^ r)))) := by
      intro k
      rw [hpow, hmul_pow [1, 1] (2 ^ r) (2 ^ r) k]
      exact (PolyModEq.mul ih ih) k
    apply PolyModEq.trans h1
    intro k
    rw [polyMul_add _ _ _ k, polyCoeff_add,
        polyAdd_mul _ _ _ k, polyCoeff_add,
        polyAdd_mul _ _ _ k, polyCoeff_add,
        polyMul_const_left 1 _ k, polyCoeff_scale, Int.one_mul,
        polyMul_comm (polyMonom 1 (2 ^ r)) [1] k, polyMul_const_left 1 _ k, polyCoeff_scale, Int.one_mul,
        polyMul_monom 1 1 (2 ^ r) (2 ^ r) k, Int.one_mul, ← hpow,
        polyCoeff_add, polyCoeff_singleton, polyCoeff_monom, polyCoeff_monom]
    refine ⟨if k = 2 ^ r then 1 else 0, ?_⟩
    by_cases hk : k = 2 ^ r <;> simp [hk] <;> omega

theorem one_plus_X_pow_two_pow_mod4 : ∀ r : Nat, 1 ≤ r →
    PolyModEq 4 (polyPow [1, 1] (2 ^ r))
      (polyAdd [1] (polyAdd (polyMonom 2 (2 ^ (r - 1))) (polyMonom 1 (2 ^ r))))
  | 0, h => by omega
  | 1, _ => by
    have heq : PolyEq (polyPow [1, 1] 2) (polyAdd [1] (polyAdd (polyMonom 2 1) (polyMonom 1 2))) :=
      polyEq_of_trim_eq rfl
    intro k
    change Int.ofNat 4 ∣ (polyCoeff (polyPow [1, 1] 2) k - polyCoeff (polyAdd [1] (polyAdd (polyMonom 2 1) (polyMonom 1 2))) k)
    rw [heq k, Int.sub_self]
    exact ⟨0, rfl⟩
  | r + 2, _ => by
    have ih := one_plus_X_pow_two_pow_mod4 (r + 1) (by omega)
    let H := 2 ^ r
    let N := 2 ^ (r + 1)
    have hN : N = H + H := by dsimp [N, H]; rw [Nat.pow_succ]; omega
    have h2N : 2 ^ (r + 2) = N + N := by dsimp [N]; rw [Nat.pow_succ]; omega
    have hmul_pow : ∀ (P : IntPoly) (a b : Nat), PolyEq (polyPow P (a + b)) (polyMul (polyPow P a) (polyPow P b)) := by
      intro P a b
      induction a with
      | zero =>
        rw [Nat.zero_add]; intro k
        change polyCoeff (polyPow P b) k = polyCoeff (polyMul [1] (polyPow P b)) k
        rw [polyMul_const_left 1 _ k, polyCoeff_scale, Int.one_mul]
      | succ a' iha =>
        rw [Nat.succ_add, polyPow_succ, polyPow_succ]
        exact PolyEq.trans (PolyEq.mul_right P iha) (PolyEq.symm (polyMul_assoc P _ _))
    let M := polyAdd [1] (polyAdd (polyMonom 2 H) (polyMonom 1 N))
    have h1 : PolyModEq 4 (polyPow [1, 1] (2 ^ (r + 2))) (polyMul M M) := by
      intro k
      rw [h2N, hmul_pow [1, 1] N N k]
      change Int.ofNat 4 ∣ _
      exact (PolyModEq.mul ih ih) k
    apply PolyModEq.trans h1
    -- Compute (polyMul M M)_k directly via linearity:
    -- M_i = (if i = 0 then 1 else 0) + (if i = H then 2 else 0) + (if i = N then 1 else 0)
    intro k
    have hM_eq : PolyEq M (polyAdd (polyMonom 1 0) (polyAdd (polyMonom 2 H) (polyMonom 1 N))) := by
      intro idx; dsimp [M, polyMonom]
    have hMM : polyCoeff (polyMul M M) k =
        (if k = 0 then 1 else 0) +
        (if k = H then 4 else 0) +
        (if k = N then 6 else 0) +
        (if k = H + N then 4 else 0) +
        (if k = N + N then 1 else 0) := by
      -- Expand M * M using distributivity & polyMul_monom!
      rw [PolyEq.mul_left M hM_eq k, PolyEq.mul_right _ hM_eq k]
      rw [polyAdd_mul _ _ _ k, polyCoeff_add, polyAdd_mul _ _ _ k, polyCoeff_add]
      rw [polyMul_add _ _ _ k, polyCoeff_add, polyMul_add _ _ _ k, polyCoeff_add,
          polyMul_add _ _ _ k, polyCoeff_add, polyMul_add _ _ _ k, polyCoeff_add,
          polyMul_add _ _ _ k, polyCoeff_add, polyMul_add _ _ _ k, polyCoeff_add]
      rw [polyMul_monom 1 1 0 0 k, polyMul_monom 1 2 0 H k, polyMul_monom 1 1 0 N k,
          polyMul_monom 2 1 H 0 k, polyMul_monom 2 2 H H k, polyMul_monom 2 1 H N k,
          polyMul_monom 1 1 N 0 k, polyMul_monom 1 2 N H k, polyMul_monom 1 1 N N k]
      simp only [polyCoeff_monom, Nat.zero_add, Nat.add_zero]
      rw [← hN, show N + H = H + N by omega]
      by_cases h0 : k = 0 <;> by_cases hH : k = H <;> by_cases hNk : k = N <;>
        by_cases hHN : k = H + N <;> by_cases hNN : k = N + N <;>
        simp [h0, hH, hNk, hHN, hNN] <;> omega
    rw [hMM]
    simp only [polyCoeff_add, polyCoeff_singleton, polyCoeff_monom]
    change Int.ofNat 4 ∣
      (((if k = 0 then 1 else 0) + (if k = H then 4 else 0) + (if k = N then 6 else 0) +
        (if k = H + N then 4 else 0) + (if k = N + N then 1 else 0)) -
       ((if k = 0 then 1 else 0) + ((if k = N then 2 else 0) + (if k = 2 ^ (r + 2) then 1 else 0))))
    rw [h2N]
    refine ⟨(if k = H then 1 else 0) + (if k = N then 1 else 0) + (if k = H + N then 1 else 0), ?_⟩
    by_cases hH : k = H <;> by_cases hNk : k = N <;> by_cases hHN : k = H + N <;>
      simp [hH, hNk, hHN] <;> omega

/-- Corollary: `C(2^r + t, v) ≡ C(t, v) + C(t, v - 2^r) (mod 2)` for `v < 2^r` gives `C(2^r + t, v) ≡ C(t, v) (mod 2)`. -/
theorem choose_two_pow_add_mod2 (r t v : Nat) (hv : v < 2 ^ r) :
    Int.ofNat 2 ∣ (Int.ofNat (natChoose (2 ^ r + t) v) - Int.ofNat (natChoose t v)) := by
  have hmul_pow : PolyEq (polyPow [1, 1] (2 ^ r + t))
      (polyMul (polyPow [1, 1] (2 ^ r)) (polyPow [1, 1] t)) := by
    induction (2 ^ r) with
    | zero =>
      rw [Nat.zero_add]; intro k
      change polyCoeff (polyPow [1, 1] t) k = polyCoeff (polyMul [1] (polyPow [1, 1] t)) k
      rw [polyMul_const_left 1 _ k, polyCoeff_scale, Int.one_mul]
    | succ a' iha =>
      rw [Nat.succ_add, polyPow_succ, polyPow_succ]
      exact PolyEq.trans (PolyEq.mul_right [1, 1] iha) (PolyEq.symm (polyMul_assoc [1, 1] _ _))
  have hm := PolyModEq.mul (one_plus_X_pow_two_pow_mod2 r) (PolyModEq.refl 2 (polyPow [1, 1] t)) v
  rw [← hmul_pow v, polyCoeff_one_plus_X_pow (2 ^ r + t) v,
      polyAdd_mul [1] (polyMonom 1 (2 ^ r)) (polyPow [1, 1] t) v, polyCoeff_add,
      polyMul_const_left 1 _ v, polyCoeff_scale, Int.one_mul,
      polyMul_monom_coeff 1 (2 ^ r) _ v,
      polyCoeff_one_plus_X_pow t v] at hm
  have hnot : ¬ (2 ^ r ≤ v) := by omega
  simp only [hnot, ↓reduceIte, Int.add_zero] at hm
  exact hm

/-- Corollary: for `r ≥ 1` and `v < 2^r`,
    `C(2^r + t, v) ≡ C(t, v) + 2 * (if 2^(r-1) ≤ v then C(t, v - 2^(r-1)) else 0) (mod 4)`. -/
theorem choose_two_pow_add_mod4 {r : Nat} (hr : 1 ≤ r) (t v : Nat) (hv : v < 2 ^ r) :
    Int.ofNat 4 ∣
      (Int.ofNat (natChoose (2 ^ r + t) v) -
       (Int.ofNat (natChoose t v) +
        2 * (if 2 ^ (r - 1) ≤ v then Int.ofNat (natChoose t (v - 2 ^ (r - 1))) else 0))) := by
  have hmul_pow : PolyEq (polyPow [1, 1] (2 ^ r + t))
      (polyMul (polyPow [1, 1] (2 ^ r)) (polyPow [1, 1] t)) := by
    induction (2 ^ r) with
    | zero =>
      rw [Nat.zero_add]; intro k
      change polyCoeff (polyPow [1, 1] t) k = polyCoeff (polyMul [1] (polyPow [1, 1] t)) k
      rw [polyMul_const_left 1 _ k, polyCoeff_scale, Int.one_mul]
    | succ a' iha =>
      rw [Nat.succ_add, polyPow_succ, polyPow_succ]
      exact PolyEq.trans (PolyEq.mul_right [1, 1] iha) (PolyEq.symm (polyMul_assoc [1, 1] _ _))
  have hm := PolyModEq.mul (one_plus_X_pow_two_pow_mod4 r hr) (PolyModEq.refl 4 (polyPow [1, 1] t)) v
  rw [← hmul_pow v, polyCoeff_one_plus_X_pow (2 ^ r + t) v,
      polyAdd_mul _ _ (polyPow [1, 1] t) v, polyCoeff_add,
      polyAdd_mul _ _ (polyPow [1, 1] t) v, polyCoeff_add,
      polyMul_const_left 1 _ v, polyCoeff_scale, Int.one_mul,
      polyMul_monom_coeff 2 (2 ^ (r - 1)) _ v,
      polyMul_monom_coeff 1 (2 ^ r) _ v,
      polyCoeff_one_plus_X_pow t v] at hm
  have hnot : ¬ (2 ^ r ≤ v) := by omega
  simp only [hnot, ↓reduceIte, Int.add_zero] at hm
  by_cases hle : 2 ^ (r - 1) ≤ v
  · simp only [hle, ↓reduceIte, polyCoeff_one_plus_X_pow t (v - 2 ^ (r - 1))] at hm ⊢
    exact hm
  · simp only [hle, ↓reduceIte, Int.mul_zero] at hm ⊢
    exact hm

/-! ### Exact 2-Adic Valuation and Mod-4 Law for `F(2^r, m)` -/

def cSpec (r m : Nat) : Int :=
  if r == 1 then
    if m == 1 then 1 else -1
  else
    if m ≤ 2 ^ (r - 1) then 1
    else if 2 ^ r - 1 ≤ m then 1
    else -1

def chiSpec (r u : Nat) : Int :=
  if 2 ^ (r - 1) < u ∧ u ≤ 2 ^ r - 2 then 1 else 0

theorem cSpec_eq_one_sub_two_chi {r u : Nat} (hr2 : 2 ≤ r) (hu1 : 1 ≤ u) (huN : u ≤ 2 ^ r) :
    cSpec r u = 1 - 2 * chiSpec r u := by
  unfold cSpec chiSpec
  rw [nat_beq_false_of_ne (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : u ≤ 2 ^ (r - 1)
  · have hnot : ¬ (2 ^ (r - 1) < u ∧ u ≤ 2 ^ r - 2) := by omega
    simp [h1, hnot]
  · by_cases h2 : 2 ^ r - 1 ≤ u
    · have hnot : ¬ (2 ^ (r - 1) < u ∧ u ≤ 2 ^ r - 2) := by omega
      simp [h1, h2, hnot]
    · have htrue : 2 ^ (r - 1) < u ∧ u ≤ 2 ^ r - 2 := by omega
      simp [h1, h2, htrue]

theorem pow2_ge_two_mul {r : Nat} (hr : 1 ≤ r) : 2 ^ r = 2 * 2 ^ (r - 1) := by
  cases r with
  | zero => omega
  | succ r' =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.pow_succ]
    omega

theorem pow2_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k' ih => rw [Nat.pow_succ]; omega

theorem int_pow2_dvd_eight {k : Nat} (hk : 3 ≤ k) : Int.ofNat 8 ∣ Int.ofNat (2 ^ k) := by
  have hex : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
  obtain ⟨t, rfl⟩ := hex
  have hp : 2 ^ (t + 3) = 8 * (2 ^ t) := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    omega
  rw [hp]
  exact ⟨Int.ofNat (2 ^ t), rfl⟩

theorem int_pow2_dvd_four {k : Nat} (hk : 2 ≤ k) : Int.ofNat 4 ∣ Int.ofNat (2 ^ k) := by
  have hex : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
  obtain ⟨t, rfl⟩ := hex
  have hp : 2 ^ (t + 2) = 4 * (2 ^ t) := by
    rw [Nat.pow_succ, Nat.pow_succ]; omega
  rw [hp]; exact ⟨Int.ofNat (2 ^ t), rfl⟩

theorem int_pow2_dvd_two {k : Nat} (hk : 1 ≤ k) : Int.ofNat 2 ∣ Int.ofNat (2 ^ k) := by
  have hex : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  obtain ⟨t, rfl⟩ := hex
  rw [Nat.pow_succ]
  exact ⟨Int.ofNat (2 ^ t), by simp only [Int.ofNat_eq_natCast]; push_cast; grind⟩

/-- Any symmetric integer sum `∑_{v=0}^M f(v)` with `f(M - v) = f(v)` and `2 ∣ f(M / 2)` (when `M` is even) is even! -/
theorem symm_finSumInt_even (M : Nat) (f : Nat → Int)
    (hsym : ∀ v, v ≤ M → f (M - v) = f v)
    (hmid : ∀ h, M = 2 * h → Int.ofNat 2 ∣ f h) :
    Int.ofNat 2 ∣ finSumInt (M + 1) f := by
  -- Split into v < (M + 1) / 2, optional middle v = M / 2, and v > M / 2:
  -- Even simpler: 2 * sum f = sum (f(v) + f(M - v))? Wait: dividing by 2 needs split!
  -- Split finSumInt (M + 1) f into low (v < (M + 1)/2), mid, and high:
  let H := (M + 1) / 2
  have hdecomp : finSumInt (M + 1) f =
      finSumInt (M + 1) (fun v => if v < H then 2 * f v else if 2 * v = M then f v else 0) := by
    -- Pair v > M - H with M - v < H!
    have hlow_high : finSumInt (M + 1) f =
        finSumInt (M + 1) (fun v => if v < H then f v else 0) +
        finSumInt (M + 1) (fun v => if 2 * v = M then f v else 0) +
        finSumInt (M + 1) (fun v => if H ≤ v ∧ 2 * v ≠ M then f v else 0) := by
      rw [← finSumInt_add, ← finSumInt_add]
      apply finSumInt_congr
      intro v hv
      by_cases h1 : v < H
      · have hn2 : ¬ (2 * v = M) := by dsimp [H] at h1; omega
        have hn3 : ¬ (H ≤ v ∧ 2 * v ≠ M) := by omega
        rw [ite_true h1, ite_false hn2, ite_false hn3]
        omega
      · by_cases h2 : 2 * v = M
        · have hn3 : ¬ (H ≤ v ∧ 2 * v ≠ M) := by omega
          rw [ite_false h1, ite_true h2, ite_false hn3]
          omega
        · have h3 : H ≤ v ∧ 2 * v ≠ M := by omega
          rw [ite_false h1, ite_false h2, ite_true h3]
          omega
    have hrev_high : finSumInt (M + 1) (fun v => if H ≤ v ∧ 2 * v ≠ M then f v else 0) =
        finSumInt (M + 1) (fun v => if v < H then f v else 0) := by
      conv => lhs; rw [finSumInt_rev (M + 1)]
      apply finSumInt_congr
      intro v hv
      simp only [Nat.add_sub_cancel]
      by_cases hlt : v < H
      · have hcond : H ≤ M - v ∧ 2 * (M - v) ≠ M := by dsimp [H] at hlt ⊢; omega
        rw [ite_true hcond, ite_true hlt, hsym v (by omega)]
      · have hnot : ¬ (H ≤ M - v ∧ 2 * (M - v) ≠ M) := by dsimp [H] at hlt ⊢; omega
        rw [ite_false hnot, ite_false hlt]
    rw [hlow_high, hrev_high, ← finSumInt_add, ← finSumInt_add]
    apply finSumInt_congr
    intro v hv
    by_cases h1 : v < H
    · have hn2 : ¬ (2 * v = M) := by dsimp [H] at h1; omega
      rw [ite_true h1, ite_true h1]; omega
    · rw [ite_false h1, ite_false h1]; omega
  rw [hdecomp]
  apply finSumInt_dvd
  intro v _
  by_cases h1 : v < H
  · simp only [h1, ↓reduceIte]
    exact ⟨f v, rfl⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 2 * v = M
    · simp only [h2, ↓reduceIte]
      exact hmid v h2.symm
    · simp [h2]

theorem central_binom_even (h : Nat) (hh : 1 ≤ h) : 2 ∣ natChoose (2 * h) h := by
  cases h with
  | zero => omega
  | succ h' =>
    have heq := natChoose_mul_succ (2 * h' + 1) h'
    have h2 : 2 * (h' + 1) = (2 * h' + 1) + 1 := by omega
    rw [← h2] at heq
    -- (h' + 1) * C(2h, h) = 2h * C(2h - 1, h - 1)? Wait:
    -- heq : (h' + 1) * C(2*(h'+1), h'+1) = 2*(h'+1) * C(2*h'+1, h')
    have hrw : (2 * h' + 1 + 1) * natChoose (2 * h' + 1) h' =
        (h' + 1) * (2 * natChoose (2 * h' + 1) h') := by grind
    rw [h2] at heq
    rw [hrw] at heq
    have hcancel := Nat.eq_of_mul_eq_mul_left (by omega) heq
    exact ⟨natChoose (2 * h' + 1) h', hcancel⟩

/-- Sub-lemma 1 (`B0_mod8`): for `r ≥ 2`, `N = 2^r`, and `1 ≤ m ≤ 2N`,
    `∑_{v=max(1, m-N)}^{min(N, m-1)} C(m, v) ≡ 0 (m=1), 2 (m=2 or N+2 ≤ m ≤ N+H), 6 (otherwise) (mod 8)`. -/
theorem slice_B0_mod8 {r m : Nat} (hr2 : 2 ≤ r) (hm1 : 1 ≤ m) (hm2N : m ≤ 2 * (2 ^ r)) :
    let N := 2 ^ r
    let H := 2 ^ (r - 1)
    let B0 := finSumInt (m + 1) (fun v =>
      if (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m) then Int.ofNat (natChoose m v) else 0)
    let exp0 : Int :=
      if m == 1 then 0
      else if (m == 2 ∨ (N + 2 ≤ m ∧ m ≤ N + H)) then 2
      else 6
    Int.ofNat 8 ∣ (B0 - exp0) := by
  intro N H B0 exp0
  have hm2N' : m ≤ 2 * N := hm2N
  have hNH : N = 2 * H := pow2_ge_two_mul (by omega)
  have hH_ge2 : 2 ≤ H := by
    have hex : ∃ t, r - 1 = t + 1 := ⟨r - 2, by omega⟩
    obtain ⟨t, ht⟩ := hex
    dsimp [H]; rw [ht, Nat.pow_succ]; have := pow2_pos t; omega
  by_cases hm_le_N : m ≤ N
  · -- When 1 <= m <= N: condition reduces to 1 <= v <= m - 1, so B0 = 2^m - 2 (for m >= 2) and 0 (for m = 1)!
    by_cases hm_eq1 : m = 1
    · subst hm_eq1
      have hB0 : B0 = 0 := by
        dsimp [B0]; rw [finSumInt_congr (g := fun _ => 0)]
        · exact finSumInt_zero_fn 2
        · intro v _
          have hnot : ¬ (1 ≤ v ∧ 1 ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ 1) := by omega
          exact ite_false hnot
      have hexp : exp0 = 0 := rfl
      rw [hB0, hexp]; exact ⟨0, rfl⟩
    · have hB0_eq : B0 = Int.ofNat (2 ^ m) - 2 := by
        have hfull := congrArg Int.ofNat (natChoose_sum_pow2 m)
        rw [ofNat_finSumNat] at hfull
        -- Peel v = m and v = 0!
        have hsplit : finSumInt (m + 1) (fun v => Int.ofNat (natChoose m v)) = B0 + 2 := by
          dsimp [B0]
          have h1 : (2 : Int) = finSumInt (m + 1) (fun v => if v == 0 ∨ v == m then (1 : Int) else 0) := by
            cases m with
            | zero => omega
            | succ m' =>
              rw [finSumInt_succ (m' + 1)]
              rw [ite_true (Or.inr (beq_self_eq_true (m' + 1)))]
              rw [finSumInt_succ_first m']
              rw [ite_true (Or.inl (beq_self_eq_true 0))]
              have hmid0' : finSumInt m' (fun i => if (i + 1 == 0) = true ∨ (i + 1 == m' + 1) = true then (1 : Int) else 0) = 0 := by
                rw [finSumInt_congr (g := fun _ => 0)]
                · exact finSumInt_zero_fn m'
                · intro i hi
                  have hn_or : ¬ ((i + 1 == 0) = true ∨ (i + 1 == m' + 1) = true) := by
                    rw [nat_beq_false_of_ne (by omega), nat_beq_false_of_ne (by omega)]
                    rintro (h | h) <;> cases h
                  exact ite_false hn_or
              rw [hmid0']; omega
          rw [h1, ← finSumInt_add]
          apply finSumInt_congr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0
            have hnot0 : ¬ (1 ≤ 0 ∧ m ≤ N + 0 ∧ 0 ≤ N ∧ 0 + 1 ≤ m) := by omega
            rw [ite_false hnot0, ite_true (Or.inl (beq_self_eq_true 0)), natChoose_zero_right]
            rfl
          · by_cases hvm : v = m
            · subst hvm
              have hnot : ¬ (1 ≤ v ∧ v ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ v) := by omega
              rw [ite_false hnot, ite_true (Or.inr (beq_self_eq_true v)), natChoose_self]
              rfl
            · have hcond : 1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m := by omega
              have hnor : ¬ ((v == 0) = true ∨ (v == m) = true) := by
                rw [nat_beq_false_of_ne hv0, nat_beq_false_of_ne hvm]
                rintro (h | h) <;> cases h
              rw [ite_true hcond, ite_false hnor, Int.add_zero]
        omega
      rw [hB0_eq]
      by_cases hm_eq2 : m = 2
      · subst hm_eq2
        have hexp : exp0 = 2 := rfl
        rw [hexp]; exact ⟨0, rfl⟩
      · have hm_ge3 : 3 ≤ m := by omega
        have hexp : exp0 = 6 := by
          dsimp [exp0]
          rw [ite_false (by rw [nat_beq_false_of_ne hm_eq1]; intro h; cases h)]
          have hnot : ¬ ((m == 2) = true ∨ (N + 2 ≤ m ∧ m ≤ N + H)) := by
            rw [nat_beq_false_of_ne hm_eq2]
            rintro (h | ⟨_, _⟩)
            · cases h
            · omega
          exact ite_false hnot
        rw [hexp]
        obtain ⟨u, hu⟩ := int_pow2_dvd_eight hm_ge3
        exact ⟨u - 1, by rw [hu]; grind⟩
  · -- When N + 1 <= m <= 2N: write m = N + t with 1 <= t <= N!
    let t := m - N
    have ht1 : 1 ≤ t := by dsimp [t]; omega
    have htN : t ≤ N := by dsimp [t]; omega
    have hm_eq : m = N + t := by dsimp [t]; omega
    -- Missing terms from full sum 2^m are 0 <= v < t and N < v <= N + t (which equal 0 <= m - v < t by symmetry!)
    have hB0_tails : B0 = Int.ofNat (2 ^ m) - 2 * finSumInt t (fun v => Int.ofNat (natChoose m v)) := by
      have hfull := congrArg Int.ofNat (natChoose_sum_pow2 m)
      rw [ofNat_finSumNat] at hfull
      -- Show full sum = low_tail + B0 + high_tail, and high_tail = low_tail!
      have hdecomp : finSumInt (m + 1) (fun v => Int.ofNat (natChoose m v)) =
          finSumInt (m + 1) (fun v => if v < t then Int.ofNat (natChoose m v) else 0) +
          B0 +
          finSumInt (m + 1) (fun v => if N < v then Int.ofNat (natChoose m v) else 0) := by
        dsimp [B0]
        rw [← finSumInt_add, ← finSumInt_add]
        apply finSumInt_congr
        intro v hv
        by_cases h1 : v < t
        · have hn2 : ¬ (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m) := by omega
          have hn3 : ¬ (N < v) := by omega
          rw [ite_true h1, ite_false hn2, ite_false hn3]; omega
        · by_cases h3 : N < v
          · have hn2 : ¬ (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m) := by omega
            rw [ite_false h1, ite_false hn2, ite_true h3]; omega
          · have h2 : 1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m := by omega
            rw [ite_false h1, ite_true h2, ite_false h3]; omega
      have hhigh_eq_low : finSumInt (m + 1) (fun v => if N < v then Int.ofNat (natChoose m v) else 0) =
          finSumInt (m + 1) (fun v => if v < t then Int.ofNat (natChoose m v) else 0) := by
        conv => lhs; rw [finSumInt_rev (m + 1)]
        apply finSumInt_congr
        intro v hv
        simp only [Nat.add_sub_cancel]
        by_cases hlt : v < t
        · have hgt : N < m - v := by omega
          rw [ite_true hgt, ite_true hlt, natChoose_symm m v (by omega)]
        · have hngt : ¬ (N < m - v) := by omega
          rw [ite_false hngt, ite_false hlt]
      have hlow_trunc : finSumInt (m + 1) (fun v => if v < t then Int.ofNat (natChoose m v) else 0) =
          finSumInt t (fun v => Int.ofNat (natChoose m v)) := by
        have hpad : ∀ k : Nat, t ≤ k →
            finSumInt k (fun v => if v < t then Int.ofNat (natChoose m v) else 0) =
            finSumInt t (fun v => Int.ofNat (natChoose m v)) := by
          intro k hk
          induction k with
          | zero =>
            have ht0 : t = 0 := by omega
            rw [ht0]; rfl
          | succ k' ihk =>
            by_cases heq : t = k' + 1
            · rw [← heq]
              apply finSumInt_congr; intro v hv; exact ite_true hv
            · rw [finSumInt_succ k', ihk (by omega)]
              have hnot : ¬ (k' < t) := by omega
              rw [ite_false hnot, Int.add_zero]
        exact hpad (m + 1) (by omega)
      rw [hdecomp, hhigh_eq_low, hlow_trunc] at hfull
      omega
    -- Now reduce finSumInt t (C(N + t, v)) modulo 4 using choose_two_pow_add_mod4!
    have htail_mod4 : Int.ofNat 4 ∣
        (finSumInt t (fun v => Int.ofNat (natChoose m v)) -
         (finSumInt t (fun v => Int.ofNat (natChoose t v)) +
          2 * finSumInt t (fun v => if H ≤ v then Int.ofNat (natChoose t (v - H)) else 0))) := by
      rw [← finSumInt_mul_left, ← finSumInt_add]
      have hsub : ∀ L (f g : Nat → Int), finSumInt L f - finSumInt L g = finSumInt L (fun v => f v - g v) := by
        intro L f g; induction L with | zero => rfl | succ L' ih => rw [finSumInt_succ, finSumInt_succ, finSumInt_succ, ← ih]; omega
      rw [hsub]
      apply finSumInt_dvd
      intro v hv
      rw [hm_eq]
      exact choose_two_pow_add_mod4 (r := r) (by omega) t v (by omega)
    have hsum_t : finSumInt t (fun v => Int.ofNat (natChoose t v)) = Int.ofNat (2 ^ t) - 1 := by
      have hfull := congrArg Int.ofNat (natChoose_sum_pow2 t)
      rw [ofNat_finSumNat, finSumInt_succ t, natChoose_self t] at hfull
      simp only [Int.ofNat_eq_natCast] at hfull ⊢
      omega
    obtain ⟨u8, hu8⟩ := int_pow2_dvd_eight (k := m) (by omega)
    obtain ⟨u4, hu4⟩ := htail_mod4
    -- Note 2 * (4 * u4) = 8 * u4!
    by_cases ht_eq1 : t = 1
    · -- m = N + 1: exp0 = 6, sum_t = 1, H-sum = 0 -> B0 ≡ 0 - 2 * 1 = -2 ≡ 6 (mod 8)
      have hm_ne1 : m ≠ 1 := by omega
      have hm_ne2 : m ≠ 2 := by omega
      have hexp : exp0 = 6 := by
        dsimp [exp0]
        rw [ite_false (by rw [nat_beq_false_of_ne hm_ne1]; intro h; cases h)]
        have hnot : ¬ ((m == 2) = true ∨ (N + 2 ≤ m ∧ m ≤ N + H)) := by
          rw [nat_beq_false_of_ne hm_ne2]
          rintro (h | ⟨_, _⟩)
          · cases h
          · omega
        exact ite_false hnot
      have hH0 : finSumInt t (fun v => if H ≤ v then Int.ofNat (natChoose t (v - H)) else 0) = 0 := by
        rw [ht_eq1, finSumInt_succ 0, finSumInt, Int.zero_add, ite_false (by omega : ¬ (H ≤ 0))]
      have hsum_t1 : finSumInt t (fun v => Int.ofNat (natChoose t v)) = 1 := by
        rw [hsum_t, ht_eq1]; rfl
      rw [hB0_tails, hexp, hu8]
      rw [hsum_t1, hH0] at hu4
      refine ⟨u8 - u4 - 1, ?_⟩
      simp only [Int.ofNat_eq_natCast] at hu4 ⊢
      omega
    · by_cases ht_le_H : t ≤ H
      · -- N + 2 <= m <= N + H: exp0 = 2, 4 | 2^t, H-sum = 0 -> B0 ≡ -2*(0 - 1) = 2 (mod 8)
        have hm_ne1 : m ≠ 1 := by omega
        have hexp : exp0 = 2 := by
          dsimp [exp0]
          rw [ite_false (by rw [nat_beq_false_of_ne hm_ne1]; intro h; cases h)]
          have htr : (m == 2) = true ∨ (N + 2 ≤ m ∧ m ≤ N + H) := Or.inr ⟨by omega, by omega⟩
          exact ite_true htr
        have hH0 : finSumInt t (fun v => if H ≤ v then Int.ofNat (natChoose t (v - H)) else 0) = 0 := by
          rw [finSumInt_congr (g := fun _ => 0)]
          · exact finSumInt_zero_fn t
          · intro v hv
            have hnotv : ¬ (H ≤ v) := by omega
            exact ite_false hnotv
        obtain ⟨ut, hut⟩ := int_pow2_dvd_four (k := t) (by omega)
        rw [hB0_tails, hexp, hu8]
        rw [hsum_t, hut, hH0] at hu4
        refine ⟨u8 - u4 - ut, ?_⟩
        simp only [Int.ofNat_eq_natCast] at hu4 ⊢
        omega
      · -- N + H + 1 <= m <= 2N: t = H + s with 1 <= s <= H!
        have hm_ne1 : m ≠ 1 := by omega
        have hm_ne2 : m ≠ 2 := by omega
        have hexp : exp0 = 6 := by
          dsimp [exp0]
          rw [ite_false (by rw [nat_beq_false_of_ne hm_ne1]; intro h; cases h)]
          have hnot : ¬ ((m == 2) = true ∨ (N + 2 ≤ m ∧ m ≤ N + H)) := by
            rw [nat_beq_false_of_ne hm_ne2]
            rintro (h | ⟨_, _⟩)
            · cases h
            · omega
          exact ite_false hnot
        let s := t - H
        have hs1 : 1 ≤ s := by dsimp [s]; omega
        have hsH : s ≤ H := by dsimp [s]; omega
        have ht_eq : t = H + s := by dsimp [s]; omega
        -- Reindex H <= v < H + s as w = v - H in 0 .. s - 1!
        have hH_shift : finSumInt t (fun v => if H ≤ v then Int.ofNat (natChoose t (v - H)) else 0) =
            finSumInt s (fun w => Int.ofNat (natChoose (H + s) w)) := by
          have hshift : ∀ k : Nat, finSumInt (H + k) (fun v => if H ≤ v then Int.ofNat (natChoose (H + s) (v - H)) else 0) =
              finSumInt k (fun w => Int.ofNat (natChoose (H + s) w)) := by
            intro k
            induction k with
            | zero =>
              rw [Nat.add_zero, finSumInt, finSumInt_congr (g := fun _ => 0)]
              · exact finSumInt_zero_fn H
              · intro v hv
                have hnotv : ¬ (H ≤ v) := by omega
                exact ite_false hnotv
            | succ k' ihk =>
              rw [← Nat.add_assoc, finSumInt_succ (H + k'), finSumInt_succ k', ihk]
              have hle : H ≤ H + k' := by omega
              have hsub : H + k' - H = k' := by omega
              rw [ite_true hle, hsub]
          rw [ht_eq]
          exact hshift s
        -- Modulo 2, C(H + s, w) ≡ C(s, w) for w < s <= H = 2^(r-1), so sum_{w=0}^{s-1} C(H+s, w) ≡ 2^s - 1 ≡ 1 (mod 2)!
        have hH_odd : Int.ofNat 2 ∣
            (finSumInt s (fun w => Int.ofNat (natChoose (H + s) w)) - 1) := by
          have hdiff : Int.ofNat 2 ∣
              (finSumInt s (fun w => Int.ofNat (natChoose (H + s) w)) -
               finSumInt s (fun w => Int.ofNat (natChoose s w))) := by
            have hsub : ∀ L (f g : Nat → Int), finSumInt L f - finSumInt L g = finSumInt L (fun w => f w - g w) := by
              intro L f g; induction L with | zero => rfl | succ L' ih => rw [finSumInt_succ, finSumInt_succ, finSumInt_succ, ← ih]; omega
            rw [hsub]
            apply finSumInt_dvd
            intro w hw
            dsimp [H]
            exact choose_two_pow_add_mod2 (r - 1) s w (by dsimp [H] at hsH; omega)
          have hsum_s : finSumInt s (fun w => Int.ofNat (natChoose s w)) = Int.ofNat (2 ^ s) - 1 := by
            have hf := congrArg Int.ofNat (natChoose_sum_pow2 s)
            rw [ofNat_finSumNat, finSumInt_succ s, natChoose_self s] at hf
            simp only [Int.ofNat_eq_natCast] at hf ⊢
            omega
          obtain ⟨u1, hu1⟩ := hdiff
          obtain ⟨u2, hu2⟩ := int_pow2_dvd_two hs1
          rw [hsum_s, hu2] at hu1
          refine ⟨u1 + u2 - 1, ?_⟩
          simp only [Int.ofNat_eq_natCast] at hu1 ⊢
          omega
        obtain ⟨ut, hut⟩ := int_pow2_dvd_four (k := t) (by omega)
        rw [hH_shift] at hu4
        obtain ⟨uh, huh⟩ := hH_odd
        rw [hB0_tails, hexp, hu8]
        rw [hsum_t, hut] at hu4
        refine ⟨u8 - u4 - ut - uh - 1, ?_⟩
        simp only [Int.ofNat_eq_natCast] at hu4 huh ⊢
        omega

/-- Sub-lemma 2 (`D0_half_mod2`): for `r ≥ 2`, `N = 2^r`, `H = 2^(r-1)`, and `1 ≤ m ≤ 2N`,
    `∑_{v=max(1, m-N)}^{min(N, m-1)} C(m, v) * chiSpec r v ≡ 1 (if N + H + 1 ≤ m ≤ 2N - 2) else 0 (mod 2)`. -/
theorem slice_D0_half_mod2 {r m : Nat} (hr2 : 2 ≤ r) (_hm1 : 1 ≤ m) (hm2N : m ≤ 2 * (2 ^ r)) :
    let N := 2 ^ r
    let H := 2 ^ (r - 1)
    let D0h := finSumInt (m + 1) (fun v =>
      if (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m) then Int.ofNat (natChoose m v) * chiSpec r v else 0)
    let expD : Int := if (N + H + 1 ≤ m ∧ m ≤ 2 * N - 2) then 1 else 0
    Int.ofNat 2 ∣ (D0h - expD) := by
  intro N H D0h expD
  have hm2N' : m ≤ 2 * N := hm2N
  have hNH : N = 2 * H := pow2_ge_two_mul (by omega)
  have hH_ge2 : 2 ≤ H := by
    have hex : ∃ t, r - 1 = t + 1 := ⟨r - 2, by omega⟩
    obtain ⟨t, ht⟩ := hex; dsimp [H]; rw [ht, Nat.pow_succ]; have := pow2_pos t; omega
  -- Simplify summand: condition + chiSpec r v is simply `H < v ∧ v ≤ N - 2 ∧ m ≤ N + v ∧ v + 1 ≤ m`!
  have hD0_simp : D0h = finSumInt N (fun v =>
      if (H < v ∧ v ≤ N - 2 ∧ m ≤ N + v ∧ v + 1 ≤ m) then Int.ofNat (natChoose m v) else 0) := by
    have htrunc : ∀ (L1 L2 : Nat) (g : Nat → Int),
        (∀ v, L1 ≤ v → g v = 0) → (∀ v, L2 ≤ v → g v = 0) →
        finSumInt L1 g = finSumInt L2 g := by
      intro L1 L2 g h1 h2
      have hpad : ∀ A B : Nat, A ≤ B → (∀ v, A ≤ v → g v = 0) → finSumInt A g = finSumInt B g := by
        intro A B hab hz
        induction B with
        | zero =>
          have hA0 : A = 0 := by omega
          subst hA0
          rfl
        | succ B' ih =>
          by_cases heq : A = B' + 1
          · subst heq; rfl
          · rw [finSumInt_succ B', ← ih (by omega), hz B' (by omega), Int.add_zero]
      by_cases hle : L1 ≤ L2
      · exact hpad L1 L2 hle h1
      · exact (hpad L2 L1 (by omega) h2).symm
    have hfn_eq : ∀ v : Nat,
        (if (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m) then Int.ofNat (natChoose m v) * chiSpec r v else 0) =
        (if (H < v ∧ v ≤ N - 2 ∧ m ≤ N + v ∧ v + 1 ≤ m) then Int.ofNat (natChoose m v) else 0) := by
      intro v
      unfold chiSpec
      change (if (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m) then
          Int.ofNat (natChoose m v) * (if H < v ∧ v ≤ N - 2 then 1 else 0) else 0) = _
      by_cases hc1 : (H < v ∧ v ≤ N - 2 ∧ m ≤ N + v ∧ v + 1 ≤ m)
      · have hc0 : 1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m := by omega
        have hchi : H < v ∧ v ≤ N - 2 := ⟨hc1.1, hc1.2.1⟩
        rw [ite_true hc0, ite_true hchi, ite_true hc1, Int.mul_one]
      · by_cases hc0 : (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m)
        · have hnchi : ¬ (H < v ∧ v ≤ N - 2) := by omega
          rw [ite_true hc0, ite_false hnchi, ite_false hc1, Int.mul_zero]
        · rw [ite_false hc0, ite_false hc1]
    change finSumInt (m + 1) (fun v =>
      if (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m) then Int.ofNat (natChoose m v) * chiSpec r v else 0) = _
    rw [finSumInt_congr (fun v _ => hfn_eq v)]
    apply htrunc (m + 1) N
    · intro v hv
      have hn : ¬ (H < v ∧ v ≤ N - 2 ∧ m ≤ N + v ∧ v + 1 ≤ m) := by omega
      exact ite_false hn
    · intro v hv
      have hn : ¬ (H < v ∧ v ≤ N - 2 ∧ m ≤ N + v ∧ v + 1 ≤ m) := by omega
      exact ite_false hn
  rw [hD0_simp]
  by_cases hm_le_H1 : m ≤ H + 1
  · have hexp : expD = 0 := by
      dsimp [expD]
      have hn : ¬ (N + H + 1 ≤ m ∧ m ≤ 2 * N - 2) := by omega
      exact ite_false hn
    rw [hexp, Int.sub_zero, finSumInt_congr (g := fun _ => 0)]
    · rw [finSumInt_zero_fn]; exact ⟨0, rfl⟩
    · intro v _
      have hn : ¬ (H < v ∧ v ≤ N - 2 ∧ m ≤ N + v ∧ v + 1 ≤ m) := by omega
      exact ite_false hn
  · by_cases hm_le_N : m ≤ N
    · -- H + 2 <= m <= N: write m = H + s with 2 <= s <= H!
      have hexp : expD = 0 := by
        dsimp [expD]
        have hn : ¬ (N + H + 1 ≤ m ∧ m ≤ 2 * N - 2) := by omega
        exact ite_false hn
      rw [hexp, Int.sub_zero]
      let s := m - H
      have hs2 : 2 ≤ s := by dsimp [s]; omega
      have hsH : s ≤ H := by dsimp [s]; omega
      have hm_eq : m = H + s := by dsimp [s]; omega
      -- Range is H + 1 <= v <= min(H + s - 1, N - 2)! Shift w = v - H in 1 .. min(s - 1, H - 2)!
      have hshift_all : ∀ k : Nat, k ≤ s →
          finSumInt (H + k) (fun v =>
            if (H < v ∧ v ≤ N - 2 ∧ m ≤ N + v ∧ v + 1 ≤ m) then Int.ofNat (natChoose m v) else 0) =
          finSumInt k (fun w => if 1 ≤ w ∧ w ≤ H - 2 ∧ w + 1 ≤ s then Int.ofNat (natChoose (H + s) (H + w)) else 0) := by
        intro k hk
        induction k with
        | zero =>
          rw [Nat.add_zero, finSumInt, finSumInt_congr (g := fun _ => 0)]
          · exact finSumInt_zero_fn H
          · intro v hv
            have hn : ¬ (H < v ∧ v ≤ N - 2 ∧ m ≤ N + v ∧ v + 1 ≤ m) := by omega
            exact ite_false hn
        | succ k' ihk =>
          rw [← Nat.add_assoc, finSumInt_succ (H + k'), finSumInt_succ k', ihk (by omega)]
          by_cases h1 : (1 ≤ k' ∧ k' ≤ H - 2 ∧ k' + 1 ≤ s)
          · have hc : H < H + k' ∧ H + k' ≤ N - 2 ∧ m ≤ N + (H + k') ∧ (H + k') + 1 ≤ m := by omega
            rw [ite_true hc, ite_true h1, hm_eq]
          · have hnc : ¬ (H < H + k' ∧ H + k' ≤ N - 2 ∧ m ≤ N + (H + k') ∧ (H + k') + 1 ≤ m) := by omega
            rw [ite_false hnc, ite_false h1]
      have htruncN : finSumInt N (fun v =>
          if (H < v ∧ v ≤ N - 2 ∧ m ≤ N + v ∧ v + 1 ≤ m) then Int.ofNat (natChoose m v) else 0) =
          finSumInt (H + s) (fun v =>
          if (H < v ∧ v ≤ N - 2 ∧ m ≤ N + v ∧ v + 1 ≤ m) then Int.ofNat (natChoose m v) else 0) := by
        have hpad : ∀ k : Nat, H + s ≤ k →
            finSumInt k (fun v => if (H < v ∧ v ≤ N - 2 ∧ m ≤ N + v ∧ v + 1 ≤ m) then Int.ofNat (natChoose m v) else 0) =
            finSumInt (H + s) (fun v => if (H < v ∧ v ≤ N - 2 ∧ m ≤ N + v ∧ v + 1 ≤ m) then Int.ofNat (natChoose m v) else 0) := by
          intro k hk
          induction k with
          | zero => omega
          | succ k' ihk =>
            by_cases heq : H + s = k' + 1
            · rw [heq]
            · rw [finSumInt_succ k', ihk (by omega)]
              have hn : ¬ (H < k' ∧ k' ≤ N - 2 ∧ m ≤ N + k' ∧ k' + 1 ≤ m) := by omega
              rw [ite_false hn, Int.add_zero]
        exact hpad N (by omega)
      rw [htruncN, hshift_all s (Nat.le_refl s)]
      have hmod_s : Int.ofNat 2 ∣
          (finSumInt s (fun w => if 1 ≤ w ∧ w ≤ H - 2 ∧ w + 1 ≤ s then Int.ofNat (natChoose (H + s) (H + w)) else 0) -
           finSumInt s (fun w => if 1 ≤ w ∧ w ≤ H - 2 ∧ w + 1 ≤ s then Int.ofNat (natChoose s w) else 0)) := by
        have hsub : ∀ L (f g : Nat → Int), finSumInt L f - finSumInt L g = finSumInt L (fun w => f w - g w) := by
          intro L f g; induction L with | zero => rfl | succ L' ih => rw [finSumInt_succ, finSumInt_succ, finSumInt_succ, ← ih]; omega
        rw [hsub]
        apply finSumInt_dvd
        intro w hw
        by_cases h1 : 1 ≤ w ∧ w ≤ H - 2 ∧ w + 1 ≤ s
        · rw [ite_true h1, ite_true h1]
          have hsym1 : natChoose (H + s) (H + w) = natChoose (H + s) (s - w) := by
            rw [← natChoose_symm (H + s) (s - w) (by omega)]
            congr 1; omega
          have hsym2 : natChoose s w = natChoose s (s - w) := by
            rw [natChoose_symm s w (by omega)]
          rw [hsym1, hsym2]
          dsimp [H]
          exact choose_two_pow_add_mod2 (r - 1) s (s - w) (by dsimp [H] at hsH; omega)
        · rw [ite_false h1, ite_false h1]; exact ⟨0, rfl⟩
      -- Note `sum_{w: 1 <= w <= s - 1} C(s, w) = 2^s - 2` (even), and if `s = H` the extra term `w = H - 1` is `C(H, H - 1) = H = 2^(r-1)` (also even)!
      have hsum_s_even : Int.ofNat 2 ∣ finSumInt s (fun w => if 1 ≤ w ∧ w ≤ H - 2 ∧ w + 1 ≤ s then Int.ofNat (natChoose s w) else 0) := by
        have hfull_1 : Int.ofNat 2 ∣ finSumInt s (fun w => if 1 ≤ w ∧ w + 1 ≤ s then Int.ofNat (natChoose s w) else 0) := by
          cases hs_c : s with
          | zero => omega
          | succ s' =>
            have hf2 := congrArg Int.ofNat (natChoose_sum_pow2 (s' + 1))
            rw [ofNat_finSumNat, finSumInt_succ (s' + 1), natChoose_self (s' + 1)] at hf2
            have h0_peel : finSumInt (s' + 1) (fun w => Int.ofNat (natChoose (s' + 1) w)) =
                1 + finSumInt (s' + 1) (fun w => if 1 ≤ w ∧ w + 1 ≤ s' + 1 then Int.ofNat (natChoose (s' + 1) w) else 0) := by
              rw [finSumInt_succ_first s', finSumInt_succ_first s', natChoose_zero_right]
              rw [ite_false (by omega : ¬ (1 ≤ 0 ∧ 0 + 1 ≤ s' + 1)), Int.zero_add]
              congr 1
              apply finSumInt_congr
              intro i hi
              have hc : 1 ≤ i + 1 ∧ (i + 1) + 1 ≤ s' + 1 := by omega
              rw [ite_true hc]
            rw [h0_peel] at hf2
            rw [← hs_c] at hf2 ⊢
            obtain ⟨u2, hu2⟩ := int_pow2_dvd_two (k := s) (by omega)
            refine ⟨u2 - 1, ?_⟩
            simp only [Int.ofNat_eq_natCast] at hf2 hu2 ⊢
            omega
        by_cases hs_lt : s < H
        · have heq_sum : finSumInt s (fun w => if 1 ≤ w ∧ w ≤ H - 2 ∧ w + 1 ≤ s then Int.ofNat (natChoose s w) else 0) =
              finSumInt s (fun w => if 1 ≤ w ∧ w + 1 ≤ s then Int.ofNat (natChoose s w) else 0) := by
            apply finSumInt_congr
            intro w hw
            by_cases hc : 1 ≤ w ∧ w + 1 ≤ s
            · rw [ite_true ⟨hc.1, by omega, hc.2⟩, ite_true hc]
            · rw [ite_false (fun h => hc ⟨h.1, h.2.2⟩), ite_false hc]
          rw [heq_sum]; exact hfull_1
        · have hs_eq_H : s = H := by omega
          have hdiff_H : finSumInt s (fun w => if 1 ≤ w ∧ w + 1 ≤ s then Int.ofNat (natChoose s w) else 0) =
              finSumInt s (fun w => if 1 ≤ w ∧ w ≤ H - 2 ∧ w + 1 ≤ s then Int.ofNat (natChoose s w) else 0) +
              Int.ofNat H := by
            have hex_H : ∃ h', H = h' + 2 := ⟨H - 2, by omega⟩
            obtain ⟨h', hh'⟩ := hex_H
            rw [hs_eq_H, hh', finSumInt_succ (h' + 1), finSumInt_succ (h' + 1)]
            rw [ite_true (by omega : 1 ≤ h' + 1 ∧ h' + 1 + 1 ≤ h' + 2),
                ite_false (by omega : ¬ (1 ≤ h' + 1 ∧ h' + 1 ≤ h' + 2 - 2 ∧ h' + 1 + 1 ≤ h' + 2)),
                Int.add_zero]
            have hchoose_1 : natChoose (h' + 2) (h' + 1) = h' + 2 := by
              have hs1 := natChoose_symm (h' + 2) 1 (by omega)
              have hsub1 : h' + 2 - 1 = h' + 1 := by omega
              rw [hsub1, natChoose_one_right] at hs1
              exact hs1
            rw [hchoose_1]
            congr 1
            apply finSumInt_congr
            intro w hw
            by_cases hc : 1 ≤ w ∧ w + 1 ≤ h' + 2
            · rw [ite_true hc, ite_true ⟨hc.1, by omega, hc.2⟩]
            · rw [ite_false hc, ite_false (fun h => hc ⟨h.1, h.2.2⟩)]
          obtain ⟨uf, huf⟩ := hfull_1
          obtain ⟨uH, huH⟩ := int_pow2_dvd_two (k := r - 1) (by omega)
          change Int.ofNat H = Int.ofNat 2 * uH at huH
          rw [hdiff_H, huH] at huf
          exact ⟨uf - uH, by simp only [Int.ofNat_eq_natCast] at huf ⊢; omega⟩
      obtain ⟨u1, hu1⟩ := hmod_s
      obtain ⟨u2, hu2⟩ := hsum_s_even
      refine ⟨u1 + u2, ?_⟩
      simp only [Int.ofNat_eq_natCast] at hu1 hu2 ⊢
      omega
    · -- N + 1 <= m <= 2N: write m = N + t with 1 <= t <= N!
      let t := m - N
      have ht1 : 1 ≤ t := by dsimp [t]; omega
      have htN : t ≤ N := by dsimp [t]; omega
      have hm_eq : m = N + t := by dsimp [t]; omega
      -- Modulo 2, for every v < N, C(N + t, v) ≡ C(t, v) (mod 2)!
      have hmod_t : Int.ofNat 2 ∣
          (finSumInt N (fun v => if (H < v ∧ v ≤ N - 2 ∧ m ≤ N + v ∧ v + 1 ≤ m) then Int.ofNat (natChoose m v) else 0) -
           finSumInt N (fun v => if (H < v ∧ v ≤ N - 2 ∧ t ≤ v) then Int.ofNat (natChoose t v) else 0)) := by
        have hsub : ∀ L (f g : Nat → Int), finSumInt L f - finSumInt L g = finSumInt L (fun v => f v - g v) := by
          intro L f g; induction L with | zero => rfl | succ L' ih => rw [finSumInt_succ, finSumInt_succ, finSumInt_succ, ← ih]; omega
        rw [hsub]
        apply finSumInt_dvd
        intro v hv
        have hiff : (H < v ∧ v ≤ N - 2 ∧ m ≤ N + v ∧ v + 1 ≤ m) ↔ (H < v ∧ v ≤ N - 2 ∧ t ≤ v) := by omega
        by_cases hc : (H < v ∧ v ≤ N - 2 ∧ t ≤ v)
        · have hc' : H < v ∧ v ≤ N - 2 ∧ m ≤ N + v ∧ v + 1 ≤ m := hiff.mpr hc
          rw [ite_true hc', ite_true hc, hm_eq]
          exact choose_two_pow_add_mod2 r t v hv
        · have hnc' : ¬ (H < v ∧ v ≤ N - 2 ∧ m ≤ N + v ∧ v + 1 ≤ m) := fun h => hc (hiff.mp h)
          rw [ite_false hnc', ite_false hc]; exact ⟨0, rfl⟩
      -- Notice `natChoose t v = 0` for `t < v`, so inside `t ≤ v` ONLY `v = t` can be nonzero!
      have hsingle_t : finSumInt N (fun v => if (H < v ∧ v ≤ N - 2 ∧ t ≤ v) then Int.ofNat (natChoose t v) else 0) =
          expD := by
        dsimp [expD]
        by_cases hrange : N + H + 1 ≤ m ∧ m ≤ 2 * N - 2
        · rw [ite_true hrange]
          have ht_in : H < t ∧ t ≤ N - 2 ∧ t ≤ t := by omega
          rw [finSumInt_eq_single t (by omega)]
          · rw [ite_true ht_in, natChoose_self]; rfl
          · intro v _ hne
            by_cases hc : H < v ∧ v ≤ N - 2 ∧ t ≤ v
            · rw [ite_true hc, natChoose_gt t v (by omega)]; rfl
            · exact ite_false hc
        · rw [ite_false hrange]
          rw [finSumInt_congr (g := fun _ => 0)]
          · exact finSumInt_zero_fn N
          · intro v _
            by_cases hc : H < v ∧ v ≤ N - 2 ∧ t ≤ v
            · rw [ite_true hc]
              have hgt : t < v := by omega
              rw [natChoose_gt t v hgt]; rfl
            · exact ite_false hc
      rw [← hsingle_t]
      exact hmod_t

/-- Sub-lemma 3 (`B1_mod4`): for `r ≥ 2`, `N = 2^r`, and `1 ≤ m ≤ 2N`,
    `∑_{v=max(1, m+1-N)}^{min(N, m)} C(m, v) * v ≡ 1 (m = 1), 2 (m = N + 1), 0 (otherwise) (mod 4)`. -/
theorem slice_B1_mod4 {r m : Nat} (hr2 : 2 ≤ r) (hm1 : 1 ≤ m) (hm2N : m ≤ 2 * (2 ^ r)) :
    let N := 2 ^ r
    let B1 := finSumInt (m + 1) (fun v =>
      if (1 ≤ v ∧ m ≤ N + v - 1 ∧ v ≤ N ∧ v ≤ m) then Int.ofNat (natChoose m v * v) else 0)
    let exp1 : Int := if m == 1 then 1 else if m == N + 1 then 2 else 0
    Int.ofNat 4 ∣ (B1 - exp1) := by
  intro N B1 exp1
  have hm2N' : m ≤ 2 * N := hm2N
  have hNH : N = 2 * 2 ^ (r - 1) := pow2_ge_two_mul (by omega)
  have hN_ge4 : 4 ≤ N := by
    have hex : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
    obtain ⟨t, ht⟩ := hex
    dsimp [N]
    rw [ht, Nat.pow_succ, Nat.pow_succ]
    have := pow2_pos t
    omega
  cases hm_c : m with
  | zero => omega
  | succ m' =>
    -- Reindex v = w + 1 (w in 0 .. m') and use C(m'+1, w+1)*(w+1) = (m'+1)*C(m', w)!
    have hB1_eq : B1 = Int.ofNat (m' + 1) * finSumInt (m' + 1) (fun w =>
        if (m' ≤ N + w - 1 ∧ w + 1 ≤ N) then Int.ofNat (natChoose m' w) else 0) := by
      dsimp only [B1]
      rw [hm_c, finSumInt_succ_first (m' + 1)]
      rw [ite_false (by omega : ¬ (1 ≤ 0 ∧ m' + 1 ≤ N + 0 - 1 ∧ 0 ≤ N ∧ 0 ≤ m' + 1)), Int.zero_add]
      rw [← finSumInt_mul_left]
      apply finSumInt_congr
      intro w hw
      have hiff : (1 ≤ w + 1 ∧ m' + 1 ≤ N + (w + 1) - 1 ∧ w + 1 ≤ N ∧ w + 1 ≤ m' + 1) ↔
          (m' ≤ N + w - 1 ∧ w + 1 ≤ N) := by omega
      by_cases hc : (m' ≤ N + w - 1 ∧ w + 1 ≤ N)
      · have hc' := hiff.mpr hc
        rw [ite_true hc', ite_true hc]
        have habs := natChoose_mul_succ m' w
        rw [Nat.mul_comm (natChoose (m' + 1) (w + 1)) (w + 1), habs, int_ofNat_mul]
      · have hnc' : ¬ (1 ≤ w + 1 ∧ m' + 1 ≤ N + (w + 1) - 1 ∧ w + 1 ≤ N ∧ w + 1 ≤ m' + 1) :=
          fun h => hc (hiff.mp h)
        rw [ite_false hnc', ite_false hc, Int.mul_zero]
    rw [hB1_eq]
    by_cases hm'_zero : m' = 0
    · subst hm'_zero
      have hexp : exp1 = 1 := by dsimp [exp1]; rw [hm_c]; rfl
      rw [hexp, finSumInt_succ 0, finSumInt, Int.zero_add, ite_true (by omega : 0 ≤ N + 0 - 1 ∧ 1 ≤ N)]
      exact ⟨0, rfl⟩
    · by_cases hm'_eq1 : m' = 1
      · subst hm'_eq1
        have hexp : exp1 = 0 := by
          dsimp [exp1]; rw [hm_c, nat_beq_false_of_ne (by omega), nat_beq_false_of_ne (by omega)]; rfl
        rw [hexp, Int.sub_zero, finSumInt_succ 1, finSumInt_succ 0, finSumInt, Int.zero_add,
            ite_true (by omega : 1 ≤ N + 0 - 1 ∧ 1 ≤ N), ite_true (by omega : 1 ≤ N + 1 - 1 ∧ 2 ≤ N)]
        exact ⟨1, rfl⟩
      · by_cases hm'_lt_N : m' < N
        · -- 2 <= m' <= N - 1 (3 <= m <= N): full sum 2^m' divisible by 4!
          have hexp : exp1 = 0 := by
            dsimp [exp1]; rw [hm_c, nat_beq_false_of_ne (by omega), nat_beq_false_of_ne (by omega)]; rfl
          rw [hexp, Int.sub_zero]
          have hfull_w : finSumInt (m' + 1) (fun w =>
              if (m' ≤ N + w - 1 ∧ w + 1 ≤ N) then Int.ofNat (natChoose m' w) else 0) =
              Int.ofNat (2 ^ m') := by
            have hf := congrArg Int.ofNat (natChoose_sum_pow2 m')
            rw [ofNat_finSumNat] at hf
            rw [← hf]
            apply finSumInt_congr
            intro w hw
            have hc : m' ≤ N + w - 1 ∧ w + 1 ≤ N := by omega
            exact ite_true hc
          rw [hfull_w]
          obtain ⟨u, hu⟩ := int_pow2_dvd_four (k := m') (by omega)
          exact ⟨Int.ofNat (m' + 1) * u, by rw [hu]; grind⟩
        · by_cases hm'_eq_N : m' = N
          · -- m = N + 1: exp1 = 2, w runs 1 .. N - 1, sum = 2^N - 2!
            subst hm'_eq_N
            have hexp : exp1 = 2 := by
              dsimp [exp1]; rw [hm_c, nat_beq_false_of_ne (by omega), beq_self_eq_true]; rfl
            rw [hexp]
            have hw_sum : finSumInt (N + 1) (fun w =>
                if (N ≤ N + w - 1 ∧ w + 1 ≤ N) then Int.ofNat (natChoose N w) else 0) =
                Int.ofNat (2 ^ N) - 2 := by
              cases hN_c : N with
              | zero => omega
              | succ N' =>
                have hf2 := congrArg Int.ofNat (natChoose_sum_pow2 (N' + 1))
                rw [ofNat_finSumNat, finSumInt_succ (N' + 1), natChoose_self (N' + 1),
                    finSumInt_succ_first N', natChoose_zero_right] at hf2
                rw [finSumInt_succ (N' + 1),
                    ite_false (by omega : ¬ (N' + 1 ≤ N' + 1 + (N' + 1) - 1 ∧ N' + 1 + 1 ≤ N' + 1)),
                    Int.add_zero, finSumInt_succ_first N',
                    ite_false (by omega : ¬ (N' + 1 ≤ N' + 1 + 0 - 1 ∧ 0 + 1 ≤ N' + 1)),
                    Int.zero_add]
                have hmid_eq : finSumInt N' (fun i =>
                    if (N' + 1 ≤ N' + 1 + (i + 1) - 1 ∧ i + 1 + 1 ≤ N' + 1) then
                      Int.ofNat (natChoose (N' + 1) (i + 1)) else 0) =
                    finSumInt N' (fun i => Int.ofNat (natChoose (N' + 1) (i + 1))) := by
                  apply finSumInt_congr
                  intro i hi
                  have hc : N' + 1 ≤ N' + 1 + (i + 1) - 1 ∧ i + 1 + 1 ≤ N' + 1 := by omega
                  exact ite_true hc
                rw [hmid_eq]
                simp only [Int.ofNat_eq_natCast] at hf2 ⊢
                omega
            rw [hw_sum]
            obtain ⟨u, hu⟩ := int_pow2_dvd_four (k := N) (by omega)
            have hN_div4 : Int.ofNat 4 ∣ Int.ofNat N := int_pow2_dvd_four hr2
            obtain ⟨v4, hv4⟩ := hN_div4
            refine ⟨Int.ofNat (N + 1) * u - 2 * v4 - 1, ?_⟩
            rw [hu]
            have hN1 : Int.ofNat (N + 1) = Int.ofNat N + 1 := int_ofNat_add N 1
            rw [hN1, hv4]
            simp only [Int.ofNat_eq_natCast]; grind
          · -- N + 1 <= m' <= 2N - 1 (N + 2 <= m <= 2N): exp1 = 0!
            have hexp : exp1 = 0 := by
              dsimp [exp1]; rw [hm_c, nat_beq_false_of_ne (by omega), nat_beq_false_of_ne (by omega)]; rfl
            rw [hexp, Int.sub_zero]
            let S_w := finSumInt (m' + 1) (fun w =>
              if (m' ≤ N + w - 1 ∧ w + 1 ≤ N) then Int.ofNat (natChoose m' w) else 0)
            change Int.ofNat 4 ∣ Int.ofNat (m' + 1) * S_w
            let k := m' - N
            have hk1 : 1 ≤ k := by dsimp [k]; omega
            have hkN : k < N := by dsimp [k]; omega
            have hm'_eq : m' = N + k := by dsimp [k]; omega
            have hterm_even : ∀ w : Nat, (m' ≤ N + w - 1 ∧ w + 1 ≤ N) →
                Int.ofNat 2 ∣ Int.ofNat (natChoose m' w) := by
              intro w hw
              have hgt : k < w := by omega
              have hcz : natChoose k w = 0 := natChoose_gt k w hgt
              have hm2 := choose_two_pow_add_mod2 r k w (by omega)
              rw [← hm'_eq, hcz] at hm2
              simpa using hm2
            by_cases hev : (m' + 1) % 2 = 0
            · -- m' + 1 is even AND S_w is even -> product is divisible by 4!
              have h1 : Int.ofNat 2 ∣ Int.ofNat (m' + 1) :=
                ⟨Int.ofNat ((m' + 1) / 2), by simp only [Int.ofNat_eq_natCast]; omega⟩
              have h2 : Int.ofNat 2 ∣ S_w := by
                apply finSumInt_dvd
                intro w _
                by_cases hc : m' ≤ N + w - 1 ∧ w + 1 ≤ N
                · rw [ite_true hc]; exact hterm_even w hc
                · rw [ite_false hc]; exact ⟨0, rfl⟩
              obtain ⟨u1, hu1⟩ := h1
              obtain ⟨u2, hu2⟩ := h2
              exact ⟨u1 * u2, by rw [hu1, hu2]; simp only [Int.ofNat_eq_natCast]; grind⟩
            · -- m' + 1 is odd, so m' = 2 * h is even!
              have hm'_ev : m' % 2 = 0 := by omega
              let h := m' / 2
              have hm'_2h : m' = 2 * h := by omega
              have hSw_split : S_w =
                  2 * finSumInt (m' + 1) (fun w =>
                    if (w < h ∧ m' ≤ N + w - 1 ∧ w + 1 ≤ N) then Int.ofNat (natChoose m' w) else 0) +
                  (if (m' ≤ N + h - 1 ∧ h + 1 ≤ N) then Int.ofNat (natChoose m' h) else 0) := by
                dsimp only [S_w]
                have hmid_single : (if (m' ≤ N + h - 1 ∧ h + 1 ≤ N) then Int.ofNat (natChoose m' h) else 0) =
                    finSumInt (m' + 1) (fun w =>
                      if (w = h ∧ m' ≤ N + w - 1 ∧ w + 1 ≤ N) then Int.ofNat (natChoose m' w) else 0) := by
                  symm
                  rw [finSumInt_eq_single h (by omega)]
                  · by_cases hc : m' ≤ N + h - 1 ∧ h + 1 ≤ N
                    · rw [ite_true ⟨rfl, hc⟩, ite_true hc]
                    · rw [ite_false (fun h1 => hc h1.2), ite_false hc]
                  · intro w _ hne
                    exact ite_false (fun h1 => hne h1.1)
                have hhigh_rev : finSumInt (m' + 1) (fun w =>
                    if (w < h ∧ m' ≤ N + w - 1 ∧ w + 1 ≤ N) then Int.ofNat (natChoose m' w) else 0) =
                    finSumInt (m' + 1) (fun w =>
                    if (h < w ∧ m' ≤ N + w - 1 ∧ w + 1 ≤ N) then Int.ofNat (natChoose m' w) else 0) := by
                  conv => rhs; rw [finSumInt_rev (m' + 1)]
                  apply finSumInt_congr
                  intro w hw
                  simp only [Nat.add_sub_cancel]
                  have hiff : (h < m' - w ∧ m' ≤ N + (m' - w) - 1 ∧ (m' - w) + 1 ≤ N) ↔
                      (w < h ∧ m' ≤ N + w - 1 ∧ w + 1 ≤ N) := by omega
                  by_cases hc : (w < h ∧ m' ≤ N + w - 1 ∧ w + 1 ≤ N)
                  · have hc' := hiff.mpr hc
                    rw [ite_true hc, ite_true hc', natChoose_symm m' w (by omega)]
                  · have hnc' : ¬ (h < m' - w ∧ m' ≤ N + (m' - w) - 1 ∧ (m' - w) + 1 ≤ N) :=
                      fun h1 => hc (hiff.mp h1)
                    rw [ite_false hc, ite_false hnc']
                let S_low := finSumInt (m' + 1) (fun w =>
                    if (w < h ∧ m' ≤ N + w - 1 ∧ w + 1 ≤ N) then Int.ofNat (natChoose m' w) else 0)
                let S_high := finSumInt (m' + 1) (fun w =>
                    if (h < w ∧ m' ≤ N + w - 1 ∧ w + 1 ≤ N) then Int.ofNat (natChoose m' w) else 0)
                let S_mid := finSumInt (m' + 1) (fun w =>
                    if (w = h ∧ m' ≤ N + w - 1 ∧ w + 1 ≤ N) then Int.ofNat (natChoose m' w) else 0)
                change _ = 2 * S_low + _
                rw [hmid_single]
                change _ = 2 * S_low + S_mid
                have h2S : 2 * S_low + S_mid = S_low + S_high + S_mid := by
                  have : S_low = S_high := hhigh_rev
                  omega
                rw [h2S]
                dsimp only [S_low, S_high, S_mid]
                rw [← finSumInt_add, ← finSumInt_add]
                apply finSumInt_congr
                intro w _
                by_cases hmw : m' ≤ N + w - 1 ∧ w + 1 ≤ N
                · rw [ite_true hmw]
                  by_cases hlt : w < h
                  · rw [ite_true ⟨hlt, hmw⟩, ite_false (fun h1 => by omega), ite_false (fun h1 => by omega)]; omega
                  · by_cases heq : w = h
                    · rw [ite_false (fun h1 => hlt h1.1), ite_false (fun h1 => by omega), ite_true ⟨heq, hmw⟩]; omega
                    · have hgt : h < w := by omega
                      rw [ite_false (fun h1 => hlt h1.1), ite_true ⟨hgt, hmw⟩, ite_false (fun h1 => heq h1.1)]; omega
                · rw [ite_false hmw, ite_false (fun h1 => hmw h1.2), ite_false (fun h1 => hmw h1.2), ite_false (fun h1 => hmw h1.2)]
                  rfl
              have hleft4 : Int.ofNat 4 ∣
                  2 * finSumInt (m' + 1) (fun w =>
                    if (w < h ∧ m' ≤ N + w - 1 ∧ w + 1 ≤ N) then Int.ofNat (natChoose m' w) else 0) := by
                have hev_sum : Int.ofNat 2 ∣ finSumInt (m' + 1) (fun w =>
                    if (w < h ∧ m' ≤ N + w - 1 ∧ w + 1 ≤ N) then Int.ofNat (natChoose m' w) else 0) := by
                  apply finSumInt_dvd
                  intro w _
                  by_cases hc : w < h ∧ m' ≤ N + w - 1 ∧ w + 1 ≤ N
                  · rw [ite_true hc]; exact hterm_even w hc.2
                  · rw [ite_false hc]; exact ⟨0, rfl⟩
                obtain ⟨u, hu⟩ := hev_sum
                exact ⟨u, by rw [hu]; simp only [Int.ofNat_eq_natCast]; omega⟩
              have hmid4 : Int.ofNat 4 ∣
                  (if (m' ≤ N + h - 1 ∧ h + 1 ≤ N) then Int.ofNat (natChoose m' h) else 0) := by
                have hc_true : m' ≤ N + h - 1 ∧ h + 1 ≤ N := by omega
                rw [ite_true hc_true]
                let H := 2 ^ (r - 1)
                let s := h - H
                have hs1 : 1 ≤ s := by dsimp [s, H, h] at *; omega
                have h_eq : h = H + s := by dsimp [s, H, h] at *; omega
                have hk_2s : k = 2 * s := by dsimp [k, s, H, h] at *; omega
                have hm4 := choose_two_pow_add_mod4 (r := r) (by omega) k h (by dsimp [N] at hc_true; omega)
                change Int.ofNat 4 ∣ (Int.ofNat (natChoose (N + k) h) -
                  (Int.ofNat (natChoose k h) + 2 * (if H ≤ h then Int.ofNat (natChoose k (h - H)) else 0))) at hm4
                rw [← hm'_eq] at hm4
                have hle_H : H ≤ h := by omega
                have hgt_kh : k < h := by dsimp [H] at *; omega
                rw [natChoose_gt k h hgt_kh, ite_true hle_H] at hm4
                change Int.ofNat 4 ∣ (Int.ofNat (natChoose m' h) - (0 + 2 * Int.ofNat (natChoose k s))) at hm4
                rw [hk_2s] at hm4
                obtain ⟨u2, hu2⟩ := central_binom_even s hs1
                obtain ⟨u4, hu4⟩ := hm4
                refine ⟨u4 + Int.ofNat u2, ?_⟩
                rw [hu2] at hu4
                simp only [Int.ofNat_eq_natCast] at hu4 ⊢
                push_cast at hu4 ⊢
                omega
              rw [hSw_split]
              obtain ⟨u1, hu1⟩ := hleft4
              obtain ⟨u2, hu2⟩ := hmid4
              exact ⟨Int.ofNat (m' + 1) * (u1 + u2), by rw [hu1, hu2]; simp only [Int.ofNat_eq_natCast]; grind⟩

/-- Sub-lemma 4 (`B2_mod2`): for `r ≥ 2`, `N = 2^r`, and `1 ≤ m ≤ 2N`,
    `∑_{v=max(1, m+2-N)}^{min(N, m+1)} C(m, v) * C(v, 2) ≡ 1 (m = 2) else 0 (mod 2)`. -/
theorem slice_B2_mod2 {r m : Nat} (hr2 : 2 ≤ r) (hm1 : 1 ≤ m) (hm2N : m ≤ 2 * (2 ^ r)) :
    let N := 2 ^ r
    let B2 := finSumInt (m + 1) (fun v =>
      if (1 ≤ v ∧ m ≤ N + v - 2 ∧ v ≤ N) then Int.ofNat (natChoose m v * natChoose v 2) else 0)
    let exp2 : Int := if m == 2 then 1 else 0
    Int.ofNat 2 ∣ (B2 - exp2) := by
  intro N B2 exp2
  have hNH : N = 2 * 2 ^ (r - 1) := pow2_ge_two_mul (by omega)
  have hN_ge4 : 4 ≤ N := by
    have hex : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
    obtain ⟨t, rfl⟩ := hex; dsimp [N]; rw [Nat.pow_succ, Nat.pow_succ]; have := pow2_pos t; omega
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    have hexp : exp2 = 0 := rfl
    rw [hexp, Int.sub_zero]
    dsimp [B2]; simp [finSumInt, natChoose]
  · by_cases hm_eq2 : m = 2
    · subst hm_eq2
      have hexp : exp2 = 1 := rfl
      rw [hexp]
      dsimp [B2]
      simp only [finSumInt, show 1 ≤ 1 ∧ 2 ≤ N + 1 - 2 ∧ 1 ≤ N by omega,
                 show 1 ≤ 2 ∧ 2 ≤ N + 2 - 2 ∧ 2 ≤ N by omega,
                 show ¬ (1 ≤ 0 ∧ 2 ≤ N + 0 - 2 ∧ 0 ≤ N) by omega,
                 and_self, ↓reduceIte, natChoose]
      exact ⟨0, rfl⟩
    · -- m >= 3: exp2 = 0! Reindex w = v - 2 (0 <= w <= m - 2) using C(m, w+2)*C(w+2, 2) = C(m, 2)*C(m-2, w)!
      have hexp : exp2 = 0 := by dsimp [exp2]; rw [nat_beq_false_of_ne hm_eq2]; rfl
      rw [hexp, Int.sub_zero]
      let m2 := m - 2
      have hm2_ge1 : 1 ≤ m2 := by dsimp [m2]; omega
      have hm_eq : m = m2 + 2 := by dsimp [m2]; omega
      have hB2_shift : B2 = Int.ofNat (natChoose m 2) *
          finSumInt (m2 + 1) (fun w =>
            if (m2 ≤ N + w - 2 ∧ w + 2 ≤ N) then Int.ofNat (natChoose m2 w) else 0) := by
        dsimp only [B2]
        rw [hm_eq, finSumInt_succ_first (m2 + 2), finSumInt_succ_first (m2 + 1)]
        rw [ite_false (by omega : ¬ (1 ≤ 0 ∧ m2 + 2 ≤ N + 0 - 2 ∧ 0 ≤ N)), Int.zero_add]
        have hz1 : (if (1 ≤ 0 + 1 ∧ m2 + 2 ≤ N + (0 + 1) - 2 ∧ 0 + 1 ≤ N) then Int.ofNat (natChoose (m2 + 2) (0 + 1) * natChoose (0 + 1) 2) else 0) = 0 := by
          have hc12 : natChoose 1 2 = 0 := rfl
          change (if (1 ≤ 1 ∧ m2 + 2 ≤ N + 1 - 2 ∧ 1 ≤ N) then Int.ofNat (natChoose (m2 + 2) 1 * natChoose 1 2) else 0) = 0
          rw [hc12, Nat.mul_zero]
          by_cases hc : 1 ≤ 1 ∧ m2 + 2 ≤ N + 1 - 2 ∧ 1 ≤ N
          · rw [ite_true hc]; rfl
          · rw [ite_false hc]
        rw [hz1, Int.zero_add, ← hm_eq, ← finSumInt_mul_left]
        apply finSumInt_congr
        intro w hw
        change (if (1 ≤ w + 2 ∧ m ≤ N + (w + 2) - 2 ∧ w + 2 ≤ N) then Int.ofNat (natChoose m (w + 2) * natChoose (w + 2) 2) else 0) = _
        have hiff : (1 ≤ w + 2 ∧ m ≤ N + (w + 2) - 2 ∧ w + 2 ≤ N) ↔ (m2 ≤ N + w - 2 ∧ w + 2 ≤ N) := by omega
        by_cases hc : (m2 ≤ N + w - 2 ∧ w + 2 ≤ N)
        · have hc' := hiff.mpr hc
          rw [ite_true hc', ite_true hc]
          have hid := natChoose_mul_choose_two (m := m) (v := w + 2) (by omega) (by omega)
          have hsub : w + 2 - 2 = w := by omega
          rw [hsub] at hid
          rw [hid, int_ofNat_mul]
        · have hnc' : ¬ (1 ≤ w + 2 ∧ m ≤ N + (w + 2) - 2 ∧ w + 2 ≤ N) := fun h => hc (hiff.mp h)
          rw [ite_false hnc', ite_false hc, Int.mul_zero]
      rw [hB2_shift]
      have hinner_even : Int.ofNat 2 ∣
          finSumInt (m2 + 1) (fun w =>
            if (m2 ≤ N + w - 2 ∧ w + 2 ≤ N) then Int.ofNat (natChoose m2 w) else 0) := by
        apply symm_finSumInt_even m2
        · intro w hw
          have hiff : (m2 ≤ N + (m2 - w) - 2 ∧ (m2 - w) + 2 ≤ N) ↔ (m2 ≤ N + w - 2 ∧ w + 2 ≤ N) := by omega
          by_cases hc : (m2 ≤ N + w - 2 ∧ w + 2 ≤ N)
          · have hc' := hiff.mpr hc
            rw [ite_true hc', ite_true hc, natChoose_symm m2 w hw]
          · have hnc' : ¬ (m2 ≤ N + (m2 - w) - 2 ∧ (m2 - w) + 2 ≤ N) := fun h => hc (hiff.mp h)
            rw [ite_false hnc', ite_false hc]
        · intro h hm2_2h
          have hh1 : 1 ≤ h := by omega
          by_cases hc : (m2 ≤ N + h - 2 ∧ h + 2 ≤ N)
          · rw [ite_true hc, hm2_2h]
            obtain ⟨u, hu⟩ := central_binom_even h hh1
            exact ⟨Int.ofNat u, by rw [hu]; rfl⟩
          · rw [ite_false hc]; exact ⟨0, rfl⟩
      obtain ⟨u, hu⟩ := hinner_even
      exact ⟨Int.ofNat (natChoose m 2) * u, by rw [hu]; simp only [Int.ofNat_eq_natCast]; grind⟩

theorem odd_sq_mod8 (c : Int) (hodd : Int.ofNat 2 ∣ (c - 1)) :
    Int.ofNat 8 ∣ (c * c - 1) := by
  obtain ⟨k, hk⟩ := hodd
  have hc : c = 2 * k + 1 := by simp only [Int.ofNat_eq_natCast] at hk; omega
  rw [hc]
  have hev : ∃ q : Int, k * (k + 1) = 2 * q := by
    by_cases h0 : k % 2 = 0
    · have hk2 : k = 2 * (k / 2) := by omega
      refine ⟨(k / 2) * (k + 1), ?_⟩
      conv => lhs; arg 1; rw [hk2]
      grind
    · have hk2 : k + 1 = 2 * ((k + 1) / 2) := by omega
      refine ⟨k * ((k + 1) / 2), ?_⟩
      conv => lhs; arg 2; rw [hk2]
      grind
  obtain ⟨q, hq⟩ := hev
  refine ⟨q, ?_⟩
  calc (2 * k + 1) * (2 * k + 1) - 1 = 4 * (k * (k + 1)) := by grind
    _ = 4 * (2 * q) := by rw [hq]
    _ = Int.ofNat 8 * q := by simp only [Int.ofNat_eq_natCast]; omega

/-- **Main 2-Adic Valuation & Mod-4 Theorem for `surjCount (2^r) m`**:
    For every `r ≥ 1` and `1 ≤ m ≤ 2^r`, `F(2^r, m) = 2^(m - 1) * d` where `d` is odd
    and `(-1)^(m - 1) * d ≡ cSpec r m (mod 4)`. -/
theorem two_pow_surj_div_and_mod4 : ∀ (r : Nat), 1 ≤ r → ∀ (m : Nat), 1 ≤ m → m ≤ 2 ^ r →
    ∃ d : Nat,
      surjCount (2 ^ r) m = (2 ^ (m - 1)) * d ∧
      d % 2 = 1 ∧
      Int.ofNat 4 ∣ (altSign (m - 1) * Int.ofNat d - cSpec r m) := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r0 ihr =>
    intro _ m hm1 hm_le
    cases r0 with
    | zero =>
      -- Base r = 1: 2^1 = 2, m in {1, 2}!
      have hcases : m = 1 ∨ m = 2 := by omega
      rcases hcases with rfl | rfl
      · exact ⟨1, rfl, rfl, ⟨0, rfl⟩⟩
      · exact ⟨1, rfl, rfl, ⟨0, rfl⟩⟩
    | succ r1 =>
      -- Step from r = r1 + 1 (>= 1) to r + 1 = r1 + 2 (>= 2):
      by_cases hr1_zero : r1 = 0
      · -- r + 1 = 2 (2^2 = 4, m in {1, 2, 3, 4}): direct 4-case verification!
        subst hr1_zero
        have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · exact ⟨1, rfl, rfl, ⟨0, rfl⟩⟩
        · exact ⟨7, rfl, rfl, ⟨-2, rfl⟩⟩
        · exact ⟨9, rfl, rfl, ⟨2, rfl⟩⟩
        · exact ⟨3, rfl, rfl, ⟨-1, rfl⟩⟩
      · -- General step: r = r1 + 1 >= 2, N = 2^r, 2^(r + 1) = N + N!
        let r := r1 + 1
        have hr2 : 2 ≤ r := by dsimp [r]; omega
        let N := 2 ^ r
        have h2N : 2 ^ (r + 1) = N + N := by dsimp [N]; rw [Nat.pow_succ]; omega
        have hm2N : m ≤ 2 * N := by dsimp [r] at h2N; omega
        have ih := ihr (by omega)
        -- Extract total function d_fn (u : Nat) : Nat and c_fn (u : Nat) : Int for 1 <= u <= N!
        let d_fn (u : Nat) : Nat := surjCount N u / (2 ^ (u - 1))
        let c_fn (u : Nat) : Int := altSign (u - 1) * Int.ofNat (d_fn u)
        have hd_spec : ∀ u : Nat, 1 ≤ u → u ≤ N →
            surjCount N u = (2 ^ (u - 1)) * d_fn u ∧
            (d_fn u) % 2 = 1 ∧
            Int.ofNat 4 ∣ (c_fn u - cSpec r u) := by
          intro u hu1 huN
          obtain ⟨d, hd_eq, hd_odd, hd_mod⟩ := ih u hu1 huN
          have hdiv : d_fn u = d := by
            dsimp [d_fn]; rw [hd_eq, Nat.mul_div_right d (pow2_pos (u - 1))]
          rw [hdiv]
          exact ⟨hd_eq, hd_odd, by dsimp [c_fn]; rw [hdiv]; exact hd_mod⟩
        -- Apply surjCount_add N N m and multiply by 2:
        have hadd := congrArg (fun x => 2 * Int.ofNat x) (surjCount_add N N m)
        rw [← h2N] at hadd
        unfold surjAddConv at hadd
        rw [ofNat_finSumNat] at hadd
        -- Reindex outer i -> v = m - i (0 <= v <= m) and inner j -> k = v - j (0 <= k <= v):
        have hreindex : (2 : Int) * finSumInt (m + 1) (fun i =>
            Int.ofNat (natChoose m i * finSumNat (m - i + 1) (fun j =>
              natChoose (m - i) j * surjCount N (m - j) * surjCount N (m - i)))) =
            Int.ofNat (2 ^ (m - 1)) * finSumInt (m + 1) (fun k =>
              (2 ^ k : Int) * finSumInt (m + 1) (fun v =>
                if (1 ≤ v ∧ v ≤ N ∧ k ≤ v ∧ 1 ≤ m + k - v ∧ m + k - v ≤ N) then
                  Int.ofNat (natChoose m v * natChoose v k) * Int.ofNat (d_fn (m + k - v) * d_fn v)
                else 0)) := by
          -- Step 1: reverse outer sum i <-> m - v
          conv => lhs; arg 2; rw [finSumInt_rev (m + 1)]
          simp only [Nat.add_sub_cancel]
          have houter : finSumInt (m + 1) (fun v =>
              Int.ofNat (natChoose m (m - v) * finSumNat (m - (m - v) + 1) (fun j =>
                natChoose (m - (m - v)) j * surjCount N (m - j) * surjCount N (m - (m - v))))) =
              finSumInt (m + 1) (fun v => finSumInt (v + 1) (fun k =>
                Int.ofNat (natChoose m v * natChoose v k * surjCount N (m + k - v) * surjCount N v))) := by
            apply finSumInt_congr
            intro v hv
            have hmv : m - (m - v) = v := by omega
            rw [hmv, natChoose_symm m v (by omega), int_ofNat_mul, ofNat_finSumNat,
                ← finSumInt_mul_left, finSumInt_rev (v + 1)]
            simp only [Nat.add_sub_cancel]
            apply finSumInt_congr
            intro k hk
            have hvk : m - (v - k) = m + k - v := by omega
            rw [hvk, natChoose_symm v k (by omega), ← int_ofNat_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
          rw [houter, finSumInt_swap_tri m, ← finSumInt_mul_left, ← finSumInt_mul_left]
          apply finSumInt_congr
          intro k hk
          rw [← finSumInt_mul_left, ← Int.mul_assoc, ← finSumInt_mul_left]
          apply finSumInt_congr
          intro v hv
          by_cases hkv : k ≤ v
          · rw [ite_true hkv]
            by_cases hrange : (1 ≤ v ∧ v ≤ N ∧ 1 ≤ m + k - v ∧ m + k - v ≤ N)
            · have hall : 1 ≤ v ∧ v ≤ N ∧ k ≤ v ∧ 1 ≤ m + k - v ∧ m + k - v ≤ N :=
                ⟨hrange.1, hrange.2.1, hkv, hrange.2.2.1, hrange.2.2.2⟩
              rw [ite_true hall]
              have hu_eq := (hd_spec (m + k - v) hrange.2.2.1 hrange.2.2.2).1
              have hv_eq := (hd_spec v hrange.1 hrange.2.1).1
              rw [hu_eq, hv_eq]
              have hexp_eq : 2 * (2 ^ (m + k - v - 1) * 2 ^ (v - 1)) = 2 ^ (m - 1) * 2 ^ k := by
                have hpow_add : ∀ a b : Nat, (2 ^ a) * (2 ^ b) = 2 ^ (a + b) := by
                  intro a b; induction b with
                  | zero => simp
                  | succ b' ihb => rw [Nat.pow_succ, ← Nat.mul_assoc, ihb, ← Nat.pow_succ]; rfl
                rw [hpow_add, Nat.mul_comm 2 _, ← Nat.pow_succ, hpow_add]
                congr 1; omega
              have hnat_eq : 2 * (natChoose m v * natChoose v k * ((2 ^ (m + k - v - 1)) * d_fn (m + k - v)) * ((2 ^ (v - 1)) * d_fn v)) =
                  (2 ^ (m - 1)) * ((2 ^ k) * ((natChoose m v * natChoose v k) * (d_fn (m + k - v) * d_fn v))) := by
                calc 2 * (natChoose m v * natChoose v k * ((2 ^ (m + k - v - 1)) * d_fn (m + k - v)) * ((2 ^ (v - 1)) * d_fn v))
                    = (2 * (2 ^ (m + k - v - 1) * 2 ^ (v - 1))) * ((natChoose m v * natChoose v k) * (d_fn (m + k - v) * d_fn v)) := by grind
                  _ = (2 ^ (m - 1) * 2 ^ k) * ((natChoose m v * natChoose v k) * (d_fn (m + k - v) * d_fn v)) := by rw [hexp_eq]
                  _ = (2 ^ (m - 1)) * ((2 ^ k) * ((natChoose m v * natChoose v k) * (d_fn (m + k - v) * d_fn v))) := by grind
              have hint := congrArg Int.ofNat hnat_eq
              simp only [Int.ofNat_eq_natCast] at hint ⊢
              push_cast at hint ⊢
              rw [hint, ← Int.mul_assoc]
            · have hnall : ¬ (1 ≤ v ∧ v ≤ N ∧ k ≤ v ∧ 1 ≤ m + k - v ∧ m + k - v ≤ N) := by omega
              rw [ite_false hnall, Int.mul_zero]
              have hz : surjCount N (m + k - v) * surjCount N v = 0 := by
                by_cases hv0 : v = 0
                · subst hv0
                  have hs0 : surjCount N 0 = 0 := by
                    cases hN : N with | zero => have := pow2_pos r; omega | succ _ => rfl
                  rw [hs0, Nat.mul_zero]
                · by_cases hvN : N < v
                  · rw [surjCount_gt N v hvN, Nat.mul_zero]
                  · by_cases hu0 : m + k - v = 0
                    · rw [hu0]
                      have hs0 : surjCount N 0 = 0 := by
                        cases hN : N with | zero => have := pow2_pos r; omega | succ _ => rfl
                      rw [hs0, Nat.zero_mul]
                    · have huN : N < m + k - v := by omega
                      rw [surjCount_gt N (m + k - v) huN, Nat.zero_mul]
              have hprod0 : natChoose m v * natChoose v k * surjCount N (m + k - v) * surjCount N v = 0 := by
                calc natChoose m v * natChoose v k * surjCount N (m + k - v) * surjCount N v
                    = (natChoose m v * natChoose v k) * (surjCount N (m + k - v) * surjCount N v) := by grind
                  _ = 0 := by rw [hz, Nat.mul_zero]
              rw [hprod0]; rfl
          · have hnall : ¬ (1 ≤ v ∧ v ≤ N ∧ k ≤ v ∧ 1 ≤ m + k - v ∧ m + k - v ≤ N) := by omega
            rw [ite_false hkv, ite_false hnall, Int.mul_zero, Int.mul_zero]
        rw [hreindex] at hadd
        let Q_int : Int := finSumInt (m + 1) (fun k =>
          (2 ^ k : Int) * finSumInt (m + 1) (fun v =>
            if (1 ≤ v ∧ v ≤ N ∧ k ≤ v ∧ 1 ≤ m + k - v ∧ m + k - v ≤ N) then
              Int.ofNat (natChoose m v * natChoose v k) * Int.ofNat (d_fn (m + k - v) * d_fn v)
            else 0))
        change 2 * Int.ofNat (surjCount (2 ^ (r + 1)) m) = Int.ofNat (2 ^ (m - 1)) * Q_int at hadd
        -- Now evaluate altSign (m - 1) * Q_int modulo 8!
        -- First relate altSign (m - 1) * d_fn (m + k - v) * d_fn v = altSign (k + 1) * c_fn (m + k - v) * c_fn v!
        have halt_rel : ∀ u v k : Nat, 1 ≤ u → 1 ≤ v → u + v = m + k →
            altSign (m - 1) * Int.ofNat (d_fn u * d_fn v) = altSign (k + 1) * (c_fn u * c_fn v) := by
          intro u v k hu1 hv1 huv
          dsimp [c_fn]
          have halt_pow : ∀ t : Nat, altSign t = (-1 : Int) ^ t := by
            intro t; induction t with | zero => rfl | succ t' ih => rw [altSign_succ, ih, Int.pow_succ]; omega
          have hsign_eq : altSign (m - 1) = altSign (k + 1) * altSign (u - 1) * altSign (v - 1) := by
            -- (m - 1) + (k + 1) + (u - 1) + (v - 1) = m + k + u + v - 2 = 2*(m + k - 1), which is EVEN!
            have hev_sum : ((m - 1) + ((k + 1) + (u - 1) + (v - 1))) % 2 = 0 := by omega
            have hm_par : (m - 1) % 2 = ((k + 1) + (u - 1) + (v - 1)) % 2 := by omega
            have halt_mod : ∀ a b : Nat, a % 2 = b % 2 → altSign a = altSign b := by
              intro a b hab; unfold altSign; rw [hab]
            have halt_add : ∀ a b : Nat, altSign (a + b) = altSign a * altSign b := by
              intro a b; induction b with
              | zero => rw [Nat.add_zero]; change altSign a = altSign a * 1; omega
              | succ b' ihb => rw [← Nat.add_assoc, altSign_succ, ihb, altSign_succ]; grind
            rw [halt_mod _ _ hm_par, halt_add, halt_add]
          rw [hsign_eq]
          push_cast
          grind
        -- Define slices s0, s1, s2 (over k = 0, 1, 2):
        let s_slice (k : Nat) : Int :=
          finSumInt (m + 1) (fun v =>
            if (1 ≤ v ∧ v ≤ N ∧ k ≤ v ∧ 1 ≤ m + k - v ∧ m + k - v ≤ N) then
              Int.ofNat (natChoose m v * natChoose v k) * (c_fn (m + k - v) * c_fn v)
            else 0)
        have hQ_mod8 : Int.ofNat 8 ∣ (altSign (m - 1) * Q_int - (- s_slice 0 + 2 * s_slice 1 - 4 * s_slice 2)) := by
          dsimp only [Q_int]
          rw [← finSumInt_mul_left]
          have h3 : finSumInt (m + 1) (fun k =>
              altSign (m - 1) * ((2 ^ k : Int) * finSumInt (m + 1) (fun v =>
                if (1 ≤ v ∧ v ≤ N ∧ k ≤ v ∧ 1 ≤ m + k - v ∧ m + k - v ≤ N) then
                  Int.ofNat (natChoose m v * natChoose v k) * Int.ofNat (d_fn (m + k - v) * d_fn v)
                else 0))) =
              finSumInt (m + 1) (fun k => (2 ^ k : Int) * altSign (k + 1) * s_slice k) := by
            apply finSumInt_congr
            intro k hk
            dsimp only [s_slice]
            rw [← Int.mul_assoc, Int.mul_comm (altSign (m - 1)) ((2 : Int) ^ k), Int.mul_assoc,
                Int.mul_assoc ((2 : Int) ^ k) (altSign (k + 1))]
            congr 1
            rw [← finSumInt_mul_left, ← finSumInt_mul_left]
            apply finSumInt_congr
            intro v hv
            by_cases hc : (1 ≤ v ∧ v ≤ N ∧ k ≤ v ∧ 1 ≤ m + k - v ∧ m + k - v ≤ N)
            · rw [ite_true hc, ite_true hc]
              have hr := halt_rel (m + k - v) v k hc.2.2.2.1 hc.1 (by omega)
              grind
            · rw [ite_false hc, ite_false hc, Int.mul_zero, Int.mul_zero]
          rw [h3]
          -- Note s_slice k = 0 when k > m! Split k = 0, k = 1, k = 2, and k >= 3 (divisible by 8):
          have hsplit3 : finSumInt (m + 1) (fun k => (2 ^ k : Int) * altSign (k + 1) * s_slice k) =
              (- s_slice 0 + 2 * (if 1 ≤ m then s_slice 1 else 0) - 4 * (if 2 ≤ m then s_slice 2 else 0)) +
              finSumInt (m + 1) (fun k => if 3 ≤ k then (2 ^ k : Int) * altSign (k + 1) * s_slice k else 0) := by
            have h012 : (- s_slice 0 + 2 * (if 1 ≤ m then s_slice 1 else 0) - 4 * (if 2 ≤ m then s_slice 2 else 0)) =
                finSumInt (m + 1) (fun k => if k < 3 then (2 ^ k : Int) * altSign (k + 1) * s_slice k else 0) := by
              cases m with
              | zero => omega
              | succ m0 =>
                cases m0 with
                | zero =>
                  simp [finSumInt, altSign]
                | succ m1 =>
                  rw [finSumInt_succ_first (m1 + 2), finSumInt_succ_first (m1 + 1), finSumInt_succ_first m1]
                  have hz : finSumInt m1 (fun i => if i + 3 < 3 then (2 ^ (i + 3) : Int) * altSign (i + 4) * s_slice (i + 3) else 0) = 0 := by
                    rw [finSumInt_congr (g := fun _ => 0)]
                    · exact finSumInt_zero_fn m1
                    · intro i _
                      have hn3 : ¬ (i + 3 < 3) := by omega
                      exact ite_false hn3
                  change _ = (2 ^ 0 : Int) * altSign 1 * s_slice 0 +
                    ((2 ^ 1 : Int) * altSign 2 * s_slice 1 +
                     ((2 ^ 2 : Int) * altSign 3 * s_slice 2 +
                      finSumInt m1 (fun i => if i + 3 < 3 then (2 ^ (i + 3) : Int) * altSign (i + 4) * s_slice (i + 3) else 0)))
                  rw [hz]
                  have ha1 : altSign 1 = -1 := rfl
                  have ha2 : altSign 2 = 1 := rfl
                  have ha3 : altSign 3 = -1 := rfl
                  rw [ha1, ha2, ha3]
                  simp only [show 1 ≤ m1 + 2 by omega, show 2 ≤ m1 + 2 by omega, ↓reduceIte]
                  omega
            rw [h012, ← finSumInt_add]
            apply finSumInt_congr
            intro k _
            by_cases hk3 : k < 3
            · have hn : ¬ (3 ≤ k) := by omega
              rw [ite_true hk3, ite_false hn, Int.add_zero]
            · have hp : 3 ≤ k := by omega
              rw [ite_false hk3, ite_true hp, Int.zero_add]
          have hs1_vanish : (if 1 ≤ m then s_slice 1 else 0) = s_slice 1 := ite_true hm1
          have hs2_vanish : (if 2 ≤ m then s_slice 2 else 0) = s_slice 2 := by
            by_cases hm2 : 2 ≤ m
            · exact ite_true hm2
            · have hm_eq1 : m = 1 := by omega
              subst hm_eq1
              rw [ite_false (by omega : ¬ (2 ≤ 1))]
              dsimp only [s_slice]
              rw [finSumInt_succ 1, finSumInt_succ 0, finSumInt,
                  ite_false (by omega : ¬ (1 ≤ 0 ∧ 0 ≤ N ∧ 2 ≤ 0 ∧ 1 ≤ 1 + 2 - 0 ∧ 1 + 2 - 0 ≤ N)),
                  ite_false (by omega : ¬ (1 ≤ 1 ∧ 1 ≤ N ∧ 2 ≤ 1 ∧ 1 ≤ 1 + 2 - 1 ∧ 1 + 2 - 1 ≤ N))]
              rfl
          rw [hsplit3, hs1_vanish, hs2_vanish]
          have hcancel : ((- s_slice 0 + 2 * s_slice 1 - 4 * s_slice 2) +
              finSumInt (m + 1) (fun k => if 3 ≤ k then (2 ^ k : Int) * altSign (k + 1) * s_slice k else 0)) -
              (- s_slice 0 + 2 * s_slice 1 - 4 * s_slice 2) =
              finSumInt (m + 1) (fun k => if 3 ≤ k then (2 ^ k : Int) * altSign (k + 1) * s_slice k else 0) := by omega
          rw [hcancel]
          have hp2_int : ∀ t : Nat, (2 : Int) ^ t = Int.ofNat (2 ^ t) := by
            intro t; induction t with | zero => rfl | succ t' ih => rw [Int.pow_succ, ih, Nat.pow_succ]; rfl
          apply finSumInt_dvd
          intro k _
          by_cases hk3 : 3 ≤ k
          · rw [ite_true hk3, hp2_int k]
            obtain ⟨u, hu⟩ := int_pow2_dvd_eight hk3
            exact ⟨u * altSign (k + 1) * s_slice k, by rw [hu]; grind⟩
          · rw [ite_false hk3]; exact ⟨0, rfl⟩
        -- Next replace c_fn by cSpec inside (-s_slice 0 + 2*s_slice 1 - 4*s_slice 2) modulo 8!
        let s0_spec : Int := finSumInt (m + 1) (fun v =>
          if (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m) then
            Int.ofNat (natChoose m v) * (cSpec r (m - v) * cSpec r v)
          else 0)
        let s1_spec : Int := finSumInt (m + 1) (fun v =>
          if (1 ≤ v ∧ m ≤ N + v - 1 ∧ v ≤ N ∧ v ≤ m) then
            Int.ofNat (natChoose m v * v) * (cSpec r (m + 1 - v) * cSpec r v)
          else 0)
        let B2 : Int := finSumInt (m + 1) (fun v =>
          if (1 ≤ v ∧ m ≤ N + v - 2 ∧ v ≤ N) then
            Int.ofNat (natChoose m v * natChoose v 2)
          else 0)
        -- Helper: for any 1 <= u <= N, c_fn u is odd (`2 | c_fn u - 1`) and `4 | c_fn u - cSpec r u`!
        have hc_odd : ∀ u : Nat, 1 ≤ u → u ≤ N → Int.ofNat 2 ∣ (c_fn u - 1) := by
          intro u hu1 huN
          obtain ⟨_, hd_odd, _⟩ := hd_spec u hu1 huN
          change Int.ofNat 2 ∣ (altSign (u - 1) * Int.ofNat (d_fn u) - 1)
          have hd_eq : Int.ofNat (d_fn u) = 2 * Int.ofNat (d_fn u / 2) + 1 := by
            simp only [Int.ofNat_eq_natCast]; omega
          rw [hd_eq]
          have has : altSign (u - 1) = 1 ∨ altSign (u - 1) = -1 := by
            unfold altSign; by_cases h : (u - 1) % 2 = 0 <;> simp [h]
          rcases has with h1 | hm1_s
          · rw [h1]; exact ⟨Int.ofNat (d_fn u / 2), by simp only [Int.ofNat_eq_natCast]; omega⟩
          · rw [hm1_s]; exact ⟨- Int.ofNat (d_fn u / 2) - 1, by simp only [Int.ofNat_eq_natCast]; omega⟩
        -- 1) s_slice 0 ≡ s0_spec (mod 8)!
        have hs0_mod8 : Int.ofNat 8 ∣ (s_slice 0 - s0_spec) := by
          have hsub : ∀ L (f g : Nat → Int), finSumInt L f - finSumInt L g = finSumInt L (fun v => f v - g v) := by
            intro L f g; induction L with | zero => rfl | succ L' ih => rw [finSumInt_succ, finSumInt_succ, finSumInt_succ, ← ih]; omega
          let diff0 (v : Nat) : Int :=
            if (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m) then
              Int.ofNat (natChoose m v) * (c_fn (m - v) * c_fn v - cSpec r (m - v) * cSpec r v)
            else 0
          have hcongr0 : s_slice 0 - s0_spec = finSumInt (m + 1) diff0 := by
            dsimp only [s_slice, s0_spec]
            rw [hsub]
            apply finSumInt_congr
            intro v hv
            dsimp only [diff0]
            have hiff : (1 ≤ v ∧ v ≤ N ∧ 0 ≤ v ∧ 1 ≤ m + 0 - v ∧ m + 0 - v ≤ N) ↔
                (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m) := by omega
            by_cases hc : (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m)
            · have hc' := hiff.mpr hc
              rw [ite_true hc', ite_true hc, ite_true hc, Nat.add_zero, natChoose_zero_right, Nat.mul_one]
              grind
            · have hnc' : ¬ (1 ≤ v ∧ v ≤ N ∧ 0 ≤ v ∧ 1 ≤ m + 0 - v ∧ m + 0 - v ≤ N) := fun h => hc (hiff.mp h)
              rw [ite_false hnc', ite_false hc, ite_false hc, Int.sub_self]
          rw [hcongr0]
          let H_m := (m + 1) / 2
          have hpair : finSumInt (m + 1) diff0 =
              finSumInt (m + 1) (fun v => if v < H_m then 2 * diff0 v else if 2 * v = m then diff0 v else 0) := by
            have hsym_d : ∀ v, v ≤ m → diff0 (m - v) = diff0 v := by
              intro v hv
              dsimp [diff0]
              have hiff : (1 ≤ m - v ∧ m ≤ N + (m - v) ∧ m - v ≤ N ∧ (m - v) + 1 ≤ m) ↔
                  (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m) := by omega
              by_cases hc : (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m)
              · have hc' := hiff.mpr hc
                have hm_sub : m - (m - v) = v := by omega
                rw [ite_true hc', ite_true hc, hm_sub, natChoose_symm m v hv]
                grind
              · have hnc' : ¬ (1 ≤ m - v ∧ m ≤ N + (m - v) ∧ m - v ≤ N ∧ (m - v) + 1 ≤ m) := fun h => hc (hiff.mp h)
                rw [ite_false hnc', ite_false hc]
            have hlow_high : finSumInt (m + 1) diff0 =
                finSumInt (m + 1) (fun v => if v < H_m then diff0 v else 0) +
                finSumInt (m + 1) (fun v => if 2 * v = m then diff0 v else 0) +
                finSumInt (m + 1) (fun v => if H_m ≤ v ∧ 2 * v ≠ m then diff0 v else 0) := by
              rw [← finSumInt_add, ← finSumInt_add]
              apply finSumInt_congr
              intro v _
              by_cases h1 : v < H_m
              · have hn2 : ¬ (2 * v = m) := by dsimp [H_m] at h1; omega
                have hn3 : ¬ (H_m ≤ v ∧ 2 * v ≠ m) := by omega
                rw [ite_true h1, ite_false hn2, ite_false hn3]; omega
              · by_cases h2 : 2 * v = m
                · have hn3 : ¬ (H_m ≤ v ∧ 2 * v ≠ m) := by omega
                  rw [ite_false h1, ite_true h2, ite_false hn3]; omega
                · have h3 : H_m ≤ v ∧ 2 * v ≠ m := by omega
                  rw [ite_false h1, ite_false h2, ite_true h3]; omega
            have hrev : finSumInt (m + 1) (fun v => if H_m ≤ v ∧ 2 * v ≠ m then diff0 v else 0) =
                finSumInt (m + 1) (fun v => if v < H_m then diff0 v else 0) := by
              conv => lhs; rw [finSumInt_rev (m + 1)]
              apply finSumInt_congr
              intro v hv
              simp only [Nat.add_sub_cancel]
              by_cases hlt : v < H_m
              · have hc : H_m ≤ m - v ∧ 2 * (m - v) ≠ m := by dsimp [H_m] at hlt ⊢; omega
                rw [ite_true hc, ite_true hlt, hsym_d v (by omega)]
              · have hnc : ¬ (H_m ≤ m - v ∧ 2 * (m - v) ≠ m) := by dsimp [H_m] at hlt ⊢; omega
                rw [ite_false hnc, ite_false hlt]
            rw [hlow_high, hrev, ← finSumInt_add, ← finSumInt_add]
            apply finSumInt_congr
            intro v _
            by_cases h1 : v < H_m
            · rw [ite_true h1, ite_true h1]; omega
            · rw [ite_false h1, ite_false h1]; omega
          rw [hpair]
          apply finSumInt_dvd
          intro v _
          by_cases h1 : v < H_m
          · rw [ite_true h1]
            dsimp [diff0]
            by_cases hc : (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m)
            · rw [ite_true hc]
              obtain ⟨u1, hu1⟩ := (hd_spec (m - v) (by omega) (by omega)).2.2
              obtain ⟨u2, hu2⟩ := (hd_spec v hc.1 hc.2.2.1).2.2
              refine ⟨Int.ofNat (natChoose m v) * (u1 * c_fn v + cSpec r (m - v) * u2), ?_⟩
              have hprod_diff : c_fn (m - v) * c_fn v - cSpec r (m - v) * cSpec r v =
                  (c_fn (m - v) - cSpec r (m - v)) * c_fn v + cSpec r (m - v) * (c_fn v - cSpec r v) := by grind
              rw [hprod_diff, hu1, hu2]
              simp only [Int.ofNat_eq_natCast]; grind
            · rw [ite_false hc, Int.mul_zero]; exact ⟨0, rfl⟩
          · rw [ite_false h1]
            by_cases h2 : 2 * v = m
            · rw [ite_true h2]
              dsimp [diff0]
              by_cases hc : (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m)
              · rw [ite_true hc]
                have hmv : m - v = v := by omega
                rw [hmv]
                have hcs_sq : cSpec r v * cSpec r v = 1 := by
                  rw [cSpec_eq_one_sub_two_chi hr2 hc.1 hc.2.2.1]
                  unfold chiSpec
                  by_cases hch : 2 ^ (r - 1) < v ∧ v ≤ 2 ^ r - 2
                  · rw [ite_true hch]; rfl
                  · rw [ite_false hch]; rfl
                rw [hcs_sq]
                obtain ⟨q, hq⟩ := odd_sq_mod8 (c_fn v) (hc_odd v hc.1 hc.2.2.1)
                exact ⟨Int.ofNat (natChoose m v) * q, by rw [hq]; simp only [Int.ofNat_eq_natCast]; grind⟩
              · rw [ite_false hc]; exact ⟨0, rfl⟩
            · rw [ite_false h2]; exact ⟨0, rfl⟩
        -- 2) 2 * s_slice 1 ≡ 2 * s1_spec (mod 8) (i.e. 4 | s_slice 1 - s1_spec)!
        have hs1_mod8 : Int.ofNat 8 ∣ (2 * s_slice 1 - 2 * s1_spec) := by
          suffices h4 : Int.ofNat 4 ∣ (s_slice 1 - s1_spec) by
            obtain ⟨u, hu⟩ := h4
            exact ⟨u, by simp only [Int.ofNat_eq_natCast] at hu ⊢; omega⟩
          have hsub : ∀ L (f g : Nat → Int), finSumInt L f - finSumInt L g = finSumInt L (fun v => f v - g v) := by
            intro L f g; induction L with | zero => rfl | succ L' ih => rw [finSumInt_succ, finSumInt_succ, finSumInt_succ, ← ih]; omega
          change Int.ofNat 4 ∣ (finSumInt (m + 1) _ - finSumInt (m + 1) _)
          rw [hsub]
          apply finSumInt_dvd
          intro v hv
          have hiff : (1 ≤ v ∧ v ≤ N ∧ 1 ≤ v ∧ 1 ≤ m + 1 - v ∧ m + 1 - v ≤ N) ↔
              (1 ≤ v ∧ m ≤ N + v - 1 ∧ v ≤ N ∧ v ≤ m) := by omega
          by_cases hc : (1 ≤ v ∧ m ≤ N + v - 1 ∧ v ≤ N ∧ v ≤ m)
          · have hc' := hiff.mpr hc
            rw [ite_true hc', ite_true hc, natChoose_one_right v]
            obtain ⟨u1, hu1⟩ := (hd_spec (m + 1 - v) (by omega) (by omega)).2.2
            obtain ⟨u2, hu2⟩ := (hd_spec v hc.1 hc.2.2.1).2.2
            refine ⟨Int.ofNat (natChoose m v * v) * (u1 * c_fn v + cSpec r (m + 1 - v) * u2), ?_⟩
            have hprod_diff : Int.ofNat (natChoose m v * v) * (c_fn (m + 1 - v) * c_fn v) -
                Int.ofNat (natChoose m v * v) * (cSpec r (m + 1 - v) * cSpec r v) =
                Int.ofNat (natChoose m v * v) * ((c_fn (m + 1 - v) - cSpec r (m + 1 - v)) * c_fn v +
                  cSpec r (m + 1 - v) * (c_fn v - cSpec r v)) := by grind
            rw [hprod_diff, hu1, hu2]
            simp only [Int.ofNat_eq_natCast]; grind
          · have hnc' : ¬ (1 ≤ v ∧ v ≤ N ∧ 1 ≤ v ∧ 1 ≤ m + 1 - v ∧ m + 1 - v ≤ N) := fun h => hc (hiff.mp h)
            rw [ite_false hnc', ite_false hc]; exact ⟨0, rfl⟩
        -- 3) 4 * s_slice 2 ≡ 4 * B2 (mod 8) (i.e. 2 | s_slice 2 - B2)!
        have hs2_mod8 : Int.ofNat 8 ∣ (4 * s_slice 2 - 4 * B2) := by
          suffices h2 : Int.ofNat 2 ∣ (s_slice 2 - B2) by
            obtain ⟨u, hu⟩ := h2
            exact ⟨u, by simp only [Int.ofNat_eq_natCast] at hu ⊢; omega⟩
          have hsub : ∀ L (f g : Nat → Int), finSumInt L f - finSumInt L g = finSumInt L (fun v => f v - g v) := by
            intro L f g; induction L with | zero => rfl | succ L' ih => rw [finSumInt_succ, finSumInt_succ, finSumInt_succ, ← ih]; omega
          change Int.ofNat 2 ∣ (finSumInt (m + 1) _ - finSumInt (m + 1) _)
          rw [hsub]
          apply finSumInt_dvd
          intro v hv
          by_cases hv2 : 2 ≤ v
          · have hiff : (1 ≤ v ∧ v ≤ N ∧ 2 ≤ v ∧ 1 ≤ m + 2 - v ∧ m + 2 - v ≤ N) ↔
                (1 ≤ v ∧ m ≤ N + v - 2 ∧ v ≤ N) := by omega
            by_cases hc : (1 ≤ v ∧ m ≤ N + v - 2 ∧ v ≤ N)
            · have hc' := hiff.mpr hc
              rw [ite_true hc', ite_true hc]
              obtain ⟨u1, hu1⟩ := hc_odd (m + 2 - v) (by omega) (by omega)
              obtain ⟨u2, hu2⟩ := hc_odd v hc.1 hc.2.2
              refine ⟨Int.ofNat (natChoose m v * natChoose v 2) * (u1 * c_fn v + u2), ?_⟩
              have hprod : Int.ofNat (natChoose m v * natChoose v 2) * (c_fn (m + 2 - v) * c_fn v) -
                  Int.ofNat (natChoose m v * natChoose v 2) =
                  Int.ofNat (natChoose m v * natChoose v 2) * ((c_fn (m + 2 - v) - 1) * c_fn v + (c_fn v - 1)) := by grind
              rw [hprod, hu1, hu2]
              simp only [Int.ofNat_eq_natCast]; grind
            · have hnc' : ¬ (1 ≤ v ∧ v ≤ N ∧ 2 ≤ v ∧ 1 ≤ m + 2 - v ∧ m + 2 - v ≤ N) := fun h => hc (hiff.mp h)
              rw [ite_false hnc', ite_false hc]; exact ⟨0, rfl⟩
          · have hc20 : natChoose v 2 = 0 := natChoose_gt v 2 (by omega)
            rw [hc20, Nat.mul_zero]
            have hz_l : (if (1 ≤ v ∧ v ≤ N ∧ 2 ≤ v ∧ 1 ≤ m + 2 - v ∧ m + 2 - v ≤ N) then Int.ofNat 0 * (c_fn (m + 2 - v) * c_fn v) else 0) = 0 :=
              ite_false (fun h => hv2 h.2.2.1)
            have hz_r : (if (1 ≤ v ∧ m ≤ N + v - 2 ∧ v ≤ N) then Int.ofNat 0 else 0) = 0 := by
              by_cases hc : 1 ≤ v ∧ m ≤ N + v - 2 ∧ v ≤ N
              · rw [ite_true hc]; rfl
              · rw [ite_false hc]
            rw [hz_l, hz_r]; exact ⟨0, rfl⟩
        -- 4) Decompose s0_spec and 2 * s1_spec via cSpec = 1 - 2 * chiSpec!
        let B0 : Int := finSumInt (m + 1) (fun v =>
          if (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m) then Int.ofNat (natChoose m v) else 0)
        let D0h : Int := finSumInt (m + 1) (fun v =>
          if (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m) then Int.ofNat (natChoose m v) * chiSpec r v else 0)
        let B1 : Int := finSumInt (m + 1) (fun v =>
          if (1 ≤ v ∧ m ≤ N + v - 1 ∧ v ≤ N ∧ v ≤ m) then Int.ofNat (natChoose m v * v) else 0)
        have hs0_spec_mod8 : Int.ofNat 8 ∣ (s0_spec - (B0 - 4 * D0h)) := by
          let D0_m : Int := finSumInt (m + 1) (fun v =>
            if (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m) then Int.ofNat (natChoose m v) * chiSpec r (m - v) else 0)
          let D0_q : Int := finSumInt (m + 1) (fun v =>
            if (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m) then Int.ofNat (natChoose m v) * (chiSpec r (m - v) * chiSpec r v) else 0)
          have hlin_sym : D0_m = D0h := by
            dsimp [D0_m, D0h]
            conv => lhs; rw [finSumInt_rev (m + 1)]
            apply finSumInt_congr
            intro v hv
            simp only [Nat.add_sub_cancel]
            have hiff : (1 ≤ m - v ∧ m ≤ N + (m - v) ∧ m - v ≤ N ∧ (m - v) + 1 ≤ m) ↔
                (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m) := by omega
            by_cases hc : (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m)
            · have hc' := hiff.mpr hc
              have hmv : m - (m - v) = v := by omega
              rw [ite_true hc', ite_true hc, hmv, natChoose_symm m v (by omega)]
            · have hnc' : ¬ (1 ≤ m - v ∧ m ≤ N + (m - v) ∧ m - v ≤ N ∧ (m - v) + 1 ≤ m) := fun h => hc (hiff.mp h)
              rw [ite_false hnc', ite_false hc]
          have hexpand : s0_spec = B0 - 2 * D0_m - 2 * D0h + 4 * D0_q := by
            have h1 : B0 - 2 * D0_m - 2 * D0h + 4 * D0_q =
                B0 + (-2) * D0_m + (-2) * D0h + 4 * D0_q := by omega
            rw [h1]
            dsimp [s0_spec, B0, D0_m, D0h, D0_q]
            rw [← finSumInt_mul_left, ← finSumInt_mul_left, ← finSumInt_mul_left,
                ← finSumInt_add, ← finSumInt_add, ← finSumInt_add]
            apply finSumInt_congr
            intro v hv
            by_cases hc : (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m)
            · rw [ite_true hc, ite_true hc, ite_true hc, ite_true hc, ite_true hc]
              rw [cSpec_eq_one_sub_two_chi hr2 (by omega) (by omega),
                  cSpec_eq_one_sub_two_chi hr2 hc.1 hc.2.2.1]
              grind
            · rw [ite_false hc, ite_false hc, ite_false hc, ite_false hc, ite_false hc]; omega
          have hq_even : Int.ofNat 2 ∣ D0_q := by
            dsimp [D0_q]
            apply symm_finSumInt_even m
            · intro v hv
              have hiff : (1 ≤ m - v ∧ m ≤ N + (m - v) ∧ m - v ≤ N ∧ (m - v) + 1 ≤ m) ↔
                  (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m) := by omega
              by_cases hc : (1 ≤ v ∧ m ≤ N + v ∧ v ≤ N ∧ v + 1 ≤ m)
              · have hc' := hiff.mpr hc
                have hmv : m - (m - v) = v := by omega
                rw [ite_true hc', ite_true hc, hmv, natChoose_symm m v hv]
                grind
              · have hnc' : ¬ (1 ≤ m - v ∧ m ≤ N + (m - v) ∧ m - v ≤ N ∧ (m - v) + 1 ≤ m) := fun h => hc (hiff.mp h)
                rw [ite_false hnc', ite_false hc]
            · intro h hm_2h
              by_cases hc : (1 ≤ h ∧ m ≤ N + h ∧ h ≤ N ∧ h + 1 ≤ m)
              · rw [ite_true hc]
                obtain ⟨u, hu⟩ := central_binom_even h hc.1
                rw [hm_2h, hu]
                exact ⟨Int.ofNat u * (chiSpec r (2 * h - h) * chiSpec r h), by simp only [Int.ofNat_eq_natCast]; push_cast; grind⟩
              · rw [ite_false hc]; exact ⟨0, rfl⟩
          rw [hexpand, hlin_sym]
          obtain ⟨uq, huq⟩ := hq_even
          refine ⟨uq, ?_⟩
          rw [huq]; simp only [Int.ofNat_eq_natCast]; omega
        have hs1_spec_mod8 : Int.ofNat 8 ∣ (2 * s1_spec - 2 * B1) := by
          let D1_a : Int := finSumInt (m + 1) (fun v =>
            if (1 ≤ v ∧ m ≤ N + v - 1 ∧ v ≤ N ∧ v ≤ m) then Int.ofNat (natChoose m v * v) * chiSpec r (m + 1 - v) else 0)
          let D1_b : Int := finSumInt (m + 1) (fun v =>
            if (1 ≤ v ∧ m ≤ N + v - 1 ∧ v ≤ N ∧ v ≤ m) then Int.ofNat (natChoose m v * v) * chiSpec r v else 0)
          let D1_q : Int := finSumInt (m + 1) (fun v =>
            if (1 ≤ v ∧ m ≤ N + v - 1 ∧ v ≤ N ∧ v ≤ m) then Int.ofNat (natChoose m v * v) * (chiSpec r (m + 1 - v) * chiSpec r v) else 0)
          have hsym1 : D1_a = D1_b := by
            change finSumInt (m + 1) _ = finSumInt (m + 1) _
            rw [finSumInt_succ_first m, finSumInt_succ_first m,
                ite_false (by omega : ¬ (1 ≤ 0 ∧ m ≤ N + 0 - 1 ∧ 0 ≤ N ∧ 0 ≤ m)),
                ite_false (by omega : ¬ (1 ≤ 0 ∧ m ≤ N + 0 - 1 ∧ 0 ≤ N ∧ 0 ≤ m)),
                Int.zero_add, Int.zero_add]
            conv => lhs; rw [finSumInt_rev m]
            apply finSumInt_congr
            intro w hw
            have hv_sym : m + 1 - (m - 1 - w + 1) = w + 1 := by omega
            have hiff : (1 ≤ m - 1 - w + 1 ∧ m ≤ N + (m - 1 - w + 1) - 1 ∧ m - 1 - w + 1 ≤ N ∧ m - 1 - w + 1 ≤ m) ↔
                (1 ≤ w + 1 ∧ m ≤ N + (w + 1) - 1 ∧ w + 1 ≤ N ∧ w + 1 ≤ m) := by omega
            by_cases hc : (1 ≤ w + 1 ∧ m ≤ N + (w + 1) - 1 ∧ w + 1 ≤ N ∧ w + 1 ≤ m)
            · have hc' := hiff.mpr hc
              rw [ite_true hc', ite_true hc, hv_sym]
              cases hm_c : m with
              | zero => omega
              | succ m' =>
                have hmw : m' + 1 - 1 - w + 1 = (m' - w) + 1 := by omega
                rw [hmw]
                have h1 := natChoose_mul_succ m' (m' - w)
                have h2 := natChoose_mul_succ m' w
                have hs := natChoose_symm m' w (by omega)
                have heq_nat : natChoose (m' + 1) ((m' - w) + 1) * ((m' - w) + 1) =
                    natChoose (m' + 1) (w + 1) * (w + 1) := by
                  rw [Nat.mul_comm, h1, hs, ← h2, Nat.mul_comm]
                rw [heq_nat]
            · have hnc' : ¬ (1 ≤ m - 1 - w + 1 ∧ m ≤ N + (m - 1 - w + 1) - 1 ∧ m - 1 - w + 1 ≤ N ∧ m - 1 - w + 1 ≤ m) :=
                fun h => hc (hiff.mp h)
              rw [ite_false hnc', ite_false hc]
          have hexp1 : 2 * s1_spec - 2 * B1 = (-4) * D1_a + (-4) * D1_b + 8 * D1_q := by
            have h1 : 2 * s1_spec - 2 * B1 = 2 * s1_spec + (-2) * B1 := by omega
            rw [h1]
            dsimp [s1_spec, B1, D1_a, D1_b, D1_q]
            rw [← finSumInt_mul_left, ← finSumInt_mul_left, ← finSumInt_mul_left,
                ← finSumInt_mul_left, ← finSumInt_mul_left,
                ← finSumInt_add, ← finSumInt_add, ← finSumInt_add]
            apply finSumInt_congr
            intro v _
            by_cases hc : (1 ≤ v ∧ m ≤ N + v - 1 ∧ v ≤ N ∧ v ≤ m)
            · rw [ite_true hc, ite_true hc, ite_true hc, ite_true hc, ite_true hc]
              rw [cSpec_eq_one_sub_two_chi hr2 (by omega) (by omega),
                  cSpec_eq_one_sub_two_chi hr2 hc.1 hc.2.2.1]
              grind
            · rw [ite_false hc, ite_false hc, ite_false hc, ite_false hc, ite_false hc]; omega
          rw [hexp1, hsym1]
          exact ⟨D1_q - D1_b, by simp only [Int.ofNat_eq_natCast]; omega⟩
        -- 5) Combine our 4 clean sub-lemmas (`slice_B0_mod8`, `slice_D0_half_mod2`, `slice_B1_mod4`, `slice_B2_mod2`)!
        let H := 2 ^ (r - 1)
        let exp0 : Int := if m == 1 then 0 else if (m == 2 ∨ (N + 2 ≤ m ∧ m ≤ N + H)) then 2 else 6
        let expD : Int := if (N + H + 1 ≤ m ∧ m ≤ 2 * N - 2) then 1 else 0
        let exp1 : Int := if m == 1 then 1 else if m == N + 1 then 2 else 0
        let exp2 : Int := if m == 2 then 1 else 0
        obtain ⟨uB0, huB0⟩ := slice_B0_mod8 hr2 hm1 hm2N
        obtain ⟨uD0, huD0⟩ := slice_D0_half_mod2 hr2 hm1 hm2N
        obtain ⟨uB1, huB1⟩ := slice_B1_mod4 hr2 hm1 hm2N
        obtain ⟨uB2, huB2⟩ := slice_B2_mod2 hr2 hm1 hm2N
        change B0 - exp0 = Int.ofNat 8 * uB0 at huB0
        change D0h - expD = Int.ofNat 2 * uD0 at huD0
        change B1 - exp1 = Int.ofNat 4 * uB1 at huB1
        change B2 - exp2 = Int.ofNat 2 * uB2 at huB2
        obtain ⟨uq0, huq0⟩ := hQ_mod8
        obtain ⟨us0, hus0⟩ := hs0_mod8
        obtain ⟨us1, hus1⟩ := hs1_mod8
        obtain ⟨us2, hus2⟩ := hs2_mod8
        obtain ⟨usp0, husp0⟩ := hs0_spec_mod8
        obtain ⟨usp1, husp1⟩ := hs1_spec_mod8
        have hcomb_exp : Int.ofNat 8 ∣ ((-(exp0 - 4 * expD) + 2 * exp1 - 4 * exp2) - 2 * cSpec (r + 1) m) := by
          have hc_r1 : cSpec (r + 1) m = (if m ≤ N then 1 else if N + N - 1 ≤ m then 1 else -1) := by
            unfold cSpec
            rw [ite_false (by rw [nat_beq_false_of_ne (by omega : r + 1 ≠ 1)]; intro h; cases h)]
            simp only [Nat.add_sub_cancel]
            rw [h2N]
          rw [hc_r1]
          dsimp only [exp0, expD, exp1, exp2]
          have hH_ge2 : 2 ≤ H := by
            have hex : ∃ t, r - 1 = t + 1 := ⟨r - 2, by omega⟩
            obtain ⟨t, ht⟩ := hex; dsimp [H]; rw [ht, Nat.pow_succ]; have := pow2_pos t; omega
          have hNH : N = 2 * H := pow2_ge_two_mul (by omega)
          by_cases hm_eq1 : m = 1
          · subst hm_eq1
            have h12_f : ¬ ((1 == 2) = true) := by intro h; cases h
            rw [ite_true (beq_self_eq_true 1),
                ite_false (by omega : ¬ (N + H + 1 ≤ 1 ∧ 1 ≤ 2 * N - 2)),
                ite_true (beq_self_eq_true 1),
                ite_false h12_f,
                ite_true (by omega : 1 ≤ N)]
            exact ⟨0, rfl⟩
          · have hne1_b : ¬ ((m == 1) = true) := by rw [nat_beq_false_of_ne hm_eq1]; intro h; cases h
            rw [ite_false hne1_b, ite_false hne1_b]
            by_cases hm_eq2 : m = 2
            · subst hm_eq2
              rw [ite_true (Or.inl (beq_self_eq_true 2)),
                  ite_false (by omega : ¬ (N + H + 1 ≤ 2 ∧ 2 ≤ 2 * N - 2)),
                  ite_false (by rw [nat_beq_false_of_ne (by omega : 2 ≠ N + 1)]; intro h; cases h),
                  ite_true (beq_self_eq_true 2),
                  ite_true (by omega : 2 ≤ N)]
              exact ⟨-1, rfl⟩
            · have hne2_b : ¬ ((m == 2) = true) := by rw [nat_beq_false_of_ne hm_eq2]; intro h; cases h
              rw [ite_false hne2_b]
              by_cases hm_leN : m ≤ N
              · have hno0 : ¬ ((m == 2) = true ∨ (N + 2 ≤ m ∧ m ≤ N + H)) := by
                  rintro (h | _)
                  · exact hne2_b h
                  · omega
                rw [ite_false hno0,
                    ite_false (by omega : ¬ (N + H + 1 ≤ m ∧ m ≤ 2 * N - 2)),
                    ite_false (by rw [nat_beq_false_of_ne (by omega : m ≠ N + 1)]; intro h; cases h),
                    ite_true hm_leN]
                exact ⟨-1, rfl⟩
              · rw [ite_false hm_leN]
                by_cases hm_N1 : m = N + 1
                · subst hm_N1
                  have hno0 : ¬ ((N + 1 == 2) = true ∨ (N + 2 ≤ N + 1 ∧ N + 1 ≤ N + H)) := by
                    rintro (h | _)
                    · exact hne2_b h
                    · omega
                  rw [ite_false hno0,
                      ite_false (by omega : ¬ (N + H + 1 ≤ N + 1 ∧ N + 1 ≤ 2 * N - 2)),
                      ite_true (beq_self_eq_true (N + 1)),
                      ite_false (by omega : ¬ (N + N - 1 ≤ N + 1))]
                  exact ⟨0, rfl⟩
                · have hneN1_b : ¬ ((m == N + 1) = true) := by
                    rw [nat_beq_false_of_ne hm_N1]; intro h; cases h
                  rw [ite_false hneN1_b]
                  by_cases hm_NH : m ≤ N + H
                  · have hyes0 : (m == 2) = true ∨ (N + 2 ≤ m ∧ m ≤ N + H) := Or.inr ⟨by omega, hm_NH⟩
                    rw [ite_true hyes0,
                        ite_false (by omega : ¬ (N + H + 1 ≤ m ∧ m ≤ 2 * N - 2)),
                        ite_false (by omega : ¬ (N + N - 1 ≤ m))]
                    exact ⟨0, rfl⟩
                  · have hno0 : ¬ ((m == 2) = true ∨ (N + 2 ≤ m ∧ m ≤ N + H)) := by
                      rintro (h | _)
                      · exact hne2_b h
                      · omega
                    rw [ite_false hno0]
                    by_cases hm_2N2 : m ≤ 2 * N - 2
                    · have hyesD : N + H + 1 ≤ m ∧ m ≤ 2 * N - 2 := ⟨by omega, hm_2N2⟩
                      rw [ite_true hyesD,
                          ite_false (by omega : ¬ (N + N - 1 ≤ m))]
                      exact ⟨0, rfl⟩
                    · rw [ite_false (by omega : ¬ (N + H + 1 ≤ m ∧ m ≤ 2 * N - 2)),
                          ite_true (by omega : N + N - 1 ≤ m)]
                      exact ⟨-1, rfl⟩
        obtain ⟨uce, huce⟩ := hcomb_exp
        have hQ_final : Int.ofNat 8 ∣ (altSign (m - 1) * Q_int - 2 * cSpec (r + 1) m) := by
          refine ⟨uq0 - us0 + us1 - us2 - usp0 + usp1 - uB0 + uD0 + uB1 - uB2 + uce, ?_⟩
          simp only [Int.ofNat_eq_natCast] at huq0 hus0 hus1 hus2 husp0 husp1 huB0 huD0 huB1 huB2 huce ⊢
          omega
        -- Deduce Q_int is positive, even (`Q_int = 2 * d`), `d` is odd, and `4 | altSign (m - 1) * d - cSpec (r + 1) m`!
        have hQ_nonneg : 0 ≤ Q_int := by
          have hp2_pos : (0 : Int) < Int.ofNat (2 ^ (m - 1)) := by
            have := pow2_pos (m - 1); simp only [Int.ofNat_eq_natCast]; omega
          have hlhs_nonneg : (0 : Int) ≤ 2 * Int.ofNat (surjCount (2 ^ (r + 1)) m) := by
            simp only [Int.ofNat_eq_natCast]; omega
          rw [hadd] at hlhs_nonneg
          by_contra hneg
          have hlt0 : Q_int < 0 := by omega
          have hmul_neg : Int.ofNat (2 ^ (m - 1)) * Q_int < Int.ofNat (2 ^ (m - 1)) * 0 :=
            Int.mul_lt_mul_of_pos_left hlt0 hp2_pos
          rw [Int.mul_zero] at hmul_neg
          omega
        obtain ⟨w8, hw8⟩ := hQ_final
        have has_pm : altSign (m - 1) = 1 ∨ altSign (m - 1) = -1 := by
          unfold altSign; by_cases h : (m - 1) % 2 = 0 <;> simp [h]
        have hcs_pm : cSpec (r + 1) m = 1 ∨ cSpec (r + 1) m = -1 := by
          unfold cSpec
          rw [ite_false (by rw [nat_beq_false_of_ne (by omega : r + 1 ≠ 1)]; intro h; cases h)]
          by_cases h1 : m ≤ 2 ^ (r + 1 - 1)
          · rw [ite_true h1]; exact Or.inl rfl
          · rw [ite_false h1]
            by_cases h2 : 2 ^ (r + 1) - 1 ≤ m
            · rw [ite_true h2]; exact Or.inl rfl
            · rw [ite_false h2]; exact Or.inr rfl
        have hQ_even_nat : ∃ d : Nat, Q_int = 2 * Int.ofNat d ∧ d % 2 = 1 := by
          have hQ_mod4 : Q_int % 4 = 2 := by
            rcases has_pm with ha1 | ham1 <;> rcases hcs_pm with hc1 | hcm1
            · rw [ha1, hc1] at hw8; simp only [Int.ofNat_eq_natCast] at hw8; omega
            · rw [ha1, hcm1] at hw8; simp only [Int.ofNat_eq_natCast] at hw8; omega
            · rw [ham1, hc1] at hw8; simp only [Int.ofNat_eq_natCast] at hw8; omega
            · rw [ham1, hcm1] at hw8; simp only [Int.ofNat_eq_natCast] at hw8; omega
          let d : Nat := (Q_int / 2).toNat
          have hd_int : Int.ofNat d = Q_int / 2 := by
            dsimp only [d]
            rw [Int.ofNat_eq_natCast]
            exact Int.toNat_of_nonneg (by omega)
          refine ⟨d, ?_, ?_⟩
          · simp only [Int.ofNat_eq_natCast] at hd_int ⊢; omega
          · simp only [Int.ofNat_eq_natCast] at hd_int; omega
        obtain ⟨d, hQd, hd_odd⟩ := hQ_even_nat
        refine ⟨d, ?_, hd_odd, ?_⟩
        · rw [hQd] at hadd
          have h2cancel : Int.ofNat (surjCount (2 ^ (r + 1)) m) = Int.ofNat ((2 ^ (m - 1)) * d) := by
            simp only [Int.ofNat_eq_natCast] at hadd ⊢; push_cast; grind
          exact Int.ofNat.inj h2cancel
        · rw [hQd, show altSign (m - 1) * (2 * Int.ofNat d) = 2 * (altSign (m - 1) * Int.ofNat d) by grind] at hw8
          refine ⟨w8, ?_⟩
          dsimp only [r] at hw8
          simp only [Int.ofNat_eq_natCast] at hw8 ⊢; omega

/-! ### Construction of `E_r(w)` and Standard Eisenstein Irreducibility of `halfSigmoidPoly (2^r)` -/

def cCoeff2Pow (r m : Nat) : Int :=
  altSign (m - 1) * Int.ofNat (surjCount (2 ^ r) m / (2 ^ (m - 1)))

def zPoly2PowAux (r : Nat) : Nat → Nat → IntPoly
  | _, 0 => []
  | j, rem + 1 =>
    polyAdd (polyScale (cCoeff2Pow r (j + 1)) (polyPow [1, -1] j))
            (zPoly2PowAux r (j + 1) rem)

/-- `Q̃_r(z) = ∑_{m=1}^{2^r} c_r(m) (1 - z)^{m - 1} ∈ ℤ[z]`, satisfying `Q̃_r(1 - 2X) = Q_{2^r}(X)`. -/
def zPoly2Pow (r : Nat) : IntPoly :=
  zPoly2PowAux r 0 (2 ^ r)

def oddCoeffsPoly (P : IntPoly) (len : Nat) : IntPoly :=
  (List.range len).map (fun k => polyCoeff P (2 * k + 1))

/-- `E_r(w) ∈ ℤ[w]` of degree `2^{r-1} - 1`, extracted from the odd coefficients of `Q̃_r(z)`
    so that `Q̃_r(z) = z * E_r(z²)` and `W_{2^r}(s) = E_r(1 - 4s)`. -/
def eisenstein2Pow (r : Nat) : IntPoly :=
  oddCoeffsPoly (zPoly2Pow r) (2 ^ (r - 1))

theorem polyCoeff_zPoly2Pow (r k : Nat) :
    polyCoeff (zPoly2Pow r) k =
      finSumInt (2 ^ r) (fun j => cCoeff2Pow r (j + 1) * polyCoeff (polyPow [1, -1] j) k) := by
  have haux : ∀ (a rem : Nat),
      polyCoeff (zPoly2PowAux r a rem) k =
        finSumInt rem (fun i => cCoeff2Pow r (a + i + 1) * polyCoeff (polyPow [1, -1] (a + i)) k) := by
    intro a rem
    induction rem generalizing a with
    | zero => rfl
    | succ rem' ih =>
      unfold zPoly2PowAux
      rw [polyCoeff_add, polyCoeff_scale, ih (a + 1), finSumInt_succ_first]
      simp only [Nat.add_zero]
      congr 1
      apply finSumInt_congr
      intro i _
      have heq_a : a + 1 + i = a + (i + 1) := by omega
      rw [heq_a]
  unfold zPoly2Pow
  rw [haux 0 (2 ^ r)]
  apply finSumInt_congr
  intro j _; simp

theorem zPoly2Pow_comp_one_sub_2X {r : Nat} (hr : 1 ≤ r) :
    PolyEq (polyComp (zPoly2Pow r) [1, -2]) (corePoly (2 ^ r)) := by
  have hpow_2X : ∀ j : Nat, PolyEq (polyComp (polyPow [1, -1] j) [1, -2]) (polyMonom ((2 : Int) ^ j) j) := by
    intro j
    induction j with
    | zero => exact polyEq_of_trim_eq rfl
    | succ j' ih =>
      rw [polyPow_succ]
      apply PolyEq.trans (polyComp_mul [1, -1] (polyPow [1, -1] j') [1, -2])
      have hbase : PolyEq (polyComp [1, -1] [1, -2]) (polyMonom 2 1) := polyEq_of_trim_eq rfl
      apply PolyEq.trans (PolyEq.mul_left _ hbase)
      apply PolyEq.trans (PolyEq.mul_right (polyMonom 2 1) ih)
      apply PolyEq.trans (polyMul_monom 2 ((2 : Int) ^ j') 1 j')
      have hexp : (2 : Int) * (2 : Int) ^ j' = (2 : Int) ^ (j' + 1) := by rw [Int.pow_succ, Int.mul_comm]
      have hidx : 1 + j' = j' + 1 := by omega
      rw [hexp, hidx]
      exact PolyEq.refl _
  have haux_comp : ∀ (a rem : Nat) (k : Nat),
      polyCoeff (polyComp (zPoly2PowAux r a rem) [1, -2]) k =
        finSumInt rem (fun i =>
          if k = a + i then cCoeff2Pow r (a + i + 1) * ((2 : Int) ^ (a + i)) else 0) := by
    intro a rem
    induction rem generalizing a with
    | zero => intro k; rfl
    | succ rem' ih =>
      intro k
      unfold zPoly2PowAux
      rw [polyComp_add _ _ [1, -2] k, polyCoeff_add, ih (a + 1) k, finSumInt_succ_first,
          polyComp_scale _ _ [1, -2] k, polyCoeff_scale,
          hpow_2X a k, polyCoeff_monom]
      simp only [Nat.add_zero]
      congr 1
      · by_cases h : k = a <;> simp [h]
      · apply finSumInt_congr
        intro i _
        have heq_a : a + 1 + i = a + (i + 1) := by omega
        rw [heq_a]
  have hp2_all : ∀ t : Nat, (2 : Int) ^ t = Int.ofNat (2 ^ t) := by
    intro t; induction t with | zero => rfl | succ t' iht => rw [Int.pow_succ, iht, Nat.pow_succ]; rfl
  intro k
  unfold zPoly2Pow
  rw [haux_comp 0 (2 ^ r) k, corePoly_coeff_surj (2 ^ r) (pow2_pos r) k]
  by_cases hk : k < 2 ^ r
  · rw [finSumInt_eq_single k hk]
    · simp only [Nat.zero_add, ↓reduceIte]
      unfold cCoeff2Pow
      simp only [Nat.add_sub_cancel]
      obtain ⟨d, hd_eq, _, _⟩ := two_pow_surj_div_and_mod4 r hr (k + 1) (by omega) (by omega)
      have hdiv : surjCount (2 ^ r) (k + 1) / (2 ^ k) = d := by
        rw [hd_eq]; simp only [Nat.add_sub_cancel]; exact Nat.mul_div_right d (pow2_pos k)
      rw [hdiv, hp2_all k, hd_eq]
      simp only [Nat.add_sub_cancel, Int.ofNat_eq_natCast]; push_cast; grind
    · intro i _ hne
      simp only [Nat.zero_add]
      exact ite_false (Ne.symm hne)
  · rw [surjCount_gt (2 ^ r) (k + 1) (by omega), show Int.ofNat 0 = (0 : Int) from rfl, Int.mul_zero]
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero_fn (2 ^ r)
    · intro i hi
      simp only [Nat.zero_add]
      have hne : k ≠ i := by omega
      exact ite_false hne

theorem polyComp_injective_nonconst_linear {a b : Int} (hb : b ≠ 0) (G : IntPoly)
    (h0 : PolyEq (polyComp G [a, b]) []) : PolyEq G [] := by
  by_contra hnot
  have hne : polyTrim G ≠ [] := by
    intro hnil; apply hnot; intro k; exact (polyTrim_eq_nil_iff G).mp hnil k
  -- Prove top coeff of polyComp G [a, b] at polyDeg G is b^(polyDeg G) * polyLead G != 0!
  let d := polyDeg G
  have hlead_comp : ∀ (P : IntPoly) (m : Nat),
      (∀ i, m < i → polyCoeff P i = 0) →
      polyCoeff (polyComp P [a, b]) m = (b ^ m) * polyCoeff P m := by
    intro P
    induction P with
    | nil => intro m _; simp [polyComp]
    | cons c cs ih =>
      intro m hgt
      rw [polyComp_cons, polyCoeff_add]
      cases m with
      | zero =>
        have hcs0 : PolyEq cs [] := fun k => hgt (k + 1) (by omega)
        rw [PolyEq.mul_right [a, b] (polyComp_congr_left [a, b] hcs0) 0,
            show polyComp ([] : IntPoly) [a, b] = [] from rfl,
            polyMul_nil_right [a, b] 0, polyCoeff_nil, Int.add_zero]
        simp
      | succ m' =>
        have hc0 : polyCoeff ([c] : IntPoly) (m' + 1) = 0 := rfl
        rw [hc0, Int.zero_add, polyCoeff_mul_linear a b _ (m' + 1), nat_beq_false_of_ne (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
        -- Show polyComp cs [a, b] has coeff 0 above m'!
        have hdeg_cs : ∀ (A : IntPoly) (n : Nat),
            (∀ i, n < i → polyCoeff A i = 0) → ∀ idx, n < idx → polyCoeff (polyComp A [a, b]) idx = 0 := by
          intro A
          induction A with
          | nil => intro _ _ _ _; rfl
          | cons x xs iha =>
            intro n hn idx hidx
            rw [polyComp_cons, polyCoeff_add]
            have hx0 : polyCoeff ([x] : IntPoly) idx = 0 := by cases idx with | zero => omega | succ _ => rfl
            rw [hx0, Int.zero_add, polyCoeff_mul_linear a b _ idx]
            cases n with
            | zero =>
              have hxs0 : PolyEq xs [] := fun k => hn (k + 1) (by omega)
              have hc_nil := polyComp_congr_left [a, b] hxs0
              rw [hc_nil idx]
              cases idx with
              | zero => omega
              | succ idx' =>
                rw [nat_beq_false_of_ne (by omega)]
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, hc_nil idx']
                simp [polyComp]
            | succ n' =>
              cases idx with
              | zero => omega
              | succ idx' =>
                rw [nat_beq_false_of_ne (by omega)]
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
                rw [iha n' (fun i hi => hn (i + 1) (by omega)) (idx' + 1) (by omega),
                    iha n' (fun i hi => hn (i + 1) (by omega)) idx' (by omega)]
                simp
        have hcs_gt : ∀ i, m' < i → polyCoeff cs i = 0 := fun i hi => hgt (i + 1) (by omega)
        rw [hdeg_cs cs m' hcs_gt (m' + 1) (by omega), Int.mul_zero, Int.zero_add,
            ih m' hcs_gt, polyCoeff_cons_succ, Int.pow_succ]
        grind
  have htop := h0 d
  rw [hlead_comp G d (fun i hi => polyCoeff_gt_deg G i hi), polyCoeff_deg_eq_lead G hne, polyCoeff_nil] at htop
  have hbp_ne : (b ^ d) ≠ 0 := by
    induction d with
    | zero => simp
    | succ d' ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih hb
  exact Int.mul_ne_zero hbp_ne (polyLead_ne_zero hne) htop

theorem zPoly2Pow_odd_and_half_bridge {r : Nat} (hr2 : 2 ≤ r) :
    PolyEq (zPoly2Pow r) (polyMul [0, 1] (polyComp (eisenstein2Pow r) [0, 0, 1])) ∧
    PolyEq (halfSigmoidPoly (2 ^ r)) (polyComp (eisenstein2Pow r) [1, -4]) := by
  let N := 2 ^ r
  let H := 2 ^ (r - 1)
  have hNH : N = 2 * H := pow2_ge_two_mul (by omega)
  have hN_ev : N % 2 = 0 := by omega
  -- Step 1: Q_{2^r}(X) = (1 - 2X) W_{2^r}(X(1 - X)) and Q_{2^r}(1 - X) = - Q_{2^r}(X) => Q̃_r(-z) = - Q̃_r(z)!
  have hcomp_Q := zPoly2Pow_comp_one_sub_2X (r := r) (by omega)
  have hred := corePoly_half_reduction N (pow2_pos r)
  have hb_ev : (N % 2 == 1) = false := nat_beq_false_of_ne (by omega)
  rw [hb_ev] at hred; simp only [Bool.false_eq_true, ↓reduceIte] at hred
  -- Note [0, 1, -1] == polyComp [1/4 * (1 - z^2)]? Wait: (1 - (1 - 2X)^2) = 4 X (1 - X)!
  -- Even cleaner: first prove Q̃_r(-z) == - Q̃_r(z), because:
  -- comp (Q̃_r(-z) + Q̃_r(z)) [1, -2] == Q̃_r(2X - 1) + Q̃_r(1 - 2X)
  --   == comp (Q̃_r(1 - 2X)) [1, -1] + Q̃_r(1 - 2X) == comp ((1 - 2X) W(s)) [1, -1] + (1 - 2X) W(s)
  --   == -(1 - 2X) W(s) + (1 - 2X) W(s) == 0!
  have hz_odd : PolyEq (polyAdd (polyComp (zPoly2Pow r) [0, -1]) (zPoly2Pow r)) [] := by
    apply polyComp_injective_nonconst_linear (a := 1) (b := -2) (by omega)
    intro k
    rw [polyComp_add _ _ [1, -2] k, polyCoeff_add]
    -- Show comp (comp Q̃ [0, -1]) [1, -2] == comp (comp Q̃ [1, -2]) [1, -1]!
    have hcomp_assoc_lin : ∀ P : IntPoly,
        PolyEq (polyComp (polyComp P [0, -1]) [1, -2]) (polyComp (polyComp P [1, -2]) [1, -1]) := by
      intro P
      induction P with
      | nil => exact PolyEq.refl _
      | cons c cs ih =>
        rw [polyComp_cons, polyComp_cons]
        apply PolyEq.trans (polyComp_add [c] _ [1, -2])
        apply PolyEq.trans _ (PolyEq.symm (polyComp_add [c] _ [1, -1]))
        have hc_const : PolyEq (polyComp [c] [1, -2]) (polyComp [c] [1, -1]) := by
          intro idx; rw [polyComp_cons, polyComp_cons, polyCoeff_add, polyCoeff_add,
                         show polyComp [] [1, -2] = [] from rfl, show polyComp [] [1, -1] = [] from rfl,
                         polyMul_nil_right _ idx, polyMul_nil_right _ idx]
        apply PolyEq.add_congr hc_const
        apply PolyEq.trans (polyComp_mul [0, -1] _ [1, -2])
        apply PolyEq.trans _ (PolyEq.symm (polyComp_mul [1, -2] _ [1, -1]))
        have hlin_eq : PolyEq (polyComp [0, -1] [1, -2]) (polyComp [1, -2] [1, -1]) := polyEq_of_trim_eq rfl
        exact PolyEq.trans (PolyEq.mul_left _ hlin_eq) (PolyEq.mul_right _ ih)
    rw [hcomp_assoc_lin (zPoly2Pow r) k,
        polyComp_congr_left [1, -1] (PolyEq.trans hcomp_Q hred) k,
        (PolyEq.trans hcomp_Q hred) k,
        polyComp_mul [1, -2] _ [1, -1] k]
    -- comp [1, -2] [1, -1] == [-1, 2] = polyScale (-1) [1, -2], and comp (comp W S) [1, -1] == comp W S!
    have hW_sym : ∀ W : IntPoly, PolyEq (polyComp (polyComp W [0, 1, -1]) [1, -1]) (polyComp W [0, 1, -1]) := by
      intro W
      induction W with
      | nil => exact PolyEq.refl _
      | cons w ws ih =>
        rw [polyComp_cons]
        apply PolyEq.trans (polyComp_add [w] _ [1, -1])
        have hw_c : PolyEq (polyComp [w] [1, -1]) [w] := by
          intro idx; rw [polyComp_cons, polyCoeff_add, show polyComp [] [1, -1] = [] from rfl, polyMul_nil_right _ idx]
          cases idx <;> simp
        apply PolyEq.add_congr hw_c
        apply PolyEq.trans (polyComp_mul [0, 1, -1] _ [1, -1])
        have hs_c : PolyEq (polyComp [0, 1, -1] [1, -1]) [0, 1, -1] := polyEq_of_trim_eq rfl
        exact PolyEq.trans (PolyEq.mul_left _ hs_c) (PolyEq.mul_right [0, 1, -1] ih)
    have hz_neg : PolyEq (polyComp [1, -2] [1, -1]) (polyScale (-1) [1, -2]) := polyEq_of_trim_eq rfl
    rw [PolyEq.mul_left _ hz_neg k,
        PolyEq.mul_right _ (hW_sym (halfSigmoidPoly N)) k,
        polyScale_mul (-1) [1, -2] _ k, polyCoeff_scale, polyCoeff_nil]
    omega
  -- Deduce every even coefficient of zPoly2Pow r is 0!
  have hcomp_negX : ∀ (P : IntPoly) (idx : Nat),
      polyCoeff (polyComp P [0, -1]) idx = altSign idx * polyCoeff P idx := by
    intro P
    induction P with
    | nil => intro idx; simp [polyComp]
    | cons c cs ih =>
      intro idx
      rw [polyComp_cons, polyCoeff_add, polyCoeff_mul_linear 0 (-1) _ idx, Int.zero_mul, Int.zero_add]
      cases idx with
      | zero => simp [altSign]
      | succ idx' =>
        rw [nat_beq_false_of_ne (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, Int.zero_add,
                   ih idx', altSign_succ, polyCoeff_cons_succ, polyCoeff_nil]
        grind
  have heven_zero : ∀ m : Nat, polyCoeff (zPoly2Pow r) (2 * m) = 0 := by
    intro m
    have h := hz_odd (2 * m)
    rw [polyCoeff_add, hcomp_negX (zPoly2Pow r) (2 * m), polyCoeff_nil] at h
    have has_ev : altSign (2 * m) = 1 := by
      unfold altSign
      have : (2 * m) % 2 = 0 := by omega
      simp [this]
    rw [has_ev, Int.one_mul] at h
    omega
  have hgt_z : ∀ k : Nat, N ≤ k → polyCoeff (zPoly2Pow r) k = 0 := by
    intro k hk
    rw [polyCoeff_zPoly2Pow]
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero_fn N
    · intro j hj
      have hpow_gt : ∀ (n idx : Nat), n < idx → polyCoeff (polyPow [1, -1] n) idx = 0 := by
        intro n
        induction n with
        | zero => intro idx hidx; cases idx with | zero => omega | succ _ => rfl
        | succ n' ihn =>
          intro idx hidx
          rw [polyPow_succ, polyCoeff_mul_linear 1 (-1) _ idx]
          cases idx with
          | zero => omega
          | succ idx' =>
            rw [nat_beq_false_of_ne (by omega)]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
            rw [ihn (idx' + 1) (by omega), ihn idx' (by omega)]; simp
      rw [hpow_gt j k (by omega), Int.mul_zero]
  -- Step 2: compute coeff of `polyMul [0, 1] (polyComp E [0, 0, 1])`!
  have hcomp_X2 : ∀ (E : IntPoly) (idx : Nat),
      polyCoeff (polyComp E [0, 0, 1]) idx = if idx % 2 == 0 then polyCoeff E (idx / 2) else 0 := by
    intro E
    induction E with
    | nil => intro idx; simp [polyComp]
    | cons e es ih =>
      intro idx
      rw [polyComp_cons, polyCoeff_add, polyCoeff_mul_quad_zero 0 1 _ idx, Int.zero_mul, Int.zero_add, Int.one_mul]
      cases idx with
      | zero => simp
      | succ i1 =>
        cases i1 with
        | zero =>
          have h12 : (1 % 2 == 0) = false := rfl
          rw [h12]; simp
        | succ i2 =>
          have hn1 : ¬ (i2 + 2 ≤ 1) := by omega
          have hsub2 : i2 + 2 - 2 = i2 := by omega
          have hmod2 : (i2 + 2) % 2 = i2 % 2 := by omega
          have hdiv2 : (i2 + 2) / 2 = i2 / 2 + 1 := by omega
          simp only [↓reduceIte, Int.zero_add, hn1, hsub2, ih i2, hmod2, hdiv2,
                     polyCoeff_cons_succ, polyCoeff_nil]
  have hE_coeff : ∀ k : Nat, polyCoeff (eisenstein2Pow r) k =
      if k < H then polyCoeff (zPoly2Pow r) (2 * k + 1) else 0 := by
    intro k
    unfold eisenstein2Pow oddCoeffsPoly
    have hmap : ∀ (L : List Nat) (idx : Nat),
        polyCoeff (L.map (fun j => polyCoeff (zPoly2Pow r) (2 * j + 1))) idx =
          match L[idx]? with
          | some j => polyCoeff (zPoly2Pow r) (2 * j + 1)
          | none => 0 := by
      intro L
      induction L with
      | nil => intro idx; simp
      | cons a as iha => intro idx; cases idx with | zero => simp | succ idx' => simp [iha idx']
    rw [hmap]
    by_cases hlt : k < H
    · have hlt' : k < 2 ^ (r - 1) := hlt
      rw [List.getElem?_range hlt', ite_true hlt]
    · have hnone : (List.range (2 ^ (r - 1)))[k]? = none := List.getElem?_eq_none (by dsimp [H] at hlt; simp; omega)
      rw [hnone, ite_false hlt]
  have hbridge1 : PolyEq (zPoly2Pow r) (polyMul [0, 1] (polyComp (eisenstein2Pow r) [0, 0, 1])) := by
    intro idx
    rw [polyCoeff_mul_linear 0 1 _ idx, Int.zero_mul, Int.zero_add, Int.one_mul]
    cases idx with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte]
      exact heven_zero 0
    | succ idx' =>
      rw [nat_beq_false_of_ne (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, hcomp_X2]
      by_cases hev : idx' % 2 = 0
      · have hb : (idx' % 2 == 0) = true := beq_iff_eq.mpr hev
        rw [hb]; simp only [↓reduceIte, hE_coeff (idx' / 2)]
        have h2k : 2 * (idx' / 2) + 1 = idx' + 1 := by omega
        rw [h2k]
        by_cases hlt : idx' / 2 < H
        · simp [hlt]
        · simp only [hlt, ↓reduceIte]
          exact hgt_z (idx' + 1) (by omega)
      · have hb : (idx' % 2 == 0) = false := nat_beq_false_of_ne hev
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hm : ∃ m, idx' + 1 = 2 * m := ⟨(idx' + 1) / 2, by omega⟩
        obtain ⟨m, hm_eq⟩ := hm
        rw [hm_eq]; exact heven_zero m
  refine ⟨hbridge1, ?_⟩
  -- Step 3: Compose hbridge1 with [1, -2]!
  -- LHS: Q_{2^r}(X) == [1, -2] * comp (W_{2^r}) [0, 1, -1].
  -- RHS: [1, -2] * comp (comp E [0, 0, 1]) [1, -2] == [1, -2] * comp (comp E [1, -4]) [0, 1, -1]!
  have hsq_comp : ∀ E : IntPoly,
      PolyEq (polyComp (polyComp E [0, 0, 1]) [1, -2])
             (polyComp (polyComp E [1, -4]) [0, 1, -1]) := by
    intro E
    induction E with
    | nil => exact PolyEq.refl _
    | cons e es ih =>
      rw [polyComp_cons, polyComp_cons]
      apply PolyEq.trans (polyComp_add [e] _ [1, -2])
      apply PolyEq.trans _ (PolyEq.symm (polyComp_add [e] _ [0, 1, -1]))
      have he_c : PolyEq (polyComp [e] [1, -2]) (polyComp [e] [0, 1, -1]) := by
        intro idx; rw [polyComp_cons, polyComp_cons, polyCoeff_add, polyCoeff_add,
                       show polyComp [] [1, -2] = [] from rfl, show polyComp [] [0, 1, -1] = [] from rfl,
                       polyMul_nil_right _ idx, polyMul_nil_right _ idx]
      apply PolyEq.add_congr he_c
      apply PolyEq.trans (polyComp_mul [0, 0, 1] _ [1, -2])
      apply PolyEq.trans _ (PolyEq.symm (polyComp_mul [1, -4] _ [0, 1, -1]))
      have hbase_eq : PolyEq (polyComp [0, 0, 1] [1, -2]) (polyComp [1, -4] [0, 1, -1]) :=
        polyEq_of_trim_eq rfl
      exact PolyEq.trans (PolyEq.mul_left _ hbase_eq) (PolyEq.mul_right _ ih)
  have hmul_1m2X : PolyEq
      (polyMul [1, -2] (polyComp (halfSigmoidPoly N) [0, 1, -1]))
      (polyMul [1, -2] (polyComp (polyComp (eisenstein2Pow r) [1, -4]) [0, 1, -1])) := by
    apply PolyEq.trans (PolyEq.symm hred)
    apply PolyEq.trans (PolyEq.symm hcomp_Q)
    apply PolyEq.trans (polyComp_congr_left [1, -2] hbridge1)
    apply PolyEq.trans (polyComp_mul [0, 1] _ [1, -2])
    have hx_id : PolyEq (polyComp [0, 1] [1, -2]) [1, -2] := polyEq_of_trim_eq rfl
    exact PolyEq.trans (PolyEq.mul_left _ hx_id) (PolyEq.mul_right [1, -2] (hsq_comp (eisenstein2Pow r)))
  -- Cancel `[1, -2]` in `ℤ[X]` (since `[1, -2]` has nonzero constant term `1`)!
  have hcancel_1m2X : ∀ A B : IntPoly, PolyEq (polyMul [1, -2] A) (polyMul [1, -2] B) → PolyEq A B := by
    intro A B heq k
    induction k with
    | zero =>
      have h0 := heq 0
      rw [polyCoeff_mul_one_minus_2X, polyCoeff_mul_one_minus_2X] at h0
      simpa using h0
    | succ k' ih =>
      have hk := heq (k' + 1)
      rw [polyCoeff_mul_one_minus_2X, polyCoeff_mul_one_minus_2X, nat_beq_false_of_ne (by omega)] at hk
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hk
      omega
  have hcomp_s_eq := hcancel_1m2X _ _ hmul_1m2X
  -- Cancel composition with `[0, 1, -1]` (`s = X(1 - X)`) in `ℤ[s]` via `polyComp_X_sub_X2_top_coeff`!
  let Diff := polySub (halfSigmoidPoly N) (polyComp (eisenstein2Pow r) [1, -4])
  suffices hDiff0 : PolyEq Diff [] by
    intro k
    have hk := hDiff0 k
    dsimp only [Diff, N] at hk
    rw [polyCoeff_sub, polyCoeff_nil] at hk
    omega
  by_contra hnot0
  have hneD : polyTrim Diff ≠ [] := by
    intro hnil; apply hnot0; intro k; exact (polyTrim_eq_nil_iff Diff).mp hnil k
  -- First show `polyComp Diff [0, 1, -1] == []`!
  have hcomp_sub : ∀ A B : IntPoly,
      PolyEq (polyComp (polySub A B) [0, 1, -1])
             (polySub (polyComp A [0, 1, -1]) (polyComp B [0, 1, -1])) := by
    intro A B
    have hneg_scale : ∀ P : IntPoly, polyNeg P = polyScale (-1) P := by
      intro P; induction P with | nil => rfl | cons p ps ih => simp [polyNeg, polyScale, ih]
    unfold polySub
    rw [hneg_scale B]
    apply PolyEq.trans (polyComp_add A (polyScale (-1) B) [0, 1, -1])
    intro k
    rw [polyCoeff_add, polyComp_scale (-1) B [0, 1, -1] k, polyCoeff_scale, polyCoeff_add, polyCoeff_neg]
    omega
  have hDiff_comp0 : PolyEq (polyComp Diff [0, 1, -1]) [] := by
    intro k
    rw [hcomp_sub _ _ k, polyCoeff_sub, hcomp_s_eq k, Int.sub_self, polyCoeff_nil]
  let dD := polyDeg Diff
  have htop := hDiff_comp0 (2 * dD)
  rw [polyComp_X_sub_X2_top_coeff Diff dD (fun i hi => polyCoeff_gt_deg Diff i hi),
      polyCoeff_deg_eq_lead Diff hneD, polyCoeff_nil] at htop
  have has_ne : altSign dD ≠ 0 := by unfold altSign; by_cases h : dD % 2 = 0 <;> simp [h]
  exact Int.mul_ne_zero has_ne (polyLead_ne_zero hneD) htop

theorem eisenstein2Pow_irreducible {r : Nat} (hr2 : 2 ≤ r) :
    IsIrreducibleQPoly (eisenstein2Pow r) := by
  let N := 2 ^ r
  let H := 2 ^ (r - 1)
  have hNH : N = 2 * H := pow2_ge_two_mul (by omega)
  have hH_ge2 : 2 ≤ H := by
    have hex : ∃ t, r - 1 = t + 1 := ⟨r - 2, by omega⟩
    obtain ⟨t, ht⟩ := hex; dsimp [H]; rw [ht, Nat.pow_succ]; have := pow2_pos t; omega
  let d := H - 1
  have hd1 : 1 ≤ d := by dsimp [d]; omega
  have hp2 : IsNatPrime 2 := by
    refine ⟨Nat.le_refl 2, ?_⟩
    intro k hk
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      obtain ⟨u, hu⟩ := hk
      rw [hk0, Nat.zero_mul] at hu
      omega
    have hk_le : k ≤ 2 := Nat.le_of_dvd (by omega) hk
    omega
  have hgeom_coeff : ∀ m k : Nat, polyCoeff (geom1SubZ m) k =
      finSumInt m (fun j => polyCoeff (polyPow [1, -1] j) k) := by
    intro m k; induction m with | zero => rfl | succ m' ih => unfold geom1SubZ; rw [polyCoeff_add, ih, finSumInt_succ]
  have hz_mod_geom : PolyModEq 2 (zPoly2Pow r) (geom1SubZ N) := by
    intro k
    rw [polyCoeff_zPoly2Pow, hgeom_coeff N k]
    have hsub : ∀ L (f g : Nat → Int), finSumInt L f - finSumInt L g = finSumInt L (fun j => f j - g j) := by
      intro L f g; induction L with | zero => rfl | succ L' ih => rw [finSumInt_succ, finSumInt_succ, finSumInt_succ, ← ih]; omega
    rw [hsub]
    apply finSumInt_dvd
    intro j hj
    obtain ⟨dj, hdj_eq, hdj_odd, _⟩ := two_pow_surj_div_and_mod4 r (by omega) (j + 1) (by omega) (by omega)
    have hc_eq : cCoeff2Pow r (j + 1) = altSign j * Int.ofNat dj := by
      unfold cCoeff2Pow; simp only [Nat.add_sub_cancel]
      rw [hdj_eq]; simp only [Nat.add_sub_cancel, Nat.mul_div_right dj (pow2_pos j)]
    have hc_odd : Int.ofNat 2 ∣ (cCoeff2Pow r (j + 1) - 1) := by
      rw [hc_eq]
      have hdj2 : Int.ofNat dj = 2 * Int.ofNat (dj / 2) + 1 := by simp only [Int.ofNat_eq_natCast]; omega
      rw [hdj2]
      have has : altSign j = 1 ∨ altSign j = -1 := by unfold altSign; by_cases h : j % 2 = 0 <;> simp [h]
      rcases has with h1 | hm1_s
      · rw [h1]; exact ⟨Int.ofNat (dj / 2), by simp only [Int.ofNat_eq_natCast]; omega⟩
      · rw [hm1_s]; exact ⟨- Int.ofNat (dj / 2) - 1, by simp only [Int.ofNat_eq_natCast]; omega⟩
    obtain ⟨u, hu⟩ := hc_odd
    refine ⟨u * polyCoeff (polyPow [1, -1] j) k, ?_⟩
    have : cCoeff2Pow r (j + 1) * polyCoeff (polyPow [1, -1] j) k - polyCoeff (polyPow [1, -1] j) k =
        (cCoeff2Pow r (j + 1) - 1) * polyCoeff (polyPow [1, -1] j) k := by grind
    rw [this, hu]; grind
  have htele : ∀ m : Nat, PolyEq (polyMul [0, 1] (geom1SubZ m)) (polySub [1] (polyPow [1, -1] m)) := by
    intro m
    induction m with
    | zero => exact polyEq_of_trim_eq rfl
    | succ m' ih =>
      unfold geom1SubZ
      apply PolyEq.trans (polyMul_add [0, 1] (geom1SubZ m') (polyPow [1, -1] m'))
      apply PolyEq.trans (PolyEq.add_congr ih (PolyEq.refl _))
      -- ([1] - (1 - z)^m') + z * (1 - z)^m' = [1] - (1 - z)*(1 - z)^m'
      rw [polyPow_succ [1, -1] m']
      intro k
      rw [polyCoeff_add, polyCoeff_sub, polyCoeff_sub,
          polyCoeff_mul_linear 0 1 _ k, polyCoeff_mul_linear 1 (-1) _ k]
      omega
  -- Notice `polyPow [1, -1] N ≡ [1] + z^N (mod 2)` because `[1, -1] ≡ [1, 1] (mod 2)`!
  have h1m1_mod2 : PolyModEq 2 [1, -1] [1, 1] := by
    intro k
    cases k with
    | zero => exact ⟨0, rfl⟩
    | succ k1 =>
      cases k1 with
      | zero => exact ⟨-1, rfl⟩
      | succ _ => exact ⟨0, rfl⟩
  have hpow_mod2 : ∀ m : Nat, PolyModEq 2 (polyPow [1, -1] m) (polyPow [1, 1] m) := by
    intro m
    induction m with
    | zero => exact PolyModEq.refl 2 [1]
    | succ m' ih => exact PolyModEq.mul h1m1_mod2 ih
  have hz_mul_mod2 : PolyModEq 2 (polyMul [0, 1] (zPoly2Pow r)) (polyMonom 1 N) := by
    apply PolyModEq.trans (PolyModEq.mul (PolyModEq.refl 2 [0, 1]) hz_mod_geom)
    intro k
    rw [htele N k, polyCoeff_sub]
    have hN_mod := PolyModEq.trans (hpow_mod2 N) (one_plus_X_pow_two_pow_mod2 r) k
    rw [polyCoeff_add, polyCoeff_monom] at hN_mod
    obtain ⟨u, hu⟩ := hN_mod
    -- (1 - (1 - z)^N)_k - (z^N)_k = - ((1 - z)^N_k - (1 + z^N_k)) - 2 * (z^N)_k!
    rw [polyCoeff_monom]
    refine ⟨-u - (if k = N then 1 else 0), ?_⟩
    by_cases hk : k = N <;> simp only [hk, ↓reduceIte, Int.ofNat_eq_natCast] at hu ⊢ <;> omega
  -- Cancel `z = [0, 1]` at index `k + 1` to get `zPoly2Pow r ≡ polyMonom 1 (N - 1) (mod 2)`!
  have hz_monom_mod2 : PolyModEq 2 (zPoly2Pow r) (polyMonom 1 (N - 1)) := by
    intro k
    have hk1 := hz_mul_mod2 (k + 1)
    rw [polyCoeff_mul_linear 0 1 _ (k + 1), nat_beq_false_of_ne (by omega)] at hk1
    simp only [Int.zero_mul, Int.zero_add, Int.one_mul, Bool.false_eq_true, ↓reduceIte,
               Nat.add_sub_cancel, polyCoeff_monom] at hk1 ⊢
    have hiff : (k + 1 = N) ↔ (k = N - 1) := by have := pow2_pos r; omega
    by_cases h : k = N - 1
    · have h' : k + 1 = N := hiff.mpr h
      rw [ite_true h'] at hk1
      rw [ite_true h]
      exact hk1
    · have h' : k + 1 ≠ N := fun h1 => h (hiff.mp h1)
      rw [ite_false h'] at hk1
      rw [ite_false h]
      exact hk1
  -- Transfer directly to `E_r(w) ≡ polyMonom 1 d (mod 2)`!
  have hE_coeff : ∀ k : Nat, polyCoeff (eisenstein2Pow r) k =
      if k < H then polyCoeff (zPoly2Pow r) (2 * k + 1) else 0 := by
    intro k
    unfold eisenstein2Pow oddCoeffsPoly
    have hmap : ∀ (L : List Nat) (idx : Nat),
        polyCoeff (L.map (fun j => polyCoeff (zPoly2Pow r) (2 * j + 1))) idx =
          match L[idx]? with
          | some j => polyCoeff (zPoly2Pow r) (2 * j + 1)
          | none => 0 := by
      intro L; induction L with | nil => intro idx; simp | cons a as iha => intro idx; cases idx <;> simp [iha]
    rw [hmap]
    by_cases hlt : k < H
    · have hlt' : k < 2 ^ (r - 1) := hlt
      rw [List.getElem?_range hlt', ite_true hlt]
    · have hnone : (List.range (2 ^ (r - 1)))[k]? = none := List.getElem?_eq_none (by dsimp [H] at hlt; simp; omega)
      rw [hnone, ite_false hlt]
  have hE_mod2 : ∀ k : Nat, Int.ofNat 2 ∣ (polyCoeff (eisenstein2Pow r) k - (if k = d then 1 else 0)) := by
    intro k
    rw [hE_coeff k]
    by_cases hlt : k < H
    · rw [ite_true hlt]
      have hm := hz_monom_mod2 (2 * k + 1)
      rw [polyCoeff_monom] at hm
      have hiff : (2 * k + 1 = N - 1) ↔ (k = d) := by dsimp [d]; omega
      by_cases hkd : k = d
      · have h' := hiff.mpr hkd
        rw [ite_true h'] at hm
        rw [ite_true hkd]
        exact hm
      · have h' : 2 * k + 1 ≠ N - 1 := fun h1 => hkd (hiff.mp h1)
        rw [ite_false h'] at hm
        rw [ite_false hkd]
        exact hm
    · have hne : k ≠ d := by dsimp [d]; omega
      rw [ite_false hlt, ite_false hne]; exact ⟨0, rfl⟩
  -- 2) Degree of `eisenstein2Pow r` is `d` (`E_d` is odd => `E_d ≠ 0`, and `E_k = 0` for `k > d`):
  have hEd_odd : ¬ (Int.ofNat 2 ∣ polyCoeff (eisenstein2Pow r) d) := by
    rintro ⟨u, hu⟩
    obtain ⟨v, hv⟩ := hE_mod2 d
    rw [ite_true rfl] at hv
    rw [hu] at hv
    simp only [Int.ofNat_eq_natCast] at hv
    omega
  have hEd_ne : polyCoeff (eisenstein2Pow r) d ≠ 0 := by
    intro h0; apply hEd_odd; rw [h0]; exact ⟨0, rfl⟩
  have hE_gt : ∀ k : Nat, d < k → polyCoeff (eisenstein2Pow r) k = 0 := by
    intro k hk; rw [hE_coeff k]; exact ite_false (by dsimp [d] at hk; omega)
  obtain ⟨hdegE, _⟩ := polyDeg_eq_of_lead hEd_ne hE_gt
  -- 3) Constant term `E_r(0) = Q̃_r[1] = - ∑_{j=0}^{N-1} j * c_r(j + 1) ≡ 2 (mod 4)`, so `4 ∤ E_r(0)`!
  have hpow_coeff1 : ∀ j : Nat, polyCoeff (polyPow [1, -1] j) 1 = - Int.ofNat j := by
    intro j
    induction j with
    | zero => rfl
    | succ j' ih =>
      have hpow0 : ∀ n : Nat, polyCoeff (polyPow [1, -1] n) 0 = 1 := by
        intro n; induction n with
        | zero => rfl
        | succ n' ihn => rw [polyPow_succ, polyCoeff_mul_linear 1 (-1) _ 0]; simp [ihn]
      rw [polyPow_succ, polyCoeff_mul_linear 1 (-1) _ 1]
      have h10 : (1 == 0) = false := rfl
      rw [h10]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, ih, hpow0 j']
      simp only [Int.ofNat_eq_natCast]; omega
  have hE0_mod4 : Int.ofNat 4 ∣ (polyCoeff (eisenstein2Pow r) 0 - 2) := by
    rw [hE_coeff 0]
    simp only [show 0 < H by omega, ↓reduceIte, Nat.mul_zero, Nat.zero_add, polyCoeff_zPoly2Pow]
    -- Replace `cCoeff2Pow r (j + 1)` with `cSpec r (j + 1)` modulo 4!
    have h1 : Int.ofNat 4 ∣
        (finSumInt N (fun j => cCoeff2Pow r (j + 1) * polyCoeff (polyPow [1, -1] j) 1) -
         finSumInt N (fun j => cSpec r (j + 1) * (- Int.ofNat j))) := by
      have hsub : ∀ L (f g : Nat → Int), finSumInt L f - finSumInt L g = finSumInt L (fun j => f j - g j) := by
        intro L f g; induction L with | zero => rfl | succ L' ih => rw [finSumInt_succ, finSumInt_succ, finSumInt_succ, ← ih]; omega
      rw [hsub]
      apply finSumInt_dvd
      intro j hj
      rw [hpow_coeff1 j]
      obtain ⟨dj, hdj_eq, _, hdj_mod⟩ := two_pow_surj_div_and_mod4 r (by omega) (j + 1) (by omega) (by omega)
      have hc_eq : cCoeff2Pow r (j + 1) = altSign j * Int.ofNat dj := by
        unfold cCoeff2Pow; simp only [Nat.add_sub_cancel]
        rw [hdj_eq]; simp only [Nat.add_sub_cancel, Nat.mul_div_right dj (pow2_pos j)]
      rw [hc_eq]
      simp only [Nat.add_sub_cancel] at hdj_mod
      obtain ⟨u, hu⟩ := hdj_mod
      refine ⟨u * (- Int.ofNat j), ?_⟩
      have : altSign j * Int.ofNat dj * (- Int.ofNat j) - cSpec r (j + 1) * (- Int.ofNat j) =
          (altSign j * Int.ofNat dj - cSpec r (j + 1)) * (- Int.ofNat j) := by grind
      rw [this, hu]; grind
    -- Compute `finSumInt N (fun j => cSpec r (j + 1) * (- Int.ofNat j))` modulo 4:
    -- Notice `cSpec r (j + 1) = 1 - 2 * chiSpec r (j + 1)`:
    --   `- sum_{j=0}^{N-1} j + 2 * sum_{j=H}^{N-3} j`:
    --   1) `sum_{j=0}^{N-1} j = H * (N - 1)`:
    --      - if `r = 2` (`H = 2, N = 4`): `sum = 6 ≡ 2 (mod 4)`, and `H .. N - 3` (`2 .. 1`) is empty (`0`) -> `-6 ≡ 2 (mod 4)`!
    --      - if `r >= 3` (`4 | H`): `4 | H * (N - 1)`, and `sum_{j=H}^{N-3} j = sum_{t=0}^{H-3} (H + t) ≡ sum_{t=0}^{H-3} t = (H - 3)*(H - 2)/2`!
    --        Since `r >= 3 => H = 2^(r-1) >= 4` is divisible by 4, `(H - 2)/2 = H/2 - 1` is ODD and `H - 3` is ODD, so product is ODD -> `2 * odd ≡ 2 (mod 4)`!
    have h2 : Int.ofNat 4 ∣ (finSumInt N (fun j => cSpec r (j + 1) * (- Int.ofNat j)) - 2) := by
      have harith_sum : ∀ L : Nat, 2 * finSumInt L (fun j => Int.ofNat j) = Int.ofNat L * Int.ofNat (L - 1) := by
        intro L
        induction L with
        | zero => rfl
        | succ L' ih =>
          rw [finSumInt_succ, Int.mul_add, ih]
          cases L' with
          | zero => rfl
          | succ L'' =>
            simp only [Nat.add_sub_cancel, Int.ofNat_eq_natCast]
            push_cast; grind
      have hexp_c : finSumInt N (fun j => cSpec r (j + 1) * (- Int.ofNat j)) =
          - finSumInt N (fun j => Int.ofNat j) +
          2 * finSumInt N (fun j => chiSpec r (j + 1) * Int.ofNat j) := by
        have hneg : - finSumInt N (fun j => Int.ofNat j) = (-1) * finSumInt N (fun j => Int.ofNat j) := by omega
        rw [hneg, ← finSumInt_mul_left, ← finSumInt_mul_left, ← finSumInt_add]
        apply finSumInt_congr
        intro j hj
        rw [cSpec_eq_one_sub_two_chi hr2 (by omega) (by omega)]
        grind
      rw [hexp_c]
      by_cases hr_eq2 : r = 2
      · subst hr_eq2
        exact ⟨-2, rfl⟩
      · have hr3 : 3 ≤ r := by omega
        have h4_div_H : Int.ofNat 4 ∣ Int.ofNat H := int_pow2_dvd_four (k := r - 1) (by omega)
        -- 1) 4 | finSumInt N (fun j => Int.ofNat j) = H * (N - 1)!
        have hfull_N : finSumInt N (fun j => Int.ofNat j) = Int.ofNat H * Int.ofNat (N - 1) := by
          have hs := harith_sum N
          have hN2H : Int.ofNat N = 2 * Int.ofNat H := by rw [hNH]; rfl
          rw [hN2H] at hs
          simp only [Int.ofNat_eq_natCast] at hs ⊢; grind
        -- 2) finSumInt N (chiSpec r (j + 1) * j) = sum_{t=0}^{H-3} (H + t)
        have hchi_sum : finSumInt N (fun j => chiSpec r (j + 1) * Int.ofNat j) =
            Int.ofNat (H - 2) * Int.ofNat H + finSumInt (H - 2) (fun t => Int.ofNat t) := by
          -- Truncate from N = 2H down to H + (H - 2) = N - 2!
          have htrunc : finSumInt N (fun j => chiSpec r (j + 1) * Int.ofNat j) =
              finSumInt (H + (H - 2)) (fun j => chiSpec r (j + 1) * Int.ofNat j) := by
            have heqN : N = (H + (H - 2)) + 2 := by omega
            conv => lhs; rw [heqN]
            rw [finSumInt_succ, finSumInt_succ]
            have hz1 : chiSpec r ((H + (H - 2)) + 1) = 0 := by
              unfold chiSpec
              exact ite_false (by omega : ¬ (H < H + (H - 2) + 1 ∧ H + (H - 2) + 1 ≤ N - 2))
            have hz2 : chiSpec r ((H + (H - 2) + 1) + 1) = 0 := by
              unfold chiSpec
              exact ite_false (by omega : ¬ (H < H + (H - 2) + 1 + 1 ∧ H + (H - 2) + 1 + 1 ≤ N - 2))
            rw [hz1, hz2]; simp
          have hshift : ∀ k : Nat, k ≤ H - 2 →
              finSumInt (H + k) (fun j => chiSpec r (j + 1) * Int.ofNat j) =
              Int.ofNat k * Int.ofNat H + finSumInt k (fun t => Int.ofNat t) := by
            intro k hk
            induction k with
            | zero =>
              rw [Nat.add_zero, finSumInt, show Int.ofNat 0 = (0 : Int) from rfl, Int.zero_mul, Int.zero_add]
              rw [finSumInt_congr (g := fun _ => 0)]
              · exact finSumInt_zero_fn H
              · intro j hj
                have hz : chiSpec r (j + 1) = 0 := by
                  unfold chiSpec
                  exact ite_false (by omega : ¬ (H < j + 1 ∧ j + 1 ≤ N - 2))
                rw [hz, Int.zero_mul]
            | succ k' ihk =>
              rw [← Nat.add_assoc, finSumInt_succ (H + k'), finSumInt_succ k', ihk (by omega)]
              have hc1 : chiSpec r ((H + k') + 1) = 1 := by
                unfold chiSpec
                exact ite_true (by omega : H < H + k' + 1 ∧ H + k' + 1 ≤ N - 2)
              rw [hc1, Int.one_mul]
              simp only [Int.ofNat_eq_natCast]; push_cast; grind
          rw [htrunc, hshift (H - 2) (Nat.le_refl _)]
        rw [hfull_N, hchi_sum]
        have hs_H2 := harith_sum (H - 2)
        obtain ⟨uH, huH⟩ := h4_div_H
        have hH_ge4 : 4 ≤ H := by
          have hex : ∃ t, r - 1 = t + 2 := ⟨r - 3, by omega⟩
          obtain ⟨t, ht⟩ := hex; dsimp [H]; rw [ht, Nat.pow_succ, Nat.pow_succ]; have := pow2_pos t; omega
        have hH2_sub : Int.ofNat (H - 2) = 4 * uH - 2 := by
          rw [int_ofNat_sub (by omega), huH]; simp only [Int.ofNat_eq_natCast]; omega
        have hH3_sub : Int.ofNat ((H - 2) - 1) = 4 * uH - 3 := by
          have : (H - 2) - 1 = H - 3 := by omega
          rw [this, int_ofNat_sub (by omega), huH]; simp only [Int.ofNat_eq_natCast]; omega
        rw [hH2_sub, hH3_sub] at hs_H2
        -- 2 * sum_{t=0}^{H-3} t = (4*uH - 2)*(4*uH - 3) = 4*(4*uH^2 - 5*uH + 1) + 2!
        refine ⟨- (uH * Int.ofNat (N - 1)) + 2 * Int.ofNat (H - 2) * uH + (4 * uH * uH - 5 * uH + 1), ?_⟩
        rw [huH]
        simp only [Int.ofNat_eq_natCast] at hs_H2 ⊢
        grind
    obtain ⟨u1, hu1⟩ := h1
    obtain ⟨u2, hu2⟩ := h2
    dsimp only [N] at hu1 hu2
    refine ⟨u1 + u2, ?_⟩
    simp only [Int.ofNat_eq_natCast] at hu1 hu2 ⊢
    omega
  have hE0_not4 : ¬ (Int.ofNat (2 * 2) ∣ polyCoeff (eisenstein2Pow r) 0) := by
    rintro ⟨u, hu⟩
    obtain ⟨v, hv⟩ := hE0_mod4
    rw [hu] at hv
    simp only [Int.ofNat_eq_natCast] at hv
    omega
  apply irreducible_of_standard_eisenstein hp2 hd1 hdegE hEd_odd _ hE0_not4
  intro k hkd
  have hk := hE_mod2 k
  have hne : k ≠ d := by omega
  simpa [hne] using hk

/-! ### Linear Variable-Change Irreducibility Transfer `E_r(w) → W_{2^r}(s) = E_r(1 - 4s)` -/

def transform1SubW (d : Nat) (P : IntPoly) : IntPoly :=
  let rec go : Nat → Nat → IntPoly
    | _, 0 => []
    | k, rem + 1 =>
      polyAdd (polyScale (polyCoeff P k * ((4 : Int) ^ (d - k))) (polyPow [1, -1] k))
              (go (k + 1) rem)
  go 0 (d + 1)

theorem transform1SubW_comp_one_sub_4s (d : Nat) (P : IntPoly)
    (hdeg : ∀ k, d < k → polyCoeff P k = 0) :
    PolyEq (polyComp (transform1SubW d P) [1, -4]) (polyScale ((4 : Int) ^ d) P) := by
  have hpow_4s : ∀ k : Nat, PolyEq (polyComp (polyPow [1, -1] k) [1, -4]) (polyMonom ((4 : Int) ^ k) k) := by
    intro k
    induction k with
    | zero => exact polyEq_of_trim_eq rfl
    | succ k' ih =>
      rw [polyPow_succ]
      apply PolyEq.trans (polyComp_mul [1, -1] (polyPow [1, -1] k') [1, -4])
      have hbase : PolyEq (polyComp [1, -1] [1, -4]) (polyMonom 4 1) := polyEq_of_trim_eq rfl
      apply PolyEq.trans (PolyEq.mul_left _ hbase)
      apply PolyEq.trans (PolyEq.mul_right (polyMonom 4 1) ih)
      apply PolyEq.trans (polyMul_monom 4 ((4 : Int) ^ k') 1 k')
      have hexp : (4 : Int) * (4 : Int) ^ k' = (4 : Int) ^ (k' + 1) := by rw [Int.pow_succ, Int.mul_comm]
      have hidx : 1 + k' = k' + 1 := by omega
      rw [hexp, hidx]
      exact PolyEq.refl _
  have hgo : ∀ (a rem : Nat), a + rem = d + 1 → ∀ idx : Nat,
      polyCoeff (polyComp (transform1SubW.go d P a rem) [1, -4]) idx =
        finSumInt rem (fun i =>
          if idx = a + i then polyCoeff P (a + i) * ((4 : Int) ^ d) else 0) := by
    intro a rem
    induction rem generalizing a with
    | zero => intro _ idx; rfl
    | succ rem' ih =>
      intro hsum idx
      unfold transform1SubW.go
      rw [polyComp_add _ _ [1, -4] idx, polyCoeff_add, ih (a + 1) (by omega) idx,
          finSumInt_succ_first, polyComp_scale _ _ [1, -4] idx, polyCoeff_scale,
          hpow_4s a idx, polyCoeff_monom]
      simp only [Nat.add_zero]
      congr 1
      · by_cases h : idx = a
        · rw [ite_true h, ite_true h]
          have hpow_split : ((4 : Int) ^ (d - a)) * ((4 : Int) ^ a) = (4 : Int) ^ d := by
            have hp_add : ∀ u v : Nat, ((4 : Int) ^ u) * ((4 : Int) ^ v) = (4 : Int) ^ (u + v) := by
              intro u v; induction v with
              | zero => simp
              | succ v' ihv => rw [Int.pow_succ, ← Int.mul_assoc, ihv, ← Int.pow_succ]; rfl
            rw [hp_add]; congr 1; omega
          rw [Int.mul_assoc, hpow_split]
        · rw [ite_false h, ite_false h, Int.mul_zero]
      · apply finSumInt_congr
        intro i _
        have heq_a : a + 1 + i = a + (i + 1) := by omega
        rw [heq_a]
  intro idx
  unfold transform1SubW
  rw [hgo 0 (d + 1) (by omega) idx, polyCoeff_scale]
  by_cases hle : idx ≤ d
  · rw [finSumInt_eq_single idx (by omega)]
    · simp [Int.mul_comm]
    · intro i _ hne; simp only [Nat.zero_add]; exact ite_false (Ne.symm hne)
  · rw [hdeg idx (by omega), Int.mul_zero]
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero_fn (d + 1)
    · intro i hi
      have hne : idx ≠ 0 + i := by omega
      exact ite_false hne

theorem transform1SubW_deg (P : IntPoly) (hne : polyTrim P ≠ []) :
    polyDeg (transform1SubW (polyDeg P) P) = polyDeg P := by
  let d := polyDeg P
  -- Show coeff at d is altSign d * polyLead P != 0, and coeff > d is 0!
  have hpow_top : ∀ k : Nat, polyCoeff (polyPow [1, -1] k) k = altSign k ∧
      ∀ idx : Nat, k < idx → polyCoeff (polyPow [1, -1] k) idx = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨rfl, fun idx hidx => by cases idx with | zero => omega | succ _ => rfl⟩
    | succ k' ih =>
      refine ⟨?_, ?_⟩
      · rw [polyPow_succ, polyCoeff_mul_linear 1 (-1) _ (k' + 1), nat_beq_false_of_ne (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, ih.2 (k' + 1) (by omega),
                   ih.1, altSign_succ]
        omega
      · intro idx hidx
        rw [polyPow_succ, polyCoeff_mul_linear 1 (-1) _ idx]
        cases idx with
        | zero => omega
        | succ idx' =>
          rw [nat_beq_false_of_ne (by omega)]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
                     ih.2 (idx' + 1) (by omega), ih.2 idx' (by omega)]
          simp
  have hgo_coeff : ∀ (a rem idx : Nat),
      polyCoeff (transform1SubW.go d P a rem) idx =
        finSumInt rem (fun i =>
          polyCoeff P (a + i) * ((4 : Int) ^ (d - (a + i))) * polyCoeff (polyPow [1, -1] (a + i)) idx) := by
    intro a rem idx
    induction rem generalizing a with
    | zero => rfl
    | succ rem' ih =>
      unfold transform1SubW.go
      rw [polyCoeff_add, polyCoeff_scale, ih (a + 1), finSumInt_succ_first]
      simp only [Nat.add_zero]
      congr 1
      apply finSumInt_congr
      intro i _
      have heq_a : a + 1 + i = a + (i + 1) := by omega
      rw [heq_a]
  have htop_eq : polyCoeff (transform1SubW d P) d = altSign d * polyLead P := by
    unfold transform1SubW
    rw [hgo_coeff 0 (d + 1) d]
    rw [finSumInt_eq_single d (by omega)]
    · rw [Nat.zero_add, Nat.sub_self, Int.pow_zero, Int.mul_one,
          (hpow_top d).1, polyCoeff_deg_eq_lead P hne, Int.mul_comm]
    · intro i hi hne
      simp only [Nat.zero_add]
      rw [(hpow_top i).2 d (by omega), Int.mul_zero]
  have hgt_zero : ∀ idx : Nat, d < idx → polyCoeff (transform1SubW d P) idx = 0 := by
    intro idx hidx
    unfold transform1SubW
    rw [hgo_coeff 0 (d + 1) idx]
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero_fn (d + 1)
    · intro i hi; simp only [Nat.zero_add]; rw [(hpow_top i).2 idx (by omega), Int.mul_zero]
  have has_ne : altSign d ≠ 0 := by unfold altSign; by_cases h : d % 2 = 0 <;> simp [h]
  have htop_ne : polyCoeff (transform1SubW d P) d ≠ 0 := by
    rw [htop_eq]; exact Int.mul_ne_zero has_ne (polyLead_ne_zero hne)
  exact (polyDeg_eq_of_lead htop_ne hgt_zero).1

/-- **Theorem 7 (Power-of-Two Irreducibility & Universal Non-Coincidence)**:
    For every `r ≥ 2`, `halfSigmoidPoly (2 ^ r)` is `ℚ`-irreducible, and for EVERY `r ≥ 1`
    and ALL `1 ≤ m < 2 ^ r`, `P_m` and `P_{2^r}` share zero roots on `(0, 1/2)`. -/
theorem halfSigmoidPoly_irreducible_of_two_pow {r : Nat} (hr2 : 2 ≤ r) :
    IsIrreducibleQPoly (halfSigmoidPoly (2 ^ r)) := by
  have hEz := eisenstein2Pow_irreducible hr2
  have hbridge := (zPoly2Pow_odd_and_half_bridge hr2).2
  obtain ⟨_, hdegW, _⟩ := halfSigmoidPoly_deg_and_lead (2 ^ r) (pow2_pos r)
  let d := (2 ^ r - 1) / 2
  have hd_ge1 : 1 ≤ d := by
    dsimp [d]
    have h4 : 4 ≤ 2 ^ r := by
      have hex : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
      obtain ⟨t, rfl⟩ := hex; rw [Nat.pow_succ, Nat.pow_succ]; have := pow2_pos t; omega
    omega
  refine ⟨by rw [hdegW]; exact hd_ge1, ?_⟩
  intro m A B hm hdA hdB heq
  have hAne : polyTrim A ≠ [] := by intro h; simp [polyDeg, h] at hdA
  have hBne : polyTrim B ≠ [] := by intro h; simp [polyDeg, h] at hdB
  let dA := polyDeg A
  let dB := polyDeg B
  have hd_sum : dA + dB = d := by
    have hm_deg := (polyDeg_mul hAne hBne).2.1
    have hs_deg := (polyDeg_scale_nonzero (c := Int.ofNat m) (int_ofNat_ne_zero hm)
      (halfSigmoidPoly_deg_and_lead (2 ^ r) (pow2_pos r)).1).2.1
    rw [← polyDeg_eq_of_PolyEq heq, hs_deg, hdegW] at hm_deg
    exact hm_deg.symm
  let A_star := transform1SubW dA A
  let B_star := transform1SubW dB B
  have hdA_star : polyDeg A_star = dA := transform1SubW_deg A hAne
  have hdB_star : polyDeg B_star = dB := transform1SubW_deg B hBne
  -- Check `(m * 4^d) • E_r - A_star * B_star` vanishes upon composing with `[1, -4]`!
  let M_nat : Nat := m * (4 ^ d)
  have hM_pos : 1 ≤ M_nat := by
    have h4pos : ∀ u, 1 ≤ 4 ^ u := fun u => by
      induction u with | zero => exact Nat.le_refl 1 | succ u' ih => rw [Nat.pow_succ]; omega
    exact Nat.le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul hm (h4pos d))
  let Diff := polySub (polyScale (Int.ofNat M_nat) (eisenstein2Pow r)) (polyMul A_star B_star)
  have hDiff_comp0 : PolyEq (polyComp Diff [1, -4]) [] := by
    have hneg_scale : ∀ P : IntPoly, polyNeg P = polyScale (-1) P := by
      intro P; induction P with | nil => rfl | cons p ps ih => simp [polyNeg, polyScale, ih]
    intro k
    dsimp only [Diff]
    unfold polySub
    rw [hneg_scale (polyMul A_star B_star),
        polyComp_add _ _ [1, -4] k, polyCoeff_add,
        polyComp_scale (-1) _ [1, -4] k, polyCoeff_scale,
        polyComp_scale (Int.ofNat M_nat) _ [1, -4] k, polyCoeff_scale,
        polyComp_mul A_star B_star [1, -4] k]
    have hAB_comp : polyCoeff (polyMul (polyComp A_star [1, -4]) (polyComp B_star [1, -4])) k =
        ((4 : Int) ^ d) * polyCoeff (polyMul A B) k := by
      have hAc := transform1SubW_comp_one_sub_4s dA A (fun idx h => polyCoeff_gt_deg A idx h)
      have hBc := transform1SubW_comp_one_sub_4s dB B (fun idx h => polyCoeff_gt_deg B idx h)
      rw [PolyEq.mul_left _ hAc k, PolyEq.mul_right _ hBc k,
          polyScale_mul ((4 : Int) ^ dA) A _ k, polyCoeff_scale,
          polyMul_scale A ((4 : Int) ^ dB) B k, polyCoeff_scale, ← Int.mul_assoc]
      have hp4_add : ∀ u v : Nat, ((4 : Int) ^ u) * ((4 : Int) ^ v) = (4 : Int) ^ (u + v) := by
        intro u v; induction v with
        | zero => simp
        | succ v' ihv => rw [Int.pow_succ, ← Int.mul_assoc, ihv, ← Int.pow_succ]; rfl
      rw [hp4_add dA dB, hd_sum]
    rw [hAB_comp, ← hbridge k, ← heq k, polyCoeff_scale, polyCoeff_nil]
    have hM_cast : Int.ofNat M_nat = Int.ofNat m * ((4 : Int) ^ d) := by
      dsimp only [M_nat]
      have hp4 : ∀ u : Nat, Int.ofNat (4 ^ u) = (4 : Int) ^ u := by
        intro u; induction u with
        | zero => rfl
        | succ u' ih => rw [Nat.pow_succ, Int.pow_succ, int_ofNat_mul, ih]; rfl
      rw [int_ofNat_mul, hp4 d]
    rw [hM_cast]
    grind
  have hDiff0 := polyComp_injective_nonconst_linear (a := 1) (b := -4) (by omega) Diff hDiff_comp0
  have hfacE : PolyEq (polyScale (Int.ofNat M_nat) (eisenstein2Pow r)) (polyMul A_star B_star) := by
    intro k
    have hk := hDiff0 k
    dsimp only [Diff] at hk
    rw [polyCoeff_sub, polyCoeff_nil] at hk
    omega
  exact hEz.2 M_nat A_star B_star hM_pos (by rw [hdA_star]; exact hdA) (by rw [hdB_star]; exact hdB) hfacE

theorem power_of_two_order_non_coincidence {R : Type} (S : OrderedCommRingSpec R)
    {m r : Nat} (hr1 : 1 ≤ r) (hm1 : 1 ≤ m) (hmr : m < 2 ^ r)
    {x : R} (hx : InOpenZeroHalf S x)
    (hPm : S.polyEval (sigmoidDerivPoly m) x = S.zero) :
    S.polyEval (sigmoidDerivPoly (2 ^ r)) x ≠ S.zero := by
  by_cases hr_eq1 : r = 1
  · subst hr_eq1
    have hm_eq1 : m = 1 := by omega
    subst hm_eq1
    obtain ⟨hm3, _⟩ := eval_halfSigmoid_zero_of_eval_sigmoid_zero S hx hPm (Nat.le_refl 1)
    omega
  · exact non_coincidence_of_half_irreducible S hm1 hmr
      (halfSigmoidPoly_irreducible_of_two_pow (by omega)) hx hPm

end SigmoidVanishing
