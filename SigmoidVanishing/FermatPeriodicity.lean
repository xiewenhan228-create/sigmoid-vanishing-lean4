module

public import SigmoidVanishing.GaussEisenstein

@[expose] public section

/-!
# Fermat Periodicity & Irreducibility of Prime and Prime-Plus-One Sigmoid Orders
(`SigmoidVanishing/FermatPeriodicity.lean`)

Establishes in pure core Lean 4 (`Init` only):
1. Binomial coefficients, prime divisibility `p ∣ C(p, k)` (`1 ≤ k < p`), and Fermat's Little Theorem;
2. Alternating binomial power-sum representation `F(n, k) = ∑_{j=1}^k (-1)^{k-j} C(k, j) j^n`
   and `k! ∣ F(n, k)`;
3. **Fermat Periodicity**: `corePoly (n + (p - 1)) ≡ corePoly n (mod p)` for every prime `p`;
4. Coefficient transfer `W_n(X(1 - X)) ≡ 1 (mod p) ⇒ W_n(s) ≡ 1 (mod p)`;
5. **Theorem 4 (General Fermat-Periodicity Master Criterion)**;
6. **Theorem 5 (Prime Order Irreducibility & Universal Non-Coincidence)**;
7. **Theorem 6 (Prime-Plus-One Order Irreducibility & Universal Non-Coincidence)**.
-/

namespace SigmoidVanishing

/-! ### Binomial Coefficients & Fermat's Little Theorem -/

def natChoose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

theorem natChoose_zero_right (n : Nat) : natChoose n 0 = 1 := by
  cases n <;> rfl

theorem natChoose_gt : ∀ n k : Nat, n < k → natChoose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    unfold natChoose
    rw [natChoose_gt n k (by omega), natChoose_gt n (k + 1) (by omega)]

theorem natChoose_self : ∀ n : Nat, natChoose n n = 1
  | 0 => rfl
  | n + 1 => by
    unfold natChoose
    rw [natChoose_self n, natChoose_gt n (n + 1) (by omega)]

theorem natChoose_mul_succ : ∀ n k : Nat,
    (k + 1) * natChoose (n + 1) (k + 1) = (n + 1) * natChoose n k
  | 0, 0 => rfl
  | 0, k + 1 => by
    simp [natChoose]
  | n + 1, 0 => by
    have h1 : ∀ m : Nat, natChoose (m + 1) 1 = m + 1 := by
      intro m
      induction m with
      | zero => rfl
      | succ m' ih => unfold natChoose; rw [natChoose_zero_right, ih]; omega
    rw [h1 (n + 1), natChoose_zero_right]
    omega
  | n + 1, k + 1 => by
    conv => lhs; rw [natChoose]
    rw [Nat.mul_add, natChoose_mul_succ n (k + 1)]
    have ih1 := natChoose_mul_succ n k
    -- Need (k + 2) * C(n+1, k+1) + (n + 1) * C(n, k+1) = (n + 2) * (C(n, k) + C(n, k+1))
    -- Note (k + 2) * C(n+1, k+1) = (k + 1) * C(n+1, k+1) + C(n+1, k+1) = (n + 1) * C(n, k) + C(n, k) + C(n, k+1)!
    have hsplit : (k + 2) * natChoose (n + 1) (k + 1) =
        (k + 1) * natChoose (n + 1) (k + 1) + natChoose (n + 1) (k + 1) := by grind
    rw [hsplit, ih1]
    conv => lhs; arg 1; arg 2; rw [natChoose]
    conv => rhs; arg 2; rw [natChoose]
    grind

theorem prime_dvd_choose {p k : Nat} (hp : IsNatPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ natChoose p k := by
  cases p with
  | zero => have := hp.1; omega
  | succ p' =>
    cases k with
    | zero => omega
    | succ k' =>
      have habs := natChoose_mul_succ p' k'
      have hdvd : (p' + 1) ∣ (k' + 1) * natChoose (p' + 1) (k' + 1) :=
        ⟨natChoose p' k', habs⟩
      rcases prime_dvd_mul hp hdvd with h1 | h2
      · have := Nat.le_of_dvd (by omega) h1; omega
      · exact h2

theorem int_binom_expand (a : Int) : ∀ n : Nat,
    (a + 1) ^ n = finSumInt (n + 1) (fun k => Int.ofNat (natChoose n k) * (a ^ k))
  | 0 => by simp [finSumInt, natChoose]
  | n + 1 => by
    rw [Int.pow_succ, int_binom_expand a n]
    -- (sum_{k=0}^n C(n,k) a^k) * (a + 1) = sum_{k=0}^n C(n,k) a^{k+1} + sum_{k=0}^n C(n,k) a^k
    have hmul_r : ∀ (m : Nat) (f : Nat → Int) (c : Int),
        (finSumInt m f) * c = finSumInt m (fun i => f i * c) := by
      intro m f c
      induction m with
      | zero => simp [finSumInt]
      | succ m' ihm => unfold finSumInt; rw [Int.add_mul, ihm]
    rw [Int.mul_add, Int.mul_one, hmul_r]
    have h1 : finSumInt (n + 1) (fun k => Int.ofNat (natChoose n k) * (a ^ k) * a) =
        finSumInt (n + 2) (fun k => if k == 0 then 0 else Int.ofNat (natChoose n (k - 1)) * (a ^ k)) := by
      symm
      rw [finSumInt_succ_first (n + 1)]
      simp only [beq_self_eq_true, ↓reduceIte, Int.zero_add]
      apply finSumInt_congr
      intro i _
      have hf : (i + 1 == 0) = false := nat_beq_false_of_ne (by omega)
      rw [hf]; simp [Int.pow_succ, Int.mul_assoc]
    have h2 : finSumInt (n + 1) (fun k => Int.ofNat (natChoose n k) * (a ^ k)) =
        finSumInt (n + 2) (fun k => if k < n + 1 then Int.ofNat (natChoose n k) * (a ^ k) else 0) := by
      symm
      unfold finSumInt
      simp only [Nat.lt_irrefl, ↓reduceIte, Int.add_zero]
      apply finSumInt_congr
      intro i hi; simp [hi]
    rw [h1, h2, ← finSumInt_add]
    apply finSumInt_congr
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      have hlt : 0 < n + 1 := by omega
      simp [hlt, natChoose_zero_right]
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hf : (k' + 1 == 0) = false := nat_beq_false_of_ne (by omega)
      rw [hf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub1 : (k' + 1) - 1 = k' := by omega
      rw [hsub1]
      by_cases hlt : k' + 1 < n + 1
      · simp only [hlt, ↓reduceIte]
        have hc : natChoose (n + 1) (k' + 1) = natChoose n k' + natChoose n (k' + 1) := rfl
        rw [hc]; push_cast; grind
      · have heq : k' = n := by omega
        rw [heq]
        simp only [Nat.lt_irrefl, ↓reduceIte, Int.add_zero, natChoose_self]

theorem fermat_little_nat {p : Nat} (hp : IsNatPrime p) :
    ∀ a : Nat, Int.ofNat p ∣ ((Int.ofNat a) ^ p - Int.ofNat a)
  | 0 => by
    have hp1 : 1 ≤ p := by have := hp.1; omega
    cases p with
    | zero => omega
    | succ p' =>
      simp [Int.pow_succ]
  | a + 1 => by
    have ih := fermat_little_nat hp a
    have hexp : Int.ofNat (a + 1) = Int.ofNat a + 1 := rfl
    rw [hexp, int_binom_expand (Int.ofNat a) p]
    -- Separate k = 0 (1), 1 <= k < p (divisible by p), and k = p (a^p)!
    cases hp_cases : p with
    | zero => have := hp.1; omega
    | succ p' =>
      rw [← hp_cases]
      have htop_split : finSumInt (p + 1) (fun k => Int.ofNat (natChoose p k) * (Int.ofNat a) ^ k) =
          Int.ofNat 1 + finSumInt p' (fun i => Int.ofNat (natChoose p (i + 1)) * (Int.ofNat a) ^ (i + 1)) +
          (Int.ofNat a) ^ p := by
        conv => lhs; rw [hp_cases]; rw [finSumInt_succ (p' + 1)]
        rw [← hp_cases, natChoose_self p, show Int.ofNat 1 = (1 : Int) from rfl, Int.one_mul]
        rw [hp_cases, finSumInt_succ_first p', ← hp_cases, natChoose_zero_right p, Int.pow_zero, Int.mul_one]
        rfl
      rw [htop_split, show Int.ofNat 1 = (1 : Int) from rfl]
      have hmid : Int.ofNat p ∣ finSumInt p' (fun i => Int.ofNat (natChoose p (i + 1)) * (Int.ofNat a) ^ (i + 1)) := by
        apply finSumInt_dvd
        intro i hi
        have hpc : p ∣ natChoose p (i + 1) := prime_dvd_choose hp (by omega) (by rw [hp_cases]; omega)
        obtain ⟨u, hu⟩ := hpc
        exact ⟨Int.ofNat u * (Int.ofNat a) ^ (i + 1), by
          rw [hu]; simp only [Int.ofNat_eq_natCast]; push_cast; grind⟩
      obtain ⟨u1, hu1⟩ := hmid
      obtain ⟨u2, hu2⟩ := ih
      refine ⟨u1 + u2, ?_⟩
      grind

theorem fermat_little_unit {p a : Nat} (hp : IsNatPrime p) (hnd : ¬ (p ∣ a)) :
    Int.ofNat p ∣ ((Int.ofNat a) ^ (p - 1) - 1) := by
  have hfl := fermat_little_nat hp a
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hpow : (Int.ofNat a) ^ p - Int.ofNat a = Int.ofNat a * ((Int.ofNat a) ^ (p - 1) - 1) := by
    have : p = (p - 1) + 1 := by omega
    conv => lhs; arg 1; rw [this, Int.pow_succ]
    grind
  rw [hpow] at hfl
  rcases int_prime_dvd_mul hp hfl with ha | hunit
  · rw [int_dvd_iff_natAbs_dvd] at ha
    exact False.elim (hnd ha)
  · exact hunit

/-! ### Stirling Numbers `S(n, k)`, Factorial Divisibility & Alternating Power-Sum Formula -/

def stirlingS2 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirlingS2 n (k + 1) + stirlingS2 n k

theorem surjCount_eq_fact_mul_stirling : ∀ n k : Nat,
    surjCount n k = natFact k * stirlingS2 n k
  | 0, 0 => rfl
  | 0, _ + 1 => by simp [surjCount, stirlingS2]
  | _ + 1, 0 => by simp [surjCount, stirlingS2]
  | n + 1, k + 1 => by
    unfold surjCount stirlingS2
    rw [surjCount_eq_fact_mul_stirling n (k + 1), surjCount_eq_fact_mul_stirling n k]
    have hf : natFact (k + 1) = (k + 1) * natFact k := rfl
    rw [hf]
    grind

theorem fact_dvd_surjCount (n k : Nat) : natFact k ∣ surjCount n k :=
  ⟨stirlingS2 n k, surjCount_eq_fact_mul_stirling n k⟩

theorem alt_binom_sum_zero : ∀ m : Nat, 1 ≤ m →
    finSumInt (m + 1) (fun j => altSign (m - j) * Int.ofNat (natChoose m j)) = 0 := by
  intro m hm
  -- Expand (1 + (-1))^m = 0 using int_binom_expand (-1) m!
  have hb := int_binom_expand (-1) m
  have h0 : ((-1 : Int) + 1) ^ m = 0 := by
    cases m with
    | zero => omega
    | succ m' => simp [Int.pow_succ]
  rw [h0] at hb
  -- Multiply hb by (-1)^m = altSign m!
  have hsign : ∀ k : Nat, k ≤ m → altSign m * ((-1 : Int) ^ k) = altSign (m - k) := by
    intro k hk
    have halt : ∀ t : Nat, altSign t = (-1 : Int) ^ t := by
      intro t
      induction t with
      | zero => rfl
      | succ t' iht => rw [altSign_succ, iht, Int.pow_succ]; omega
    rw [halt m, halt (m - k)]
    have hm_split : m = (m - k) + k := by omega
    conv => lhs; arg 1; rw [hm_split]
    have hpow_add : ∀ u v : Nat, (-1 : Int) ^ (u + v) = ((-1 : Int) ^ u) * ((-1 : Int) ^ v) := by
      intro u v
      induction v with
      | zero => simp
      | succ v' ihv => rw [← Nat.add_assoc, Int.pow_succ, ihv, Int.pow_succ]; grind
    rw [hpow_add (m - k) k]
    have hsq : ((-1 : Int) ^ k) * ((-1 : Int) ^ k) = 1 := by
      induction k with
      | zero => rfl
      | succ k' ihk => rw [Int.pow_succ]; grind
    grind
  have hmul := congrArg (fun x => altSign m * x) hb.symm
  rw [Int.mul_zero, ← finSumInt_mul_left] at hmul
  rw [← hmul]
  apply finSumInt_congr
  intro j hj
  have h1 : altSign m * (Int.ofNat (natChoose m j) * ((-1 : Int) ^ j)) =
      (altSign m * ((-1 : Int) ^ j)) * Int.ofNat (natChoose m j) := by grind
  rw [h1, hsign j (by omega)]

theorem surjCount_power_sum : ∀ n k : Nat, 1 ≤ n → 1 ≤ k →
    Int.ofNat (surjCount n k) =
      finSumInt (k + 1) (fun j => altSign (k - j) * Int.ofNat (natChoose k j) * ((Int.ofNat j) ^ n))
  | 0, _, hn, _ => by omega
  | _, 0, _, hk => by omega
  | 1, k, _, hk => by
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        simp [surjCount, finSumInt, natChoose, altSign]
      | succ k'' =>
        rw [surjCount_gt 1 (k'' + 2) (by omega)]
        rw [finSumInt_succ_first (k'' + 2)]
        rw [show Int.ofNat 0 = (0 : Int) from rfl, Int.pow_one, Int.mul_zero, Int.zero_add]
        have hrw : finSumInt (k'' + 2)
            (fun i => altSign (k'' + 2 - (i + 1)) * Int.ofNat (natChoose (k'' + 2) (i + 1)) * (Int.ofNat (i + 1)) ^ 1) =
            Int.ofNat (k'' + 2) * finSumInt (k'' + 2)
              (fun i => altSign (k'' + 1 - i) * Int.ofNat (natChoose (k'' + 1) i)) := by
          rw [← finSumInt_mul_left]
          apply finSumInt_congr
          intro i _
          simp only [Nat.succ_sub_succ_eq_sub, Int.pow_one]
          have habs := congrArg Int.ofNat (natChoose_mul_succ (k'' + 1) i)
          simp only [Int.ofNat_eq_natCast] at habs ⊢
          push_cast at habs ⊢
          grind
        rw [hrw, alt_binom_sum_zero (k'' + 1) (by omega), Int.mul_zero]
  | n + 2, k, _, hk => by
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        rw [surjCount_one (n + 2) (by omega)]
        have h1pow : ∀ m : Nat, (1 : Int) ^ m = 1 := by
          intro m; induction m with | zero => rfl | succ m' ih => rw [Int.pow_succ, ih]; rfl
        have h0pow : (0 : Int) ^ (n + 2) = 0 := by rw [Int.pow_succ]; simp
        simp [finSumInt, natChoose, altSign]
        rw [h0pow, h1pow]
        omega
      | succ k'' =>
        have ih1 := surjCount_power_sum (n + 1) (k'' + 2) (by omega) (by omega)
        have ih2 := surjCount_power_sum (n + 1) (k'' + 1) (by omega) (by omega)
        unfold surjCount
        have hcast : Int.ofNat ((k'' + 2) * (surjCount (n + 1) (k'' + 2) + surjCount (n + 1) (k'' + 1))) =
            Int.ofNat (k'' + 2) * (Int.ofNat (surjCount (n + 1) (k'' + 2)) + Int.ofNat (surjCount (n + 1) (k'' + 1))) := by
          simp only [Int.ofNat_eq_natCast]; push_cast; rfl
        rw [hcast, ih1, ih2, Int.mul_add]
        -- Extend ih2 sum from length (k'' + 2) to (k'' + 3) since natChoose (k'' + 1) (k'' + 2) = 0!
        have hext : finSumInt (k'' + 2)
            (fun j => altSign (k'' + 1 - j) * Int.ofNat (natChoose (k'' + 1) j) * (Int.ofNat j) ^ (n + 1)) =
            finSumInt (k'' + 3)
            (fun j => if j ≤ k'' + 1 then altSign (k'' + 1 - j) * Int.ofNat (natChoose (k'' + 1) j) * (Int.ofNat j) ^ (n + 1) else 0) := by
          symm; unfold finSumInt
          have hnot : ¬ (k'' + 2 ≤ k'' + 1) := by omega
          simp only [hnot, ↓reduceIte, Int.add_zero]
          apply finSumInt_congr
          intro j hj
          have hle : j ≤ k'' + 1 := by omega
          simp only [hle, ↓reduceIte]
        rw [hext, ← finSumInt_mul_left, ← finSumInt_mul_left, ← finSumInt_add]
        apply finSumInt_congr
        intro j hj
        by_cases hj_top : j = k'' + 2
        · subst hj_top
          have hnot : ¬ (k'' + 2 ≤ k'' + 1) := by omega
          simp only [hnot, ↓reduceIte, Int.mul_zero, Int.add_zero, Nat.sub_self, natChoose_self]
          rw [Int.pow_succ]
          grind
        · have hle : j ≤ k'' + 1 := by omega
          simp only [hle, ↓reduceIte]
          have hsub : k'' + 2 - j = (k'' + 1 - j) + 1 := by omega
          rw [hsub, altSign_succ, Int.pow_succ]
          -- Need: (k'' + 2) * (-s * C(k''+2, j) * j^(n+1) + s * C(k''+1, j) * j^(n+1)) = (-s) * C(k''+2, j) * (j^(n+1) * j)
          -- i.e. (k'' + 2) * C(k''+1, j) = (k'' + 2 - j) * C(k''+2, j)!
          -- Note C(k''+2, j) = C(k''+1, j) + C(k''+1, j-1) and j * C(k''+2, j) = (k''+2) * C(k''+1, j-1)!
          have hcomb : (k'' + 2 - j) * natChoose (k'' + 2) j = (k'' + 2) * natChoose (k'' + 1) j := by
            cases j with
            | zero => simp [natChoose_zero_right]
            | succ j' =>
              have habs := natChoose_mul_succ (k'' + 1) j'
              have hmul_sub : (k'' + 2 - (j' + 1)) * natChoose (k'' + 2) (j' + 1) +
                  (j' + 1) * natChoose (k'' + 2) (j' + 1) =
                  (k'' + 2) * (natChoose (k'' + 1) j' + natChoose (k'' + 1) (j' + 1)) := by
                rw [← Nat.add_mul, show k'' + 2 - (j' + 1) + (j' + 1) = k'' + 2 by omega]
                rfl
              rw [habs, Nat.mul_add] at hmul_sub
              grind
          have hcomb_int : Int.ofNat (k'' + 2 - j) * Int.ofNat (natChoose (k'' + 2) j) =
              Int.ofNat (k'' + 2) * Int.ofNat (natChoose (k'' + 1) j) := congrArg Int.ofNat hcomb
          have hle2 : j ≤ k'' + 2 := by omega
          rw [int_ofNat_sub hle2] at hcomb_int
          simp only [Int.ofNat_eq_natCast] at hcomb_int ⊢
          push_cast at hcomb_int ⊢
          grind

/-- **Fermat Periodicity of `corePoly`**:
    For every prime `p` and every `n ≥ 1`, `Q_{n + (p - 1)}(X) ≡ Q_n(X) (mod p)`. -/
theorem corePoly_fermat_periodic {p : Nat} (hp : IsNatPrime p) (n : Nat) (hn : 1 ≤ n) :
    PolyModEq p (corePoly (n + (p - 1))) (corePoly n) := by
  have hp2 := hp.1
  intro k
  rw [corePoly_coeff_surj (n + (p - 1)) (by omega) k,
      corePoly_coeff_surj n hn k, ← Int.mul_sub]
  by_cases hge : p ≤ k + 1
  · -- Both surjCount values are divisible by (k + 1)!, which is divisible by p!
    have hp_fact : p ∣ natFact (k + 1) := by
      have hd : ∀ m : Nat, p ≤ m → p ∣ natFact m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m' ihm =>
          by_cases heq : p = m' + 1
          · subst heq; exact (prime_dvd_fact_self hp).1
          · unfold natFact; exact Nat.dvd_mul_left_of_dvd (ihm (by omega)) (m' + 1)
      exact hd (k + 1) hge
    have hd1 : p ∣ surjCount (n + (p - 1)) (k + 1) :=
      Nat.dvd_trans hp_fact (fact_dvd_surjCount _ _)
    have hd2 : p ∣ surjCount n (k + 1) :=
      Nat.dvd_trans hp_fact (fact_dvd_surjCount _ _)
    obtain ⟨u1, hu1⟩ := hd1
    obtain ⟨u2, hu2⟩ := hd2
    refine ⟨altSign k * (Int.ofNat u1 - Int.ofNat u2), ?_⟩
    rw [hu1, hu2]
    simp only [Int.ofNat_eq_natCast]; push_cast; grind
  · -- 1 <= k + 1 < p: apply Fermat's Little Theorem to every j in 1 .. k + 1!
    rw [surjCount_power_sum (n + (p - 1)) (k + 1) (by omega) (by omega),
        surjCount_power_sum n (k + 1) hn (by omega)]
    have hsub_sum : ∀ L (f g : Nat → Int), finSumInt L f - finSumInt L g =
        finSumInt L (fun j => f j - g j) := by
      intro L f g
      induction L with
      | zero => rfl
      | succ L' ihL => unfold finSumInt; rw [← ihL]; omega
    rw [hsub_sum]
    have hd : Int.ofNat p ∣ finSumInt (k + 2) (fun j =>
        altSign (k + 1 - j) * Int.ofNat (natChoose (k + 1) j) *
          ((Int.ofNat j) ^ (n + (p - 1)) - (Int.ofNat j) ^ n)) := by
      apply finSumInt_dvd
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        have hz1 : (Int.ofNat 0) ^ (n + (p - 1)) = 0 := by
          cases h : n + (p - 1) with | zero => omega | succ _ => rw [Int.pow_succ]; simp
        have hz2 : (Int.ofNat 0) ^ n = 0 := by
          cases n with | zero => omega | succ _ => rw [Int.pow_succ]; simp
        rw [hz1, hz2]; simp
      · have hnd : ¬ (p ∣ j) := by
          intro hdj; have := Nat.le_of_dvd (by omega) hdj; omega
        have hpow_split : (Int.ofNat j) ^ (n + (p - 1)) - (Int.ofNat j) ^ n =
            (Int.ofNat j) ^ n * ((Int.ofNat j) ^ (p - 1) - 1) := by
          have hpadd : ∀ (x : Int) (a b : Nat), x ^ (a + b) = (x ^ a) * (x ^ b) := by
            intro x a b
            induction b with
            | zero => simp
            | succ b' ihb => rw [← Nat.add_assoc, Int.pow_succ, ihb, Int.pow_succ, Int.mul_assoc]
          rw [hpadd]
          grind
        rw [hpow_split]
        obtain ⟨u, hu⟩ := fermat_little_unit hp hnd
        exact ⟨altSign (k + 1 - j) * Int.ofNat (natChoose (k + 1) j) * (Int.ofNat j) ^ n * u,
               by rw [hu]; grind⟩
    have hrw : finSumInt (k + 2) (fun j =>
        altSign (k + 1 - j) * Int.ofNat (natChoose (k + 1) j) * (Int.ofNat j) ^ (n + (p - 1)) -
        altSign (k + 1 - j) * Int.ofNat (natChoose (k + 1) j) * (Int.ofNat j) ^ n) =
        finSumInt (k + 2) (fun j =>
        altSign (k + 1 - j) * Int.ofNat (natChoose (k + 1) j) *
          ((Int.ofNat j) ^ (n + (p - 1)) - (Int.ofNat j) ^ n)) := by
      apply finSumInt_congr
      intro j _; grind
    rw [hrw]
    obtain ⟨w, hw⟩ := hd
    exact ⟨altSign k * w, by rw [hw]; grind⟩

theorem corePoly_fermat_periodic_mul {p : Nat} (hp : IsNatPrime p) (r : Nat) (hr : 1 ≤ r) :
    ∀ q : Nat, PolyModEq p (corePoly (r + q * (p - 1))) (corePoly r)
  | 0 => by simp; exact PolyModEq.refl p (corePoly r)
  | q + 1 => by
    have hrw : r + (q + 1) * (p - 1) = (r + q * (p - 1)) + (p - 1) := by grind
    rw [hrw]
    exact PolyModEq.trans (corePoly_fermat_periodic hp (r + q * (p - 1)) (by omega))
                          (corePoly_fermat_periodic_mul hp r hr q)

/-! ### Degree, Constant Term, Leading Coefficient & Mod-`p` Transfer of `halfSigmoidPoly` -/

theorem halfSigmoidPoly_props : ∀ n : Nat, 1 ≤ n →
    let k := (n - 1) / 2
    polyCoeff (halfSigmoidPoly n) 0 = 1 ∧
    (∀ j : Nat, k < j → polyCoeff (halfSigmoidPoly n) j = 0) ∧
    polyCoeff (halfSigmoidPoly n) k =
      if n % 2 == 1 then
        altSign k * Int.ofNat (natFact (2 * k + 1))
      else
        altSign k * Int.ofNat ((k + 1) * natFact (2 * k + 1)) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero =>
      dsimp only
      have h1 : (1 % 2 == 1) = true := rfl
      rw [h1]
      refine ⟨rfl, fun j hj => by cases j with | zero => omega | succ _ => rfl, rfl⟩
    | succ m' =>
      have ihm := ih (by omega)
      dsimp only at ihm ⊢
      by_cases hodd : (m' + 1) % 2 = 1
      · let k := m' / 2
        have hk1 : ((m' + 1) - 1) / 2 = k := rfl
        have hk2 : ((m' + 2) - 1) / 2 = k := by omega
        have hb1 : ((m' + 1) % 2 == 1) = true := beq_iff_eq.mpr hodd
        have hb2 : ((m' + 2) % 2 == 1) = false := nat_beq_false_of_ne (by omega)
        rw [hk1, hb1] at ihm
        simp only [↓reduceIte] at ihm
        rw [hk2, hb2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hw : halfSigmoidPoly (m' + 2) = polyDeriv (0 :: halfSigmoidPoly (m' + 1)) := by
          rw [halfSigmoidPoly_succ_succ m', hb1]; rfl
        rw [hw]
        refine ⟨?_, ?_, ?_⟩
        · rw [polyCoeff_deriv]; simp [ihm.1]
        · intro j hj; rw [polyCoeff_deriv]; simp [ihm.2.1 j hj]
        · rw [polyCoeff_deriv]
          simp only [polyCoeff_cons_succ, ihm.2.2, Int.ofNat_eq_natCast]
          push_cast; grind
      · let k := m' / 2
        have hk1 : ((m' + 1) - 1) / 2 = k := rfl
        have hk2 : ((m' + 2) - 1) / 2 = k + 1 := by omega
        have hb1 : ((m' + 1) % 2 == 1) = false := nat_beq_false_of_ne hodd
        have hb2 : ((m' + 2) % 2 == 1) = true := beq_iff_eq.mpr (by omega)
        rw [hk1, hb1] at ihm
        simp only [Bool.false_eq_true, ↓reduceIte] at ihm
        rw [hk2, hb2]
        simp only [↓reduceIte]
        have hw : halfSigmoidPoly (m' + 2) =
            polyAdd (polyMul [1, -6] (halfSigmoidPoly (m' + 1)))
                    (polyMul [0, 1, -4] (polyDeriv (halfSigmoidPoly (m' + 1)))) := by
          rw [halfSigmoidPoly_succ_succ m', hb1]; rfl
        rw [hw]
        have hm16 : ∀ Q idx, polyCoeff (polyMul [1, -6] Q) idx =
            polyCoeff Q idx - 6 * (if idx == 0 then 0 else polyCoeff Q (idx - 1)) := by
          intro Q idx; rw [polyCoeff_mul_linear 1 (-6) Q idx]; omega
        have hm014 : ∀ Q idx, polyCoeff (polyMul [0, 1, -4] Q) idx =
            (if idx == 0 then 0 else polyCoeff Q (idx - 1)) -
            4 * (if idx ≤ 1 then 0 else polyCoeff Q (idx - 2)) := by
          intro Q idx; rw [polyCoeff_mul_quad_zero 1 (-4) Q idx]; omega
        refine ⟨?_, ?_, ?_⟩
        · rw [polyCoeff_add, hm16, hm014]; simp [ihm.1]
        · intro j hj
          rw [polyCoeff_add, hm16, hm014]
          have hj1 : k < j := by omega
          have hj2 : k < j - 1 := by omega
          have h0f : (j == 0) = false := nat_beq_false_of_ne (by omega)
          rw [h0f, ihm.2.1 j hj1, ihm.2.1 (j - 1) hj2]
          simp only [Bool.false_eq_true, ↓reduceIte, polyCoeff_deriv]
          have h1 : j - 1 + 1 = j := by omega
          rw [h1, ihm.2.1 j hj1]
          by_cases hle1 : j ≤ 1
          · omega
          · simp only [hle1, ↓reduceIte]
            have h2 : j - 2 + 1 = j - 1 := by omega
            rw [h2, ihm.2.1 (j - 1) hj2]; simp
        · rw [polyCoeff_add, hm16, hm014]
          have h0f : (k + 1 == 0) = false := nat_beq_false_of_ne (by omega)
          rw [h0f, ihm.2.1 (k + 1) (by omega)]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, polyCoeff_deriv,
                     ihm.2.1 (k + 1) (by omega)]
          have hderiv_term :
              (if k + 1 ≤ 1 then (0 : Int) else Int.ofNat (k + 1 - 2 + 1) * polyCoeff (halfSigmoidPoly (m' + 1)) (k + 1 - 2 + 1)) =
              Int.ofNat k * polyCoeff (halfSigmoidPoly (m' + 1)) k := by
            by_cases hk0 : k = 0
            · rw [hk0]; simp
            · have hnot1 : ¬ (k + 1 ≤ 1) := by omega
              have hsub : k + 1 - 2 + 1 = k := by omega
              simp only [hnot1, ↓reduceIte, hsub]
          rw [hderiv_term, ihm.2.2]
          have hfact2 : natFact (2 * (k + 1) + 1) = (2 * k + 3) * ((2 * k + 2) * natFact (2 * k + 1)) := by
            have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
            rw [heq]; rfl
          rw [hfact2, altSign_succ k]
          simp only [Int.ofNat_eq_natCast]
          push_cast
          grind

theorem halfSigmoidPoly_deg_and_lead (n : Nat) (hn : 1 ≤ n) :
    let k := (n - 1) / 2
    polyTrim (halfSigmoidPoly n) ≠ [] ∧
    polyDeg (halfSigmoidPoly n) = k ∧
    polyLead (halfSigmoidPoly n) =
      if n % 2 == 1 then
        altSign k * Int.ofNat (natFact (2 * k + 1))
      else
        altSign k * Int.ofNat ((k + 1) * natFact (2 * k + 1)) := by
  have hp := halfSigmoidPoly_props n hn
  dsimp only at hp ⊢
  let k := (n - 1) / 2
  have hfact_pos : ∀ m : Nat, 1 ≤ natFact m := by
    intro m
    induction m with
    | zero => exact Nat.le_refl 1
    | succ m' ihm =>
      unfold natFact
      exact Nat.le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul (by omega) ihm)
  have has_ne : altSign k ≠ 0 := by
    unfold altSign; by_cases h : k % 2 = 0 <;> simp [h]
  have htop_ne : polyCoeff (halfSigmoidPoly n) k ≠ 0 := by
    rw [hp.2.2]
    by_cases hodd : n % 2 = 1
    · have hb : (n % 2 == 1) = true := beq_iff_eq.mpr hodd
      rw [hb]; simp only [↓reduceIte]
      exact Int.mul_ne_zero has_ne (int_ofNat_ne_zero (hfact_pos (2 * k + 1)))
    · have hb : (n % 2 == 1) = false := nat_beq_false_of_ne hodd
      rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hpos : 1 ≤ (k + 1) * natFact (2 * k + 1) :=
        Nat.le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul (by omega) (hfact_pos (2 * k + 1)))
      exact Int.mul_ne_zero has_ne (int_ofNat_ne_zero hpos)
  obtain ⟨hd, hl⟩ := polyDeg_eq_of_lead htop_ne hp.2.1
  exact ⟨polyTrim_ne_nil_of_coeff_ne_zero htop_ne, hd, hl.trans hp.2.2⟩

theorem polyComp_X_sub_X2_top_coeff : ∀ (G : IntPoly) (m : Nat),
    (∀ i : Nat, m < i → polyCoeff G i = 0) →
    polyCoeff (polyComp G [0, 1, -1]) (2 * m) = altSign m * polyCoeff G m := by
  -- Instead of raw induction on G, prove modulo p too! Let's prove exact coeff for all G:
  intro G
  induction G with
  | nil => intro m _; simp [polyComp]
  | cons c cs ih =>
    intro m hgt
    unfold polyComp
    rw [polyCoeff_add]
    cases m with
    | zero =>
      simp only [Nat.mul_zero, polyCoeff_cons_zero, altSign, Nat.zero_mod, beq_self_eq_true, ↓reduceIte]
      have hcs0 : PolyEq (polyComp cs [0, 1, -1]) [] := by
        have h0 : PolyEq cs [] := fun k => hgt (k + 1) (by omega)
        exact polyComp_congr_left [0, 1, -1] h0
      rw [PolyEq.mul_right [0, 1, -1] hcs0 0, polyMul_nil_right _ 0]
      simp
    | succ m' =>
      have hc0 : polyCoeff ([c] : IntPoly) (2 * (m' + 1)) = 0 := by
        have : 2 * (m' + 1) = (2 * m' + 1) + 1 := by omega
        rw [this]; rfl
      rw [hc0, Int.zero_add, polyCoeff_mul_X_minus_X2]
      have h0f : (2 * (m' + 1) == 0) = false := nat_beq_false_of_ne (by omega)
      have hnot1 : ¬ (2 * (m' + 1) ≤ 1) := by omega
      rw [h0f]
      simp only [Bool.false_eq_true, ↓reduceIte, hnot1]
      have hdeg_bound : ∀ (A : IntPoly) (d : Nat),
          (∀ i : Nat, d < i → polyCoeff A i = 0) →
          ∀ k : Nat, 2 * d < k → polyCoeff (polyComp A [0, 1, -1]) k = 0 := by
        intro A
        induction A with
        | nil => intro _ _ _ _; rfl
        | cons a as iha =>
          intro d hd k hk
          rw [polyComp_cons, polyCoeff_add]
          have ha0 : polyCoeff ([a] : IntPoly) k = 0 := by
            cases k with | zero => omega | succ _ => rfl
          rw [ha0, Int.zero_add, polyCoeff_mul_X_minus_X2]
          cases d with
          | zero =>
            have h0 : PolyEq as [] := fun i => hd (i + 1) (by omega)
            have hc_nil := polyComp_congr_left [0, 1, -1] h0
            rw [hc_nil (k - 1), hc_nil (k - 2)]
            simp [polyComp]
          | succ d' =>
            have h1 := iha d' (fun i hi => hd (i + 1) (by omega)) (k - 1) (by omega)
            have h2 := iha d' (fun i hi => hd (i + 1) (by omega)) (k - 2) (by omega)
            rw [h1, h2]; simp
      have hcs_gt : ∀ i : Nat, m' < i → polyCoeff cs i = 0 := fun i hi => hgt (i + 1) (by omega)
      rw [hdeg_bound cs m' hcs_gt (2 * (m' + 1) - 1) (by omega)]
      have hsub2 : 2 * (m' + 1) - 2 = 2 * m' := by omega
      rw [hsub2, ih m' hcs_gt, altSign_succ m']
      simp only [polyCoeff_cons_succ]
      grind

theorem polyModEq_zero_of_comp_X_sub_X2 {p : Nat} (G : IntPoly)
    (hmod : PolyModEq p (polyComp G [0, 1, -1]) []) :
    PolyModEq p G [] := by
  by_contra hnot
  have hex : ∃ k : Nat, ¬ (Int.ofNat p ∣ polyCoeff G k) := by
    by_contra hall; apply hnot; intro k; simp only [polyCoeff_nil, Int.sub_zero]
    by_contra hk; exact hall ⟨k, hk⟩
  -- Bound above by G.length:
  have hgt_len : ∀ k : Nat, G.length ≤ k → polyCoeff G k = 0 := polyCoeff_eq_zero_of_gt_length G
  -- Find maximum m < G.length with ¬ (p ∣ G_m)!
  have hex_max : ∃ m : Nat, ¬ (Int.ofNat p ∣ polyCoeff G m) ∧
      ∀ i : Nat, m < i → Int.ofNat p ∣ polyCoeff G i := by
    suffices haux : ∀ L : Nat, (∃ k, k < L ∧ ¬ (Int.ofNat p ∣ polyCoeff G k)) →
        ∃ m : Nat, m < L ∧ ¬ (Int.ofNat p ∣ polyCoeff G m) ∧
          ∀ i : Nat, m < i → i < L → Int.ofNat p ∣ polyCoeff G i by
      obtain ⟨k, hk⟩ := hex
      have hk_lt : k < G.length := by
        by_contra hge; exact hk ⟨0, by rw [hgt_len k (by omega)]; simp⟩
      obtain ⟨m, hm_lt, hm_nd, hm_max⟩ := haux G.length ⟨k, hk_lt, hk⟩
      refine ⟨m, hm_nd, ?_⟩
      intro i hi
      by_cases hilt : i < G.length
      · exact hm_max i hi hilt
      · exact ⟨0, by rw [hgt_len i (by omega)]; simp⟩
    intro L
    induction L with
    | zero => rintro ⟨_, hk, _⟩; omega
    | succ L' ihL =>
      intro hexL
      by_cases htop : Int.ofNat p ∣ polyCoeff G L'
      · have hex' : ∃ k, k < L' ∧ ¬ (Int.ofNat p ∣ polyCoeff G k) := by
          obtain ⟨k, hk_lt, hk_nd⟩ := hexL
          by_cases heq : k = L'
          · subst heq; exact False.elim (hk_nd htop)
          · exact ⟨k, by omega, hk_nd⟩
        obtain ⟨m, hm_lt, hm_nd, hm_max⟩ := ihL hex'
        refine ⟨m, by omega, hm_nd, ?_⟩
        intro i hi1 hi2
        by_cases heq : i = L'
        · subst heq; exact htop
        · exact hm_max i hi1 (by omega)
      · refine ⟨L', Nat.lt_succ_self L', htop, ?_⟩
        intro i hi1 hi2; omega
  obtain ⟨m, hm_nd, hm_max⟩ := hex_max
  -- Truncate G at degree m: G = G_low + G_high where p divides every coeff of G_high and G_low has degree <= m!
  let Glow : IntPoly := (List.range (m + 1)).map (polyCoeff G)
  have hGlow_coeff : ∀ i : Nat, polyCoeff Glow i = if i ≤ m then polyCoeff G i else 0 := by
    intro i
    have hmap : ∀ (L : List Nat) (idx : Nat),
        polyCoeff (L.map (polyCoeff G)) idx =
          match L[idx]? with
          | some v => polyCoeff G v
          | none => 0 := by
      intro L
      induction L with
      | nil => intro idx; simp
      | cons a as iha =>
        intro idx
        cases idx with
        | zero => simp
        | succ idx' => simp [iha idx']
    rw [hmap]
    by_cases hle : i ≤ m
    · have hlt : i < m + 1 := by omega
      simp [List.getElem?_range hlt, hle]
    · have hge : m + 1 ≤ i := by omega
      have hnone : (List.range (m + 1))[i]? = none :=
        List.getElem?_eq_none (by simp; omega)
      simp [hnone, hle]
  have hG_mod_low : PolyModEq p G Glow := by
    intro i
    rw [hGlow_coeff]
    by_cases hle : i ≤ m
    · simp [hle]
    · simp only [hle, ↓reduceIte, Int.sub_zero]
      exact hm_max i (by omega)
  have hcomp_mod : ∀ A B : IntPoly, PolyModEq p A B →
      PolyModEq p (polyComp A [0, 1, -1]) (polyComp B [0, 1, -1]) := by
    -- Induction on max length!
    intro A B hab
    suffices hlen : ∀ (N : Nat) (A1 B1 : IntPoly), A1.length ≤ N → B1.length ≤ N →
        PolyModEq p A1 B1 → PolyModEq p (polyComp A1 [0, 1, -1]) (polyComp B1 [0, 1, -1]) from
      hlen (A.length + B.length) A B (by omega) (by omega) hab
    intro N
    induction N with
    | zero =>
      intro A1 B1 hA1 hB1 _
      cases A1 with
      | nil =>
        cases B1 with
        | nil => exact PolyModEq.refl _ _
        | cons _ _ => simp at hB1
      | cons _ _ => simp at hA1
    | succ N' ihN =>
      intro A1 B1 hA1 hB1 h12
      let a0 := polyCoeff A1 0
      let b0 := polyCoeff B1 0
      let as := A1.tail
      let bs := B1.tail
      have hexp : ∀ L : IntPoly, PolyEq (polyComp L [0, 1, -1])
          (polyAdd [polyCoeff L 0] (polyMul [0, 1, -1] (polyComp L.tail [0, 1, -1]))) := by
        intro L
        cases L with
        | nil =>
          intro k
          simp only [List.tail_nil, polyComp, polyCoeff_nil]
          have : polyCoeff (polyMul [0, 1, -1] []) k = 0 := polyMul_nil_right [0, 1, -1] k
          rw [polyCoeff_add, this]
          cases k <;> rfl
        | cons x xs => exact PolyEq.refl _
      have htail_mod : PolyModEq p as bs := by
        intro k
        have hk := h12 (k + 1)
        have ht : ∀ L : IntPoly, polyCoeff L.tail k = polyCoeff L (k + 1) := by
          intro L; cases L <;> rfl
        rw [ht A1, ht B1]; exact hk
      have ih_tail := ihN as bs (by simp [as]; omega) (by simp [bs]; omega) htail_mod
      have hc0_mod : PolyModEq p [a0] [b0] := by
        intro k
        cases k with
        | zero => exact h12 0
        | succ _ => simp
      have hmid := PolyModEq.add hc0_mod (PolyModEq.mul (PolyModEq.refl p [0, 1, -1]) ih_tail)
      intro k
      rw [(hexp A1) k, (hexp B1) k]
      exact hmid k
  have hlow_zero : PolyModEq p (polyComp Glow [0, 1, -1]) [] :=
    PolyModEq.trans (PolyModEq.symm (hcomp_mod G Glow hG_mod_low)) hmod
  have htop := hlow_zero (2 * m)
  simp only [polyCoeff_nil, Int.sub_zero] at htop
  rw [polyComp_X_sub_X2_top_coeff Glow m (fun i hi => by
    rw [hGlow_coeff]
    have hni : ¬ (i ≤ m) := by omega
    simp only [hni, ↓reduceIte])] at htop
  rw [hGlow_coeff m] at htop
  simp only [Nat.le_refl, ↓reduceIte] at htop
  have halt_pm : altSign m = 1 ∨ altSign m = -1 := by
    unfold altSign; by_cases h : m % 2 = 0 <;> simp [h]
  rcases halt_pm with h1 | hm1
  · rw [h1, Int.one_mul] at htop; exact hm_nd htop
  · rw [hm1] at htop
    obtain ⟨u, hu⟩ := htop
    exact hm_nd ⟨-u, by grind⟩

theorem halfSigmoidPoly_mod_one_of_odd_periodic {p n q : Nat}
    (hp : IsNatPrime p) (hp_odd : p % 2 = 1) (_hq : 1 ≤ q) (hn : n = 1 + q * (p - 1)) :
    PolyModEq p (halfSigmoidPoly n) [1] := by
  have hn_odd : n % 2 = 1 := by
    have h2 : ∃ t, p - 1 = 2 * t := ⟨(p - 1) / 2, by omega⟩
    obtain ⟨t, ht⟩ := h2
    rw [hn, ht]
    have hmul_ev : (q * (2 * t)) % 2 = 0 := by
      have : q * (2 * t) = 2 * (q * t) := by grind
      rw [this]; omega
    omega
  have hcore_mod : PolyModEq p (corePoly n) [1] := by
    rw [hn]
    exact corePoly_fermat_periodic_mul hp 1 (Nat.le_refl 1) q
  have hred := corePoly_half_reduction n (by omega)
  have hb : (n % 2 == 1) = true := beq_iff_eq.mpr hn_odd
  rw [hb] at hred; simp only [↓reduceIte] at hred
  -- comp (W_n - [1]) [0, 1, -1] == comp W_n [0, 1, -1] - [1] == corePoly n - [1] ≡ 0 (mod p)!
  let G := polySub (halfSigmoidPoly n) [1]
  have hcompG : PolyEq (polyComp G [0, 1, -1]) (polySub (corePoly n) [1]) := by
    intro k
    dsimp only [G]
    cases hW : halfSigmoidPoly n with
    | nil =>
      have h0 := (halfSigmoidPoly_props n (by omega)).1
      rw [hW] at h0; contradiction
    | cons w0 ws =>
      have hw0 : w0 = 1 := by
        have h0 := (halfSigmoidPoly_props n (by omega)).1
        rwa [hW, polyCoeff_cons_zero] at h0
      subst hw0
      -- polySub (1 :: ws) [1] = 0 :: ws!
      have hsub_cons : polySub (1 :: ws) [1] = 0 :: polyAdd ws [] := rfl
      have hws_id : polyAdd ws [] = ws := by cases ws <;> rfl
      rw [hsub_cons, hws_id]
      -- polyComp (0 :: ws) S = [0] + S * polyComp ws S, while polyComp (1 :: ws) S = [1] + S * polyComp ws S!
      have h1 := hred k
      rw [hW] at h1
      rw [polyCoeff_sub, h1, polyComp_cons, polyComp_cons, polyCoeff_add, polyCoeff_add]
      cases k <;> simp <;> omega
  have hG_mod0 : PolyModEq p (polyComp G [0, 1, -1]) [] := by
    intro k
    rw [hcompG k, polyCoeff_nil, Int.sub_zero, polyCoeff_sub]
    exact hcore_mod k
  have hG0 := polyModEq_zero_of_comp_X_sub_X2 G hG_mod0
  intro k
  have hk := hG0 k
  dsimp only [G] at hk
  rw [polyCoeff_nil, Int.sub_zero, polyCoeff_sub] at hk
  exact hk

theorem polyModEq_cancel_one_minus_2X {p : Nat} (hp : IsNatPrime p) (hp_odd : p % 2 = 1)
    (A : IntPoly) (hmod : PolyModEq p (polyMul [1, -2] A) []) :
    PolyModEq p A [] := by
  by_contra hnot
  have hex : ∃ k : Nat, ¬ (Int.ofNat p ∣ polyCoeff A k) := by
    by_contra hall; apply hnot; intro k; simp only [polyCoeff_nil, Int.sub_zero]
    by_contra hk; exact hall ⟨k, hk⟩
  have hgt_len := polyCoeff_eq_zero_of_gt_length A
  -- Find maximum index m < A.length with p ∤ A_m:
  obtain ⟨k0, hk0⟩ := hex
  have hk0_lt : k0 < A.length := by
    by_contra hge; exact hk0 ⟨0, by rw [hgt_len k0 (by omega)]; simp⟩
  have hex_max : ∃ m : Nat, ¬ (Int.ofNat p ∣ polyCoeff A m) ∧
      ∀ i : Nat, m < i → Int.ofNat p ∣ polyCoeff A i := by
    suffices haux : ∀ L : Nat, (∃ k, k < L ∧ ¬ (Int.ofNat p ∣ polyCoeff A k)) →
        ∃ m : Nat, m < L ∧ ¬ (Int.ofNat p ∣ polyCoeff A m) ∧
          ∀ i : Nat, m < i → i < L → Int.ofNat p ∣ polyCoeff A i by
      obtain ⟨m, _, hm_nd, hm_max⟩ := haux A.length ⟨k0, hk0_lt, hk0⟩
      refine ⟨m, hm_nd, fun i hi => ?_⟩
      by_cases hilt : i < A.length
      · exact hm_max i hi hilt
      · exact ⟨0, by rw [hgt_len i (by omega)]; simp⟩
    intro L
    induction L with
    | zero => rintro ⟨_, hk, _⟩; omega
    | succ L' ihL =>
      intro hexL
      by_cases htop : Int.ofNat p ∣ polyCoeff A L'
      · obtain ⟨k, hk_lt, hk_nd⟩ := hexL
        have hlt' : k < L' := by
          by_cases heq : k = L'
          · subst heq; exact False.elim (hk_nd htop)
          · omega
        obtain ⟨m, hm_lt, hm_nd, hm_max⟩ := ihL ⟨k, hlt', hk_nd⟩
        refine ⟨m, by omega, hm_nd, fun i hi1 hi2 => ?_⟩
        by_cases heq : i = L'
        · subst heq; exact htop
        · exact hm_max i hi1 (by omega)
      · exact ⟨L', Nat.lt_succ_self L', htop, fun _ h1 h2 => by omega⟩
  obtain ⟨m, hm_nd, hm_max⟩ := hex_max
  -- Look at coefficient (m + 1) of (1 - 2X) * A: it equals A_{m+1} - 2 * A_m!
  have htop := hmod (m + 1)
  simp only [polyCoeff_nil, Int.sub_zero, polyCoeff_mul_one_minus_2X] at htop
  have h0f : (m + 1 == 0) = false := nat_beq_false_of_ne (by omega)
  rw [h0f] at htop
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at htop
  obtain ⟨u1, hu1⟩ := htop
  obtain ⟨u2, hu2⟩ := hm_max (m + 1) (by omega)
  have h2Am : Int.ofNat p ∣ (2 : Int) * polyCoeff A m := ⟨u2 - u1, by grind⟩
  rcases int_prime_dvd_mul hp h2Am with hp2 | hpA
  · rw [int_dvd_iff_natAbs_dvd] at hp2
    change p ∣ 2 at hp2
    rcases hp.2 p (Nat.dvd_refl p) with h1 | _
    · have := hp.1; omega
    · have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hp2
      have := hp.1
      have hp_eq : p = 2 := by omega
      omega
  · exact hm_nd hpA

theorem halfSigmoidPoly_mod_one_of_even_periodic {p n q : Nat}
    (hp : IsNatPrime p) (hp_odd : p % 2 = 1) (_hq : 1 ≤ q) (hn : n = 2 + q * (p - 1)) :
    PolyModEq p (halfSigmoidPoly n) [1] := by
  have hn_even : n % 2 = 0 := by
    have h2 : ∃ t, p - 1 = 2 * t := ⟨(p - 1) / 2, by omega⟩
    obtain ⟨t, ht⟩ := h2
    rw [hn, ht]
    have hmul_ev : (q * (2 * t)) % 2 = 0 := by
      have : q * (2 * t) = 2 * (q * t) := by grind
      rw [this]; omega
    omega
  have hcore_mod : PolyModEq p (corePoly n) [1, -2] := by
    rw [hn]
    have hc2 : PolyEq (corePoly 2) [1, -2] := polyEq_of_trim_eq rfl
    intro idx
    rw [← hc2 idx]
    exact corePoly_fermat_periodic_mul hp 2 (by omega) q idx
  have hred := corePoly_half_reduction n (by omega)
  have hb : (n % 2 == 1) = false := nat_beq_false_of_ne (by omega)
  rw [hb] at hred; simp only [Bool.false_eq_true, ↓reduceIte] at hred
  let G := polySub (halfSigmoidPoly n) [1]
  have hmulG : PolyModEq p (polyMul [1, -2] (polyComp G [0, 1, -1])) [] := by
    -- (1 - 2X) * comp (W_n - [1]) S == (1 - 2X) * comp W_n S - [1, -2] == corePoly n - [1, -2] ≡ 0 (mod p)!
    have hcompG : PolyEq (polyComp G [0, 1, -1]) (polySub (polyComp (halfSigmoidPoly n) [0, 1, -1]) [1]) := by
      intro k
      dsimp only [G]
      cases hW : halfSigmoidPoly n with
      | nil =>
        have h0 := (halfSigmoidPoly_props n (by omega)).1
        rw [hW] at h0; contradiction
      | cons w0 ws =>
        have hw0 : w0 = 1 := by
          have h0 := (halfSigmoidPoly_props n (by omega)).1
          rwa [hW, polyCoeff_cons_zero] at h0
        subst hw0
        have hsub_cons : polySub (1 :: ws) [1] = 0 :: polyAdd ws [] := rfl
        have hws_id : polyAdd ws [] = ws := by cases ws <;> rfl
        rw [hsub_cons, hws_id, polyCoeff_sub, polyComp_cons, polyComp_cons, polyCoeff_add, polyCoeff_add]
        cases k <;> simp <;> omega
    intro k
    rw [PolyEq.mul_right [1, -2] hcompG k, polyCoeff_nil, Int.sub_zero]
    have hsub_eq : PolyEq (polySub (polyComp (halfSigmoidPoly n) [0, 1, -1]) [1])
        (polyAdd (polyComp (halfSigmoidPoly n) [0, 1, -1]) [-1]) := by
      intro idx; unfold polySub; rw [polyCoeff_add, polyCoeff_add, polyCoeff_neg]
      cases idx <;> simp
    rw [PolyEq.mul_right [1, -2] hsub_eq k, polyMul_add [1, -2] _ _ k, polyCoeff_add,
        ← hred k]
    have hm1 : polyCoeff (polyMul [1, -2] [-1]) k = - polyCoeff [1, -2] k := by
      cases k with
      | zero => rfl
      | succ k1 => cases k1 <;> rfl
    rw [hm1]
    have hk := hcore_mod k
    have : polyCoeff (corePoly n) k + - polyCoeff [1, -2] k =
        polyCoeff (corePoly n) k - polyCoeff [1, -2] k := by omega
    rw [this]; exact hk
  have hcompG0 := polyModEq_cancel_one_minus_2X hp hp_odd _ hmulG
  have hG0 := polyModEq_zero_of_comp_X_sub_X2 G hcompG0
  intro k
  have hk := hG0 k
  dsimp only [G] at hk
  rw [polyCoeff_nil, Int.sub_zero, polyCoeff_sub] at hk
  exact hk

/-! ### Universal Root Non-Coincidence from `halfSigmoidPoly` Bézout or Irreducibility -/

def InOpenZeroHalf {R : Type} (S : OrderedCommRingSpec R) (x : R) : Prop :=
  S.lt S.zero x ∧ S.lt (S.add x x) S.one

theorem eval_halfSigmoid_zero_of_eval_sigmoid_zero {R : Type} (S : OrderedCommRingSpec R)
    {n : Nat} {x : R} (hx : InOpenZeroHalf S x)
    (hPn : S.polyEval (sigmoidDerivPoly n) x = S.zero) (hn1 : 1 ≤ n) :
    3 ≤ n ∧ S.polyEval (halfSigmoidPoly n) (S.polyEval [0, 1, -1] x) = S.zero := by
  have hx_pos := hx.1
  have h2x_lt := hx.2
  have hx_ne : x ≠ S.zero := by intro h; rw [h] at hx_pos; exact S.lt_irrefl _ hx_pos
  -- 1 - 2x > 0
  let z := S.add S.one (S.neg (S.add x x))
  have hz_pos : S.lt S.zero z := by
    have h1 := S.add_lt_add_left (S.add x x) S.one (S.neg (S.add x x)) h2x_lt
    rw [S.add_left_neg, S.add_comm] at h1
    exact h1
  have hz_eval : S.polyEval [1, -2] x = z := by
    simp only [OrderedCommRingSpec.polyEval, S.ofInt_one, S.mul_zero, S.add_zero]
    have hm2 : S.ofInt (-2) = S.neg (S.add S.one S.one) := by
      have : (-2 : Int) = -(1 + 1) := rfl
      rw [this, S.ofInt_neg, S.ofInt_add, S.ofInt_one]
    rw [hm2, S.mul_comm x _, S.neg_mul, S.right_distrib, S.one_mul]
  have hz_ne : S.polyEval [1, -2] x ≠ S.zero := by
    rw [hz_eval]; intro h0; rw [h0] at hz_pos; exact S.lt_irrefl _ hz_pos
  -- 1 - x = (1 - 2x) + x > 0
  let y := S.add S.one (S.neg x)
  have hy_pos : S.lt S.zero y := by
    have hsum : y = S.add z x := by
      have h1 : S.add z (S.add x x) = S.one := by
        dsimp only [z]
        rw [S.add_assoc, S.add_left_neg, S.add_zero]
      have h2 : S.add y x = S.one := by
        dsimp only [y]
        rw [S.add_assoc, S.add_left_neg, S.add_zero]
      apply S.add_left_cancel (a := x)
      rw [S.add_comm x y, h2, S.add_comm x (S.add z x), S.add_assoc z x x, h1]
    rw [hsum]
    have h1 := S.add_lt_add_left S.zero x z hx_pos
    rw [S.add_zero] at h1
    exact S.lt_trans S.zero z (S.add z x) hz_pos h1
  let s := S.polyEval [0, 1, -1] x
  have hs_eq : s = S.mul x y := by
    dsimp only [s, y]
    simp only [OrderedCommRingSpec.polyEval, S.ofInt_zero, S.zero_add, S.ofInt_one,
               S.mul_zero, S.add_zero]
    have hm1 : S.ofInt (-1) = S.neg S.one := by rw [S.ofInt_neg, S.ofInt_one]
    rw [hm1, S.left_distrib, S.mul_neg, S.mul_one, S.left_distrib, S.mul_one]
  have hs_pos : S.lt S.zero s := by rw [hs_eq]; exact S.mul_pos x y hx_pos hy_pos
  have hs_ne : s ≠ S.zero := by intro h0; rw [h0] at hs_pos; exact S.lt_irrefl _ hs_pos
  -- Deduce eval (corePoly n) x = 0:
  have hP_core := S.polyEval_eq_of_PolyEq (sigmoidDerivPoly_eq_mul_core n hn1) x
  rw [hPn, S.polyEval_mul] at hP_core
  have hQn : S.polyEval (corePoly n) x = S.zero := by
    rcases S.mul_eq_zero hP_core.symm with hs0 | hQ0
    · exact False.elim (hs_ne hs0)
    · exact hQ0
  -- Deduce eval (halfSigmoidPoly n) s = 0:
  have hred := corePoly_half_reduction n hn1
  have hWn : S.polyEval (halfSigmoidPoly n) s = S.zero := by
    by_cases hodd : n % 2 = 1
    · have hb : (n % 2 == 1) = true := beq_iff_eq.mpr hodd
      rw [hb] at hred; simp only [↓reduceIte] at hred
      have hev := S.polyEval_eq_of_PolyEq hred x
      rw [hQn, S.polyEval_comp] at hev
      exact hev.symm
    · have hb : (n % 2 == 1) = false := by
        cases h : (n % 2 == 1)
        · rfl
        · exact False.elim (hodd (eq_of_beq h))
      rw [hb] at hred; simp only [Bool.false_eq_true, ↓reduceIte] at hred
      have hev := S.polyEval_eq_of_PolyEq hred x
      rw [hQn, S.polyEval_mul, S.polyEval_comp] at hev
      rcases S.mul_eq_zero hev.symm with hz0 | hw0
      · exact False.elim (hz_ne hz0)
      · exact hw0
  -- Deduce n >= 3 (since W_1 = [1] and W_2 = [1], which evaluate to 1 != 0!):
  have hn3 : 3 ≤ n := by
    by_contra hlt3
    have hcases : n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl
    · simp only [halfSigmoidPoly, OrderedCommRingSpec.polyEval, S.ofInt_one,
                 S.mul_zero, S.add_zero] at hWn
      have h01 := S.zero_lt_one; rw [hWn] at h01; exact S.lt_irrefl _ h01
    · have hWn2 : halfSigmoidPoly 2 = [1] := rfl
      rw [hWn2] at hWn
      simp only [OrderedCommRingSpec.polyEval, S.ofInt_one, S.mul_zero, S.add_zero] at hWn
      have h01 := S.zero_lt_one; rw [hWn] at h01; exact S.lt_irrefl _ h01
  exact ⟨hn3, hWn⟩

theorem non_coincidence_of_half_irreducible {R : Type} (S : OrderedCommRingSpec R)
    {m n : Nat} (hm1 : 1 ≤ m) (hmn : m < n)
    (hirr : IsIrreducibleQPoly (halfSigmoidPoly n))
    {x : R} (hx : InOpenZeroHalf S x)
    (hPm : S.polyEval (sigmoidDerivPoly m) x = S.zero) :
    S.polyEval (sigmoidDerivPoly n) x ≠ S.zero := by
  intro hPn
  obtain ⟨hm3, hWm⟩ := eval_halfSigmoid_zero_of_eval_sigmoid_zero S hx hPm hm1
  obtain ⟨hn3, hWn⟩ := eval_halfSigmoid_zero_of_eval_sigmoid_zero S hx hPn (by omega)
  obtain ⟨hWm_ne, hdeg_m, hlead_m⟩ := halfSigmoidPoly_deg_and_lead m hm1
  obtain ⟨_, hdeg_n, hlead_n⟩ := halfSigmoidPoly_deg_and_lead n (by omega)
  have hcase : polyDeg (halfSigmoidPoly m) < polyDeg (halfSigmoidPoly n) ∨
      (polyDeg (halfSigmoidPoly m) = polyDeg (halfSigmoidPoly n) ∧
       polyCoeff (halfSigmoidPoly m) 0 = 1 ∧
       polyCoeff (halfSigmoidPoly n) 0 = 1 ∧
       ¬ PolyEq (halfSigmoidPoly m) (halfSigmoidPoly n)) := by
    by_cases hlt : (m - 1) / 2 < (n - 1) / 2
    · exact Or.inl (by rw [hdeg_m, hdeg_n]; exact hlt)
    · right
      have heq_k : (m - 1) / 2 = (n - 1) / 2 := by omega
      have hm_odd : m % 2 = 1 := by omega
      have hn_eq : n = m + 1 := by omega
      subst hn_eq
      have hn_ev : (m + 1) % 2 = 0 := by omega
      refine ⟨by rw [hdeg_m, hdeg_n]; exact heq_k,
              (halfSigmoidPoly_props m hm1).1,
              (halfSigmoidPoly_props (m + 1) (by omega)).1, ?_⟩
      intro hpeq
      have hl_eq := polyLead_eq_of_PolyEq hpeq
      rw [hlead_m, hlead_n, ← heq_k] at hl_eq
      have hb1 : (m % 2 == 1) = true := beq_iff_eq.mpr hm_odd
      have hb2 : ((m + 1) % 2 == 1) = false := nat_beq_false_of_ne (by omega)
      rw [hb1, hb2] at hl_eq
      simp only [↓reduceIte, Bool.false_eq_true] at hl_eq
      let k := (m - 1) / 2
      have hk1 : 1 ≤ k := by dsimp [k]; omega
      have hfact_pos : 1 ≤ natFact (2 * k + 1) := by
        have : ∀ u, 1 ≤ natFact u := fun u => by
          induction u with
          | zero => exact Nat.le_refl 1
          | succ u' ih =>
            unfold natFact
            exact Nat.le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul (by omega) ih)
        exact this _
      have has_pm : altSign k = 1 ∨ altSign k = -1 := by
        unfold altSign; by_cases h : k % 2 = 0 <;> simp [h]
      rcases has_pm with h1 | hm1_s
      · rw [h1, Int.one_mul, Int.one_mul] at hl_eq
        have hnat : natFact (2 * k + 1) = (k + 1) * natFact (2 * k + 1) := Int.ofNat.inj hl_eq
        have : 1 * natFact (2 * k + 1) < (k + 1) * natFact (2 * k + 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      · rw [hm1_s] at hl_eq
        have hl_eq' : Int.ofNat (natFact (2 * k + 1)) = Int.ofNat ((k + 1) * natFact (2 * k + 1)) := by grind
        have hnat := Int.ofNat.inj hl_eq'
        have : 1 * natFact (2 * k + 1) < (k + 1) * natFact (2 * k + 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
  have hbez := bezout_of_irreducible hWm_ne hirr hcase
  exact no_common_root_of_bezout S hbez _ hWm hWn

/-! ### Proofs of Theorems 4, 5, and 6 -/

/-- **Theorem 4 (General Fermat-Periodicity Non-Coincidence Criterion)**:
    Whenever `1 ≤ m < n` and there exists an odd prime `p > m` and `q ≥ 1` with
    `n = 1 + q * (p - 1)` or `n = 2 + q * (p - 1)`, `P_m` and `P_n` share zero roots
    on `(0, 1/2)` in EVERY `OrderedCommRingSpec R`. -/
theorem fermat_periodicity_non_coincidence {R : Type} (S : OrderedCommRingSpec R)
    {m n p q : Nat} (hm1 : 1 ≤ m) (hmn : m < n)
    (hp : IsNatPrime p) (hp_odd : p % 2 = 1) (hpm : m < p) (hq : 1 ≤ q)
    (hper : n = 1 + q * (p - 1) ∨ n = 2 + q * (p - 1))
    {x : R} (hx : InOpenZeroHalf S x)
    (hPm : S.polyEval (sigmoidDerivPoly m) x = S.zero) :
    S.polyEval (sigmoidDerivPoly n) x ≠ S.zero := by
  intro hPn
  obtain ⟨_, hWm⟩ := eval_halfSigmoid_zero_of_eval_sigmoid_zero S hx hPm hm1
  obtain ⟨_, hWn⟩ := eval_halfSigmoid_zero_of_eval_sigmoid_zero S hx hPn (by omega)
  obtain ⟨hWm_ne, _, hlead_m⟩ := halfSigmoidPoly_deg_and_lead m hm1
  obtain ⟨hWn_ne, _, _⟩ := halfSigmoidPoly_deg_and_lead n (by omega)
  have hWn_mod : PolyModEq p (halfSigmoidPoly n) [1] := by
    rcases hper with h1 | h2
    · exact halfSigmoidPoly_mod_one_of_odd_periodic hp hp_odd hq h1
    · exact halfSigmoidPoly_mod_one_of_even_periodic hp hp_odd hq h2
  have hp_not_lead_m : ¬ (Int.ofNat p ∣ polyLead (halfSigmoidPoly m)) := by
    rw [int_dvd_iff_natAbs_dvd, hlead_m]
    let k := (m - 1) / 2
    have habs_alt : (altSign k).natAbs = 1 := by
      unfold altSign; by_cases h : k % 2 = 0 <;> simp [h]
    by_cases hodd_m : m % 2 = 1
    · have hb : (m % 2 == 1) = true := beq_iff_eq.mpr hodd_m
      rw [hb]; simp only [↓reduceIte]
      rw [Int.natAbs_mul, habs_alt, Nat.one_mul, show (Int.ofNat _).natAbs = _ from rfl]
      have h2k : 2 * k + 1 = m := by dsimp [k]; omega
      rw [h2k]
      exact prime_not_dvd_fact_of_gt hp m hpm
    · have hb : (m % 2 == 1) = false := nat_beq_false_of_ne hodd_m
      rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Int.natAbs_mul, habs_alt, Nat.one_mul, show (Int.ofNat _).natAbs = _ from rfl]
      have hm_ev : m % 2 = 0 := by omega
      have h2k2 : 2 * (k + 1) = m := by dsimp [k]; omega
      -- Notice 2 * ((k + 1) * natFact (2*k + 1)) = natFact m!
      have h2mul : 2 * ((k + 1) * natFact (2 * k + 1)) = natFact m := by
        have hm_eq : m = (2 * k + 1) + 1 := by omega
        conv => rhs; rw [hm_eq, natFact]
        grind
      intro hpd
      apply prime_not_dvd_fact_of_gt hp m hpm
      rw [← h2mul]
      exact Nat.dvd_mul_left_of_dvd hpd 2
  have hbez := bezout_of_const_one_mod_prime hp hWm_ne hWn_ne hp_not_lead_m hWn_mod
  exact no_common_root_of_bezout S hbez _ hWm hWn

/-- **Theorem 5 (Prime Order Irreducibility & Universal Non-Coincidence)**:
    For every odd prime `p ≥ 3`, `W_p(s)` is `ℚ`-irreducible, and for EVERY prime `p ≥ 2`
    and ALL `1 ≤ m < p`, `P_m` and `P_p` share zero roots on `(0, 1/2)`. -/
theorem halfSigmoidPoly_irreducible_of_odd_prime {p : Nat}
    (hp : IsNatPrime p) (hp_odd : p % 2 = 1) :
    IsIrreducibleQPoly (halfSigmoidPoly p) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  let d := (p - 1) / 2
  have hd1 : 1 ≤ d := by dsimp [d]; omega
  obtain ⟨_, hdeg, hlead⟩ := halfSigmoidPoly_deg_and_lead p (by omega)
  have hmod1 : PolyModEq p (halfSigmoidPoly p) [1] :=
    halfSigmoidPoly_mod_one_of_odd_periodic hp hp_odd (Nat.le_refl 1) (by omega)
  apply irreducible_of_reverse_eisenstein hp hd1 hdeg
  · rw [(halfSigmoidPoly_props p (by omega)).1, int_dvd_iff_natAbs_dvd]
    intro hd; have := Nat.le_of_dvd (by omega) hd; omega
  · intro k hk1 _
    have hk := hmod1 k
    have h1_0 : polyCoeff ([1] : IntPoly) k = 0 := by cases k with | zero => omega | succ _ => rfl
    rw [h1_0, Int.sub_zero] at hk
    exact hk
  · have htop_eq := (halfSigmoidPoly_props p (by omega)).2.2
    have hb : (p % 2 == 1) = true := beq_iff_eq.mpr hp_odd
    rw [hb] at htop_eq; simp only [↓reduceIte] at htop_eq
    change ¬ (Int.ofNat (p * p) ∣ polyCoeff (halfSigmoidPoly p) d)
    rw [htop_eq, int_dvd_iff_natAbs_dvd]
    have habs : (altSign d).natAbs = 1 := by unfold altSign; by_cases h : d % 2 = 0 <;> simp [h]
    rw [Int.natAbs_mul, habs, Nat.one_mul, show (Int.ofNat _).natAbs = _ from rfl]
    have h2d : 2 * d + 1 = p := by dsimp [d]; omega
    rw [h2d]
    exact (prime_dvd_fact_self hp).2

theorem prime_order_non_coincidence {R : Type} (S : OrderedCommRingSpec R)
    {m p : Nat} (hm1 : 1 ≤ m) (hmp : m < p) (hp : IsNatPrime p)
    {x : R} (hx : InOpenZeroHalf S x)
    (hPm : S.polyEval (sigmoidDerivPoly m) x = S.zero) :
    S.polyEval (sigmoidDerivPoly p) x ≠ S.zero := by
  by_cases hp2 : p = 2
  · subst hp2
    have hm_eq : m = 1 := by omega
    subst hm_eq
    obtain ⟨hm3, _⟩ := eval_halfSigmoid_zero_of_eval_sigmoid_zero S hx hPm (Nat.le_refl 1)
    omega
  · have hp_odd : p % 2 = 1 := by
      by_contra hev
      have hd2 : 2 ∣ p := by omega
      rcases hp.2 2 hd2 with h1 | h2
      · omega
      · exact hp2 h2.symm
    exact non_coincidence_of_half_irreducible S hm1 hmp
      (halfSigmoidPoly_irreducible_of_odd_prime hp hp_odd) hx hPm

/-- **Theorem 6 (Prime-Plus-One Order Irreducibility & Universal Non-Coincidence)**:
    For every odd prime `p ≥ 3`, `W_{p+1}(s)` is `ℚ`-irreducible, and across ALL `1 ≤ m < p + 1`
    (including `m = p`), `P_m` and `P_{p+1}` share zero roots on `(0, 1/2)`. -/
theorem halfSigmoidPoly_irreducible_of_odd_prime_succ {p : Nat}
    (hp : IsNatPrime p) (hp_odd : p % 2 = 1) :
    IsIrreducibleQPoly (halfSigmoidPoly (p + 1)) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  let d := ((p + 1) - 1) / 2
  have hd1 : 1 ≤ d := by dsimp [d]; omega
  obtain ⟨_, hdeg, _⟩ := halfSigmoidPoly_deg_and_lead (p + 1) (by omega)
  have hmod1 : PolyModEq p (halfSigmoidPoly (p + 1)) [1] :=
    halfSigmoidPoly_mod_one_of_even_periodic hp hp_odd (Nat.le_refl 1) (by omega)
  apply irreducible_of_reverse_eisenstein hp hd1 hdeg
  · rw [(halfSigmoidPoly_props (p + 1) (by omega)).1, int_dvd_iff_natAbs_dvd]
    intro hd; have := Nat.le_of_dvd (by omega) hd; omega
  · intro k hk1 _
    have hk := hmod1 k
    have h1_0 : polyCoeff ([1] : IntPoly) k = 0 := by cases k with | zero => omega | succ _ => rfl
    rw [h1_0, Int.sub_zero] at hk
    exact hk
  · have htop_eq := (halfSigmoidPoly_props (p + 1) (by omega)).2.2
    have hb : ((p + 1) % 2 == 1) = false := nat_beq_false_of_ne (by omega)
    rw [hb] at htop_eq; simp only [Bool.false_eq_true, ↓reduceIte] at htop_eq
    change ¬ (Int.ofNat (p * p) ∣ polyCoeff (halfSigmoidPoly (p + 1)) d)
    rw [htop_eq, int_dvd_iff_natAbs_dvd]
    have habs : (altSign d).natAbs = 1 := by unfold altSign; by_cases h : d % 2 = 0 <;> simp [h]
    rw [Int.natAbs_mul, habs, Nat.one_mul, show (Int.ofNat _).natAbs = _ from rfl]
    have h2d : 2 * d + 1 = p := by dsimp [d]; omega
    rw [h2d]
    intro hp2_dvd
    -- If p*p ∣ (d + 1) * p!, then p*p ∣ 2 * (d + 1) * p! = (p + 1) * p!, so p ∣ (p + 1) * (p - 1)!, contradiction!
    have h2mul : 2 * ((d + 1) * natFact p) = (p + 1) * natFact p := by
      have : 2 * (d + 1) = p + 1 := by dsimp [d]; omega
      grind
    have hp2_full : (p * p) ∣ (p + 1) * natFact p := by
      rw [← h2mul]; exact Nat.dvd_mul_left_of_dvd hp2_dvd 2
    cases hp_c : p with
    | zero => omega
    | succ p' =>
      have hpf : natFact p = p * natFact p' := by rw [hp_c]; rfl
      rw [hpf] at hp2_full
      obtain ⟨k, hk⟩ := hp2_full
      have hcancel : p * ((p + 1) * natFact p') = p * (p * k) := by
        calc p * ((p + 1) * natFact p') = (p + 1) * (p * natFact p') := by grind
        _ = (p * p) * k := hk
        _ = p * (p * k) := by grind
      have hdiv_p : p ∣ (p + 1) * natFact p' := ⟨k, Nat.eq_of_mul_eq_mul_left (by omega) hcancel⟩
      rcases prime_dvd_mul hp hdiv_p with hp_p1 | hp_fact'
      · obtain ⟨u, hu⟩ := hp_p1
        have hp_dvd_1 : p ∣ 1 := by
          have h1 : 1 = p * u - p := by omega
          -- Since p * u = p + 1 > p, u >= 2:
          have hu2 : 2 ≤ u := by
            by_cases hu0 : u = 0
            · subst hu0; rw [Nat.mul_zero] at hu; omega
            · by_cases hu1 : u = 1
              · subst hu1; rw [Nat.mul_one] at hu; omega
              · omega
          refine ⟨u - 1, ?_⟩
          rw [Nat.mul_sub_left_distrib, ← hu, Nat.mul_one]
          omega
        have := Nat.le_of_dvd (by omega) hp_dvd_1
        omega
      · exact prime_not_dvd_fact_of_gt hp p' (by omega) hp_fact'

theorem prime_plus_one_order_non_coincidence {R : Type} (S : OrderedCommRingSpec R)
    {m p : Nat} (hm1 : 1 ≤ m) (hmp : m < p + 1) (hp : IsNatPrime p) (hp_odd : p % 2 = 1)
    {x : R} (hx : InOpenZeroHalf S x)
    (hPm : S.polyEval (sigmoidDerivPoly m) x = S.zero) :
    S.polyEval (sigmoidDerivPoly (p + 1)) x ≠ S.zero :=
  non_coincidence_of_half_irreducible S hm1 hmp
    (halfSigmoidPoly_irreducible_of_odd_prime_succ hp hp_odd) hx hPm

end SigmoidVanishing
