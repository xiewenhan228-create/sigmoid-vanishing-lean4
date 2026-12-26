module

public import SigmoidVanishing.SigmoidStirling

@[expose] public section

/-!
# Gauss's Lemma, Eisenstein Irreducibility & Cleared-Denominator Bézout Coprimality
(`SigmoidVanishing/GaussEisenstein.lean`)

Establishes in pure core Lean 4 (`Init` only, zero `Rat` needed):
1. Prime divisibility and Euclid's lemma in `Nat` and `Int`;
2. Degree and leading-coefficient multiplicativity over `IntPoly`;
3. Gauss's primitive factorization lemma (`m • P = A * B → P = A' * B'` in `ℤ[X]`);
4. Both **Reverse Eisenstein** and **Standard Eisenstein** irreducibility criteria over `ℚ[X]`;
5. Pseudo-remainder Euclidean GCD & integer Bézout identity `U * A + V * B = [D]` (`D ≥ 1`),
   yielding common-root impossibility in every `OrderedCommRingSpec R`;
6. Constant-one modular coprimality (`A(0) = 1`, `p ∤ lead(A)`, `B ≡ 1 (mod p)` `⇒` Bézout coprime).
-/

namespace SigmoidVanishing

theorem int_ofNat_ne_zero {n : Nat} (hn : 1 ≤ n) : Int.ofNat n ≠ 0 := by
  simp only [Int.ofNat_eq_natCast]
  omega

theorem int_sgn_mul_eq_natAbs (b : Int) :
    (if 0 ≤ b then (1 : Int) else -1) * b = Int.ofNat b.natAbs := by
  cases b with
  | ofNat n =>
    have h0 : (0 : Int) ≤ Int.ofNat n := Int.ofNat_le.mpr (Nat.zero_le n)
    simp only [h0, ↓reduceIte, Int.one_mul]
    rfl
  | negSucc n =>
    have hnot : ¬ ((0 : Int) ≤ Int.negSucc n) := by omega
    simp only [hnot, ↓reduceIte]
    change (-1 : Int) * (- Int.ofNat (n + 1)) = Int.ofNat (n + 1)
    simp only [Int.ofNat_eq_natCast]
    omega

def IsNatPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsNatPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.Coprime p a := by
  rw [Nat.coprime_iff_gcd_eq_one]
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp_eq
  · exact h1
  · exfalso
    have hd : p ∣ a := hp_eq ▸ Nat.gcd_dvd_right p a
    exact hnd hd

theorem prime_dvd_mul {p a b : Nat} (hp : IsNatPrime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left (prime_coprime_of_not_dvd hp ha) hd)

theorem int_dvd_iff_natAbs_dvd (p : Nat) (z : Int) :
    (Int.ofNat p ∣ z) ↔ (p ∣ z.natAbs) := by
  constructor
  · rintro ⟨q, hq⟩
    have habs := congrArg Int.natAbs hq
    rw [Int.natAbs_mul] at habs
    exact ⟨q.natAbs, habs⟩
  · rintro ⟨k, hk⟩
    cases z with
    | ofNat n =>
      change n = p * k at hk
      refine ⟨Int.ofNat k, ?_⟩
      have h1 : Int.ofNat (p * k) = Int.ofNat p * Int.ofNat k := rfl
      rw [← h1, ← hk]
    | negSucc n =>
      change n + 1 = p * k at hk
      refine ⟨- Int.ofNat k, ?_⟩
      have hneg : Int.negSucc n = - Int.ofNat (n + 1) := rfl
      have h1 : Int.ofNat (p * k) = Int.ofNat p * Int.ofNat k := rfl
      rw [hneg, hk, h1, Int.mul_neg]

theorem int_prime_dvd_mul {p : Nat} {a b : Int} (hp : IsNatPrime p)
    (hd : Int.ofNat p ∣ a * b) : (Int.ofNat p ∣ a) ∨ (Int.ofNat p ∣ b) := by
  rw [int_dvd_iff_natAbs_dvd p (a * b), Int.natAbs_mul] at hd
  rw [int_dvd_iff_natAbs_dvd p a, int_dvd_iff_natAbs_dvd p b]
  exact prime_dvd_mul hp hd

theorem exists_prime_factor : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsNatPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn2
    by_cases hcomp : ∃ d : Nat, 2 ≤ d ∧ d < n ∧ d ∣ n
    · obtain ⟨d, hd2, hdlt, hdn⟩ := hcomp
      obtain ⟨p, hp, hpd⟩ := ih d hdlt hd2
      exact ⟨p, hp, Nat.dvd_trans hpd hdn⟩
    · refine ⟨n, ⟨hn2, ?_⟩, Nat.dvd_refl n⟩
      intro d hdn
      have hd_pos : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0
        obtain ⟨u, hu⟩ := hdn
        rw [Nat.zero_mul] at hu
        omega
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
      by_cases h1 : d = 1
      · exact Or.inl h1
      · by_cases hn_eq : d = n
        · exact Or.inr hn_eq
        · exfalso
          exact hcomp ⟨d, by omega, by omega, hdn⟩

theorem prime_not_dvd_fact_of_gt {p : Nat} (hp : IsNatPrime p) :
    ∀ m : Nat, m < p → ¬ (p ∣ natFact m)
  | 0, _ => by
    unfold natFact
    intro hd
    have hp2 := hp.1
    have := Nat.le_of_dvd (by omega) hd
    omega
  | m + 1, hlt => by
    unfold natFact
    intro hd
    rcases prime_dvd_mul hp hd with h1 | h2
    · have := Nat.le_of_dvd (by omega) h1; omega
    · exact prime_not_dvd_fact_of_gt hp m (by omega) h2

theorem prime_dvd_fact_self {p : Nat} (hp : IsNatPrime p) :
    p ∣ natFact p ∧ ¬ (p * p ∣ natFact p) := by
  cases hp_eq : p with
  | zero => have := hp.1; omega
  | succ m =>
    unfold natFact
    refine ⟨Nat.dvd_mul_right (m + 1) (natFact m), ?_⟩
    rintro ⟨k, hk⟩
    have hcancel : (m + 1) * natFact m = (m + 1) * ((m + 1) * k) := by
      rw [hk]; grind
    have hfm : natFact m = (m + 1) * k := Nat.eq_of_mul_eq_mul_left (by omega) hcancel
    rw [← hp_eq] at hfm
    exact prime_not_dvd_fact_of_gt hp m (by omega) ⟨k, hfm⟩

/-! ### Polynomial Degree & Leading Coefficient Laws -/

theorem polyTrim_ne_nil_of_coeff_ne_zero {P : IntPoly} {k : Nat}
    (h : polyCoeff P k ≠ 0) : polyTrim P ≠ [] := by
  intro hnil
  exact h ((polyTrim_eq_nil_iff P).mp hnil k)

theorem polyDeg_le_of_gt_zero {P : IntPoly} {d : Nat}
    (h : ∀ k : Nat, d < k → polyCoeff P k = 0) : polyDeg P ≤ d := by
  by_cases hnil : polyTrim P = []
  · simp [polyDeg, hnil]
  · by_contra hgt
    have hlt : d < polyDeg P := by omega
    have hlead := polyCoeff_deg_eq_lead P hnil
    rw [h (polyDeg P) hlt] at hlead
    exact polyLead_ne_zero hnil hlead.symm

theorem polyDeg_eq_of_lead {P : IntPoly} {d : Nat}
    (hd : polyCoeff P d ≠ 0) (hgt : ∀ k : Nat, d < k → polyCoeff P k = 0) :
    polyDeg P = d ∧ polyLead P = polyCoeff P d := by
  have hne := polyTrim_ne_nil_of_coeff_ne_zero hd
  have hle : polyDeg P ≤ d := polyDeg_le_of_gt_zero hgt
  have hge : d ≤ polyDeg P := by
    by_contra hlt
    exact hd (polyCoeff_gt_deg P d (by omega))
  have heq : polyDeg P = d := by omega
  refine ⟨heq, ?_⟩
  rw [← polyCoeff_deg_eq_lead P hne, heq]

theorem finSumInt_eq_single {n : Nat} (i0 : Nat) (hi0 : i0 < n) (f : Nat → Int)
    (hzero : ∀ i, i < n → i ≠ i0 → f i = 0) :
    finSumInt n f = f i0 := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold finSumInt
    by_cases heq : i0 = m
    · rw [heq]
      have h0 : finSumInt m f = 0 := by
        rw [finSumInt_congr (g := fun _ => 0)]
        · exact finSumInt_zero_fn m
        · intro i hi; exact hzero i (Nat.lt_succ_of_lt hi) (by omega)
      rw [h0, Int.zero_add]
    · have hlt : i0 < m := by omega
      rw [ih hlt (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne),
          hzero m (Nat.lt_succ_self m) (Ne.symm heq), Int.add_zero]

theorem polyDeg_mul {A B : IntPoly} (hA : polyTrim A ≠ []) (hB : polyTrim B ≠ []) :
    polyTrim (polyMul A B) ≠ [] ∧
    polyDeg (polyMul A B) = polyDeg A + polyDeg B ∧
    polyLead (polyMul A B) = polyLead A * polyLead B := by
  let dA := polyDeg A
  let dB := polyDeg B
  have htop : polyCoeff (polyMul A B) (dA + dB) = polyLead A * polyLead B := by
    rw [polyCoeff_mul]
    rw [finSumInt_eq_single dA (by omega)]
    · simp only [Nat.add_sub_cancel_left]
      rw [polyCoeff_deg_eq_lead A hA, polyCoeff_deg_eq_lead B hB]
    · intro i hi hne
      by_cases h1 : dA < i
      · rw [polyCoeff_gt_deg A i h1, Int.zero_mul]
      · have h2 : dB < dA + dB - i := by omega
        rw [polyCoeff_gt_deg B (dA + dB - i) h2, Int.mul_zero]
  have htop_ne : polyCoeff (polyMul A B) (dA + dB) ≠ 0 := by
    rw [htop]
    exact Int.mul_ne_zero (polyLead_ne_zero hA) (polyLead_ne_zero hB)
  have hgt : ∀ k : Nat, dA + dB < k → polyCoeff (polyMul A B) k = 0 := by
    intro k hk
    rw [polyCoeff_mul]
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero_fn (k + 1)
    · intro i _
      by_cases h1 : dA < i
      · rw [polyCoeff_gt_deg A i h1, Int.zero_mul]
      · have h2 : dB < k - i := by omega
        rw [polyCoeff_gt_deg B (k - i) h2, Int.mul_zero]
  obtain ⟨hdeg, hlead⟩ := polyDeg_eq_of_lead htop_ne hgt
  exact ⟨polyTrim_ne_nil_of_coeff_ne_zero htop_ne, hdeg, hlead.trans htop⟩

theorem polyDeg_scale_nonzero {c : Int} {P : IntPoly} (hc : c ≠ 0) (hP : polyTrim P ≠ []) :
    polyTrim (polyScale c P) ≠ [] ∧
    polyDeg (polyScale c P) = polyDeg P ∧
    polyLead (polyScale c P) = c * polyLead P := by
  let d := polyDeg P
  have htop : polyCoeff (polyScale c P) d = c * polyLead P := by
    rw [polyCoeff_scale, polyCoeff_deg_eq_lead P hP]
  have htop_ne : polyCoeff (polyScale c P) d ≠ 0 := by
    rw [htop]; exact Int.mul_ne_zero hc (polyLead_ne_zero hP)
  have hgt : ∀ k : Nat, d < k → polyCoeff (polyScale c P) k = 0 := by
    intro k hk; rw [polyCoeff_scale, polyCoeff_gt_deg P k hk, Int.mul_zero]
  obtain ⟨hdeg, hlead⟩ := polyDeg_eq_of_lead htop_ne hgt
  exact ⟨polyTrim_ne_nil_of_coeff_ne_zero htop_ne, hdeg, hlead.trans htop⟩

theorem polyDeg_eq_of_PolyEq {P Q : IntPoly} (h : PolyEq P Q) : polyDeg P = polyDeg Q := by
  unfold polyDeg; rw [polyTrim_eq_of_PolyEq h]

theorem polyLead_eq_of_PolyEq {P Q : IntPoly} (h : PolyEq P Q) : polyLead P = polyLead Q := by
  unfold polyLead; rw [polyTrim_eq_of_PolyEq h]

/-! ### Gauss's Primitive Factorization Lemma & Eisenstein Irreducibility Criteria -/

/-- `P` is irreducible in `ℚ[X]` (stated purely over `ℤ[X]` via cleared denominators). -/
def IsIrreducibleQPoly (P : IntPoly) : Prop :=
  1 ≤ polyDeg P ∧
  ∀ (m : Nat) (A B : IntPoly),
    1 ≤ m → 1 ≤ polyDeg A → 1 ≤ polyDeg B →
    PolyEq (polyScale (Int.ofNat m) P) (polyMul A B) → False

theorem exists_min_nondiv_coeff {p : Nat} {A : IntPoly}
    (hex : ∃ k : Nat, ¬ (Int.ofNat p ∣ polyCoeff A k)) :
    ∃ i0 : Nat, ¬ (Int.ofNat p ∣ polyCoeff A i0) ∧
      ∀ i : Nat, i < i0 → (Int.ofNat p ∣ polyCoeff A i) := by
  obtain ⟨k, hk⟩ := hex
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hprev : ∃ j : Nat, j < k ∧ ¬ (Int.ofNat p ∣ polyCoeff A j)
    · obtain ⟨j, hjlt, hj⟩ := hprev
      exact ih j hjlt hj
    · refine ⟨k, hk, ?_⟩
      intro i hilt
      by_contra hnd
      exact hprev ⟨i, hilt, hnd⟩

theorem prime_dvd_mul_poly_iff {p : Nat} (hp : IsNatPrime p) (A B : IntPoly) :
    (∀ k : Nat, Int.ofNat p ∣ polyCoeff (polyMul A B) k) ↔
    (∀ k : Nat, Int.ofNat p ∣ polyCoeff A k) ∨ (∀ k : Nat, Int.ofNat p ∣ polyCoeff B k) := by
  constructor
  · intro hprod
    by_cases hA : ∀ k : Nat, Int.ofNat p ∣ polyCoeff A k
    · exact Or.inl hA
    · right
      by_contra hB
      have hexA : ∃ k, ¬ (Int.ofNat p ∣ polyCoeff A k) := by
        by_contra hall; apply hA; intro k; by_contra hk; exact hall ⟨k, hk⟩
      have hexB : ∃ k, ¬ (Int.ofNat p ∣ polyCoeff B k) := by
        by_contra hall; apply hB; intro k; by_contra hk; exact hall ⟨k, hk⟩
      obtain ⟨i0, hi0_nd, hi0_min⟩ := exists_min_nondiv_coeff hexA
      obtain ⟨j0, hj0_nd, hj0_min⟩ := exists_min_nondiv_coeff hexB
      have hsum_dvd := hprod (i0 + j0)
      rw [polyCoeff_mul] at hsum_dvd
      -- Split finSumInt (i0 + j0 + 1) into i = i0 plus the rest (all divisible by p)!
      let term (i : Nat) : Int := polyCoeff A i * polyCoeff B (i0 + j0 - i)
      let rest (i : Nat) : Int := if i == i0 then 0 else term i
      have hdecomp : finSumInt (i0 + j0 + 1) term =
          finSumInt (i0 + j0 + 1) rest + polyCoeff A i0 * polyCoeff B j0 := by
        have hsingle : polyCoeff A i0 * polyCoeff B j0 =
            finSumInt (i0 + j0 + 1) (fun i => if i == i0 then term i else 0) := by
          symm
          rw [finSumInt_eq_single i0 (by omega)]
          · simp [term]
          · intro i _ hne
            have hf : (i == i0) = false := by
              cases h : (i == i0)
              · rfl
              · exact False.elim (hne (eq_of_beq h))
            rw [hf]; rfl
        rw [hsingle, ← finSumInt_add]
        apply finSumInt_congr
        intro i _
        dsimp only [rest]
        cases (i == i0) <;> simp
      change Int.ofNat p ∣ finSumInt (i0 + j0 + 1) term at hsum_dvd
      rw [hdecomp] at hsum_dvd
      have hrest_dvd : Int.ofNat p ∣ finSumInt (i0 + j0 + 1) rest := by
        apply finSumInt_dvd
        intro i _
        dsimp only [rest, term]
        by_cases heq : i = i0
        · subst heq; simp
        · have hf : (i == i0) = false := by
            cases h : (i == i0)
            · rfl
            · exact False.elim (heq (eq_of_beq h))
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : i < i0
          · obtain ⟨u, hu⟩ := hi0_min i hlt
            exact ⟨u * polyCoeff B (i0 + j0 - i), by rw [hu]; grind⟩
          · have hjlt : i0 + j0 - i < j0 := by omega
            obtain ⟨v, hv⟩ := hj0_min (i0 + j0 - i) hjlt
            exact ⟨polyCoeff A i * v, by rw [hv]; grind⟩
      obtain ⟨u1, hu1⟩ := hsum_dvd
      obtain ⟨u2, hu2⟩ := hrest_dvd
      have hmid : Int.ofNat p ∣ polyCoeff A i0 * polyCoeff B j0 := ⟨u1 - u2, by grind⟩
      rcases int_prime_dvd_mul hp hmid with h1 | h2
      · exact hi0_nd h1
      · exact hj0_nd h2
  · intro h k
    rw [polyCoeff_mul]
    apply finSumInt_dvd
    intro i _
    rcases h with hA | hB
    · obtain ⟨u, hu⟩ := hA i; exact ⟨u * polyCoeff B (k - i), by rw [hu]; grind⟩
    · obtain ⟨v, hv⟩ := hB (k - i); exact ⟨polyCoeff A i * v, by rw [hv]; grind⟩

def polyDivInt (p : Nat) : IntPoly → IntPoly
  | [] => []
  | c :: cs => (c / Int.ofNat p) :: polyDivInt p cs

theorem polyScale_divInt {p : Nat} (P : IntPoly)
    (hdvd : ∀ k : Nat, Int.ofNat p ∣ polyCoeff P k) :
    polyScale (Int.ofNat p) (polyDivInt p P) = P := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    simp only [polyDivInt, polyScale]
    congr 1
    · obtain ⟨q, hq⟩ := hdvd 0
      simp only [polyCoeff_cons_zero] at hq
      by_cases hp0 : p = 0
      · subst hp0; simp at hq; simp [hq]
      · rw [hq, Int.mul_ediv_cancel_left q (int_ofNat_ne_zero (by omega))]
    · exact ih (fun k => hdvd (k + 1))

/-- **Gauss's Factorization Reduction**: Any `m • P = A * B` (`m ≥ 1`) reduces to `P = A' * B'` in `ℤ[X]`
    with the exact same degrees `polyDeg A' = polyDeg A` and `polyDeg B' = polyDeg B`. -/
theorem gauss_int_factorization {P A B : IntPoly} {m : Nat}
    (hm : 1 ≤ m) (hA : polyTrim A ≠ []) (hB : polyTrim B ≠ [])
    (heq : PolyEq (polyScale (Int.ofNat m) P) (polyMul A B)) :
    ∃ A' B' : IntPoly,
      polyTrim A' ≠ [] ∧ polyTrim B' ≠ [] ∧
      polyDeg A' = polyDeg A ∧ polyDeg B' = polyDeg B ∧
      PolyEq P (polyMul A' B') := by
  induction m using Nat.strongRecOn generalizing A B with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      refine ⟨A, B, hA, hB, rfl, rfl, ?_⟩
      intro k
      have hk := heq k
      simp only [polyCoeff_scale, show Int.ofNat 1 = (1 : Int) from rfl, Int.one_mul] at hk
      exact hk
    · obtain ⟨p, hp, hpm⟩ := exists_prime_factor m (by omega)
      obtain ⟨m', hm_eq⟩ := hpm
      have hm'_pos : 1 ≤ m' := by
        by_contra h0
        have hm0 : m' = 0 := by omega
        rw [hm0, Nat.mul_zero] at hm_eq
        omega
      have hm'_lt : m' < m := by
        have hp2 := hp.1
        have : 1 * m' < p * m' := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      have hall_p : ∀ k : Nat, Int.ofNat p ∣ polyCoeff (polyMul A B) k := by
        intro k
        rw [← heq k, polyCoeff_scale, hm_eq]
        refine ⟨Int.ofNat m' * polyCoeff P k, ?_⟩
        push_cast
        grind
      rcases (prime_dvd_mul_poly_iff hp A B).mp hall_p with hA_p | hB_p
      · let A1 := polyDivInt p A
        have hA_eq : polyScale (Int.ofNat p) A1 = A := polyScale_divInt A hA_p
        have hA1_ne : polyTrim A1 ≠ [] := by
          intro hnil; apply hA
          rw [← hA_eq]
          apply (polyTrim_eq_nil_iff _).mpr
          intro k; rw [polyCoeff_scale, (polyTrim_eq_nil_iff A1).mp hnil k, Int.mul_zero]
        have hA1_deg : polyDeg A1 = polyDeg A := by
          rw [← hA_eq]
          exact (polyDeg_scale_nonzero (int_ofNat_ne_zero (by have := hp.1; omega)) hA1_ne).2.1.symm
        have heq' : PolyEq (polyScale (Int.ofNat m') P) (polyMul A1 B) := by
          intro k
          have hk := heq k
          rw [← hA_eq, polyScale_mul (Int.ofNat p) A1 B k, polyCoeff_scale, polyCoeff_scale, hm_eq] at hk
          have hcast : Int.ofNat (p * m') * polyCoeff P k =
              Int.ofNat p * (Int.ofNat m' * polyCoeff P k) := by
            simp only [Int.ofNat_eq_natCast]; push_cast; grind
          rw [hcast] at hk
          rw [polyCoeff_scale]
          exact Int.eq_of_mul_eq_mul_left (int_ofNat_ne_zero (by have := hp.1; omega)) hk
        obtain ⟨A', B', hA'ne, hB'ne, hdA', hdB', hP⟩ :=
          ih m' hm'_lt hm'_pos hA1_ne hB heq'
        exact ⟨A', B', hA'ne, hB'ne, hdA'.trans hA1_deg, hdB', hP⟩
      · let B1 := polyDivInt p B
        have hB_eq : polyScale (Int.ofNat p) B1 = B := polyScale_divInt B hB_p
        have hB1_ne : polyTrim B1 ≠ [] := by
          intro hnil; apply hB
          rw [← hB_eq]
          apply (polyTrim_eq_nil_iff _).mpr
          intro k; rw [polyCoeff_scale, (polyTrim_eq_nil_iff B1).mp hnil k, Int.mul_zero]
        have hB1_deg : polyDeg B1 = polyDeg B := by
          rw [← hB_eq]
          exact (polyDeg_scale_nonzero (int_ofNat_ne_zero (by have := hp.1; omega)) hB1_ne).2.1.symm
        have heq' : PolyEq (polyScale (Int.ofNat m') P) (polyMul A B1) := by
          intro k
          have hk := heq k
          rw [← hB_eq, polyMul_scale A (Int.ofNat p) B1 k, polyCoeff_scale, polyCoeff_scale, hm_eq] at hk
          have hcast : Int.ofNat (p * m') * polyCoeff P k =
              Int.ofNat p * (Int.ofNat m' * polyCoeff P k) := by
            simp only [Int.ofNat_eq_natCast]; push_cast; grind
          rw [hcast] at hk
          rw [polyCoeff_scale]
          exact Int.eq_of_mul_eq_mul_left (int_ofNat_ne_zero (by have := hp.1; omega)) hk
        obtain ⟨A', B', hA'ne, hB'ne, hdA', hdB', hP⟩ :=
          ih m' hm'_lt hm'_pos hA hB1_ne heq'
        exact ⟨A', B', hA'ne, hB'ne, hdA', hdB'.trans hB1_deg, hP⟩

theorem exists_max_nondiv_coeff {p : Nat} {A : IntPoly} (d : Nat)
    (h0 : ¬ (Int.ofNat p ∣ polyCoeff A 0)) :
    ∃ imax : Nat, imax ≤ d ∧ ¬ (Int.ofNat p ∣ polyCoeff A imax) ∧
      ∀ i : Nat, imax < i → i ≤ d → (Int.ofNat p ∣ polyCoeff A i) := by
  induction d with
  | zero =>
    refine ⟨0, Nat.le_refl 0, h0, ?_⟩
    intro i hi1 hi2; omega
  | succ d' ih =>
    by_cases htop : Int.ofNat p ∣ polyCoeff A (d' + 1)
    · obtain ⟨im, him_le, him_nd, him_max⟩ := ih
      refine ⟨im, by omega, him_nd, ?_⟩
      intro i hi1 hi2
      by_cases heq : i = d' + 1
      · subst heq; exact htop
      · exact him_max i hi1 (by omega)
    · refine ⟨d' + 1, Nat.le_refl _, htop, ?_⟩
      intro i hi1 hi2; omega

/-- **Reverse Eisenstein Irreducibility Criterion** (`p ∤ P₀`, `p ∣ P_k` for `1 ≤ k ≤ d`, `p² ∤ P_d`). -/
theorem irreducible_of_reverse_eisenstein {P : IntPoly} {p d : Nat}
    (hp : IsNatPrime p) (hd1 : 1 ≤ d) (hdeg : polyDeg P = d)
    (h0 : ¬ (Int.ofNat p ∣ polyCoeff P 0))
    (hmid : ∀ k : Nat, 1 ≤ k → k ≤ d → Int.ofNat p ∣ polyCoeff P k)
    (htop : ¬ (Int.ofNat (p * p) ∣ polyCoeff P d)) :
    IsIrreducibleQPoly P := by
  refine ⟨by omega, ?_⟩
  intro m A B hm hdA hdB heq
  have hAne : polyTrim A ≠ [] := by intro h; simp [polyDeg, h] at hdA
  have hBne : polyTrim B ≠ [] := by intro h; simp [polyDeg, h] at hdB
  obtain ⟨A', B', hA'ne, hB'ne, hdA', hdB', hP⟩ := gauss_int_factorization hm hAne hBne heq
  have hd_sum : polyDeg A' + polyDeg B' = d := by
    have hm_deg := (polyDeg_mul hA'ne hB'ne).2.1
    rw [← polyDeg_eq_of_PolyEq hP, hdeg] at hm_deg
    exact hm_deg.symm
  have hP0 := hP 0
  rw [polyCoeff_mul] at hP0
  simp only [finSumInt, Nat.sub_zero, Int.zero_add] at hP0
  have hA'0 : ¬ (Int.ofNat p ∣ polyCoeff A' 0) := by
    rintro ⟨u, hu⟩; apply h0; rw [hP0, hu]; exact ⟨u * polyCoeff B' 0, by grind⟩
  have hB'0 : ¬ (Int.ofNat p ∣ polyCoeff B' 0) := by
    rintro ⟨v, hv⟩; apply h0; rw [hP0, hv]; exact ⟨polyCoeff A' 0 * v, by grind⟩
  obtain ⟨iM, hiM_le, hiM_nd, hiM_max⟩ := exists_max_nondiv_coeff (polyDeg A') hA'0
  obtain ⟨jM, hjM_le, hjM_nd, hjM_max⟩ := exists_max_nondiv_coeff (polyDeg B') hB'0
  have hij_zero : iM + jM = 0 := by
    by_contra hpos
    have hle_d : iM + jM ≤ d := by omega
    have hdvd_P := hmid (iM + jM) (by omega) hle_d
    rw [hP (iM + jM), polyCoeff_mul] at hdvd_P
    let term (i : Nat) : Int := polyCoeff A' i * polyCoeff B' (iM + jM - i)
    let rest (i : Nat) : Int := if i == iM then 0 else term i
    have hdecomp : finSumInt (iM + jM + 1) term =
        finSumInt (iM + jM + 1) rest + polyCoeff A' iM * polyCoeff B' jM := by
      have hsingle : polyCoeff A' iM * polyCoeff B' jM =
          finSumInt (iM + jM + 1) (fun i => if i == iM then term i else 0) := by
        symm
        rw [finSumInt_eq_single iM (by omega)]
        · simp [term]
        · intro i _ hne
          have hf : (i == iM) = false := by
            cases h : (i == iM)
            · rfl
            · exact False.elim (hne (eq_of_beq h))
          rw [hf]; rfl
      rw [hsingle, ← finSumInt_add]
      apply finSumInt_congr
      intro i _; dsimp only [rest]; cases (i == iM) <;> simp
    change Int.ofNat p ∣ finSumInt (iM + jM + 1) term at hdvd_P
    rw [hdecomp] at hdvd_P
    have hrest : Int.ofNat p ∣ finSumInt (iM + jM + 1) rest := by
      apply finSumInt_dvd
      intro i _
      dsimp only [rest, term]
      by_cases heq_i : i = iM
      · subst heq_i; simp
      · have hf : (i == iM) = false := by
          cases h : (i == iM)
          · rfl
          · exact False.elim (heq_i (eq_of_beq h))
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hgtA : iM < i
        · by_cases hleA : i ≤ polyDeg A'
          · obtain ⟨u, hu⟩ := hiM_max i hgtA hleA
            exact ⟨u * polyCoeff B' (iM + jM - i), by rw [hu]; grind⟩
          · rw [polyCoeff_gt_deg A' i (by omega), Int.zero_mul]; exact ⟨0, by simp⟩
        · have hgtB : jM < iM + jM - i := by omega
          by_cases hleB : iM + jM - i ≤ polyDeg B'
          · obtain ⟨v, hv⟩ := hjM_max (iM + jM - i) hgtB hleB
            exact ⟨polyCoeff A' i * v, by rw [hv]; grind⟩
          · rw [polyCoeff_gt_deg B' (iM + jM - i) (by omega), Int.mul_zero]; exact ⟨0, by simp⟩
    obtain ⟨u1, hu1⟩ := hdvd_P
    obtain ⟨u2, hu2⟩ := hrest
    have hmid_p : Int.ofNat p ∣ polyCoeff A' iM * polyCoeff B' jM := ⟨u1 - u2, by grind⟩
    rcases int_prime_dvd_mul hp hmid_p with h1 | h2
    · exact hiM_nd h1
    · exact hjM_nd h2
  have hi0 : iM = 0 := by omega
  have hj0 : jM = 0 := by omega
  subst hi0; subst hj0
  have hdA1 : 1 ≤ polyDeg A' := by omega
  have hdB1 : 1 ≤ polyDeg B' := by omega
  obtain ⟨uA, huA⟩ := hiM_max (polyDeg A') (by omega) (Nat.le_refl _)
  obtain ⟨uB, huB⟩ := hjM_max (polyDeg B') (by omega) (Nat.le_refl _)
  have hleadP : polyCoeff P d = polyCoeff A' (polyDeg A') * polyCoeff B' (polyDeg B') := by
    have hneP : polyTrim P ≠ [] := by intro h; simp [polyDeg, h] at hdeg; omega
    rw [← hdeg, polyCoeff_deg_eq_lead P hneP, polyLead_eq_of_PolyEq hP,
        (polyDeg_mul hA'ne hB'ne).2.2,
        polyCoeff_deg_eq_lead A' hA'ne, polyCoeff_deg_eq_lead B' hB'ne]
  apply htop
  rw [hleadP, huA, huB]
  refine ⟨uA * uB, ?_⟩
  push_cast
  grind

/-- **Standard Eisenstein Irreducibility Criterion** (`p ∤ P_d`, `p ∣ P_k` for `0 ≤ k < d`, `p² ∤ P₀`). -/
theorem irreducible_of_standard_eisenstein {P : IntPoly} {p d : Nat}
    (hp : IsNatPrime p) (hd1 : 1 ≤ d) (hdeg : polyDeg P = d)
    (htop : ¬ (Int.ofNat p ∣ polyCoeff P d))
    (hlow : ∀ k : Nat, k < d → Int.ofNat p ∣ polyCoeff P k)
    (h0 : ¬ (Int.ofNat (p * p) ∣ polyCoeff P 0)) :
    IsIrreducibleQPoly P := by
  refine ⟨by omega, ?_⟩
  intro m A B hm hdA hdB heq
  have hAne : polyTrim A ≠ [] := by intro h; simp [polyDeg, h] at hdA
  have hBne : polyTrim B ≠ [] := by intro h; simp [polyDeg, h] at hdB
  obtain ⟨A', B', hA'ne, hB'ne, hdA', hdB', hP⟩ := gauss_int_factorization hm hAne hBne heq
  have hd_sum : polyDeg A' + polyDeg B' = d := by
    have hm_deg := (polyDeg_mul hA'ne hB'ne).2.1
    rw [← polyDeg_eq_of_PolyEq hP, hdeg] at hm_deg
    exact hm_deg.symm
  have hleadP : polyCoeff P d = polyCoeff A' (polyDeg A') * polyCoeff B' (polyDeg B') := by
    have hneP : polyTrim P ≠ [] := by intro h; simp [polyDeg, h] at hdeg; omega
    rw [← hdeg, polyCoeff_deg_eq_lead P hneP, polyLead_eq_of_PolyEq hP,
        (polyDeg_mul hA'ne hB'ne).2.2,
        polyCoeff_deg_eq_lead A' hA'ne, polyCoeff_deg_eq_lead B' hB'ne]
  have hA'top : ¬ (Int.ofNat p ∣ polyCoeff A' (polyDeg A')) := by
    rintro ⟨u, hu⟩; apply htop; rw [hleadP, hu]; exact ⟨u * polyCoeff B' (polyDeg B'), by grind⟩
  have hB'top : ¬ (Int.ofNat p ∣ polyCoeff B' (polyDeg B')) := by
    rintro ⟨v, hv⟩; apply htop; rw [hleadP, hv]; exact ⟨polyCoeff A' (polyDeg A') * v, by grind⟩
  obtain ⟨im, him_nd, him_min⟩ := exists_min_nondiv_coeff ⟨polyDeg A', hA'top⟩
  obtain ⟨jm, hjm_nd, hjm_min⟩ := exists_min_nondiv_coeff ⟨polyDeg B', hB'top⟩
  have him_le : im ≤ polyDeg A' := by
    by_contra hgt; exact him_nd ⟨0, by rw [polyCoeff_gt_deg A' im (by omega)]; simp⟩
  have hjm_le : jm ≤ polyDeg B' := by
    by_contra hgt; exact hjm_nd ⟨0, by rw [polyCoeff_gt_deg B' jm (by omega)]; simp⟩
  have hij_eq_d : im + jm = d := by
    by_contra hne_d
    have hlt_d : im + jm < d := by omega
    have hdvd_P := hlow (im + jm) hlt_d
    rw [hP (im + jm), polyCoeff_mul] at hdvd_P
    let term (i : Nat) : Int := polyCoeff A' i * polyCoeff B' (im + jm - i)
    let rest (i : Nat) : Int := if i == im then 0 else term i
    have hdecomp : finSumInt (im + jm + 1) term =
        finSumInt (im + jm + 1) rest + polyCoeff A' im * polyCoeff B' jm := by
      have hsingle : polyCoeff A' im * polyCoeff B' jm =
          finSumInt (im + jm + 1) (fun i => if i == im then term i else 0) := by
        symm
        rw [finSumInt_eq_single im (by omega)]
        · simp [term]
        · intro i _ hne
          have hf : (i == im) = false := by
            cases h : (i == im)
            · rfl
            · exact False.elim (hne (eq_of_beq h))
          rw [hf]; rfl
      rw [hsingle, ← finSumInt_add]
      apply finSumInt_congr
      intro i _; dsimp only [rest]; cases (i == im) <;> simp
    change Int.ofNat p ∣ finSumInt (im + jm + 1) term at hdvd_P
    rw [hdecomp] at hdvd_P
    have hrest : Int.ofNat p ∣ finSumInt (im + jm + 1) rest := by
      apply finSumInt_dvd
      intro i _
      dsimp only [rest, term]
      by_cases heq_i : i = im
      · subst heq_i; simp
      · have hf : (i == im) = false := by
          cases h : (i == im)
          · rfl
          · exact False.elim (heq_i (eq_of_beq h))
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hltA : i < im
        · obtain ⟨u, hu⟩ := him_min i hltA
          exact ⟨u * polyCoeff B' (im + jm - i), by rw [hu]; grind⟩
        · have hltB : im + jm - i < jm := by omega
          obtain ⟨v, hv⟩ := hjm_min (im + jm - i) hltB
          exact ⟨polyCoeff A' i * v, by rw [hv]; grind⟩
    obtain ⟨u1, hu1⟩ := hdvd_P
    obtain ⟨u2, hu2⟩ := hrest
    have hmid_p : Int.ofNat p ∣ polyCoeff A' im * polyCoeff B' jm := ⟨u1 - u2, by grind⟩
    rcases int_prime_dvd_mul hp hmid_p with h1 | h2
    · exact him_nd h1
    · exact hjm_nd h2
  have him_eq : im = polyDeg A' := by omega
  have hjm_eq : jm = polyDeg B' := by omega
  subst him_eq; subst hjm_eq
  obtain ⟨uA, huA⟩ := him_min 0 (by omega)
  obtain ⟨uB, huB⟩ := hjm_min 0 (by omega)
  have hP0 := hP 0
  rw [polyCoeff_mul] at hP0
  simp only [finSumInt, Nat.sub_zero, Int.zero_add] at hP0
  apply h0
  rw [hP0, huA, huB]
  refine ⟨uA * uB, ?_⟩
  push_cast
  grind

/-! ### Cleared-Denominator Pseudo-Euclidean GCD & Bézout Coprimality in `ℤ[X]` -/

def polyMonom (c : Int) : Nat → IntPoly
  | 0 => [c]
  | k + 1 => 0 :: polyMonom c k

theorem polyCoeff_monom (c : Int) (m k : Nat) :
    polyCoeff (polyMonom c m) k = if k = m then c else 0 := by
  induction m generalizing k with
  | zero =>
    cases k <;> simp [polyMonom]
  | succ m' ihm =>
    cases k with
    | zero => simp [polyMonom]
    | succ k' =>
      simp only [polyMonom, polyCoeff_cons_succ, ihm k']
      by_cases h : k' = m'
      · subst h; simp
      · have h' : k' + 1 ≠ m' + 1 := by omega
        simp only [h', h, ↓reduceIte]

theorem polyMul_monom_coeff (c : Int) (m : Nat) (B : IntPoly) (k : Nat) :
    polyCoeff (polyMul (polyMonom c m) B) k =
      if m ≤ k then c * polyCoeff B (k - m) else 0 := by
  rw [polyCoeff_mul]
  by_cases hle : m ≤ k
  · simp only [hle, ↓reduceIte]
    rw [finSumInt_eq_single m (by omega)]
    · simp [polyCoeff_monom]
    · intro i _ hne
      rw [polyCoeff_monom]
      simp [hne]
  · simp only [hle, ↓reduceIte]
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero_fn (k + 1)
    · intro i hi
      have hne : i ≠ m := by omega
      rw [polyCoeff_monom]; simp [hne]

/-- Pseudo-Euclidean GCD Specification for two nonzero integer polynomials `A, B`. -/
structure PseudoGcdSpec (A B : IntPoly) where
  G : IntPoly
  G_ne : polyTrim G ≠ []
  mA : Nat
  mB : Nat
  hmA : 1 ≤ mA
  hmB : 1 ≤ mB
  QA : IntPoly
  QB : IntPoly
  divA : PolyEq (polyScale (Int.ofNat mA) A) (polyMul G QA)
  divB : PolyEq (polyScale (Int.ofNat mB) B) (polyMul G QB)
  U : IntPoly
  V : IntPoly
  mG : Nat
  hmG : 1 ≤ mG
  bezout : PolyEq (polyAdd (polyMul U A) (polyMul V B)) (polyScale (Int.ofNat mG) G)

def PseudoGcdSpec.swap {A B : IntPoly} (h : PseudoGcdSpec B A) : PseudoGcdSpec A B where
  G := h.G
  G_ne := h.G_ne
  mA := h.mB
  mB := h.mA
  hmA := h.hmB
  hmB := h.hmA
  QA := h.QB
  QB := h.QA
  divA := h.divB
  divB := h.divA
  U := h.V
  V := h.U
  mG := h.mG
  hmG := h.hmG
  bezout := PolyEq.trans (polyAdd_comm _ _) h.bezout

noncomputable def pseudo_gcd_step {A B : IntPoly}
    (hA : polyTrim A ≠ []) (hB : polyTrim B ≠ []) (hle : polyDeg B ≤ polyDeg A)
    (rec_fn : ∀ C D : IntPoly, polyTrim C ≠ [] → polyTrim D ≠ [] →
      polyDeg C + polyDeg D < polyDeg A + polyDeg B → PseudoGcdSpec C D) :
    PseudoGcdSpec A B := by
  let dA := polyDeg A
  let dB := polyDeg B
  let a := polyLead A
  let b := polyLead B
  have hb_ne : b ≠ 0 := polyLead_ne_zero hB
  let mb : Nat := b.natAbs
  have hmb_pos : 1 ≤ mb := by
    have : mb ≠ 0 := Int.natAbs_ne_zero.mpr hb_ne
    omega
  let sb : Int := if 0 ≤ b then 1 else -1
  have hsb_mul : sb * b = Int.ofNat mb := int_sgn_mul_eq_natAbs b
  let M : IntPoly := polyMonom (sb * a) (dA - dB)
  let R : IntPoly := polySub (polyScale (Int.ofNat mb) A) (polyMul M B)
  have hR_ge : ∀ k : Nat, dA ≤ k → polyCoeff R k = 0 := by
    intro k hk
    dsimp only [R, M]
    rw [polyCoeff_sub, polyCoeff_scale, polyMul_monom_coeff]
    have h1 : dA - dB ≤ k := by omega
    simp only [h1, ↓reduceIte]
    by_cases heq : k = dA
    · subst heq
      have hsub : dA - (dA - dB) = dB := by omega
      rw [hsub, polyCoeff_deg_eq_lead A hA, polyCoeff_deg_eq_lead B hB]
      change Int.ofNat mb * a - (sb * a) * b = 0
      have : (sb * a) * b = (sb * b) * a := by grind
      rw [this, hsb_mul]
      omega
    · have hgtA : dA < k := by omega
      have hgtB : dB < k - (dA - dB) := by omega
      rw [polyCoeff_gt_deg A k hgtA, polyCoeff_gt_deg B (k - (dA - dB)) hgtB]
      simp
  by_cases hR_nil : polyTrim R = []
  · have hR0 : ∀ k, polyCoeff R k = 0 := (polyTrim_eq_nil_iff R).mp hR_nil
    have hdivA : PolyEq (polyScale (Int.ofNat mb) A) (polyMul B M) := by
      intro k
      have hk := hR0 k
      dsimp only [R] at hk
      rw [polyCoeff_sub] at hk
      rw [polyMul_comm B M k]
      omega
    refine {
      G := B
      G_ne := hB
      mA := mb
      mB := 1
      hmA := hmb_pos
      hmB := Nat.le_refl 1
      QA := M
      QB := [1]
      divA := hdivA
      divB := by
        intro k
        rw [polyMul_comm B [1] k, polyMul_const_left 1 B k]
        rfl
      U := []
      V := [1]
      mG := 1
      hmG := Nat.le_refl 1
      bezout := by
        intro k
        rw [polyCoeff_add, polyMul_const_left 1 B k, polyCoeff_scale, polyCoeff_scale]
        show 0 + 1 * polyCoeff B k = 1 * polyCoeff B k
        omega
    }
  · have hdA_pos : 1 ≤ dA := by
      by_contra h0
      have hd0 : dA = 0 := by omega
      apply hR_nil
      apply (polyTrim_eq_nil_iff R).mpr
      intro k; exact hR_ge k (by omega)
    have hdegR : polyDeg R ≤ dA - 1 := by
      apply polyDeg_le_of_gt_zero
      intro k hk; exact hR_ge k (by omega)
    have hrec : PseudoGcdSpec B R :=
      rec_fn B R hB hR_nil (by omega)
    refine {
      G := hrec.G
      G_ne := hrec.G_ne
      mA := hrec.mA * hrec.mB * mb
      mB := hrec.mA
      hmA := Nat.mul_le_mul (Nat.mul_le_mul hrec.hmA hrec.hmB) hmb_pos
      hmB := hrec.hmA
      QA := polyAdd (polyScale (Int.ofNat hrec.mA) hrec.QB)
                    (polyScale (Int.ofNat hrec.mB) (polyMul M hrec.QA))
      QB := hrec.QA
      divA := by
        intro k
        -- (mA' * mB' * mb) * A = mA' * (mB' * R) + mB' * (M * (mA' * B))
        --                      = mA' * (G * QB') + mB' * (M * (G * QA'))
        --                      = G * (mA' * QB' + mB' * (M * QA'))
        have hAR : PolyEq (polyScale (Int.ofNat mb) A) (polyAdd R (polyMul M B)) := by
          intro idx
          dsimp only [R]
          rw [polyCoeff_add, polyCoeff_sub]
          omega
        have h1 : polyCoeff (polyScale (Int.ofNat (hrec.mA * hrec.mB * mb)) A) k =
            Int.ofNat hrec.mA * polyCoeff (polyScale (Int.ofNat hrec.mB) R) k +
            Int.ofNat hrec.mB * polyCoeff (polyMul M (polyScale (Int.ofNat hrec.mA) B)) k := by
          rw [polyCoeff_scale, polyCoeff_scale, polyMul_scale M (Int.ofNat hrec.mA) B k,
              polyCoeff_scale]
          have hk_ar := hAR k
          rw [polyCoeff_scale, polyCoeff_add] at hk_ar
          have hcast : Int.ofNat (hrec.mA * hrec.mB * mb) * polyCoeff A k =
              Int.ofNat hrec.mA * Int.ofNat hrec.mB * (Int.ofNat mb * polyCoeff A k) := by
            push_cast; grind
          rw [hcast, hk_ar]
          grind
        rw [h1, hrec.divB k]
        have hMB : PolyEq (polyMul M (polyScale (Int.ofNat hrec.mA) B))
            (polyMul hrec.G (polyMul M hrec.QA)) := by
          apply PolyEq.trans (PolyEq.mul_right M hrec.divA)
          apply PolyEq.trans (PolyEq.symm (polyMul_assoc M hrec.G hrec.QA))
          apply PolyEq.trans (PolyEq.mul_left hrec.QA (polyMul_comm M hrec.G))
          exact polyMul_assoc hrec.G M hrec.QA
        rw [hMB k]
        -- RHS: polyMul G (mA' * QB' + mB' * (M * QA'))
        rw [polyMul_add hrec.G _ _ k, polyCoeff_add,
            polyMul_scale hrec.G (Int.ofNat hrec.mA) hrec.QB k, polyCoeff_scale,
            polyMul_scale hrec.G (Int.ofNat hrec.mB) (polyMul M hrec.QA) k, polyCoeff_scale]
      divB := hrec.divA
      U := polyScale (Int.ofNat mb) hrec.V
      V := polySub hrec.U (polyMul hrec.V M)
      mG := hrec.mG
      hmG := hrec.hmG
      bezout := by
        -- (mb * V') * A + (U' - V' * M) * B = U' * B + V' * (mb * A - M * B) = U' * B + V' * R = mG * G
        apply PolyEq.trans _ hrec.bezout
        intro k
        rw [polyCoeff_add, polyCoeff_add]
        have hleft : polyCoeff (polyMul (polyScale (Int.ofNat mb) hrec.V) A) k =
            polyCoeff (polyMul hrec.V (polyScale (Int.ofNat mb) A)) k := by
          rw [polyScale_mul, polyMul_scale]
        have hsub_eq : PolyEq (polySub hrec.U (polyMul hrec.V M))
            (polyAdd hrec.U (polyScale (-1) (polyMul hrec.V M))) := by
          intro idx
          unfold polySub
          rw [polyCoeff_add, polyCoeff_add, polyCoeff_neg, polyCoeff_scale]
          omega
        have hright : polyCoeff (polyMul (polySub hrec.U (polyMul hrec.V M)) B) k =
            polyCoeff (polyMul hrec.U B) k - polyCoeff (polyMul hrec.V (polyMul M B)) k := by
          rw [PolyEq.mul_left B hsub_eq k, polyAdd_mul _ _ B k, polyCoeff_add,
              polyScale_mul (-1) (polyMul hrec.V M) B k, polyCoeff_scale,
              polyMul_assoc hrec.V M B k]
          omega
        have hVR : polyCoeff (polyMul hrec.V R) k =
            polyCoeff (polyMul hrec.V (polyScale (Int.ofNat mb) A)) k -
            polyCoeff (polyMul hrec.V (polyMul M B)) k := by
          have hR_def : PolyEq R (polyAdd (polyScale (Int.ofNat mb) A) (polyScale (-1) (polyMul M B))) := by
            intro idx
            dsimp only [R]; unfold polySub
            simp only [polyCoeff_add, polyCoeff_neg, polyCoeff_scale]
            omega
          rw [PolyEq.mul_right hrec.V hR_def k, polyMul_add hrec.V _ _ k, polyCoeff_add,
              polyMul_scale hrec.V (-1) (polyMul M B) k, polyCoeff_scale]
          omega
        rw [hleft, hright, hVR]
        omega
    }

noncomputable def exists_pseudo_gcd_of_sum : ∀ (s : Nat) (A B : IntPoly),
    polyTrim A ≠ [] → polyTrim B ≠ [] →
    polyDeg A + polyDeg B = s →
    PseudoGcdSpec A B := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro A B hA hB hsum
    by_cases hle : polyDeg B ≤ polyDeg A
    · exact pseudo_gcd_step hA hB hle (fun C D hC hD hlt =>
        ih (polyDeg C + polyDeg D) (by omega) C D hC hD rfl)
    · exact PseudoGcdSpec.swap (pseudo_gcd_step hB hA (by omega) (fun C D hC hD hlt =>
        ih (polyDeg C + polyDeg D) (by omega) C D hC hD rfl))

noncomputable def exists_pseudo_gcd (A B : IntPoly) (hA : polyTrim A ≠ []) (hB : polyTrim B ≠ []) :
    PseudoGcdSpec A B :=
  exists_pseudo_gcd_of_sum (polyDeg A + polyDeg B) A B hA hB rfl

/-- Extract an integer Bézout identity `U * A + V * B = [D]` (`D ≥ 1`) whenever `polyDeg G = 0`. -/
theorem int_bezout_of_deg_zero {A B : IntPoly} (g : PseudoGcdSpec A B) (hdeg0 : polyDeg g.G = 0) :
    ∃ (U V : IntPoly) (D : Nat), 1 ≤ D ∧
      PolyEq (polyAdd (polyMul U A) (polyMul V B)) [Int.ofNat D] := by
  have hG0_ne : polyCoeff g.G 0 ≠ 0 := by
    have hlead := polyCoeff_deg_eq_lead g.G g.G_ne
    rw [hdeg0] at hlead
    rw [hlead]
    exact polyLead_ne_zero g.G_ne
  have hG_const : PolyEq g.G [polyCoeff g.G 0] := by
    intro k
    cases k with
    | zero => rfl
    | succ k' =>
      rw [polyCoeff_gt_deg g.G (k' + 1) (by omega)]
      rfl
  let c0 : Int := Int.ofNat g.mG * polyCoeff g.G 0
  have hc0_ne : c0 ≠ 0 := Int.mul_ne_zero (int_ofNat_ne_zero g.hmG) hG0_ne
  let sgn : Int := if 0 ≤ c0 then 1 else -1
  let D : Nat := c0.natAbs
  have hD_pos : 1 ≤ D := by
    have : D ≠ 0 := Int.natAbs_ne_zero.mpr hc0_ne
    omega
  have hsgn : sgn * c0 = Int.ofNat D := int_sgn_mul_eq_natAbs c0
  refine ⟨polyScale sgn g.U, polyScale sgn g.V, D, hD_pos, ?_⟩
  intro k
  rw [polyCoeff_add, polyScale_mul sgn g.U A k, polyScale_mul sgn g.V B k,
      polyCoeff_scale, polyCoeff_scale, ← Int.mul_add, ← polyCoeff_add,
      g.bezout k, polyCoeff_scale, hG_const k]
  cases k with
  | zero =>
    simp only [polyCoeff_cons_zero]
    change sgn * c0 = Int.ofNat D
    exact hsgn
  | succ k' =>
    simp

/-- **Bézout Coprimality from Irreducibility**:
    If `B` is `ℚ`-irreducible, `A ≠ 0`, and either `deg A < deg B` or
    (`deg A = deg B`, `A(0) = B(0) = 1`, and `A` and `B` differ at some coefficient),
    then `∃ U V, ∃ D ≥ 1, U * A + V * B = [D]`. -/
theorem bezout_of_irreducible {A B : IntPoly}
    (hA : polyTrim A ≠ []) (hirr : IsIrreducibleQPoly B)
    (hcase : polyDeg A < polyDeg B ∨
             (polyDeg A = polyDeg B ∧ polyCoeff A 0 = 1 ∧ polyCoeff B 0 = 1 ∧ ¬ PolyEq A B)) :
    ∃ (U V : IntPoly) (D : Nat), 1 ≤ D ∧
      PolyEq (polyAdd (polyMul U A) (polyMul V B)) [Int.ofNat D] := by
  have hB : polyTrim B ≠ [] := by
    intro hnil; have hd := hirr.1; simp [polyDeg, hnil] at hd
  let g := exists_pseudo_gcd A B hA hB
  apply int_bezout_of_deg_zero g
  by_contra hpos
  have hdG : 1 ≤ polyDeg g.G := by omega
  have hQA_ne : polyTrim g.QA ≠ [] := by
    intro hnil
    have h0 : PolyEq g.QA [] := fun k => (polyTrim_eq_nil_iff g.QA).mp hnil k
    have h1 := g.divA (polyDeg A)
    rw [polyCoeff_scale, polyCoeff_deg_eq_lead A hA,
        PolyEq.mul_right g.G h0 (polyDeg A),
        polyMul_nil_right g.G (polyDeg A)] at h1
    exact Int.mul_ne_zero (int_ofNat_ne_zero g.hmA) (polyLead_ne_zero hA) h1
  have hQB_ne : polyTrim g.QB ≠ [] := by
    intro hnil
    have h0 : PolyEq g.QB [] := fun k => (polyTrim_eq_nil_iff g.QB).mp hnil k
    have h1 := g.divB (polyDeg B)
    rw [polyCoeff_scale, polyCoeff_deg_eq_lead B hB,
        PolyEq.mul_right g.G h0 (polyDeg B),
        polyMul_nil_right g.G (polyDeg B)] at h1
    exact Int.mul_ne_zero (int_ofNat_ne_zero g.hmB) (polyLead_ne_zero hB) h1
  have hdQB0 : polyDeg g.QB = 0 := by
    by_contra hposB
    exact hirr.2 g.mB g.G g.QB g.hmB hdG (by omega) g.divB
  have hdegG_eq : polyDeg g.G = polyDeg B := by
    have hm_deg := (polyDeg_mul g.G_ne hQB_ne).2.1
    have hs_deg := (polyDeg_scale_nonzero (c := Int.ofNat g.mB) (int_ofNat_ne_zero g.hmB) hB).2.1
    rw [← polyDeg_eq_of_PolyEq g.divB, hs_deg, hdQB0, Nat.add_zero] at hm_deg
    exact hm_deg.symm
  have hdegA_ge : polyDeg A = polyDeg g.G + polyDeg g.QA := by
    have hm_deg := (polyDeg_mul g.G_ne hQA_ne).2.1
    have hs_deg := (polyDeg_scale_nonzero (c := Int.ofNat g.mA) (int_ofNat_ne_zero g.hmA) hA).2.1
    rw [← polyDeg_eq_of_PolyEq g.divA, hs_deg] at hm_deg
    exact hm_deg
  rcases hcase with hlt | ⟨heq_deg, hA0, hB0, hneq⟩
  · omega
  · have hdQA0 : polyDeg g.QA = 0 := by omega
    have hQA_const : PolyEq g.QA [polyCoeff g.QA 0] := by
      intro k; cases k with | zero => rfl | succ k' => rw [polyCoeff_gt_deg g.QA (k' + 1) (by omega)]; rfl
    have hQB_const : PolyEq g.QB [polyCoeff g.QB 0] := by
      intro k; cases k with | zero => rfl | succ k' => rw [polyCoeff_gt_deg g.QB (k' + 1) (by omega)]; rfl
    -- Evaluate divA and divB at k = 0: mA * 1 = G_0 * QA_0 and mB * 1 = G_0 * QB_0
    have h0A := g.divA 0
    rw [polyCoeff_scale, hA0, Int.mul_one, polyCoeff_mul] at h0A
    simp only [finSumInt, Nat.sub_zero, Int.zero_add] at h0A
    have h0B := g.divB 0
    rw [polyCoeff_scale, hB0, Int.mul_one, polyCoeff_mul] at h0B
    simp only [finSumInt, Nat.sub_zero, Int.zero_add] at h0B
    -- For every k: (mA * QB_0) * A_k = QB_0 * G_k * QA_0 = QA_0 * (G_k * QB_0) = QA_0 * mB * B_k!
    -- Wait: from h0A and h0B, mA * QB_0 = G_0 * QA_0 * QB_0 = mB * QA_0, and mA >= 1, QB_0 != 0!
    have hQB0_ne : polyCoeff g.QB 0 ≠ 0 := by
      intro hz; rw [hz, Int.mul_zero] at h0B; exact int_ofNat_ne_zero g.hmB h0B
    have hrel : Int.ofNat g.mA * polyCoeff g.QB 0 = Int.ofNat g.mB * polyCoeff g.QA 0 := by
      rw [h0A, h0B]; grind
    apply hneq
    intro k
    have hkA := g.divA k
    have hkB := g.divB k
    have hmul_c : ∀ (P : IntPoly) (c : Int) (idx : Nat),
        polyCoeff (polyMul P [c]) idx = polyCoeff P idx * c := by
      intro P c idx
      rw [polyMul_comm P [c] idx, polyMul_const_left c P idx, polyCoeff_scale, Int.mul_comm]
    rw [PolyEq.mul_right g.G hQA_const k, hmul_c, polyCoeff_scale] at hkA
    rw [PolyEq.mul_right g.G hQB_const k, hmul_c, polyCoeff_scale] at hkB
    have hchain : (Int.ofNat g.mA * polyCoeff g.QB 0) * polyCoeff A k =
        (Int.ofNat g.mB * polyCoeff g.QA 0) * polyCoeff B k := by
      have h1 : (Int.ofNat g.mA * polyCoeff g.QB 0) * polyCoeff A k =
          (Int.ofNat g.mA * polyCoeff A k) * polyCoeff g.QB 0 := by grind
      have h2 : (Int.ofNat g.mB * polyCoeff g.QA 0) * polyCoeff B k =
          (Int.ofNat g.mB * polyCoeff B k) * polyCoeff g.QA 0 := by grind
      rw [h1, hkA, h2, hkB]
      grind
    rw [hrel] at hchain
    have hfac_ne : Int.ofNat g.mB * polyCoeff g.QA 0 ≠ 0 := by
      rw [← hrel]
      exact Int.mul_ne_zero (int_ofNat_ne_zero g.hmA) hQB0_ne
    exact Int.eq_of_mul_eq_mul_left hfac_ne hchain

/-- **Constant-One Modular Coprimality Criterion**:
    If `A ≠ 0`, `p` is prime with `p ∤ lead(A)`, and `B ≡ [1] (mod p)`,
    then `A` and `B` satisfy an integer Bézout identity `U * A + V * B = [D]` (`D ≥ 1`). -/
theorem bezout_of_const_one_mod_prime {A B : IntPoly} {p : Nat}
    (hp : IsNatPrime p) (hA : polyTrim A ≠ []) (hB : polyTrim B ≠ [])
    (hlead : ¬ (Int.ofNat p ∣ polyLead A))
    (hB_mod : PolyModEq p B [1]) :
    ∃ (U V : IntPoly) (D : Nat), 1 ≤ D ∧
      PolyEq (polyAdd (polyMul U A) (polyMul V B)) [Int.ofNat D] := by
  let g := exists_pseudo_gcd A B hA hB
  apply int_bezout_of_deg_zero g
  by_contra hpos
  have hdG : 1 ≤ polyDeg g.G := by omega
  have hQA_ne : polyTrim g.QA ≠ [] := by
    intro hnil
    have h0 : PolyEq g.QA [] := fun k => (polyTrim_eq_nil_iff g.QA).mp hnil k
    have h1 := g.divA (polyDeg A)
    rw [polyCoeff_scale, polyCoeff_deg_eq_lead A hA,
        PolyEq.mul_right g.G h0 (polyDeg A),
        polyMul_nil_right g.G (polyDeg A)] at h1
    exact Int.mul_ne_zero (int_ofNat_ne_zero g.hmA) (polyLead_ne_zero hA) h1
  have hQB_ne : polyTrim g.QB ≠ [] := by
    intro hnil
    have h0 : PolyEq g.QB [] := fun k => (polyTrim_eq_nil_iff g.QB).mp hnil k
    have h1 := g.divB (polyDeg B)
    rw [polyCoeff_scale, polyCoeff_deg_eq_lead B hB,
        PolyEq.mul_right g.G h0 (polyDeg B),
        polyMul_nil_right g.G (polyDeg B)] at h1
    exact Int.mul_ne_zero (int_ofNat_ne_zero g.hmB) (polyLead_ne_zero hB) h1
  -- Apply Gauss's factorization reduction to divA and divB!
  obtain ⟨GA, QA', hGA_ne, hQA'_ne, hdGA, _, hA_fac⟩ :=
    gauss_int_factorization g.hmA g.G_ne hQA_ne g.divA
  -- Wait: GA is a rational multiple of g.G! Specifically, let's reduce g.G to its primitive core H!
  -- Even simpler: trace Gauss's reduction simultaneously! Notice g.divA says mA * A = G * QA.
  -- Look at the explicit relation between GA and G: Wait - gauss_int_factorization modified BOTH factors!
  -- Instead, define `primCore (G : IntPoly)` by dividing G by all prime divisors common to ALL coefficients of G!
  have hprim : ∀ P : IntPoly, polyTrim P ≠ [] →
      ∃ (c : Nat) (H : IntPoly), 1 ≤ c ∧ polyTrim H ≠ [] ∧ polyDeg H = polyDeg P ∧
        PolyEq P (polyScale (Int.ofNat c) H) ∧
        (∀ q : Nat, IsNatPrime q → ¬ (∀ k : Nat, Int.ofNat q ∣ polyCoeff H k)) := by
    intro P hP_ne
    -- Strong induction on (polyLead P).natAbs!
    suffices haux : ∀ (M : Nat) (Q : IntPoly), polyTrim Q ≠ [] → (polyLead Q).natAbs = M →
        ∃ (c : Nat) (H : IntPoly), 1 ≤ c ∧ polyTrim H ≠ [] ∧ polyDeg H = polyDeg Q ∧
          PolyEq Q (polyScale (Int.ofNat c) H) ∧
          (∀ q : Nat, IsNatPrime q → ¬ (∀ k : Nat, Int.ofNat q ∣ polyCoeff H k)) from
      haux (polyLead P).natAbs P hP_ne rfl
    intro M
    induction M using Nat.strongRecOn with
    | ind M ih =>
      intro Q hQ_ne hM
      by_cases hdiv : ∃ q : Nat, IsNatPrime q ∧ (∀ k : Nat, Int.ofNat q ∣ polyCoeff Q k)
      · obtain ⟨q, hq, hq_all⟩ := hdiv
        let Q1 := polyDivInt q Q
        have hQ_eq : polyScale (Int.ofNat q) Q1 = Q := polyScale_divInt Q hq_all
        have hQ1_ne : polyTrim Q1 ≠ [] := by
          intro hnil; apply hQ_ne; rw [← hQ_eq]; apply (polyTrim_eq_nil_iff _).mpr
          intro k; rw [polyCoeff_scale, (polyTrim_eq_nil_iff Q1).mp hnil k, Int.mul_zero]
        obtain ⟨_, hd1, hl1⟩ := polyDeg_scale_nonzero (c := Int.ofNat q) (int_ofNat_ne_zero (by have := hq.1; omega)) hQ1_ne
        rw [hQ_eq] at hd1 hl1
        have hM1_pos : 1 ≤ (polyLead Q1).natAbs := by
          have := Int.natAbs_ne_zero.mpr (polyLead_ne_zero hQ1_ne); omega
        have hM_lt : (polyLead Q1).natAbs < M := by
          rw [← hM, hl1, Int.natAbs_mul]
          have hq_abs : (Int.ofNat q).natAbs = q := rfl
          rw [hq_abs]
          have := hq.1
          have : 1 * (polyLead Q1).natAbs < q * (polyLead Q1).natAbs :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          omega
        obtain ⟨c1, H, hc1, hH_ne, hdH, hQ1_H, hH_prim⟩ := ih _ hM_lt Q1 hQ1_ne rfl
        have hqc1_pos : 1 ≤ q * c1 := Nat.le_trans (by omega : 1 ≤ 2 * 1) (Nat.mul_le_mul hq.1 hc1)
        refine ⟨q * c1, H, hqc1_pos, hH_ne, hdH.trans hd1.symm, ?_, hH_prim⟩
        intro k
        rw [← hQ_eq, polyCoeff_scale, hQ1_H k, polyCoeff_scale, polyCoeff_scale]
        simp only [Int.ofNat_eq_natCast]; push_cast; grind
      · refine ⟨1, Q, Nat.le_refl 1, hQ_ne, rfl, ?_, ?_⟩
        · intro k; simp [polyCoeff_scale]
        · intro q hq hall; exact hdiv ⟨q, hq, hall⟩
  obtain ⟨cG, H, hcG, hH_ne, hdH, hG_eq, hH_prim⟩ := hprim g.G g.G_ne
  -- Now mA * A = cG * (H * QA) -> since H is primitive, EVERY prime dividing mA must divide QA!
  have hprim_div : ∀ (m : Nat) (P Q : IntPoly),
      1 ≤ m → polyTrim Q ≠ [] →
      PolyEq (polyScale (Int.ofNat m) P) (polyMul H Q) →
      ∃ Q' : IntPoly, polyTrim Q' ≠ [] ∧ PolyEq P (polyMul H Q') := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      intro P Q hm hQ_ne heq
      by_cases hm1 : m = 1
      · subst hm1
        refine ⟨Q, hQ_ne, ?_⟩
        intro k
        have hk := heq k
        simp only [polyCoeff_scale, show Int.ofNat 1 = (1 : Int) from rfl, Int.one_mul] at hk
        exact hk
      · obtain ⟨q, hq, q_dvd⟩ := exists_prime_factor m (by omega)
        obtain ⟨m', hm_eq⟩ := q_dvd
        have hm'_pos : 1 ≤ m' := by
          by_contra h0
          have hm0 : m' = 0 := by omega
          rw [hm0, Nat.mul_zero] at hm_eq
          omega
        have hm'_lt : m' < m := by
          have := hq.1
          have : 1 * m' < q * m' := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          omega
        have hall_q : ∀ k, Int.ofNat q ∣ polyCoeff (polyMul H Q) k := by
          intro k; rw [← heq k, polyCoeff_scale, hm_eq]
          exact ⟨Int.ofNat m' * polyCoeff P k, by push_cast; grind⟩
        rcases (prime_dvd_mul_poly_iff hq H Q).mp hall_q with hH_q | hQ_q
        · exact False.elim (hH_prim q hq hH_q)
        · let Q1 := polyDivInt q Q
          have hQ_eq := polyScale_divInt Q hQ_q
          have hQ1_ne : polyTrim Q1 ≠ [] := by
            intro hnil; apply hQ_ne; rw [← hQ_eq]; apply (polyTrim_eq_nil_iff _).mpr
            intro k; rw [polyCoeff_scale, (polyTrim_eq_nil_iff Q1).mp hnil k, Int.mul_zero]
          have heq' : PolyEq (polyScale (Int.ofNat m') P) (polyMul H Q1) := by
            intro k
            have hk := heq k
            rw [← hQ_eq, polyMul_scale H (Int.ofNat q) Q1 k, polyCoeff_scale, polyCoeff_scale, hm_eq] at hk
            have hc : Int.ofNat (q * m') * polyCoeff P k = Int.ofNat q * (Int.ofNat m' * polyCoeff P k) := by
              simp only [Int.ofNat_eq_natCast]; push_cast; grind
            rw [hc] at hk
            rw [polyCoeff_scale]
            exact Int.eq_of_mul_eq_mul_left (int_ofNat_ne_zero (by have := hq.1; omega)) hk
          exact ihm m' hm'_lt P Q1 hm'_pos hQ1_ne heq'
  have hdivA' : PolyEq (polyScale (Int.ofNat g.mA) A) (polyMul H (polyScale (Int.ofNat cG) g.QA)) := by
    apply PolyEq.trans g.divA
    intro k
    rw [PolyEq.mul_left g.QA hG_eq k, polyScale_mul (Int.ofNat cG) H g.QA k,
        polyMul_scale H (Int.ofNat cG) g.QA k]
  have hdivB' : PolyEq (polyScale (Int.ofNat g.mB) B) (polyMul H (polyScale (Int.ofNat cG) g.QB)) := by
    apply PolyEq.trans g.divB
    intro k
    rw [PolyEq.mul_left g.QB hG_eq k, polyScale_mul (Int.ofNat cG) H g.QB k,
        polyMul_scale H (Int.ofNat cG) g.QB k]
  have hcQA_ne : polyTrim (polyScale (Int.ofNat cG) g.QA) ≠ [] :=
    (polyDeg_scale_nonzero (int_ofNat_ne_zero hcG) hQA_ne).1
  have hcQB_ne : polyTrim (polyScale (Int.ofNat cG) g.QB) ≠ [] :=
    (polyDeg_scale_nonzero (int_ofNat_ne_zero hcG) hQB_ne).1
  obtain ⟨UA, hUA_ne, hA_H⟩ := hprim_div g.mA A _ g.hmA hcQA_ne hdivA'
  obtain ⟨UB, hUB_ne, hB_H⟩ := hprim_div g.mB B _ g.hmB hcQB_ne hdivB'
  -- Step 1: p ∤ polyLead H (since polyLead A = polyLead H * polyLead UA and p ∤ polyLead A)
  have hp_not_H : ¬ (Int.ofNat p ∣ polyLead H) := by
    rintro ⟨u, hu⟩
    apply hlead
    rw [polyLead_eq_of_PolyEq hA_H, (polyDeg_mul hH_ne hUA_ne).2.2, hu]
    exact ⟨u * polyLead UA, by grind⟩
  -- Step 2: B ≡ [1] (mod p) implies p ∤ UB_0 (since B_0 = H_0 * UB_0 ≡ 1 (mod p))
  have hp_not_UB0 : ¬ (Int.ofNat p ∣ polyCoeff UB 0) := by
    rintro ⟨v, hv⟩
    have hb0 := hB_mod 0
    rw [hB_H 0, polyCoeff_mul] at hb0
    simp only [finSumInt, Nat.sub_zero, Int.zero_add, polyCoeff_cons_zero] at hb0
    rw [hv] at hb0
    obtain ⟨w, hw⟩ := hb0
    have h1 : Int.ofNat p ∣ (1 : Int) := ⟨polyCoeff H 0 * v - w, by grind⟩
    rw [int_dvd_iff_natAbs_dvd] at h1
    have := Nat.le_of_dvd (by omega) h1
    have := hp.1
    omega
  -- Step 3: Let d = polyDeg H >= 1, and kM = max index <= polyDeg UB with p ∤ UB_{kM}.
  -- Then at index d + kM >= 1, (H * UB)_{d + kM} ≡ lead(H) * UB_{kM} ≢ 0 (mod p), contradicting B ≡ [1] (mod p)!
  let d := polyDeg H
  have hd_ge1 : 1 ≤ d := by dsimp [d]; omega
  obtain ⟨kM, hkM_le, hkM_nd, hkM_max⟩ := exists_max_nondiv_coeff (polyDeg UB) hp_not_UB0
  have hB_top := hB_mod (d + kM)
  have h1_zero : polyCoeff ([1] : IntPoly) (d + kM) = 0 := by
    have hpos_idx : 1 ≤ d + kM := by omega
    cases h : d + kM with
    | zero => omega
    | succ _ => rfl
  rw [h1_zero, Int.sub_zero, hB_H (d + kM), polyCoeff_mul] at hB_top
  let term (i : Nat) : Int := polyCoeff H i * polyCoeff UB (d + kM - i)
  let rest (i : Nat) : Int := if i == d then 0 else term i
  have hdecomp : finSumInt (d + kM + 1) term =
      finSumInt (d + kM + 1) rest + polyCoeff H d * polyCoeff UB kM := by
    have hsingle : polyCoeff H d * polyCoeff UB kM =
        finSumInt (d + kM + 1) (fun i => if i == d then term i else 0) := by
      symm
      rw [finSumInt_eq_single d (by omega)]
      · simp [term]
      · intro i _ hne
        have hf : (i == d) = false := by
          cases h : (i == d)
          · rfl
          · exact False.elim (hne (eq_of_beq h))
        rw [hf]; rfl
    rw [hsingle, ← finSumInt_add]
    apply finSumInt_congr
    intro i _; dsimp only [rest]; cases (i == d) <;> simp
  change Int.ofNat p ∣ finSumInt (d + kM + 1) term at hB_top
  rw [hdecomp] at hB_top
  have hrest : Int.ofNat p ∣ finSumInt (d + kM + 1) rest := by
    apply finSumInt_dvd
    intro i _
    dsimp only [rest, term]
    by_cases heq_i : i = d
    · subst heq_i; simp
    · have hf : (i == d) = false := by
        cases h : (i == d)
        · rfl
        · exact False.elim (heq_i (eq_of_beq h))
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hgtH : d < i
      · rw [polyCoeff_gt_deg H i hgtH, Int.zero_mul]; exact ⟨0, by simp⟩
      · have hgtUB : kM < d + kM - i := by omega
        by_cases hleUB : d + kM - i ≤ polyDeg UB
        · obtain ⟨v, hv⟩ := hkM_max (d + kM - i) hgtUB hleUB
          exact ⟨polyCoeff H i * v, by rw [hv]; grind⟩
        · rw [polyCoeff_gt_deg UB (d + kM - i) (by omega), Int.mul_zero]; exact ⟨0, by simp⟩
  obtain ⟨u1, hu1⟩ := hB_top
  obtain ⟨u2, hu2⟩ := hrest
  have hmid_p : Int.ofNat p ∣ polyCoeff H d * polyCoeff UB kM := ⟨u1 - u2, by grind⟩
  rw [polyCoeff_deg_eq_lead H hH_ne] at hmid_p
  rcases int_prime_dvd_mul hp hmid_p with h1 | h2
  · exact hp_not_H h1
  · exact hkM_nd h2

/-- **Universal Common-Root Obstruction from Integer Bézout Identity**:
    If `U * A + V * B = [D]` (`D ≥ 1`), then `A` and `B` share no root in ANY `OrderedCommRingSpec R`. -/
theorem no_common_root_of_bezout {R : Type} (S : OrderedCommRingSpec R)
    {A B : IntPoly}
    (hbez : ∃ (U V : IntPoly) (D : Nat), 1 ≤ D ∧
      PolyEq (polyAdd (polyMul U A) (polyMul V B)) [Int.ofNat D])
    (x : R) (hAx : S.polyEval A x = S.zero) (hBx : S.polyEval B x = S.zero) :
    False := by
  obtain ⟨U, V, D, hD1, heq⟩ := hbez
  have hev := S.polyEval_eq_of_PolyEq heq x
  rw [S.polyEval_add, S.polyEval_mul, S.polyEval_mul, hAx, hBx,
      S.mul_zero, S.mul_zero, S.zero_add] at hev
  simp only [OrderedCommRingSpec.polyEval, S.mul_zero, S.add_zero] at hev
  exact S.ofInt_ne_zero (int_ofNat_ne_zero hD1) hev.symm

end SigmoidVanishing

