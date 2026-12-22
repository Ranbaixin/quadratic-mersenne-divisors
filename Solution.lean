module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Isolating least Mersenne divisors at quadratic exponents

The definitions are shared with the comparison challenge. The conjugate
roots of X⁴ + 1 give the sign of the half power of two. A quintic
substitution and an elementary construction of subprogressions give
the sharp-divisor family. See PAPER.md for the precise scope.
-/

@[expose] public section

namespace QuadraticMersenne

/-- Quadratic polynomial whose prime values comprise OEIS A217620. -/
def P (n : ℕ) := 2 * n ^ 2 + 82 * n + 39

/-- The Mersenne number at p. -/
def M (p : ℕ) := 2 ^ p - 1

/-- Linear candidate for a prime divisor. -/
def Q (k p : ℕ) := 2 * k * p + 1

/-- Necessary residue condition on a factor index. -/
def Allowed (k : ℕ) : Prop := k % 12 = 0 ∨ k % 12 = 5 ∨ k % 12 = 8 ∨ k % 12 = 9

/-- Quintic index. All coefficients are natural numbers. -/
def N (t : ℕ) :=
  26215650643896188306543108234077 +
  125 * 36830216^4 * t +
  250 * 36830216^3 * 64625021 * t^2 +
  250 * 36830216^2 * 64625021^2 * t^3 +
  125 * 36830216 * 64625021^3 * t^4 +
  25 * 64625021^4 * t^5

/-- The degree-ten subfamily of exponents. -/
def F (t : ℕ) := P (N t)

/-- No prime divides the product of the two values for all parameters. -/
def Admissible (j : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → ∃ t : ℕ, ¬r ∣ f t * Q j (f t)

/-- Preservation of all integer congruences. -/
def Compatible (f : ℕ → ℕ) : Prop :=
  ∀ ⦃x y d : ℕ⦄, x ≡ y [MOD d] → f x ≡ f y [MOD d]

/-- Each entry of a finite list of indices has a different fixed proper prime
divisor above B. Repeating a target assigns it multiple distinct prime divisors. -/
def Prescribed (f u : ℕ → ℕ) (m B : ℕ) : Prop :=
  ∃ r : ℕ → ℕ,
    (∀ i : ℕ, i < m → (r i).Prime ∧ B < r i ∧
      ∀ t : ℕ, r i ∣ Q (u i) (f t) ∧ r i < Q (u i) (f t)) ∧
    ∀ i l : ℕ, i < l → l < m → r i < r l

private lemma congrP {n m d : ℕ} (h : n ≡ m [MOD d]) : P n ≡ P m [MOD d] :=
  (((h.pow 2).mul_left 2).add (h.mul_left 82)).add_right 39

private lemma at_least (n : ℕ) : 39 ≤ P n := by unfold P; omega

private lemma largeM {p : ℕ} (hp : 39 ≤ p) : 10 * p + 1 < M p := by
  unfold M
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [pow_add]
  have h : k < 2 ^ k := Nat.lt_two_pow_self
  norm_num
  omega

private lemma nonzero_two {q : ℕ} (hq : 2 < q) : (2 : ZMod q) ≠ 0 := by
  have hn : ¬q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hq
  simpa using (mt (ZMod.natCast_eq_zero_iff 2 q).mp hn)

private lemma dvdM {p q : ℕ} : q ∣ M p ↔ (2 : ZMod q)^p = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, M, Nat.cast_sub Nat.one_le_two_pow,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]

private lemma pow_reduce {R : Type} [Monoid R] {z : R} (h : z ^ 8 = 1) (n : ℕ) :
    z ^ n = z ^ (n % 8) := by
  calc z ^ n = z ^ (n % 8 + 8 * (n / 8)) := congrArg _ (Nat.mod_add_div n 8).symm
       _ = _ := by rw [pow_add, pow_mul, h, one_pow, mul_one]

/- The supplementary law for two, in the form needed here. In the quotient
by X⁴+1 the element s = z + z⁷ satisfies s² = 2. Frobenius acts on s by
the sign determined by q modulo eight. -/
private lemma frobenius_sign {q : ℕ} [Fact q.Prime] {R : Type} [CommRing R]
    [CharP R q] {z : R} (hz : z ^ 4 = -1) (ho : q % 2 = 1) :
    (z + z^7)^q = if q % 8 = 1 ∨ q % 8 = 7 then z + z^7 else -(z + z^7) := by
  have hz8 : z ^ 8 = 1 := by rw [show 8 = 4 * 2 by rfl, pow_mul, hz, neg_one_sq]
  have hz5 : z ^ 5 = -z := by rw [show 5 = 4 + 1 by rfl, pow_succ, hz, neg_one_mul]
  have hz7 : z ^ 7 = -(z^3) := by
    rw [show 7 = 4 + 3 by rfl, pow_add, hz, neg_one_mul]
  rw [add_pow_char, ← pow_mul, pow_reduce hz8 q, pow_reduce hz8 (7*q)]
  rcases (show q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 by omega) with h|h|h|h
  · rw [ite_eq_left (Or.inl h), h, show 7*q % 8 = 7 by omega, pow_one]
  · rw [ite_eq_right (by omega), h, show 7*q % 8 = 5 by omega, hz5, hz7]
    ring
  · rw [ite_eq_right (by omega), h, show 7*q % 8 = 3 by omega, hz5, hz7]
    ring
  · rw [ite_eq_left (Or.inr h), h, show 7*q % 8 = 1 by omega, pow_one, add_comm]

open Polynomial in
private lemma half_power {q t : ℕ} [hq : Fact q.Prime] (h : q = 2*t+1) :
    (2 : ZMod q)^t = 1 ↔ q % 8 = 1 ∨ q % 8 = 7 := by
  have hq2 : 2 < q := by have := hq.out.two_le; omega
  let f : Polynomial (ZMod q) := X^4 + C 1
  have hf : f.degree ≠ 0 := by
    unfold f
    rw [degree_X_pow_add_C] <;> norm_num
  let := AdjoinRoot.nontrivial f hf
  let e := AdjoinRoot.of f
  let := CharP.of_ringHom_of_ne_zero e q hq.out.ne_zero
  let z := AdjoinRoot.root f
  have hz : z ^ 4 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa [f, z] using AdjoinRoot.eval₂_root f
  let s := z + z^7
  have hs : s^2 = 2 := by
    unfold s
    rw [show 7 = 4 + 3 by rfl, pow_add, hz]
    linear_combination (z^2 - 2) * hz
  have hs' : s^q = (2 : AdjoinRoot f)^t * s := by
    calc s^q = s^(2*t+1) := congrArg _ h
         _ = _ := by rw [pow_succ, pow_mul, hs]
  have hsign := frobenius_sign (q := q) hz (by omega)
  change s ^ q = if _ then s else -s at hsign
  rw [hs'] at hsign
  have he : (2 : ZMod q)^t * 2 = if q%8 = 1 ∨ q%8 = 7 then 2 else -2 := by
    apply e.injective
    have hx : (s * s)^t * s = if q%8 = 1 ∨ q%8 = 7 then s else -s := by rw [← sq, hs, hsign]
    rw [map_mul, map_pow, map_ofNat, ← show s * s = 2 by rw [← sq, hs], ← mul_assoc, hx]
    split <;> simp [← sq, hs, map_ofNat]
  have hn := nonzero_two hq2
  split at he
  · exact iff_of_true (mul_right_cancel₀ hn (he.trans (one_mul _).symm)) (by assumption)
  · refine iff_of_false (fun hu ↦ ?_) (by assumption)
    rw [hu, one_mul] at he
    have hx : (2 : ZMod q) * 2 = 0 := by
      rw [mul_two]
      exact add_eq_zero_iff_eq_neg.mpr he
    exact (mul_ne_zero hn hn) hx

/-- All prime values of P lie in the same reduced residue class modulo 36. -/
theorem prime_residue {n : ℕ} (hp : (P n).Prime) : P n % 36 = 31 := by
  have h3 : ¬3 ∣ P n := fun hd ↦ by
    have := hp.eq_one_or_self_of_dvd _ hd
    have := at_least n
    omega
  have h := congrP (Nat.mod_modEq n 36)
  have h' : ¬3 ∣ P (n % 36) := mt (h.dvd_iff (by decide : 3 ∣ 36)).mp h3
  have hc : ∀ m : Fin 36, ¬3 ∣ P m → P m % 36 = 31 := by decide
  exact (show P (n%36) % 36 = P n % 36 from h).symm.trans (hc ⟨n%36, Nat.mod_lt _ (by decide)⟩ h')

set_option maxRecDepth 4096 in
private lemma prime_ex : Nat.Prime 41539 := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, fun m hm hi ↦ ?_⟩
  have h : ∀ i : Fin 204, 2 ≤ i.val → ¬i.val ∣ 41539 := by decide
  have hs : Nat.sqrt 41539 < 204 := Nat.sqrt_lt.mpr (by decide)
  exact h ⟨m, hi.trans_lt hs⟩ hm

/-- The four index classes and the sharp lower bound for every prime factor. -/
theorem factor_restrictions {n q : ℕ} (hp : (P n).Prime) (hq : q.Prime)
    (hd : q ∣ M (P n)) :
    ∃ k : ℕ, q = Q k (P n) ∧ Allowed k ∧ 5 ≤ k ∧ 10 * P n + 1 ≤ q := by
  let := Fact.mk hp
  let := Fact.mk hq
  have hpow := dvdM.mp hd
  have ht : (2 : ZMod q) ≠ 0 := by
    intro he
    rw [he, zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  have hq2 : q ≠ 2 := fun he ↦ ht (by
    simpa using (ZMod.natCast_eq_zero_iff 2 q).mpr (he ▸ dvd_rfl))
  have hqodd := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hord : orderOf (2 : ZMod q) = P n :=
    orderOf_eq_prime hpow (fun he ↦ one_ne_zero (by
      have : (1 : ZMod q) + 1 = 1 + 0 := by rw [one_add_one_eq_two, he, add_zero]
      exact add_left_cancel this))
  have hdiv := ZMod.orderOf_dvd_card_sub_one ht
  rw [hord] at hdiv
  have hq1 := hq.one_lt
  have hpl := at_least n
  have hbig := Nat.le_of_dvd (show 0 < q - 1 by omega) hdiv
  have hq3 : ¬3 ∣ q := fun he ↦ by have := hq.eq_one_or_self_of_dvd 3 he; omega
  have hcp := Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))
  obtain ⟨k,hk⟩ := hcp.mul_dvd_of_dvd_of_dvd (show 2 ∣ q-1 by omega) hdiv
  have hform : q = 2*k*P n + 1 := by rw [mul_right_comm, ← hk]; omega
  have hkp : q = 2*(P n*k)+1 := by rw [← mul_assoc, ← hk]; omega
  have hmod := (half_power hkp).mp (by rw [pow_mul, hpow, one_pow])
  have hr := prime_residue hp
  have hs : 2 * P n ≡ 14 [MOD 24] := by unfold Nat.ModEq; omega
  have he : q ≡ 14*k+1 [MOD 24] := by
    rw [hkp, ← mul_assoc]
    exact (hs.mul_right k).add_right 1
  have hkpos : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, mul_zero, zero_mul, zero_add] at hform
    omega
  have hkadm : Allowed k := by
    unfold Nat.ModEq at he
    unfold Allowed
    omega
  have hk5 : 5 ≤ k := by unfold Allowed at hkadm; omega
  refine ⟨k, hform, hkadm, hk5, ?_⟩
  rw [hform]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

/-- In a finite prime field with q−1=dp, the d-th powers among units are
exactly the p-th roots of unity. No coprimality condition on p,d is needed. -/
private lemma powers {p q d : ℕ} [Fact q.Prime] (hp : 0 < p) (hd : 0 < d)
    (he : q - 1 = d * p) {y : ZMod q} (hy : y ≠ 0) :
    y ^ p = 1 ↔ ∃ x : ZMod q, x ^ d = y := by
  constructor
  · intro h
    let u : (ZMod q)ˣ := Units.mk0 y hy
    have hu : u ^ p = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val]
      exact h
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
    have ho := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [Nat.card_units, Nat.card_zmod, he] at ho
    obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr (hg u)
    change g ^ j = u at hj
    have hm : d * p ∣ j * p := by
      rw [← ho, orderOf_dvd_iff_pow_eq_one, pow_mul, hj]
      exact hu
    obtain ⟨r, hr⟩ := Nat.dvd_of_mul_dvd_mul_right hp hm
    refine ⟨(g.val ^ r), ?_⟩
    rw [← pow_mul, mul_comm r, ← hr, ← Units.val_pow_eq_pow_val, hj]
    rfl
  · rintro ⟨x, rfl⟩
    have hn : x ≠ 0 := fun hx ↦ hy (by rw [hx, zero_pow hd.ne'])
    rw [← pow_mul, ← he, ZMod.pow_card_sub_one_eq_one hn]

/-- Power residue criterion for a prime candidate, valid at every positive exponent. -/
theorem factor_iff {k p : ℕ} (hp : 0 < p) (hk : 0 < k) (hq : (Q k p).Prime) :
    Q k p ∣ M p ↔ ∃ x : ZMod (Q k p), x ^ (2*k) = 2 := by
  let := Fact.mk hq
  have hl : 2 < Q k p := by unfold Q; nlinarith
  rw [dvdM]
  exact powers (q := Q k p) hp (by omega) (Nat.add_sub_cancel _ _) (nonzero_two hl)

/-- A finite necessary and sufficient test for compositeness at a prime value of P. -/
theorem composite_iff {n : ℕ} (hp : (P n).Prime) :
    ¬(M (P n)).Prime ↔ ∃ k : ℕ, 5 ≤ k ∧ Allowed k ∧ (Q k (P n)).Prime ∧
    Q k (P n) ^ 2 ≤ M (P n) ∧ ∃ x : ZMod (Q k (P n)), x ^ (2*k) = 2 := by
  have hm := largeM (at_least n)
  constructor
  · intro h
    have hq := Nat.minFac_prime (show M (P n) ≠ 1 by omega)
    have hd := Nat.minFac_dvd (M (P n))
    have hsq := Nat.minFac_sq_le_self (show 0 < M (P n) by omega) h
    obtain ⟨k, he, ha, hk, _⟩ := factor_restrictions hp hq hd
    rw [he] at hq hd hsq
    exact ⟨k, hk, ha, hq, hsq, (factor_iff hp.pos (by omega) hq).mp hd⟩
  · rintro ⟨k, hk, _, hq, hs, hx⟩ h
    have hd := (factor_iff hp.pos (by omega) hq).mpr hx
    have he := (h.dvd_iff_eq hq.ne_one).mp hd
    rw [he] at hs
    nlinarith [hq.one_lt]

private lemma least_bound {n : ℕ} (hp : (P n).Prime) :
    10 * P n + 1 ≤ (M (P n)).minFac := by
  have hm := largeM (at_least n)
  have hq := Nat.minFac_prime (show M (P n) ≠ 1 by omega)
  obtain ⟨_, _, _, _, h⟩ := factor_restrictions hp hq (Nat.minFac_dvd _)
  exact h

private lemma exact_least {n : ℕ} (hp : (P n).Prime) (hd : Q 5 (P n) ∣ M (P n)) :
    (M (P n)).minFac = Q 5 (P n) ∧ (Q 5 (P n)).Prime ∧ ¬(M (P n)).Prime := by
  have hm := largeM (at_least n)
  have hl := at_least n
  change 10 * P n + 1 ∣ M (P n) at hd
  have he := le_antisymm (Nat.minFac_le_of_dvd (by omega) hd) (least_bound hp)
  have hq := Nat.minFac_prime (show M (P n) ≠ 1 by omega)
  rw [he] at hq
  refine ⟨he, hq, fun h ↦ ?_⟩
  rw [h.minFac_eq] at he
  omega

/-- The lower bound is attained. The factor's primality follows from minimality. -/
theorem sharp_example : P 125 = 41539 ∧ (P 125).Prime ∧
    (M (P 125)).minFac = 415391 ∧ (415391 : ℕ).Prime ∧ ¬(M (P 125)).Prime := by
  have hp : (P 125).Prime := prime_ex
  refine ⟨rfl, hp, ?_⟩
  have hd : Q 5 (P 125) ∣ M (P 125) := by decide +kernel
  have hh := exact_least hp hd
  rw [show Q 5 (P 125) = 415391 by rfl] at hh
  exact hh

private lemma four (n : ℕ) : P n % 4 = 3 := by
  have h := congrP (Nat.mod_modEq n 4)
  have hc : ∀ m : Fin 4, P m % 4 = 3 := by decide
  exact (show P (n%4) % 4 = P n % 4 from h).symm.trans (hc ⟨n%4, Nat.mod_lt _ (by decide)⟩)

/- Reduction of 25(X+1)⁵ modulo 5X²−8014 gives 64625021 X+321521705. -/
private lemma fifth_root {n u q : ℕ} (he : 64625021 * (2*n+41) + 321521705 = 50 * u^5)
    (hq : q = Q 5 (P n)) [Fact q.Prime] :
    ∃ a : ZMod q, a ^ 5 = 2 := by
  let x : ZMod q := ↑(2*n+41 : ℕ)
  have h1 : 5 * x^2 - 8014 = 0 := by
    have h : 5 * (2*n+41)^2 = q + 8014 := by rw [hq, Q, P]; ring
    have hs := congrArg (fun i : ℕ ↦ (i : ZMod q)) h
    apply sub_eq_zero.mpr
    unfold x
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
      ZMod.natCast_self, zero_add] using hs
  have h2 : 64625021*x + 321521705 = 50 * (u : ZMod q)^5 := by
    unfold x
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] using
      congrArg (fun i : ℕ ↦ (i : ZMod q)) he
  have hr : 25 * ((x+1)^5 - 2*(u : ZMod q)^5) = 0 := by
    linear_combination (5*x^3 + 25*x^2 + 8064*x + 40120)*h1 + h2
  have hl : 2*n + 41 + 1 < q := by rw [hq, Q, P]; omega
  have h25 : (25 : ZMod q) ≠ 0 := by
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 25 q).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have ht := sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left h25)
  have hx : x+1 ≠ 0 := by
    unfold x
    rw [← Nat.cast_add_one, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hl
  have hu : (u : ZMod q)^5 ≠ 0 := by
    intro hu
    rw [hu, mul_zero] at ht
    exact (pow_ne_zero 5 hx) ht
  exact ⟨(x+1)/u, by rw [div_pow, ht, mul_div_cancel_right₀ _ hu]⟩

private lemma fifth_dvd {n u q : ℕ} (he : 64625021 * (2*n+41) + 321521705 = 50 * u^5)
    (h : q = Q 5 (P n)) (hq : q.Prime) : q ∣ M (P n) := by
  let := Fact.mk hq
  obtain ⟨a, ha⟩ := fifth_root he h
  have hl := at_least n
  have ht : (2 : ZMod q) ≠ 0 := nonzero_two (by rw [h, Q]; omega)
  have hn : a ≠ 0 := fun hx ↦ ht (by rw [← ha, hx, zero_pow (by decide : 5 ≠ 0)])
  have ha' : (2 : ZMod q) ^ (2 * P n) = 1 := by
    rw [← ha, ← pow_mul, show 5 * (2 * P n) = q - 1 by rw [h, Q]; omega]
    exact ZMod.pow_card_sub_one_eq_one hn
  have hb : (2 : ZMod q) ^ (5 * P n) = 1 :=
    (half_power (show q = 2 * (5 * P n) + 1 by rw [h, Q]; ring)).mpr
      (Or.inr (by have := four n; rw [h, Q]; omega))
  rw [show 5 * P n = 2 * P n * 2 + P n by omega, pow_add, pow_mul, ha', one_pow, one_mul] at hb
  exact dvdM.mpr hb

private lemma quintic_identity (t : ℕ) :
    64625021 * (2*N t+41) + 321521705 = 50 * (36830216 + 64625021*t)^5 := by
  unfold N
  ring

/-- Prime values of the second polynomial give a proper factor, even without
primality of the exponent. -/
theorem quintic_divisor {t : ℕ} (hq : (Q 5 (F t)).Prime) :
    Q 5 (F t) ∣ M (F t) ∧ ¬(M (F t)).Prime := by
  have hd : Q 5 (F t) ∣ M (F t) := fifth_dvd (quintic_identity t) rfl hq
  have hl : Q 5 (F t) < M (F t) := largeM (at_least (N t))
  exact ⟨hd, fun h ↦ hl.ne' ((h.dvd_iff_eq hq.ne_one).mp hd)⟩

/-- At prime exponents in the family the three conditions are equivalent. -/
theorem quintic_sharp {t : ℕ} (hp : (F t).Prime) :
    ((Q 5 (F t)).Prime ↔ Q 5 (F t) ∣ M (F t)) ∧
    (Q 5 (F t) ∣ M (F t) ↔ (M (F t)).minFac = Q 5 (F t)) := by
  refine ⟨⟨fun h ↦ (quintic_divisor h).1, fun hd ↦ (exact_least hp hd).2.1⟩,
    ⟨fun hd ↦ (exact_least hp hd).1, fun he ↦ ?_⟩⟩
  rw [← he]
  exact Nat.minFac_dvd _

/-- The two products at parameters zero and one are coprime. -/
theorem admissibleF : Admissible 5 F := by
  have hg : Nat.Coprime (F 0 * Q 5 (F 0)) (F 1 * Q 5 (F 1)) := by decide +kernel
  intro r hr
  by_cases h : r ∣ F 0 * Q 5 (F 0)
  · exact ⟨1, (hr.coprime_iff_not_dvd.mp (hg.of_dvd_left h))⟩
  exact ⟨0, h⟩

private lemma congrQ (k : ℕ) : Compatible (Q k) := by
  intro x y d h
  exact (h.mul_left (2*k)).add_right 1

private lemma monoQ {k : ℕ} (hk : 0 < k) : StrictMono (Q k) := by
  intro x y h
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h (by positivity : 0 < 2*k)) _

/- At an arbitrary large prime dividing Q_k, both f and Q_j are nonzero
unless j=k. The identity k Q_j + j = j Q_k + k avoids any field extension. -/
private lemma avoids {p j k r : ℕ} (hr : r.Prime) (hd : r ∣ Q k p)
    (hj : j < r) (hk : k < r) (hne : k ≠ j) : ¬r ∣ p * Q j p := by
  intro hx
  have hq := Nat.modEq_zero_iff_dvd.mpr hd
  rcases hr.dvd_mul.mp hx with hp | hg
  · have h1 : Q k p ≡ 1 [MOD r] := by
      have he := congrQ k (Nat.modEq_zero_iff_dvd.mpr hp)
      simpa [Q] using he
    exact hr.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (h1.symm.trans hq))
  · have ha : k * Q j p + j ≡ j [MOD r] := by
      simpa using ((Nat.modEq_zero_iff_dvd.mpr hg).mul_left k).add_right j
    have hb : j * Q k p + k ≡ k [MOD r] := by
      simpa using (hq.mul_left j).add_right k
    rw [show k * Q j p + j = j * Q k p + k by unfold Q; ring] at ha
    have hc : k % r = j % r := hb.symm.trans ha
    rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hj] at hc
    exact hne hc

private lemma refine_local {j a r : ℕ} {f : ℕ → ℕ} (hc : Compatible f)
    (ha : Admissible j f) (hr : r.Prime) (h : ¬r ∣ f a * Q j (f a)) :
    Admissible j (fun t ↦ f (a + r*t)) := by
  intro l hl
  by_cases he : l = r
  · exact ⟨0, by simpa [he]⟩
  let := Fact.mk hl
  obtain ⟨b, hb⟩ := ha l hl
  have hrl : (r : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hl hr]
    exact he
  let v : ZMod l := (b-a)/r
  have hv : a + r*v.val ≡ b [MOD l] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_val,
      ZMod.cast_id]
    unfold v
    rw [mul_div_cancel₀ _ hrl, add_sub_cancel]
  have hfv := hc hv
  exact ⟨v.val, fun hd ↦ hb (((hfv.mul (congrQ j hfv)).dvd_iff dvd_rfl).mp hd)⟩

/- Choose a single fresh prime by cancelling the constant term of Q_k(f(T)).
We take T divisible by that term times a factorial, so all primes below the
desired threshold divide the factorial and cannot divide the quotient. -/
private lemma reserve {j k B : ℕ} {f : ℕ → ℕ} (hf : StrictMono f) (hf0 : 0 < f 0)
    (hc : Compatible f) (ha : Admissible j f) (hk : 0 < k) (hne : k ≠ j) :
    ∃ a r : ℕ, r.Prime ∧ B < r ∧ Admissible j (fun t ↦ f (a + r*t)) ∧
      ∀ t : ℕ, r ∣ Q k (f (a+r*t)) ∧ r < Q k (f (a+r*t)) := by
  let L := (B+j+k).factorial
  let c := Q k (f 0)
  let a := c*L
  have hc1 : 1 < c := by
    unfold c Q
    have : 0 < 2*k*f 0 := by positivity
    omega
  have hL : 0 < L := Nat.factorial_pos _
  have ha0 : 0 < a := Nat.mul_pos (by omega) hL
  have hgc : Q k (f a) ≡ c [MOD c*L] :=
    congrQ k (hc (Nat.modEq_zero_iff_dvd.mpr (dvd_refl a)))
  obtain ⟨s, hs⟩ := (hgc.dvd_iff (dvd_mul_right c L)).mpr dvd_rfl
  have hs1 : 1 < s := by
    have hm : c < Q k (f a) := monoQ hk (hf ha0)
    rw [hs] at hm
    exact Nat.lt_of_mul_lt_mul_left (by simpa using hm : c*1 < c*s)
  have hsL : s ≡ 1 [MOD L] := by
    apply Nat.ModEq.mul_left_cancel' (show c ≠ 0 by omega)
    rw [mul_one, ← hs]
    exact hgc
  let r := s.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hd : r ∣ s := Nat.minFac_dvd s
  have hrB : B+j+k < r := by
    by_contra! h
    exact hr.not_dvd_one ((hsL.dvd_iff (Nat.dvd_factorial hr.pos h)).mp hd)
  have hrq : r ∣ Q k (f a) := by rw [hs]; exact dvd_mul_of_dvd_right hd _
  have hrq' : r < Q k (f a) := by
    rw [hs]
    exact (Nat.le_of_dvd (by omega : 0 < s) hd).trans_lt
      (by simpa using Nat.mul_lt_mul_of_pos_right hc1 (by omega : 0 < s))
  refine ⟨a, r, hr, by omega,
    refine_local hc ha hr (avoids hr hrq (by omega) (by omega) hne), ?_⟩
  intro t
  have ham : a + r*t ≡ a [MOD r] := by
    simp
  exact ⟨((congrQ k (hc ham)).dvd_iff dvd_rfl).mpr hrq,
    hrq'.trans_le ((monoQ hk).monotone (hf.monotone (by omega)))⟩

/-- Simultaneously reserve as many distinct large prime divisors as requested,
with repetitions allowed, while retaining local admissibility at index j. -/
theorem prescribe {j : ℕ} {f : ℕ → ℕ} (hf : StrictMono f) (hf0 : 0 < f 0)
    (hc : Compatible f) (ha : Admissible j f) (u : ℕ → ℕ) (m B : ℕ)
    (hu : ∀ i : ℕ, i < m → 0 < u i ∧ u i ≠ j) :
    ∃ a d : ℕ, 0 < d ∧ Admissible j (fun t ↦ f (a+d*t)) ∧
      Prescribed (fun t ↦ f (a+d*t)) u m B := by
  induction m generalizing f u B with
  | zero =>
    refine ⟨0, 1, by decide, by simpa, fun _ ↦ 0, ?_, ?_⟩ <;> intros <;> omega
  | succ m ih =>
    obtain ⟨hk, hne⟩ := hu 0 (by omega)
    obtain ⟨a, r, hr, hrB, ha', hq⟩ := reserve (B := B) hf hf0 hc ha hk hne
    have hf' : StrictMono (fun t ↦ f (a + r*t)) := by
      intro x y h
      exact hf (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h hr.pos) a)
    have hc' : Compatible (fun t ↦ f (a + r*t)) := by
      intro x y d h
      exact hc ((h.mul_left r).add_left a)
    have hf0' : 0 < f (a + r*0) := hf0.trans_le (hf.monotone (Nat.zero_le _))
    obtain ⟨b,d,hd,had,r',hs,hm⟩ :=
      ih hf' hf0' hc' ha' (fun i ↦ u (i+1)) r (fun i hi ↦ hu (i+1) (by omega))
    have hstep : (fun t ↦ f (a+r*b+r*d*t)) = (fun t ↦ f (a+r*(b+d*t))) := by
      funext t
      rw [mul_add, mul_assoc, add_assoc]
    refine ⟨a + r*b, r*d, Nat.mul_pos hr.pos hd, ?_⟩
    rw [hstep]
    refine ⟨had, fun i ↦ Nat.casesOn i r r', ?_, ?_⟩
    · rintro (_|i) hi
      · exact ⟨hr, hrB, fun t ↦ hq (b+d*t)⟩
      obtain ⟨hr', hgt, ht⟩ := hs i (by omega)
      exact ⟨hr', hrB.trans hgt, ht⟩
    · rintro (_|i) (_|l) hil hl
      · omega
      · exact (hs l (by omega)).2.1
      · omega
      · exact hm i l (by omega) (by omega)

private lemma monoF : StrictMono F := by
  intro x y hxy
  have h : N x < N y := by
    have hlt := Nat.pow_lt_pow_left (show 36830216 + 64625021*x < 36830216 + 64625021*y
      by omega) (show 5 ≠ 0 by decide)
    have := quintic_identity x
    have := quintic_identity y
    omega
  have := Nat.pow_le_pow_left h.le 2
  unfold F P
  omega

private lemma compatibleF : Compatible F := by
  intro x y d h
  apply congrP
  unfold N
  apply Nat.ModEq.add _ ((h.pow 5).mul_left _)
  apply Nat.ModEq.add _ ((h.pow 4).mul_left _)
  apply Nat.ModEq.add _ ((h.pow 3).mul_left _)
  apply Nat.ModEq.add _ ((h.pow 2).mul_left _)
  exact (h.mul_left _).add_left _

/-- In the quintic family any finite list of positive indices other than 5
can be forced to have arbitrarily large distinct proper prime divisors on
one progression. There is still no local obstruction at index 5. -/
theorem quintic_prescribe (u : ℕ → ℕ) (m B : ℕ) (hu : ∀ i : ℕ, i < m → 0 < u i ∧ u i ≠ 5) :
    ∃ a d : ℕ, 0 < d ∧ Admissible 5 (fun t ↦ F (a+d*t)) ∧
      Prescribed (fun t ↦ F (a+d*t)) u m B := by
  exact prescribe monoF (by decide) compatibleF admissibleF u m B hu

/-- All other indices through K give composite candidates on one progression.
Every simultaneous prime pair there realizes the sharp bound, with no
other prime divisor up to the stated cutoff. -/
theorem quintic_isolation (K : ℕ) :
    ∃ a d : ℕ, 0 < d ∧ Admissible 5 (fun t ↦ F (a+d*t)) ∧
      ∀ t : ℕ, let p := F (a+d*t)
               (∀ k : ℕ, 0 < k → k ≤ K → k ≠ 5 → ¬(Q k p).Prime) ∧
               (p.Prime → (Q 5 p).Prime → (M p).minFac = 10*p + 1 ∧ ¬(M p).Prime ∧
                 ∀ q : ℕ, q.Prime → q ∣ M p → q = 10*p + 1 ∨ 2*K*p + 1 < q) := by
  let u : ℕ → ℕ := fun i ↦ if i+1 = 5 then 1 else i+1
  have hu : ∀ i : ℕ, i < K → 0 < u i ∧ u i ≠ 5 := by
    intro i hi
    unfold u
    split <;> omega
  obtain ⟨a, d, hd, ha, r, hr, _⟩ := quintic_prescribe u K 0 hu
  refine ⟨a, d, hd, ha, fun t ↦ ?_⟩
  let p := F (a+d*t)
  have hcomp : ∀ k : ℕ, 0 < k → k ≤ K → k ≠ 5 → ¬(Q k p).Prime := by
    intro k hk hK hne h
    obtain ⟨hrk, _, hr'⟩ := hr (k-1) (by omega)
    have he : u (k-1) = k := by unfold u; split <;> omega
    rw [he] at hr'
    obtain ⟨hdiv, hlt⟩ := hr' t
    exact hlt.ne' ((h.dvd_iff_eq hrk.ne_one).mp hdiv)
  refine ⟨hcomp, fun hp hq ↦ ?_⟩
  obtain ⟨hleast, _, hm⟩ := exact_least hp (quintic_divisor hq).1
  refine ⟨hleast, hm, fun q hqp hdiv ↦ ?_⟩
  obtain ⟨k, he, _, hk, _⟩ := factor_restrictions hp hqp hdiv
  change q = Q k p at he
  by_cases h5 : k = 5
  · subst k; exact Or.inl he
  have hgt : K < k := by
    by_contra! h
    apply hcomp k (by omega) h h5
    rwa [← he]
  right
  rw [he]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_left hgt (by decide : 0 < 2)) hp.pos) _

open Polynomial

/-- If a rational function modulo a polynomial D represents an m-th root
of 2, the degree of D is a multiple of m. Repeated factors are allowed. -/
theorem degree_obstruction {D U V : ℚ[X]} {m : ℕ} (hc : IsCoprime V D)
    (hd : D ∣ U^m - 2 * V^m) : m ∣ D.natDegree := by
  obtain ⟨u,v,huv⟩ := hc
  let e := AdjoinRoot.mk D
  have hu : e u * e V = 1 := by
    have h := congrArg e huv
    rw [map_add, map_mul, map_mul, show e D = 0 from AdjoinRoot.mk_self,
      mul_zero, add_zero, map_one] at h
    exact h
  have hh : e U ^ m = 2 * e V ^ m := by
    have h : e (U^m - 2 * V^m) = 0 := AdjoinRoot.mk_eq_zero.mpr hd
    rwa [map_sub, map_pow, map_mul, map_ofNat, map_pow, sub_eq_zero] at h
  have hx : (e u * e U)^m = 2 := by
    rw [mul_pow, hh, mul_left_comm, ← mul_pow, hu, one_pow, mul_one]
  have hn := congrArg (Algebra.norm ℚ) hx
  have ht : Algebra.norm ℚ (2 : AdjoinRoot D) = (2 : ℚ) ^ D.natDegree := by
    have h : Module.finrank ℚ (AdjoinRoot D) = D.natDegree :=
      finrank_quotient_span_eq_natDegree
    simpa [h] using Algebra.norm_natCast ℚ (S := AdjoinRoot D) 2
  rw [map_pow, ht] at hn
  have hv := congrArg (padicValRat 2) hn
  have h2 : padicValRat 2 2 = 1 := by simpa using padicValRat.self (p := 2) (by decide)
  rw [padicValRat.pow, padicValRat.pow, h2, mul_one] at hv
  have hdiv : (m : ℤ) ∣ D.natDegree := ⟨_, hv.symm⟩
  exact_mod_cast hdiv

/-- A fifth-power certificate for the candidate 5Y²−8014 forces 5 ∣ deg Y. -/
theorem quintic_degree {Y U V : ℚ[X]} (hc : IsCoprime V (5*Y^2-8014))
    (hd : 5*Y^2-8014 ∣ U^5 - 2 * V^5) : 5 ∣ Y.natDegree := by
  have h := degree_obstruction hc hd
  rw [show (5 : ℚ[X]) = C 5 by rw [map_ofNat], show (8014 : ℚ[X]) = C 8014 by rw [map_ofNat],
    natDegree_sub_C, natDegree_C_mul (by norm_num), natDegree_pow] at h
  omega
end QuadraticMersenne
