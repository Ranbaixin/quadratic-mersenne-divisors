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

/-- All prime values of P lie in the same reduced residue class modulo 36. -/
theorem prime_residue {n : ℕ} (hp : (P n).Prime) : P n % 36 = 31 := by
  sorry

/-- The four index classes and the sharp lower bound for every prime factor. -/
theorem factor_restrictions {n q : ℕ} (hp : (P n).Prime) (hq : q.Prime)
    (hd : q ∣ M (P n)) :
    ∃ k : ℕ, q = Q k (P n) ∧ Allowed k ∧ 5 ≤ k ∧ 10 * P n + 1 ≤ q := by
  sorry

/-- Power residue criterion for a prime candidate, valid at every positive exponent. -/
theorem factor_iff {k p : ℕ} (hp : 0 < p) (hk : 0 < k) (hq : (Q k p).Prime) :
    Q k p ∣ M p ↔ ∃ x : ZMod (Q k p), x ^ (2*k) = 2 := by
  sorry

/-- A finite necessary and sufficient test for compositeness at a prime value of P. -/
theorem composite_iff {n : ℕ} (hp : (P n).Prime) :
    ¬(M (P n)).Prime ↔ ∃ k : ℕ, 5 ≤ k ∧ Allowed k ∧ (Q k (P n)).Prime ∧
    Q k (P n) ^ 2 ≤ M (P n) ∧ ∃ x : ZMod (Q k (P n)), x ^ (2*k) = 2 := by
  sorry

/-- The lower bound is attained. The factor's primality follows from minimality. -/
theorem sharp_example : P 125 = 41539 ∧ (P 125).Prime ∧
    (M (P 125)).minFac = 415391 ∧ (415391 : ℕ).Prime ∧ ¬(M (P 125)).Prime := by
  sorry

/-- Prime values of the second polynomial give a proper factor, even without
primality of the exponent. -/
theorem quintic_divisor {t : ℕ} (hq : (Q 5 (F t)).Prime) :
    Q 5 (F t) ∣ M (F t) ∧ ¬(M (F t)).Prime := by
  sorry

/-- At prime exponents in the family the three conditions are equivalent. -/
theorem quintic_sharp {t : ℕ} (hp : (F t).Prime) :
    ((Q 5 (F t)).Prime ↔ Q 5 (F t) ∣ M (F t)) ∧
    (Q 5 (F t) ∣ M (F t) ↔ (M (F t)).minFac = Q 5 (F t)) := by
  sorry

/-- The two products at parameters zero and one are coprime. -/
theorem admissibleF : Admissible 5 F := by
  sorry

/-- Simultaneously reserve as many distinct large prime divisors as requested,
with repetitions allowed, while retaining local admissibility at index j. -/
theorem prescribe {j : ℕ} {f : ℕ → ℕ} (hf : StrictMono f) (hf0 : 0 < f 0)
    (hc : Compatible f) (ha : Admissible j f) (u : ℕ → ℕ) (m B : ℕ)
    (hu : ∀ i : ℕ, i < m → 0 < u i ∧ u i ≠ j) :
    ∃ a d : ℕ, 0 < d ∧ Admissible j (fun t ↦ f (a+d*t)) ∧
      Prescribed (fun t ↦ f (a+d*t)) u m B := by
  sorry

/-- In the quintic family any finite list of positive indices other than 5
can be forced to have arbitrarily large distinct proper prime divisors on
one progression. There is still no local obstruction at index 5. -/
theorem quintic_prescribe (u : ℕ → ℕ) (m B : ℕ) (hu : ∀ i : ℕ, i < m → 0 < u i ∧ u i ≠ 5) :
    ∃ a d : ℕ, 0 < d ∧ Admissible 5 (fun t ↦ F (a+d*t)) ∧
      Prescribed (fun t ↦ F (a+d*t)) u m B := by
  sorry

/-- All other indices through K give composite candidates on one progression.
Every simultaneous prime pair there realizes the sharp bound, with no
other prime divisor up to the stated cutoff. -/
theorem quintic_isolation (K : ℕ) :
    ∃ a d : ℕ, 0 < d ∧ Admissible 5 (fun t ↦ F (a+d*t)) ∧
      ∀ t : ℕ, let p := F (a+d*t)
               (∀ k : ℕ, 0 < k → k ≤ K → k ≠ 5 → ¬(Q k p).Prime) ∧
               (p.Prime → (Q 5 p).Prime → (M p).minFac = 10*p + 1 ∧ ¬(M p).Prime ∧
                 ∀ q : ℕ, q.Prime → q ∣ M p → q = 10*p + 1 ∨ 2*K*p + 1 < q) := by
  sorry

open Polynomial

/-- If a rational function modulo a polynomial D represents an m-th root
of 2, the degree of D is a multiple of m. Repeated factors are allowed. -/
theorem degree_obstruction {D U V : ℚ[X]} {m : ℕ} (hc : IsCoprime V D)
    (hd : D ∣ U^m - 2 * V^m) : m ∣ D.natDegree := by
  sorry

/-- A fifth-power certificate for the candidate 5Y²−8014 forces 5 ∣ deg Y. -/
theorem quintic_degree {Y U V : ℚ[X]} (hc : IsCoprime V (5*Y^2-8014))
    (hd : 5*Y^2-8014 ∣ U^5 - 2 * V^5) : 5 ∣ Y.natDegree := by
  sorry
end QuadraticMersenne
