# Isolating least Mersenne divisors at quadratic exponents

For prime $p=2n^2+82n+39$, every prime divisor of $2^p-1$ is at least $10p+1$. We construct a quintic substitution $n=N(t)$ for which primality of $10p+1$ guarantees that it divides $2^p-1$. Every other candidate $2kp+1$ in a prescribed finite range of positive indices can be made composite on a single progression while no prime divides the product $p(10p+1)$ throughout that progression.

A fixed rational-function certificate for an $m$-th root of $2$ modulo a polynomial $D$ over $\mathbb{Q}$, with denominator coprime to $D$, forces $m \mid \deg D$. In particular, a fifth-root certificate of this kind modulo $5Y^2-8014$ forces $5 \mid \deg Y$. This necessary condition applies to such certificates only.

The [paper](PAPER.md) states the hypotheses and proves the assertions. The [OEIS A217620 conjecture](https://oeis.org/A217620) about compositeness for **every** prime value remains open here. Admissibility is a local condition. The conclusion about infinitely many simultaneous prime values in Section 4 depends on Schinzel's Hypothesis H.

## Formal results

The thirteen comparison targets belong to the namespace **QuadraticMersenne**. The first eleven use natural numbers starting at zero. The last two use rational polynomials and natural-valued degrees.

| Paper | Declaration in Solution | Result |
| --- | --- | --- |
| Proposition 1 | [prime_residue](Solution.lean#L154) | Every prime value is 31 modulo 36. |
| Proposition 1 | [factor_restrictions](Solution.lean#L172) | The four index classes force the lower bound. |
| Proposition 2 | [factor_iff](Solution.lean#L247) | Power criterion for any prime candidate at any positive exponent. |
| Proposition 2 | [composite_iff](Solution.lean#L255) | Equivalent test with the square of the candidate bounded by the Mersenne number. |
| Proposition 1 | [sharp_example](Solution.lean#L293) | The least factor at index 125 is 415391. |
| Theorem 3 | [quintic_divisor](Solution.lean#L363) | The second polynomial gives a proper divisor whenever prime. |
| Theorem 3 | [quintic_sharp](Solution.lean#L370) | Primality, divisibility and minimality agree at prime exponents in the family. |
| Theorem 3 | [admissibleF](Solution.lean#L379) | No prime divides every product of the two polynomial values. |
| Theorem 4 | [prescribe](Solution.lean#L482) | Simultaneous large proper prime divisors for increasing maps preserving congruences. |
| Corollary 5 | [quintic_prescribe](Solution.lean#L543) | Repeated indices can receive distinct proper prime divisors. |
| Corollary 5 | [quintic_isolation](Solution.lean#L551) | Every other prime factor exceeds the prescribed cutoff when both polynomial values are prime. |
| Proposition 6 | [degree_obstruction](Solution.lean#L592) | A rational-function certificate of an $m$-th root of 2 modulo $D$ forces $m$ to divide the natural degree of $D$. |
| Corollary 7 | [quintic_degree](Solution.lean#L619) | A fifth-root certificate modulo $5Y^2-8014$ forces the degree of $Y$ to be divisible by five. |

The degree bound applies to nonconstant substitutions admitting the fixed type of rational-function certificate described in Section 4. Its application to the particular polynomial identity over the rationals, the irreducibility argument, the conditional implication and the FLINT calculation are supplementary arguments outside the comparison targets.

## Reproduction

The toolchain pins Lean 4.35.0 and the Lake manifest fixes Mathlib and its dependencies. [Challenge.lean](Challenge.lean) contains the statement templates. Their intentional placeholders are separate from [Solution.lean](Solution.lean), which contains all proofs. With dependencies available, run the build and comparison locally.

~~~sh
lake build Challenge Solution
lake comparator --config comparator.json --paranoid
~~~

## Context and credits

The factor restrictions start from the [classical Mersenne congruences](https://t5k.org/notes/proofs/MerDiv.html). The exponent 41539 also occurs in the [A188133 data](https://oeis.org/A188133/b188133.txt). [Manuel Eberl's Isabelle development](https://isa-afp.org/entries/Mersenne_Primes.html) covers general Mersenne theory and the Lucas–Lehmer test. The Open Math Agents project includes statement PRs [15423](https://github.com/lefttosolve2/open-math-agents/blob/665980ab675a69edf190d5af63ae225f23e0d5f9/statements/oeis-a217620.lean) and [53240](https://github.com/lefttosolve2/open-math-agents/blob/f843b8eeec9fad0ce7c0398c3403109f4a62fdd2/statements/oeis-a217620.lean) and a [reduction](https://github.com/lefttosolve2/open-math-agents/blob/4db957bd3d982f2cc238da8b143b7f0978c3b082/reductions/oeis-a217620.R1.lean) that checks indices through 38 and splits the remaining indices by parity. This project imports only Mathlib. Its proofs were written independently. See the [metadata](formalization.yaml) for the fixed versions.

Ranbaixin is the author and responsible maintainer. OpenAI Codex (GPT-6.3 Astra, max) developed the argument and Lean proofs from earlier project notes and prepared this draft. A separate Codex session checked the numerical illustration in Section 5. No human peer review is claimed. The repository uses the [Apache 2.0 license](LICENSE).

## Palomar review

This clarification refers to [the reviewed commit](https://github.com/Ranbaixin/quadratic-mersenne-divisors/tree/2833ff8603706dc839baa7be6410e6af056644d3). The Lean proofs and submission metadata are unchanged.

[The two degree statements at the reviewed commit](https://github.com/Ranbaixin/quadratic-mersenne-divisors/blob/2833ff8603706dc839baa7be6410e6af056644d3/Challenge.lean#L139-L149) are now included in the summary above.
