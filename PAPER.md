# Isolating least Mersenne divisors at quadratic exponents

**Ranbaixin**

For a prime value $p$ of $P(n)=2n^2+82n+39$, every prime factor of $M(p)=2^p-1$ is at least $10p+1$. We give an integral quintic substitution $n=N(t)$ for which primality of $10P(N(t))+1$ guarantees divisibility. On a suitable arithmetic progression of $t$, any finite list of other candidates can be forced to have distinct, arbitrarily large, fixed proper prime divisors. The two polynomials intended to take prime values still have no fixed prime divisor in their product. This isolates the least factor whenever the pair is simultaneously prime.

The conjecture in [Vincenzo Librandi's OEIS A217620](https://oeis.org/A217620) asks whether $M(p)$ is composite for **every** such prime $p$. That question remains open here. The Lean results cover Sections 1–3 and the two degree bounds in Section 4. The final sections also include supplementary arguments and a numerical check.

## 1. A sharp bound and a finite criterion

Take $n\ge 0$ and put $Q_k(p)=2kp+1$. The values at $n=0,1$ are 39 and 123.

**Proposition 1.** If $p=P(n)$ is prime, then $p\equiv31\pmod{36}$. For each prime $q\mid M(p)$ there is an integer $k\ge5$ with

$$
q=Q_k(p),\qquad k\bmod12\in\{0,5,8,9\}.
$$

In particular $q\ge10p+1$. Equality holds for the least prime factor at $n=125$.

*Proof.* Since $P(n)\equiv n(1-n)\pmod3$ and $p>3$, write $n=3b+2$. Then $P(n)=18b(b+15)+211$, with $b(b+15)$ even. Lean also checks the residue implication by reducing $n$ modulo 36.

The order of 2 modulo $q$ is $p$, since it divides $p$ and cannot be 1. Thus $2p\mid q-1$. Writing $q=2kp+1$ gives $2^{(q-1)/2}=1$ in $\mathbb F_q$, so $q\equiv\pm1\pmod8$. These two restrictions are [classical](https://t5k.org/notes/proofs/MerDiv.html). The Lean proof obtains the second directly by putting $s=z+z^7$ in $\mathbb F_q[z]/(z^4+1)$. Here $s^2=2$. Frobenius gives $s^q=z^q+z^{7q}$, equal to $s$ for $q\equiv\pm1$ and $-s$ for $q\equiv\pm3$ modulo 8. Multiplication by $s$ reduces the identity to one in the base field, where 2 is nonzero.

Since $p\equiv3\pmod4$, the restriction on $q$ forces $k\equiv0$ or $1\pmod4$. Since $p\equiv1\pmod3$ and $q>3$, we have $k\not\equiv1\pmod3$. This gives the four classes and minimum positive index 5.

For $n=125$, trial division through 203 verifies primality of $P(n)=41539$, and $2^{41539}\equiv1\pmod{415391}$. The bound now forces 415391 to be the least prime factor. This example is already visible in published tables. The exponent appears in A217620 and as term 69 of [Amiram Eldar's table](https://oeis.org/A188133/b188133.txt) for [M. F. Hasler's OEIS A188133](https://oeis.org/A188133). Lean verifies the arithmetic independently. $\square$

**Proposition 2.** For any positive $p,k$ with $q=Q_k(p)$ prime,

$$
q\mid M(p)\quad\Longleftrightarrow\quad
\exists x\in\mathbb F_q,\quad x^{2k}=2.
$$

Consequently, for prime $p=P(n)$, compositeness of $M(p)$ is equivalent to the existence of $k\ge5$ in the four classes of Proposition 1 with $Q_k(p)$ prime, $Q_k(p)^2\le M(p)$, and this power equation solvable.

*Proof.* Write $2=g^b$ for a generator $g$ of the group of order $2kp$. The condition $2^p=1$ says $2kp\mid bp$, or $2k\mid b$. Conversely, a $2k$-th power raised to $p$ equals 1. The least prime factor of a composite positive integer is at most its square root. The indicated prime factor must in turn be proper since its square is at most $M(p)$. $\square$

## 2. A quintic substitution

Write $X=2n+41$. Then $2P(n)=X^2-1603$ and $Q_5(P(n))=5X^2-8014$. Put

$$
A=64625021,\qquad B=321521705,\qquad v=36830216,\qquad u=v+At.
$$

The choice of $A,B$ comes from the polynomial identity

$$
25(X+1)^5=(5X^2-8014)(5X^3+25X^2+8064X+40120)+AX+B.
$$

To produce a fifth root of 2 modulo the candidate we impose $AX+B=50u^5$. For $t\ge0$ this gives $X=2N(t)+41$ with

$$
\begin{aligned}
N(t)&=26215650643896188306543108234077\\
&\quad+125v^4t+250v^3At^2+250v^2A^2t^3+125vA^3t^4+25A^4t^5.
\end{aligned}
$$

The constant is $(50v^5-B-41A)/(2A)$. Direct expansion verifies the identity, including integrality. Put $F(t)=P(N(t))$ and $G(t)=10F(t)+1$.

**Theorem 3.** If $G(t)$ is prime then $G(t)$ is a proper divisor of $M(F(t))$. If $F(t)$ is prime, the following three conditions are equivalent.

1. $G(t)$ is prime.
2. $G(t)\mid M(F(t))$.
3. $G(t)$ is the least prime factor of $M(F(t))$.

The product $F(t)G(t)$ has no fixed prime divisor.

*Proof.* Suppose $q=G(t)$ is prime and let $p=F(t)$. Reducing the identity modulo $q>25$ gives $(X+1)^5=2u^5$. As $0<X+1<q$, we may divide by $u^5$ in the field. Fermat's theorem then gives $2^{2p}=1$. For every $n$ we have $P(n)\equiv3\pmod4$ because $n(n+41)$ is even. Thus $q\equiv7\pmod8$ and $2^{5p}=1$. Since $5p=2(2p)+p$, we obtain $2^p=1$. Also $2^p-1>10p+1$ for $p\ge39$, as follows by writing $p=39+b$ and using $2^b>b$. This proves proper divisibility without needing primality of $p$.

When $p$ is prime, any divisor $10p+1$ must itself be the least prime factor by Proposition 1. The converse from minimality to divisibility is immediate. Finally,

$$
\gcd\big(F(0)G(0),F(1)G(1)\big)=1,
$$

an exact integer check included in Lean. Hence every prime misses at least one of the two products. $\square$

## 3. Prescribing proper prime divisors at other indices

Call $(f,j)$ admissible if every prime misses $f(t)Q_j(f(t))$ at some nonnegative integer $t$. A map $f$ preserves congruences if $x\equiv y\pmod d$ implies $f(x)\equiv f(y)\pmod d$ for every modulus. Polynomials with integer coefficients have this property.

**Theorem 4.** Let $f$ be strictly increasing from the nonnegative integers to the positive integers and preserve congruences. Suppose $(f,j)$ is admissible for some $j\ge0$. Given a finite list $k_0,\ldots,k_{m-1}$ of positive indices different from $j$, with repetitions allowed, and a threshold $B_0\ge0$, there are integers $a\ge0,d>0$ and primes

$$
B_0<r_0<\cdots<r_{m-1}
$$

such that $f_*(t)=f(a+dt)$ keeps $(f_*,j)$ admissible and

$$
r_i\mid Q_{k_i}(f_*(t)),\qquad r_i<Q_{k_i}(f_*(t))
\quad(0\le i<m,\ t\ge0).
$$

*Proof.* It suffices to treat the first entry $k$ and then iterate, raising the threshold to the prime just obtained. The empty list takes $a=0,d=1$. For one entry set

$$
c=Q_k(f(0)),\qquad L=(B_0+j+k)!,\qquad a=cL.
$$

Since $Q_k\circ f$ preserves congruences, $Q_k(f(a))\equiv c\pmod{cL}$. Write $Q_k(f(a))=cs$. Strict increase yields $s>1$, and cancelling $c$ yields $s\equiv1\pmod L$. Every prime $r\mid s$ exceeds $B_0+j+k$. It is a proper divisor since $c>1$.

Put $p=f(a)$. The prime $r$ cannot divide $p$ since $r\mid2kp+1$. It cannot divide $Q_j(p)$ either, by

$$
k Q_j(p)+j=j Q_k(p)+k
$$

and $0\le j,k<r$ with $j\ne k$. On $a+rt$ the new divisor persists and remains proper by monotonicity. Admissibility at $r$ holds by the preceding calculation. For every other prime $\ell$, the map $t\mapsto a+rt$ is surjective modulo $\ell$, preserving a witness for that prime. The new function still preserves congruences and is strictly increasing and positive. Iteration composes the progressions and preserves all earlier divisibilities. $\square$

**Corollary 5.** Theorem 4 applies to $(F,5)$. For every integer $K\ge0$ there is a progression $a+dt$ retaining admissibility on which every $Q_k(p)$ with $1\le k\le K$ and $k\ne5$ is composite, for $p=F(a+dt)$. For each $t$ with $p,10p+1$ both prime, $M(p)$ is composite with least prime factor $10p+1$, and every other prime factor is strictly greater than $2Kp+1$.

*Proof.* The coefficients of $N$ give strict increase and positivity, and Theorem 3 supplies admissibility. Use the list of all the indicated indices. For a simultaneous prime pair, Theorem 3 gives minimality and Proposition 1 writes every other prime factor as $Q_k(p)$. Such an index must exceed $K$. $\square$

## 4. Degree and prime values

Proposition 6 and Corollary 7 are formalized in Lean. They and the results of Sections 1–3 hold unconditionally. Only the discussion of infinitely many prime pairs invokes a conjecture.

**Proposition 6 (degree obstruction).** Let $m\ge0$ and $D,U,V\in\mathbb Q[T]$, with $V$ coprime to $D$. If $D\mid U^m-2V^m$, then $m\mid\deg D$. Here and below the degree of the zero polynomial is taken to be zero, as in Lean's natural-valued degree.

*Proof.* If $D$ is constant the conclusion is automatic. Otherwise the finite rational algebra $R=\mathbb Q[T]/(D)$ has dimension $\deg D$. The class $b=U/V$ exists by coprimality and satisfies $b^m=2$. Taking determinants of multiplication maps gives

$$
\det(M_b)^m=2^{\deg D}.
$$

In particular $m=0$ is impossible here. For $m>0$ the determinant is a nonzero rational number. Its 2-adic valuation is an integer and $m$ times that valuation equals $\deg D$. This proof permits repeated factors of $D$. $\square$

**Corollary 7 (quintic certificates).** For $Y,U,V\in\mathbb Q[T]$ set $D=5Y^2-8014$. If $V$ is coprime to $D$ and $D\mid U^5-2V^5$, then $5\mid\deg Y$.

*Proof.* Proposition 6 gives $5\mid\deg D=2\deg Y$. $\square$

Thus degree five is optimal **among nonconstant polynomial substitutions $Y$ with a fixed rational-function certificate $U/V$ satisfying these two conditions**. Section 2 attains it with $Y=2N+41$, $U=Y+1$, $V=u$. The linear polynomial $u$ is coprime to $D$, since at its zero we have $Y=-B/A$ and $8014/5$ is not a rational square. The argument gives no degree restriction on constructions using other kinds of certificates.

**Irreducibility.** Both $F$ and $G$ are irreducible of degree ten over $\mathbb Q$. For a root $\theta$ of either polynomial set $x=2N(\theta)+41$, $w=v+A\theta$, $E=\mathbb Q(\theta)$ and $L=\mathbb Q(x)$. Then $x^2=1603$ for $F$ or $8014/5$ for $G$, both nonsquares. Thus $[L:\mathbb Q]=2$. We have $E=L(w)$ and $w^5=(B+Ax)/50$. Put $e=[E:L]\le5$.

For $F$, the norm to $\mathbb Q$ from $L$ of $w^5$ equals $(B^2-1603A^2)/2500$. The numerator is $-2$ modulo 8, giving valuation $-1$ for the quotient. For $G$, the identity of Section 2 gives $w^5=(x+1)^5/2$ with norm $(1-8014/5)^5/4$, of valuation $-2$. In each case, the norm of $w^5$ from $E$ to $\mathbb Q$ is a rational fifth power with valuation $-e$ or $-2e$. Therefore $5\mid e$ and $[E:\mathbb Q]=10$, proving the claim.

**Conditional consequence.** Every progression in Corollary 5 preserves irreducibility by invertibility of the affine substitution over $\mathbb Q$. The polynomials have positive leading coefficients and integral coefficients, and the relation $G-10F=1$ ensures coprimality. Admissibility implies primitivity of each and absence of a fixed prime divisor of the product. [Schinzel's Hypothesis H](https://t5k.org/glossary/page.php?sort=HypothesisH) would therefore imply infinitely many simultaneous prime values on each such progression. This is the only infinitude assertion about prime pairs here.

## 5. A numerical instance

An independent calculation at $t=56020$ gives a 114-digit prime $p=F(t)$ and a 115-digit prime $q=10p+1$. The following reproduces that check with python-flint 0.9.0 and FLINT 3.6.0. The two primality checks are outside Lean. This example concerns the original quintic substitution, with no specified extra divisibility conditions.

~~~python
from flint import fmpz

t = 56020
A, B, v = 64625021, 321521705, 36830216
u = v + A*t
n, rem = divmod(50*u**5 - B - 41*A, 2*A)
assert rem == 0
p = 2*n*n + 82*n + 39
q = 10*p + 1
assert (len(str(p)), len(str(q))) == (114, 115)
assert fmpz(p).is_prime() and fmpz(q).is_prime()
assert pow(2, p, q) == 1
~~~

The example establishes neither a first parameter nor infinitude.
