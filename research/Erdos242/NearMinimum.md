# The first denominator for almost all primes

Let $E(X,H)$ count the integers $X\le a<2X$ such that $p=5a+1$ is prime and has no ordered identity
$$
\frac5p=\frac1{a+h}+\frac1y+\frac1z,\qquad 1\le h\le H,\quad a+h<y<z.
$$
For every $A>0$ there is a constant depending only on $A$ such that, uniformly for $X\ge3$ and $2\le H\le X$,
$$
 E(X,H)\ll_A \frac{X}{\log X\,(\log H)^A}.
$$
In particular the number of exceptions with $h\le\exp((\log X)^\eta)$, for any fixed $0<\eta<1$, is $O_{\eta,J}(X/(\log X)^J)$ for every $J>0$. The theorem bounds a counting function and permits an unbounded sequence of exceptional primes.

## Small factors giving a representation

Choose a finite collection $T$ of primes $t\equiv4\pmod5$, all at least 19. Define $r_t=(t+1)/5$ and $B_t=t a+r_t$. Let $G_t$ be the primitive root classes modulo $t$, of cardinality $\varphi(t-1)$. The sum
$$
 \kappa=\sum_{t\in T}\frac{\varphi(t-1)}{t-1}
$$
can exceed $A+1$. Indeed each summand is at least $1/(t-1)$, and the sum of $1/t$ over primes in the reduced class 4 modulo 5 diverges. [Williams, Mertens’ theorem in arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

Write $m_t=(t-1)/2$. If $m_t$ factors of $B_t$ of size at most $Y$ belong to one class $g\in G_t$, the checked theorem `generator_moving_offset` gives $th\le Y^{t-2}+r_t$ for an ordered representation. The proof permits repeated factors. Choose $E_0=2\max_{t\in T}(t-2)$ and $Y=H^{1/E_0}$. For all $H$ above a fixed threshold the resulting $h$ is at most $H$. Thus a prime counted by $E(X,H)$ encounters at most
$$
 M=\sum_{t\in T}\varphi(t-1)(m_t-1)
$$
sieving primes $q\le Y$ for which $q\mid B_t$ and $q\bmod t\in G_t$ for some $t$. The formal statement `short_offset_bounds_prime_hits` applies to each generator class.

Fix $q_0$ larger than the moduli in $T$, their indices and $2(|T|+1)$. For $q>q_0$, the congruence $q\mid B_t$ selects a single residue class of $a\bmod q$. The classes selected by different $t$ are distinct. The determinant of the two linear forms is, up to sign, the difference of their indices. Each selected class is also distinct from $5a+1=0\pmod q$, since $5B_t=t(5a+1)+1$. Both distinctions are formalized in `SmallGeneratorHits`.

## Counting the exceptional parameters

Set $C=|T|+1$, $R=\lfloor X^{1/(32C)}\rfloor$, and $Q=\lfloor X^{1/4}\rfloor$. First restrict to $H\le X^c$, where $c>0$ is a fixed constant small enough that, for large $X$, $Y\le R$ and $Y^M\le X^{1/4}$. For example one may take $c=\min(1/2,E_0/(64C),E_0/(8(M+1)))$.

At every prime $q_0<q\le R$, primality of $5a+1>R$ rules out its zero class. At $q\le Y$, mark in addition the $\nu(q)=\#\{t\in T:q\bmod t\in G_t\}$ classes described above. For a surviving $a$, let $D$ be the product of primes where one of these marked classes occurs. This is squarefree, $\omega(D)\le M$, and $D\le Y^M$. The finite bound on the size of $D$ is checked in `bounded_hit_modulus`. There are at most $\prod_{q\mid D}\nu(q)$ corresponding classes $a_0\bmod D$ by the Chinese remainder theorem.

Fix $D,a_0$, write $a=a_0+Dk$, and omit the primes dividing $D$. For each remaining sieving prime this change preserves the number of excluded classes. It equals $w(q)=1+\nu(q)$ for $q\le Y$, and $w(q)=1$ for $Y<q\le R$. Set $w(q)=0$ outside the sieving range and at primes dividing $D$. The interval of $k$ has length $O(X/D)$. Montgomery's arithmetic large sieve with level $Q$ bounds the count by $O((X/D+Q^2)/L)$, where
$$
 L=\sum_{n\le Q}\mu^2(n)\prod_{q\mid n}\frac{w(q)}{q-w(q)}.
$$
Here $Q^2\le X^{1/2}\ll X/D$. Since $w(q)\le C$ and $R^{4C}\le Q$ for large $X$, the verified finite lemma `sieve_denominator_lower_cap` gives $2L\ge \prod_q(1-w(q)/q)^{-1}$. [Croot and Elsholtz, Theorem 1, stating Montgomery’s arithmetic large sieve](https://www.math.tugraz.at/~elsholtz/WWW/papers/papers16actamathhungarica.pdf)

Omitting the at most $M$ primes in $D$ costs at most a factor $2^M$ in the product because $q_0>2C$. Summing reciprocals of primes in the generator classes gives
$$
 \sum_{q_0<q\le Y}\frac{\nu(q)}q=\kappa\log\log Y+O_T(1).
$$
The zero class contributes $\log\log R+O(1)$. Using $1-w/q\le\exp(-w/q)$, the count for the fixed $D,a_0$ is therefore $O_T(X/(D\log X\,(\log Y)^\kappa))$. [Williams, Mertens’ theorem in arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

Finally `bounded_hit_weights` gives the following upper bound for the sum of $\prod_{q\mid D}\nu(q)/D$ over the possible $D$.
$$
 \left(1+\sum_{q_0<q\le Y}\frac{\nu(q)}q\right)^M
 \ll_T (1+\log\log Y)^M.
$$
This factor is absorbed by $(\log Y)^{\kappa-A}$ as $H$ grows. Since $\log Y=(\log H)/E_0$, the asserted estimate follows in the stated small-$H$ range. For $X^c<H\le X$, monotonicity bounds the count by its value at $X^c$, and $\log H\le\log X$. For $H$ below the fixed threshold, the usual upper bound $O(X/\log X)$ for the number of primes suffices after increasing the constant. Bounded $X$ can be absorbed in the same constant.

Lean checks the representation construction, its multiplicity consequence, the separation of the local classes, the finite sum of weights over $D$, and the lower bound for the large-sieve denominator. The application of the published analytic theorems to the progressions and the final asymptotics are the argument above.
