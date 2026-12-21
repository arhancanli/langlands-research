# A short test for a fixed eigenvalue

The main checked statement is [`QV.Arthur.short_test`](ArthurWeights.lean). It is an abstract criterion with an explicit spectral hypothesis. The application under study is the adjoint action on the Lie algebra of a geometric centralizer over a function field.

Let $z_i$ be a list of at most $R$ numbers of absolute value one, with repetitions allowed. Assume that if none is one, the list has at most $r$ elements and

$$\left|\prod_i(1-z_i)\right|\ge 1.$$

We observe $a_k$ with error at most $\delta$ from $\sum_i z_i^k$ for $M\le k<M+R+r$. Suppose

$$2\delta 5^r 10^R(5/4)^M<1.$$

Then none of the $z_i$ is one if and only if there are complex coefficients $p_0,\ldots,p_r$ such that

$$\sum_jp_j=1,\qquad\sum_j|p_j|\le 2^r,\qquad
\left|\sum_j p_j a_{n+j}\right|\le 2^r\delta\quad(M\le n<M+R).$$

For real measurements the real parts suffice, so one can use a linear program.

To see why this works, write $P(X)=\sum_jp_jX^j$. In one direction normalize $\prod_i(X-z_i)$ at one. In the other, the measurements bound a sequence with coefficients $P(z_i)\overline{z_i}^r$ on a consecutive interval. The [backwards estimate](ArthurWindow.lean) carries the bound back to the first $r+1$ terms. Pairing these in reverse order with $\overline{p_j}$ gives $\sum_i|P(z_i)|^2<1$, whereas a single $z_i=1$ contributes one. No lower bound on individual distances between distinct roots enters the proof.

[`prime_test`](ArthurCounts.lean) adds a conditional estimate for closed-point totals. It assumes a trace identity, bounds for the terms in it, the spectral hypothesis and the stated noise level. These hypotheses are where arithmetic enters. No claim about the existence, ellipticity or automorphy of an arbitrary parameter follows from the formal statement alone.

Run `./check_arthur.sh`. See the [selected names](arthur.roots) and [kernel replay](arthur-report.txt).
