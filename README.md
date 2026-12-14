# Twin primes and a GCD recurrence

**Research status.** This project has not proved the twin prime conjecture. The main result verified in Lean is a conditional implication. The analytic manuscript and the research notes are working papers and have not undergone independent peer review.

## Reading guide

- [Article in XeLaTeX](LCM_Twins.tex). Section 1 states the lower bound sought in (1.5) and the shorter interval result in (1.6). Section 9 treats total loss. The source uses AMS article style, CM Unicode, fontspec, Babel and hyperref.
- [All 600 pages of research notes](notes/README.md) · [Opening pages](notes/001-005.md) · [Lean criteria](notes/565-568.md) · [Remaining gap and finite examples](notes/591-593.md) · [Sources](notes/594-600.md).
- [Lean development](TwinReduction.lean) and [record of the Lean check](Lean_check.txt). Run `lean TwinReduction.lean` from the repository root with the pinned toolchain. Mathlib is unnecessary. The file uses zero-based indexing, so `fuel n j` is the remainder after $j$ subtractions.
- [Guide to the 30 finite checks](experiments/README.md) with program names, options and interpretation. The largest completed enumeration covered $K=28$. Its [recorded output](experiments/results/levels-28.txt) lists 53,902,880,705 proposed continuations and zero surviving paths at the cutoff. The incomplete run at $K=30$ contributes no result.
- [Recorded outputs](experiments/results/README.md) and [exploratory archive](archive/README.md). The archive includes 77 earlier programs, chain data and intermediate results. It identifies a superseded pruning rule that can remove admissible branches.

## The recurrence

For each integer $n\ge 2$, start with $a_1=n^2-1$. While $a_k>0$, set

$$
d_k=\gcd(a_k,(n+k)^2-1),\qquad a_{k+1}=a_k-d_k .
$$

Write $T$ for the first index at which $a_T=0$. Each subtraction is positive, so this always happens. The running loss and the center are

$$
S_k=\sum_{i<k}(d_i-1),\qquad C_k=a_k+n+k=n(n+1)-S_k .
$$

The final center is $P(n)=n+T$. When a subtraction equals one, the center stays fixed. The question is whether the process produces arbitrarily large centers with both neighbors prime.

## Two routes to the missing step

### Total loss

Let $\Delta(n)=S_T$. It would suffice to prove

$$
\liminf_{n\to\infty}\frac{\Delta(n)}{n^2}<\frac12 .
$$

The Lean theorem **twins_of_below_half** uses an integer formulation. Choose a single positive integer $B$. For every bound $b$, there must be an $n>b$ such that $(2B+2)\Delta(n)\le Bn^2$. The existence of such a fixed $B$ is open here.

### The least common multiple of the subtractions

Let $D_n(H)$ be the LCM of the subtractions with $1\le k\le H$ and $k<T$, taking the empty LCM to be one. Write $M(n)=D_n(T-1)$. The manuscript gives the following sufficient lower bound for arbitrarily large integers $N$.

$$
\#\left\{N<n\le 2N:\ D_n\left(\left\lfloor n/2-N^{0.69}\right\rfloor\right)\le N^{0.30}\right\}
\ge \frac{N}{(\log N)^{21.9}} .
$$

The lower bound concerns **how many inputs have a small LCM**. The manuscript obtains a lower bound of order $N/(\log N)^2$ for the number of inputs with $D_n(\lfloor N^{0.2348}\rfloor)=1$. This covers a much shorter interval. Extending the interval can increase the LCM, so the short interval estimate does not give the required conclusion.

## Reading the research record

The original page numbers are preserved in the [index of the English notes](notes/README.md). For the critical comparison, see [pages 495–498](notes/495-498.md) and [pages 521–524](notes/521-524.md). [Page 133](notes/130-135.md) includes an editorial note on an inconsistent inequality in the three-prime argument. Treat that passage as provisional.

## Scope of verification

The Lean development uses Lean 4.22.0 and its built-in Init library. Its arithmetic reductions have explicit hypotheses. It does not formalize the analytic sieve estimates, results on zeros of Dirichlet L-functions, or a proof of the required lower bound. The numerical experiments address finite ranges only.

The research record is dated December 13, 2026. This repository presents the English edition.
