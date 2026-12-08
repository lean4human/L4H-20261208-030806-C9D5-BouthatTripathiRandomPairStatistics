# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bouthat–Tripathi Problem 1 (Random Pair Statistics)

## Original statement

    For every $n\ge 0$, determine the joint distribution of the least-positive-period counts $L_g(j)$ for a uniformly random ordered pair $g=(g_1,g_2)\in S_n^2$. In particular, determine the distribution of $F_k(g)$ for each fixed size $0\le k\le n!$.
    
    With the partition formulas below, establish for every event $E$ on the two outcome vectors that
    $$
    \Pr\bigl((A,F)\in E\bigr)=
    \sum_{\substack{p=(\lambda,\nu)\in\operatorname{Part}(n)^2\\(h(p),f(p))\in E}}
    \frac{1}{z_\lambda z_\nu}.
    $$
    This gives every joint atom and both vector marginals, as well as the joint law for any finite list of period queries. The list may repeat periods and may include zero or periods above $N$. In particular, for each $0\le k\le N$ and $s\ge 0$,
    $$
    \Pr(F_k=s)=
    \sum_{\substack{p=(\lambda,\nu)\in\operatorname{Part}(n)^2\\ f_k(p)=s}}
    \frac{1}{z_\lambda z_\nu}.
    $$
    Establish that the signed table gives the actual least-period counts, is nonnegative and divisible by the period at each positive period, vanishes above $N$, and totals $N$ over positive periods. Show that the coefficient and partition-binomial formulas agree with the actual fixed-subset count. The endpoint counts $F_0$ and $F_N$ are both one. The partition-pair weights sum to one, as do the masses of the distinct realized joint outcomes.

## Source or original work

    Ludovick Bouthat and Raghavendra Tripathi, Number of orbits of k-subsets of permutations, arXiv:2508.07463v1 (2025), DOI 10.48550/arXiv.2508.07463. §5, Problem 1 (Random Pair Statistics), printed p. 16; see §2.3, Eq. (2.6), for least periods.

## Definitions and assumptions

    Let $S_n$ be the permutations of $[n]$, let $N=n!$, and sample uniformly from all $N^2$ ordered pairs in $S_n^2$. The permutation $\phi_g$ of $S_n$ sends $x$ to $g_1xg_2$. For $j>0$, $L_g(j)$ counts the elements of least positive period $j$ under $\phi_g$. Set $L_g(0)=0$. The number $F_k(g)$ counts the $k$-element subsets $U\subseteq S_n$ satisfying $\phi_g(U)=U$. Set $A=(L_g(j))_{1\le j\le N}$ and $F=(F_k(g))_{0\le k\le N}$.
    
    Write $p(g)=(\lambda,\nu)$ for the full cycle partitions of $g_1,g_2$ in that order. For a partition $q$, write $m_\ell(q)$ for its multiplicity of $\ell$ and $z_q=\prod_{\ell\ge1}\ell^{m_\ell(q)}m_\ell(q)!$. Include one-cycles and use the empty partition at $n=0$. For $d>0$, the powered partition $q^{[d]}$ replaces each part $\ell$ by $\gcd(\ell,d)$ parts of size $\ell/\gcd(\ell,d)$. For $p=(\lambda,\nu)$ let $B_p(d)=z_{\lambda^{[d]}}$ if $\lambda^{[d]}=\nu^{[d]}$, and $B_p(d)=0$ otherwise. With the number-theoretic Möbius function $\mu$, set
    $$
    H_p(j)=\sum_{d\mid j}\mu(j/d)B_p(d)\quad(j>0),\qquad H_p(0)=0.
    $$
    For $j>0$ put $C_p(j)=H_p(j)/j$. For each $k\ge 0$ the proposed subset count is
    $$
    f_k(p)=[u^k]\prod_{j=1}^{N}(1+u^j)^{C_p(j)}
          =\sum_{\rho\vdash k}\prod_{j=1}^{k}\binom{C_p(j)}{m_j(\rho)}.
    $$
    Set $h(p)=(H_p(j))_{1\le j\le N}$ and $f(p)=(f_k(p))_{0\le k\le N}$. Empty sums of masses are zero. Different ordered partition pairs can yield the same outcome, in which case their weights are added to the same atom.
