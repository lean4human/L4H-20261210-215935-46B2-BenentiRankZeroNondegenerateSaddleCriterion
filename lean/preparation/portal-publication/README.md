# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Rank-zero nondegenerate saddles in rational Benenti systems

## Original statement

    For the rational Benenti system below, determine exactly when it has a rank-zero nondegenerate saddle and locate every such point. In the saddle-saddle sense of the preceding example, a saddle here has $N$ hyperbolic Williamson blocks. Equivalently, it is a common critical point of the $H_i$ at which some real linear combination of their linearized Hamiltonian vector fields has $2N$ distinct nonzero real eigenvalues.
    
    At any phase point $(w,p)$ in the domain, set $P_w(s)=a(s)-b(s)G_w(s)$. Prove or refute the proposed criterion. The point is a rank-zero nondegenerate saddle if and only if $p=0$, $\chi_w^2\mid P_w$, and $\chi_w$ has $N$ distinct real roots $q_1,\ldots,q_N$ satisfying
    $$
    \frac{P_w''(q_j)}{b(q_j)}<0\qquad (1\le j\le N).
    $$

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev, Vladimir S. Matveev. Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry. arXiv:2611.39065v1, 28 November 2026. Section 3, Problem 4, PDF page 25, the question on rank-zero nondegenerate saddles. The Hamiltonian and its integrals are defined on PDF pages 18–22.

## Definitions and assumptions

    Let $N\ge 1$ and $n>1$ be integers. Let $c,m\in\mathbb R[s]$, with $c$ monic of degree $2N+n$, the coefficient of $s^{2N+n-1}$ equal to zero, and $m\ne 0$ of degree at most $n$. Require $m\nmid c$, so the separation potential $R=-2c/m$ is rational and nonpolynomial. Use the given presentation $(a,b)=(c,m)$, or any reduced presentation $a/b=c/m$ with $b\ne 0$ and $\gcd(a,b)=1$ up to a nonzero constant.
    
    For $w=(w_1,\ldots,w_N)\in\mathbb R^N$, let $\chi_w(s)=s^N+w_1s^{N-1}+\cdots+w_N$. The companion matrix $M(w)$ has first column $(-w_1,\ldots,-w_N)^{\mathsf T}$, ones on the superdiagonal, and zeros elsewhere. The contravariant metric matrix $B=g^{-1}$ from equation (19) has entries $B_{ij}=0$ for $i+j<N+1$, $B_{ij}=1$ for $i+j=N+1$, and $B_{ij}=w_{i+j-N-1}$ for $i+j>N+1$. The phase space is the canonical cotangent bundle of $U_b=\{w\in\mathbb R^N:\det b(M(w))\ne 0\}$, with canonical momentum $p\in\mathbb R^N$. The quantifier over $w$ includes repeated and nonreal roots of $\chi_w$ whenever $w\in U_b$.
    
    Define the coefficients $g_j(w)$ and matrices $A_i(w)$ by
    $$
    G_w(s)=\sum_{i=0}^{N-1}g_{i+1}(w)s^{N-1-i},\qquad
    G_w(M)=a(M)b(M)^{-1},\qquad
    \operatorname{adj}(sI-M)=\sum_{i=0}^{N-1}s^{N-1-i}A_i.
    $$
    The commuting integrals are $H_i(w,p)=\frac12 p^{\mathsf T}A_i(w)B(w)p+g_{i+1}(w)$ for $0\le i<N$. Here $H_0$ is the Hamiltonian. In real distinct-eigenvalue coordinates the separation term is $-R/2=a/b$.
