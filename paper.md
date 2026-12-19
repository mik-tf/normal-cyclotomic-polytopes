---
title: "Complete characterization of normal cyclotomic polytopes"
description: "We prove that for every positive integer m >= 1, the cyclotomic polytope C_m is normal if and only if m has at most two distinct odd prime factors, answering the normality question raised by Beck and Hosten (2006) in connection with Parker's conjecture by settling the entire even regime via a universal 8-octant splicing construction, free-sum and tensor lifting, 18 Lean 4 theorems covering the combinatorial core, and 12/12 zero-float Q(zeta_m) checks."
author: "Michaël Perreault"
date: "2026-12-19"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Complete characterization of normal cyclotomic polytopes"
---

**Abstract.** The cyclotomic polytope $C_m = \mathrm{conv}(\mu_m) \subset \mathbb{Z}[\zeta_m] \otimes \mathbb{R} \cong \mathbb{R}^{\varphi(m)}$ is the convex hull of the $m$-th roots of unity, introduced by Beck and Hoşten [BH06] in their study of growth series of cyclotomic lattices. Beck and Hoşten proved that $C_m$ is normal whenever $m$ has at most two distinct odd prime factors, and raised the normality of $C_{105}$ in connection with Parker's conjecture; recent work [Per26a, Per26b] proved that $C_m$ is not normal for every odd integer $m$ with at least three distinct prime factors. The entire even regime ($2 \mid m$ with at least three distinct odd prime factors, starting at $m = 210 = 2 \cdot 3 \cdot 5 \cdot 7$) remained open because central symmetry $C_m = -C_m$ forces every face functional to satisfy $|Y| \le 1$ on all roots of unity. Here we prove that $C_m$ is not normal for every even integer $m$ with at least three distinct odd prime factors, thereby completing the exact characterization for all positive integers $m \ge 1$: *$C_m$ is normal if and only if $m$ has at most two distinct odd prime factors.* Our proof introduces a Signed Lemma E for centrally symmetric polytopes together with a single universal 8-octant even splicing construction on $[P] \times [Q] \times [R]$ for all odd $P \ge 3$, $Q \ge 5$, $R \ge 7$, built from one explicit $3 \times 5 \times 7$ base face ($C_{210}$, $|S_0| = 31$, $h_0 = 14$, denominators dividing $7$) and three tiny 2D parity-balanced extenders (denominators dividing $3$ and $4$, common denominator $84$, uniform off-support margin $|Y| \le 6/7$). We prove exact 1-dimensional rank uniqueness for all $P \ge 3$, $Q \ge 5$, $R \ge 7$ via three explicit complement bipartite spanning trees, and extend to every even multiple $m$ via free-sum prime-power lifting and odd-prime tensor lifting without any smallest-prime restriction. All 18 theorems of the combinatorial core (including rank uniqueness for all $a, b, c \in \mathbb{N}$) are machine-checked in Lean 4 (`v4.36.0`, zero external dependencies, zero `sorry`, standard axioms only), while the CRT box-model equivalence and Beck and Hoşten's Corollary 9 remain in the written proof; the resulting faces are also verified in exact zero-float $\mathbb{Q}(\zeta_m)$ arithmetic across 12 cases up to $C_{2002}$ ($\varphi = 720$) and $C_{2310}$ ($\varphi = 480$). Version 1.1 corrects one statement of version 1.0.1 and clarifies the framing and Lean 4 scope; see the Version history.

**Keywords.** Cyclotomic polytopes; Integer decomposition property; Normal polytopes; Roots of unity; Centrally symmetric polytopes; Lean 4.

*Version 1.1, 2026-12-19. Corresponding author: Michaël Perreault, independent researcher, ORCID 0009-0003-0017-7658. Archived at doi:10.5281/zenodo.24963996. This work is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

# Introduction {#sec.intro}

Let $\mu_m = \{1, \zeta_m, \dots, \zeta_m^{m-1}\}$ be the group of $m$-th roots of unity inside the cyclotomic ring of integers $L_m = \mathbb{Z}[\zeta_m]$, viewed as a lattice of rank $\varphi(m)$ in $V_m = L_m \otimes_{\mathbb{Z}} \mathbb{R}$. The *cyclotomic polytope* is the lattice polytope $C_m = \mathrm{conv}(\mu_m) \subset V_m$. A lattice polytope $P$ is *normal* (has the integer decomposition property) if for every integer $h \ge 1$, every lattice point in the dilation $h P \cap L_m$ can be written as a sum of $h$ lattice points in $P \cap L_m$ [BG09].

Beck and Hoşten [BH06] introduced $C_m$ to investigate growth series of cyclotomic lattices and proved that $C_m$ is normal whenever $m$ has at most two distinct odd prime factors. More precisely, $C_1 = \{1\}$ is a single point, and for every $m \ge 2$ with at most two distinct odd prime factors (that is, $m = 2^a$, $p^b$, $2^a p^b$, $p^b q^c$, or $2^a p^b q^c$, including $C_{30}$, $C_{42}$, $C_{60}$, $C_{70}$, $C_{84}$, $C_{120}$, and $C_{140}$), Beck and Hoşten [BH06, Theorem 7, Lemma 11, and Theorem 13] established that $C_m$ decomposes as a free sum of copies of $C_{\mathrm{rad}(m)}$ whose vertex matrix is totally unimodular, yielding a unimodular triangulation and hence normality.

When $m$ has at least three distinct odd prime factors, total unimodularity fails [BH06, Section 3], and Beck and Hoşten raised the normality of $C_{105}$ in connection with Parker's conjecture [BH06, pp. 13-14]. For odd $m$, non-normality was first established at $m = 105 = 3 \cdot 5 \cdot 7$ and for all odd multiples of $3$ or $385$ with at least three distinct prime factors in [Per26a], and then proved for every odd integer $m$ with at least three distinct prime factors in [Per26b] via a uniform $Z_2 \times Z_2$-symmetric $5 \times 5 \times 5$ block family and Bernstein positivity.

That left open the entire even half of the classification: every even integer $m$ with at least three distinct odd prime factors, beginning at $m = 210 = 2 \cdot 3 \cdot 5 \cdot 7$. When $m = 2k$ with $k$ odd, the ring of integers is unchanged ($L_{2k} = L_k$, $\varphi(2k) = \varphi(k)$), while the vertex set doubles to the centrally symmetric set $\mu_{2k} = \mu_k \cup (-\mu_k)$. Consequently, $C_{2k} = \mathrm{conv}(C_k \cup (-C_k))$ is centrally symmetric, and any face functional $Y$ must satisfy $|Y(w)| \le 1$ on every $w \in \mu_k$. Every one-sided odd witness from [Per26a, Per26b] violates $Y \ge -1$ (for instance, the $C_{105}$ faces in [Per26a] reach $\min Y = -2$, and the uniform odd family in [Per26b] attains minima in $[-3.375, -2.5]$), so a genuinely symmetric construction is required.

In this paper we settle the even regime completely and unconditionally, completing the classification of normal cyclotomic polytopes for every positive integer $m \ge 1$.

**Theorem 1 (Complete characterization of normal cyclotomic polytopes).** *For every positive integer $m \ge 1$, the cyclotomic polytope $C_m = \mathrm{conv}(\mu_m)$ is normal if and only if $m$ has at most two distinct odd prime factors.*

*Proof.* If $m = 1$, $C_1 = \{1\}$ is trivially normal. If $m \ge 2$ has at most two distinct odd prime factors, $C_m$ is normal by [BH06, Theorem 7, Lemma 11, and Theorem 13]. Conversely, suppose $m$ has at least three distinct odd prime factors. If $m$ is odd, $C_m$ is not normal by [Per26b, Theorem 1]. If $m$ is even, write $m = m_1 \cdot n$ where $m_1 = r \cdot (2 P Q R)$ for three distinct odd primes $3 \le P < Q < R$ dividing $m$ with $\mathrm{rad}(m_1) = 2 P Q R$ (so $\mathrm{rad}(r) \mid 2 P Q R$) and $n \ge 1$ odd with $\gcd(m_1, n) = 1$. By Theorem 3 below, $C_{2PQR}$ carries a Signed Lemma E face; by Theorem 4 below, this face lifts first by free-sum decomposition to $C_{m_1}$ and then by odd-prime tensor lifting to $C_m$, yielding an explicit lattice point $\alpha \in h C_m \cap L_m$ that cannot be decomposed as a sum of $h$ lattice points of $C_m$. Thus $C_m$ is not normal. $\square$

The remainder of the paper establishes the three pillars of the even proof: Signed Lemma E (Section 2), the Universal 8-Octant Even Splicing Theorem (Sections 3 and 4), and the Even Free-Sum and Tensor-Lifting Theorem (Section 5), followed by our Lean 4 formalization and zero-float $\mathbb{Q}(\zeta_m)$ verification ladder (Section 6).

# Signed Lemma E for centrally symmetric $C_{2k}$ {#sec.signed}

Let $k = P Q R$ be a product of three distinct odd primes $3 \le P < Q < R$. Since $k$ is odd, $\zeta_{2k} = -\zeta_k^{(k+1)/2}$ generates the same ring of integers $L_{2k} = L_k = \mathbb{Z}[\zeta_k]$ of rank $\varphi(2k) = \varphi(k) = (P-1)(Q-1)(R-1)$, and $\mu_{2k} = \mu_k \cup (-\mu_k)$.

By the Chinese remainder theorem,
$$
\mathbb{Q}(\zeta_{2k}) = \mathbb{Q}(\zeta_k) \cong \mathbb{Q}(\zeta_P) \otimes_{\mathbb{Q}} \mathbb{Q}(\zeta_Q) \otimes_{\mathbb{Q}} \mathbb{Q}(\zeta_R),
$$
and the $k$-th roots of unity $\mu_k$ are indexed bijectively by the 3D box $[P] \times [Q] \times [R]$ via
$$
w(i, j, l) := \zeta_P^i \zeta_Q^j \zeta_R^l, \qquad (i, j, l) \in [P] \times [Q] \times [R],
$$
where $[N] := \{0, 1, \dots, N-1\}$. Let $\pi : \mathbb{Q}^{P \times Q \times R} \to \mathbb{Q}(\zeta_{2k})$ be the evaluation map $\pi(A) = \sum_{i,j,l} A(i,j,l) w(i,j,l)$. Because $\sum_{i=0}^{p-1} \zeta_p^i = 0$ generates all linear relations among $\mu_p$, the kernel $K = \ker(\pi)$ consists precisely of the *box relations* of the form
$$
A(i, j, l) = u(j, l) + v(i, l) + w(i, j)
$$
for tables $u \in \mathbb{Q}^{Q \times R}$, $v \in \mathbb{Q}^{P \times R}$, and $w \in \mathbb{Q}^{P \times Q}$. Dually, a $\mathbb{Q}$-linear functional $\ell_Y : \mathbb{Q}(\zeta_{2k}) \to \mathbb{Q}$ is represented uniquely by a table $Y \in K^\perp \subset \mathbb{Q}^{P \times Q \times R}$ whose every axis-parallel 1D line sum vanishes:
$$
\sum_{i=0}^{P-1} Y(i, j, l) = 0, \qquad \sum_{j=0}^{Q-1} Y(i, j, l) = 0, \qquad \sum_{l=0}^{R-1} Y(i, j, l) = 0,
$$
with $\ell_Y(w(i, j, l)) = Y(i, j, l)$.

Because $\mu_{2k} = \mu_k \cup (-\mu_k)$, the linear functional $\ell_Y$ satisfies $\ell_Y(v) \le 1$ on all of $C_{2k}$ if and only if $|Y(w)| \le 1$ for every $w \in [P] \times [Q] \times [R]$. Let
$$
S := \{w \in [P] \times [Q] \times [R] : |Y(w)| = 1\}, \qquad \sigma(w) := Y(w) \in \{-1, +1\} \text{ for } w \in S.
$$
Then the exposed face $F = \{x \in C_{2k} : \ell_Y(x) = 1\}$ has vertex set
$$
S_{2k} := \{\sigma(w)\, w : w \in S\} \subset \mu_{2k},
$$
with $|S_{2k}| = |S|$ (since $\sigma(w) w$ and $-\sigma(w) w$ cannot both evaluate to $+1$).

**Theorem 2 (Signed Lemma E).** *Let $k = P Q R$ be a product of three distinct odd primes, and let $Y \in K^\perp$ satisfy $|Y| \le 1$ with tight set $S = \{w : |Y(w)| = 1\}$ and signs $\sigma(w) = Y(w) \in \{-1, +1\}$. Suppose:*
1. *The space of box relations $A \in K$ supported on $S$ is 1-dimensional, spanned by a primitive integer relation $A \in \mathbb{Z}^{P \times Q \times R}$ ($\gcd(A) = 1$).*
2. *The signed vertex coefficients $a_{\sigma(w) w} := \sigma(w) A(w)$ ($w \in S$) include both a positive even integer and a negative even integer.*

*Then the sum $\sum_{v \in S_{2k}} a_v$ vanishes identically, the integer $h := \frac{1}{2} \#\{v \in S_{2k} : a_v \text{ odd}\}$ is positive, and the point*
$$
\alpha := \frac{1}{2} \sum_{\substack{v \in S_{2k} \\ a_v \text{ odd}}} v
$$
*lies in $h F \cap L_{2k}$ and cannot be written as a sum of $h$ lattice points of $C_{2k}$. In particular, $C_{2k}$ is not normal.*

*Proof.* First, the signed linear relation holds in $L_{2k}$ because $\sigma(w)^2 = 1$:
$$
\sum_{v \in S_{2k}} a_v v = \sum_{w \in S} \sigma(w) A(w) \cdot (\sigma(w) w) = \sum_{w \in S} A(w) w = 0.
$$
Because $S \to S_{2k}$, $w \mapsto \sigma(w) w$, is a bijection multiplying each vector by $\pm 1$, the space of $\mathbb{Q}$-linear relations among $S_{2k}$ is 1-dimensional and spanned by the primitive integer vector $a$.

Second, we prove that $\sum_{v \in S_{2k}} a_v = 0$ identically (note that $\sum_{w \in S} A(w)$ need *not* vanish in the even setting; for our base face $A_0$ below, $\sum A_0 = 2 \ne 0$). Since $Y \in K^\perp$ defines the $\mathbb{Q}$-linear functional $\ell_Y$ with $Y(w) = \sigma(w)$ on $S = \mathrm{supp}(A)$ and $\sum_{w \in S} A(w) w = 0$, we have directly
$$
\sum_{v \in S_{2k}} a_v = \sum_{w \in S} \sigma(w) A(w) = \sum_{w \in [P]\times[Q]\times[R]} Y(w) A(w) = \ell_Y\!\left(\sum_{w \in S} A(w) w\right) = \ell_Y(0) = 0.
$$
Hence the number of odd entries of $a$ is even. Because $a$ is primitive, at least one entry is odd, so $h = \frac{1}{2} \#\{v \in S_{2k} : a_v \text{ odd}\} \in \mathbb{Z}_{\ge 1}$.

Third, write each integer coefficient as $a_v = 2 q_v + r_v$ with $q_v \in \mathbb{Z}$ and $r_v \in \{0, 1\}$. Substituting into $\sum_{v \in S_{2k}} a_v v = 0$ gives
$$
\sum_{a_v \text{ odd}} v = \sum_{v \in S_{2k}} r_v v = -2 \sum_{v \in S_{2k}} q_v v \in 2 L_{2k}.
$$
Dividing by $2$ shows $\alpha = -\sum_{v \in S_{2k}} q_v v \in L_{2k}$. Since $\alpha = \sum_{v \in S_{2k}} \frac{r_v}{2} v$ with $\frac{r_v}{2} \ge 0$ and $\sum \frac{r_v}{2} = h$, we have $\alpha \in h F \cap L_{2k}$ and $\ell_Y(\alpha) = h$.

Finally, suppose for contradiction that $\alpha = \sum_{j=1}^h x_j$ with $x_j \in C_{2k} \cap L_{2k}$. Since $\ell_Y(x_j) \le 1$ for every $j$ and $\sum_{j=1}^h \ell_Y(x_j) = \ell_Y(\alpha) = h$, every summand satisfies $\ell_Y(x_j) = 1$ and thus lies in $F \cap L_{2k}$. By Corollary 9 of [BH06], $C_{2k} \cap L_{2k} = \mu_{2k} \cup \{0\}$; since $\ell_Y(0) = 0 < 1$, we have $F \cap L_{2k} = S_{2k}$. Collecting multiplicities yields nonnegative integers $m_v \in \mathbb{Z}_{\ge 0}$ such that $\alpha = \sum_{v \in S_{2k}} m_v v$, so $\sum_{v \in S_{2k}} (2 m_v - r_v) v = 0$. Because $a$ spans the 1-dimensional relation space on $S_{2k}$ and is primitive, there exists $q \in \mathbb{Z}$ with
$$
2 m_v = r_v + q a_v \qquad \text{for all } v \in S_{2k}.
$$
Evaluating at a positive even entry $a_{v_+} > 0$ ($r_{v_+} = 0$, $m_{v_+} \ge 0$) gives $q a_{v_+} = 2 m_{v_+} \ge 0$, so $q \ge 0$. Evaluating at a negative even entry $a_{v_-} < 0$ ($r_{v_-} = 0$, $m_{v_-} \ge 0$) gives $q a_{v_-} = 2 m_{v_-} \ge 0$, so $q \le 0$. Therefore $q = 0$. Evaluating at any odd entry $a_{v_{\mathrm{odd}}}$ ($r_{v_{\mathrm{odd}}} = 1$) then gives $2 m_{v_{\mathrm{odd}}} = 1$, impossible in $\mathbb{Z}$. $\square$

# The universal 8-octant even splicing construction {#sec.construction}

We now construct an explicit Signed Lemma E face simultaneously for *every* triple of odd integers $P \ge 3$, $Q \ge 5$, $R \ge 7$ (in particular, for every triple of distinct odd primes $3 \le P < Q < R$). Remarkably, a single $3 \times 5 \times 7$ base face from $C_{210}$ together with three tiny 2D parity-balanced extenders suffices for the entire infinite family, with common denominator $84$ and uniform off-support bound $|Y| \le 6/7$.

## Explicit finite base tables and 2D extenders {#sec.tables}

All data of the universal construction consist of five small integer tables (a $3 \times 5 \times 7$ base pair $(A_0, 7 Y_0)$, three 2D extender pairs $(B_U, 3 E_U)$, $(B_V, 4 E_V)$, $(B_W, 3 E_W)$, and one 5-entry corner pair $(q_{\mathrm{tot}}, 3 z)$).

**Base relation $A_0 \in \{-2, -1, 0, 1, 2\}^{3 \times 5 \times 7}$** ($31$ nonzero entries):

- Slice $i = 0$: $(0,1):-1$, $(0,5):1$, $(1,0):-1$, $(1,4):-1$, $(2,0):-1$, $(2,6):1$, $(3,1):1$, $(3,2):1$, $(3,3):1$, $(4,2):1$, $(4,3):1$.
- Slice $i = 1$: $(0,1):-2$, $(0,2):-1$, $(0,3):-1$, $(1,6):1$, $(2,4):1$, $(2,6):2$, $(3,5):-1$, $(4,1):-1$, $(4,5):-1$.
- Slice $i = 2$: $(0,0):1$, $(0,4):1$, $(0,5):2$, $(1,1):1$, $(1,5):1$, $(2,0):-1$, $(2,2):-1$, $(2,3):-1$, $(3,1):1$, $(3,6):-1$, $(4,6):-1$.

**Base dual functional $7 Y_0 \in [-7, 7]^{3 \times 5 \times 7}$** (rows $j \in [5]$, columns $k \in [7]$ for each slice $i \in \{0, 1, 2\}$):

$$
7 Y_0[0] = \begin{pmatrix}
-5 & -7 & -5 & 6 & -2 & 7 & 6 \\
7 & 6 & -3 & -3 & -7 & -1 & 1 \\
7 & 6 & -6 & -3 & 6 & -3 & -7 \\
-6 & -7 & 7 & 7 & -3 & 1 & 1 \\
-3 & 2 & 7 & -7 & 6 & -4 & -1
\end{pmatrix},
$$
$$
7 Y_0[1] = \begin{pmatrix}
-2 & 7 & 7 & -7 & -5 & 0 & 0 \\
-6 & 1 & 6 & 6 & 6 & -6 & -7 \\
0 & -1 & -1 & -4 & -7 & 6 & 7 \\
2 & 0 & -6 & -1 & 6 & -7 & 6 \\
6 & -7 & -6 & 6 & 0 & 7 & -6
\end{pmatrix},
$$
$$
7 Y_0[2] = \begin{pmatrix}
7 & 0 & -2 & 1 & 7 & -7 & -6 \\
-1 & -7 & -3 & -3 & 1 & 7 & 6 \\
-7 & -5 & 7 & 7 & 1 & -3 & 0 \\
4 & 7 & -1 & -6 & -3 & 6 & -7 \\
-3 & 5 & -1 & 1 & -6 & -3 & 7
\end{pmatrix}.
$$

**Axis-1 extender $(B_U, 3 E_U)$ on $[5] \times [7]$** ($10$ nonzero entries in $B_U$, denominator $3$):
$$
B_U = \begin{pmatrix}
0 & -2 & -1 & -1 & 0 & 1 & 0 \\
0 & 0 & 0 & 0 & 0 & 1 & 1 \\
0 & 0 & 0 & 0 & 1 & 1 & 2 \\
0 & 0 & 0 & 0 & 0 & 0 & 0 \\
0 & -1 & 0 & 0 & 0 & 0 & 0
\end{pmatrix},
$$
$$
3 E_U = \begin{pmatrix}
2 & -3 & 3 & -3 & 2 & -3 & 2 \\
-2 & 2 & 2 & 2 & 2 & -3 & -3 \\
1 & 0 & -2 & -2 & -3 & 3 & 3 \\
1 & -2 & -2 & 2 & -1 & 2 & 0 \\
-2 & 3 & -1 & 1 & 0 & 1 & -2
\end{pmatrix}.
$$

**Axis-2 extender $(B_V, 4 E_V)$ on $[3] \times [7]$** ($6$ nonzero entries in $B_V$, denominator $4$):
$$
B_V = \begin{pmatrix}
0 & 1 & 1 & 1 & 0 & 0 & 0 \\
0 & 0 & 0 & 0 & 0 & -1 & 0 \\
0 & 1 & 0 & 0 & 0 & 0 & -1
\end{pmatrix},
$$
$$
4 E_V = \begin{pmatrix}
3 & -4 & -4 & -4 & 3 & 3 & 3 \\
0 & 0 & 1 & 3 & -1 & -4 & 1 \\
-3 & 4 & 3 & 1 & -2 & 1 & -4
\end{pmatrix}.
$$

**Axis-3 extender $(B_W, 3 E_W)$ on $[3] \times [5]$** ($4$ nonzero entries in $B_W$, denominator $3$):
$$
B_W = \begin{pmatrix}
-1 & -1 & 0 & 0 & 0 \\
-1 & 0 & 1 & 0 & 0 \\
0 & 0 & 0 & 0 & 0
\end{pmatrix}, \qquad
3 E_W = \begin{pmatrix}
3 & -3 & 2 & -2 & 0 \\
-3 & 2 & -3 & 2 & 2 \\
0 & 1 & 1 & 0 & -2
\end{pmatrix}.
$$

**Corner vector $(q_{\mathrm{tot}}, 3 z)$ on $[5]$** ($2$ nonzero entries in $q_{\mathrm{tot}}$, denominator $3$):
$$
q_{\mathrm{tot}} = (1, 0, -1, 0, 0), \qquad 3 z = (3, -2, 3, -2, -2).
$$

Direct finite arithmetic (and Theorems 1 to 4 of our Lean 4 formalization) verifies four key structural properties of these five tables:

1. **Exact 3-axis decomposition:** For every $(i, j, l) \in [3] \times [5] \times [7]$,
   $$
   A_0(i, j, l) = B_U(j, l) + B_V(i, l) + B_W(i, j) + q_{\mathrm{tot}}(j).
   $$
   Crucially, the 1D corner terms along axes 1 and 3 vanish identically ($p \equiv 0$, $r \equiv 0$), leaving only the single 5-entry vector $q_{\mathrm{tot}}(j)$ along axis 2.
2. **Zero internal line sums:** Every 1D line sum of $7 Y_0$ on $[3] \times [5] \times [7]$, every row and column sum of $3 E_U$, $4 E_V$, and $3 E_W$, and the sum $\sum_{j=0}^4 3 z(j) = 3 - 2 + 3 - 2 - 2 = 0$ all vanish identically.
3. **Exact tightness and uniform margin:** On every finite table, the dual attains $\pm 1$ precisely on the nonzero support of its partner relation, and is strictly bounded away from $\pm 1$ everywhere off support: $|7 Y_0| \le 6$ off $\mathrm{supp}(A_0)$ (margin $6/7$), $|3 E_U| \le 2$ off $\mathrm{supp}(B_U)$ ($2/3$), $|4 E_V| \le 3$ off $\mathrm{supp}(B_V)$ ($3/4$), $|3 E_W| \le 2$ off $\mathrm{supp}(B_W)$ ($2/3$), and $|3 z| \le 2$ off $\mathrm{supp}(q_{\mathrm{tot}})$ ($2/3$).
4. **Connected complement bipartite graphs:** Writing $G_{T_U} = ([5] \times [7]) \setminus \mathrm{supp}(B_U)$, $G_{T_V} = ([3] \times [7]) \setminus \mathrm{supp}(B_V)$, and $G_{T_W} = ([3] \times [5]) \setminus \mathrm{supp}(B_W)$, each complement bipartite graph is connected. Explicit spanning trees have $11$, $9$, and $7$ edges respectively (highlighted in Figure 2):
   - $T(G_{T_U})$: $\{(j, 0) : 0 \le j \le 4\} \cup \{(3, l) : 1 \le l \le 6\}$ (11 edges on $5 + 7 = 12$ vertices).
   - $T(G_{T_V})$: $\{(0, 0), (1, 0), (2, 0), (1, 1), (1, 2), (1, 3), (1, 4), (0, 5), (1, 6)\}$ (9 edges on $3 + 7 = 10$ vertices).
   - $T(G_{T_W})$: $\{(2, j) : 0 \le j \le 4\} \cup \{(0, 2), (1, 1)\}$ (7 edges on $3 + 5 = 8$ vertices).

## The 8-octant definition and main splicing theorem {#sec.splicing}

Let $P \ge 3$, $Q \ge 5$, and $R \ge 7$ be arbitrary odd integers, so that $P - 3 = 2a$, $Q - 5 = 2b$, and $R - 7 = 2c$ are even nonnegative integers. Partition the 3D box $[P] \times [Q] \times [R]$ into eight octants by cutting at $i = 3$, $j = 5$, and $l = 7$, and define $A \in \mathbb{Z}^{P \times Q \times R}$ and $Y \in \frac{1}{84} \mathbb{Z}^{P \times Q \times R}$ by Table 1 (visualized in Figure 1).

| Octant | Region | $A(i, j, l)$ | $Y(i, j, l)$ | $84 Y$ |
|---|---|---|---|---|
| 1 (base) | $i<3, j<5, l<7$ | $A_0(i,j,l)$ | $Y_0(i,j,l)$ | $12 (7 Y_0)$ |
| 2 (axis 1) | $i\ge 3, j<5, l<7$ | $B_U(j,l)$ | $(-1)^{i-3} E_U$ | $28 (-1)^{i-3} (3 E_U)$ |
| 3 (axis 2) | $i<3, j\ge 5, l<7$ | $B_V(i,l)$ | $(-1)^{j-5} E_V$ | $21 (-1)^{j-5} (4 E_V)$ |
| 4 (axis 3) | $i<3, j<5, l\ge 7$ | $B_W(i,j)$ | $(-1)^{l-7} E_W$ | $28 (-1)^{l-7} (3 E_W)$ |
| 8 (corner) | $i\ge 3, j<5, l\ge 7$ | $-q_{\mathrm{tot}}(j)$ | $(-1)^{i+l} z(j)$ | $28 (-1)^{i+l} (3 z)$ |
| 5, 6, 7 | $j\ge 5$ ($i\ge 3$ or $l\ge 7$) | $0$ | $0$ | $0$ |

In Table 1, every entry of $84 Y$ is an exact integer lying in $[-84, 84]$, with $\pm 84$ attained solely on the support of $A$ and every off-support entry bounded in absolute value by $72 = 84 \cdot (6/7)$. Figure 1 visualizes this octant decomposition across the base slab and extended slab.

![Universal 8-Octant Even Splicing layout on the active base slab and extended slab.](figures/fig1_eight_octants.pdf){width=98%}

Figure 1 shows how the absence of corner terms along axes 1 and 3 makes three of the four outer corners (Octants 5, 6, and 7) vanish identically, while the single active corner (Octant 8) carries the rank-1 relation $-q_{\mathrm{tot}}(j)$ paired with the checkerboard-alternating functional $(-1)^{(i-3)+(l-7)} z(j)$. Because $P - 3$, $Q - 5$, and $R - 7$ are all even, every alternating strip sums to zero along every extended axis.

**Theorem 3 (Universal 8-Octant Even Splicing Theorem).** *For all odd integers $P \ge 3$, $Q \ge 5$, and $R \ge 7$, the pair $(A, Y)$ defined in Table 1 satisfies:*
1. *$A \in K$ is an exact box relation on $[P] \times [Q] \times [R]$.*
2. *$Y \in K^\perp$ has all 1D line sums equal to $0$, satisfies $|Y| \le 1$ everywhere, attains $|Y| = 1$ precisely on $S = \mathrm{supp}(A)$, and satisfies $|Y| \le 6/7$ everywhere on $S^c$.*
3. *The space of box relations supported on $S$ is 1-dimensional and spanned by $A$.*
4. *The signed vertex relation $a_{\sigma(w) w} = \sigma(w) A(w)$ is primitive, sums to $0$ identically, and contains $1 + (P - 3) \ge 1$ positive even entries ($+2$) and $2 + (P - 3) \ge 2$ negative even entries ($-2$).*

*In particular, when $P < Q < R$ are distinct odd primes, $(A, Y)$ gives a Signed Lemma E face of $C_{2 P Q R}$ with tight vertex count and witness degree*
$$
|S| = 31 + 10(P - 3) + 6(Q - 5) + 4(R - 7) + 2(P - 3)(R - 7),
$$
$$
h = 14 + 4(P - 3) + 3(Q - 5) + 2(R - 7) + (P - 3)(R - 7),
$$
*so $C_{2 P Q R}$ is not normal.*

# Proof of the universal 8-octant theorem {#sec.proof}

We prove each of the four assertions of Theorem 3 in turn. All four parts are also formally machine-checked over arbitrary $P = 3 + 2a$, $Q = 5 + 2b$, $R = 7 + 2c$ in `lean/EvenBeckHosten/Core.lean`.

## Exact box relation and zero line sums {#sec.box-lines}

*Proof of (1).* Define three 2D potential tables on $[Q] \times [R]$, $[P] \times [R]$, and $[P] \times [Q]$ by
$$
\tilde{u}(j, l) := B_U(j, l) \mathbf{1}_{j < 5,\, l < 7} - q_{\mathrm{tot}}(j) \mathbf{1}_{j < 5,\, l \ge 7},
$$
$$
\tilde{v}(i, l) := B_V(i, l) \mathbf{1}_{i < 3,\, l < 7}, \qquad
\tilde{w}(i, j) := (B_W(i, j) + q_{\mathrm{tot}}(j)) \mathbf{1}_{i < 3,\, j < 5}.
$$
Evaluating $\tilde{u}(j, l) + \tilde{v}(i, l) + \tilde{w}(i, j)$ in each of the eight octants:
- Octant 1 ($i < 3, j < 5, l < 7$): $B_U(j, l) + B_V(i, l) + B_W(i, j) + q_{\mathrm{tot}}(j) = A_0(i, j, l)$.
- Octant 2 ($i \ge 3, j < 5, l < 7$): $B_U(j, l) + 0 + 0 = B_U(j, l)$.
- Octant 3 ($i < 3, j \ge 5, l < 7$): $0 + B_V(i, l) + 0 = B_V(i, l)$.
- Octant 4 ($i < 3, j < 5, l \ge 7$): $-q_{\mathrm{tot}}(j) + 0 + (B_W(i, j) + q_{\mathrm{tot}}(j)) = B_W(i, j)$.
- Octant 8 ($i \ge 3, j < 5, l \ge 7$): $-q_{\mathrm{tot}}(j) + 0 + 0 = -q_{\mathrm{tot}}(j)$.
- Octants 5, 6, 7 ($j \ge 5$ with $i \ge 3$ or $l \ge 7$): $0 + 0 + 0 = 0$.

Thus $A = \tilde{u} + \tilde{v} + \tilde{w} \in K$ identically. $\square$

*Proof of (2).* Split every 1D line sum into its base segment and its extended segment of even length ($2a$, $2b$, or $2c$).
- Along axis 1 ($i \in [P]$): if $j < 5, l < 7$, $\sum_{i < 3} Y_0 = 0$ and $\sum_{t=0}^{2a-1} (-1)^t E_U(j, l) = 0$; if $j < 5, l \ge 7$, $(-1)^{l-7} \sum_{i < 3} E_W(i, j) = 0$ and $\sum_{t=0}^{2a-1} (-1)^{t+(l-7)} z(j) = 0$; if $j \ge 5, l < 7$, $(-1)^{j-5} \sum_{i < 3} E_V(i, l) = 0$ and the extended part is $0$; if $j \ge 5, l \ge 7$, all entries are $0$.
- Along axis 2 ($j \in [Q]$): if $i < 3, l < 7$, $\sum_{j < 5} Y_0 = 0$ and $\sum_{t=0}^{2b-1} (-1)^t E_V(i, l) = 0$; if $i < 3, l \ge 7$, $(-1)^{l-7} \sum_{j < 5} E_W(i, j) = 0$ plus zeros; if $i \ge 3, l < 7$, $(-1)^{i-3} \sum_{j < 5} E_U(j, l) = 0$ plus zeros; if $i \ge 3, l \ge 7$, $(-1)^{(i-3)+(l-7)} \sum_{j < 5} z(j) = 0$ plus zeros.
- Along axis 3 ($l \in [R]$): if $i < 3, j < 5$, $\sum_{l < 7} Y_0 = 0$ and $\sum_{t=0}^{2c-1} (-1)^t E_W(i, j) = 0$; if $i < 3, j \ge 5$, $(-1)^{j-5} \sum_{l < 7} E_V(i, l) = 0$ plus zeros; if $i \ge 3, j < 5$, $(-1)^{i-3} \sum_{l < 7} E_U(j, l) = 0$ and $\sum_{t=0}^{2c-1} (-1)^{(i-3)+t} z(j) = 0$; if $i \ge 3, j \ge 5$, all entries are $0$.

Tightness $|Y| = 1$ iff $A \ne 0$ and the uniform off-support bound $|Y| \le \max(6/7, 2/3, 3/4, 2/3, 2/3, 0) = 6/7$ follow octant by octant from the finite bounds in Section 3.1. $\square$

## Exact 1-dimensional rank uniqueness {#sec.rank}

The heart of Theorem 3 is proving that no extraneous box relation can live on $S = \mathrm{supp}(A)$ for arbitrarily large $P, Q, R$. We first establish two elementary building blocks: base uniqueness on $[3] \times [5] \times [7]$ and 2D connectedness on the complement bipartite graphs (Figure 2).

![The three 2D extenders (B_U, 3 E_U), (B_V, 4 E_V), and (B_W, 3 E_W) with their complement spanning trees highlighted in teal.](figures/fig2_extenders_graphs.pdf){width=98%}

Figure 2 displays all three extenders alongside the teal spanning trees of their complement bipartite graphs $G_{T_U}$, $G_{T_V}$, and $G_{T_W}$. Any 2D potential $f(r) + g(c)$ that vanishes on every edge of a connected bipartite graph must be identically zero on the entire grid (because walking along the spanning tree propagates $f(r) = -g(c) = \text{const}$ across all rows and columns).

**Lemma 1 (Base rank uniqueness on $[3] \times [5] \times [7]$).** *Every box relation $b(i, j, l) = u(j, l) + v(i, l) + w(i, j)$ on $[3] \times [5] \times [7]$ vanishing off $\mathrm{supp}(A_0)$ is a scalar multiple $\lambda A_0$ ($\lambda \in \mathbb{Q}$).*

*Proof.* Apply the gauge transformation
$$
u'(j, l) = u(j, l) + v(0, l) + w(0, j),
$$
$$
v'(i, l) = v(i, l) - v(0, l) + w(i, 0) - w(0, 0),
$$
$$
w'(i, j) = w(i, j) - w(0, j) - w(i, 0) + w(0, 0).
$$
Then $u'(j, l) + v'(i, l) + w'(i, j) = u(j, l) + v(i, l) + w(i, j)$ identically, while $v'(0, l) = 0$ for all $l$, $w'(0, j) = 0$ for all $j$, and $w'(i, 0) = 0$ for all $i$. Setting $i = 0$ immediately forces $u'(j, l) = 0$ at all $24$ zero entries of $A_0[0]$ (including $(0,0),(0,2),(0,3),(0,4),(0,6),(1,1),\dots,(4,6)$). Put $\lambda := u'(0, 5)$. Propagating through the remaining zero entries of $A_0$ in 32 single-variable linear steps determines every single remaining coordinate of $(u', v', w')$ as an exact integer multiple of $\lambda$:

1. From $(1,0,0), (1,0,4), (1,0,5), (1,0,6)$: $v'(1,0) = 0$, $v'(1,4) = 0$, $v'(1,5) = -\lambda$, $v'(1,6) = 0$.
2. From $(1,1,5), (1,2,5), (1,3,0), (1,4,0)$: $w'(1,1) = \lambda$, $w'(1,2) = \lambda$, $w'(1,3) = 0$, $w'(1,4) = 0$.
3. From $(2,0,2), (2,0,3), (2,0,6), (2,1,2)$: $v'(2,2) = 0$, $v'(2,3) = 0$, $v'(2,6) = 0$, $w'(2,1) = 0$.
4. From slice $i = 1$ at $(1,1,0..4), (1,2,0), (1,3,1..3), (1,4,2..3)$: $u'(1,0) = u'(1,4) = u'(2,0) = -\lambda$, $v'(1,1) = v'(1,2) = v'(1,3) = -\lambda$, and $u'(3,1) = u'(3,2) = u'(3,3) = u'(4,2) = u'(4,3) = \lambda$.
5. From slice $i = 2$ at $(2,1,0), (2,1,4), (2,2,4..6), (2,3,0), (2,4,0..1), (2,0,1)$: $v'(2,0) = v'(2,4) = v'(2,5) = v'(2,1) = \lambda$, $w'(2,2) = w'(2,3) = w'(2,4) = -\lambda$, $u'(2,6) = \lambda$, and $u'(0,1) = -\lambda$.

Substituting these 71 determined values into $u' + v' + w'$ recovers $\lambda A_0$ at all 105 cells of $[3] \times [5] \times [7]$ (formally verified in `A0_rank_uniqueness`). $\square$

*Proof of (3) in Theorem 3.* Let $b(i, j, l) = u(j, l) + v(i, l) + w(i, j)$ be any box relation on $[P] \times [Q] \times [R]$ supported on $S = \mathrm{supp}(A)$. Restricting $b$ to $[3] \times [5] \times [7]$ and applying Lemma 1 gives a unique $\lambda \in \mathbb{Q}$ such that $b|_{[3]\times[5]\times[7]} = \lambda A_0$. Set
$$
c := b - \lambda A = u_1 + v_1 + w_1 \in K,
$$
where $u_1 = u - \lambda \tilde{u}$, $v_1 = v - \lambda \tilde{v}$, and $w_1 = w - \lambda \tilde{w}$. Then $c$ is supported on $S$ and vanishes identically on $[3] \times [5] \times [7]$.

**Step A (Base gauge normalization).** Define $\beta(j) = w_1(0, j)\mathbf{1}_{j < 5}$, $\gamma(l) = (v_1(0, l) - w_1(0, 0))\mathbf{1}_{l < 7}$, $\alpha(i) = (w_1(i, 0) - w_1(0, 0))\mathbf{1}_{i < 3}$, and set
$$
u_2(j, l) = u_1(j, l) + \beta(j) + \gamma(l) + w_1(0, 0),
$$
$$
v_2(i, l) = v_1(i, l) - \gamma(l) + \alpha(i) - w_1(0, 0),
$$
$$
w_2(i, j) = w_1(i, j) - \beta(j) - \alpha(i).
$$
Then $u_2 + v_2 + w_2 = c$ everywhere, and because $c = 0$ on $[3] \times [5] \times [7]$, direct evaluation at $(0, j, l)$, $(i, 0, l)$, and $(i, j, 0)$ yields $u_2 = 0$ on $[5] \times [7]$, $v_2 = 0$ on $[3] \times [7]$, and $w_2 = 0$ on $[3] \times [5]$.

**Step B (Octants 2, 3, and 4 via complement spanning trees).**
- For each fixed $i \ge 3$ on Octant 2 ($j < 5, l < 7$), $u_2(j, l) = 0$, so $c(i, j, l) = w_2(i, j) + v_2(i, l)$ vanishes on every edge $(j, l) \in G_{T_U}$. Connectedness of $G_{T_U}$ forces $w_2(i, j) + v_2(i, l) = 0$ for all $(j, l) \in [5] \times [7]$, so $w_2(i, j) = w_2(i, 0)$ and $v_2(i, l) = -w_2(i, 0)$ on $[5] \times [7]$.
- Symmetrically, for each fixed $j \ge 5$ on Octant 3 ($i < 3, l < 7$), $v_2(i, l) = 0$, and connectedness of $G_{T_V}$ forces $w_2(i, j) + u_2(j, l) = 0$ on $[3] \times [7]$.
- For each fixed $l \ge 7$ on Octant 4 ($i < 3, j < 5$), $w_2(i, j) = 0$, and connectedness of $G_{T_W}$ forces $v_2(i, l) + u_2(j, l) = 0$ on $[3] \times [5]$.

**Step C (Per-slice gauge absorption).** Put $a_1(i) = w_2(i, 0)\mathbf{1}_{i \ge 3}$, $b_1(j) = w_2(0, j)\mathbf{1}_{j \ge 5}$, $c_1(l) = u_2(0, l)\mathbf{1}_{l \ge 7}$, and define
$$
u_3(j, l) = u_2(j, l) + b_1(j) - c_1(l), \quad
v_3(i, l) = v_2(i, l) + a_1(i) + c_1(l), \quad
w_3(i, j) = w_2(i, j) - a_1(i) - b_1(j).
$$
Then $u_3 + v_3 + w_3 = c$, while $u_3(j, l) = 0$ whenever $j < 5$ or $l < 7$, $v_3(i, l) = 0$ whenever $i < 3$ or $l < 7$, and $w_3(i, j) = 0$ whenever $i < 3$ or $j < 5$.

**Step D (Finale on Octants 8, 5, and 6).**
- On Octant 8 ($i \ge 3, l \ge 7$), evaluate at $j = 1 \notin \mathrm{supp}(q_{\mathrm{tot}})$: since $A(i, 1, l) = -q_{\mathrm{tot}}(1) = 0$, we have $0 = c(i, 1, l) = u_3(1, l) + v_3(i, l) + w_3(i, 1) = 0 + v_3(i, l) + 0 = v_3(i, l)$. Hence $v_3 \equiv 0$ everywhere on $[P] \times [R]$.
- On Octant 5 ($j \ge 5, l \ge 7$), $A(0, j, l) = 0$ gives $0 = c(0, j, l) = u_3(j, l) + v_3(0, l) + w_3(0, j) = u_3(j, l)$. Hence $u_3 \equiv 0$ everywhere on $[Q] \times [R]$.
- On Octant 6 ($i \ge 3, j \ge 5$), $A(i, j, 0) = 0$ gives $0 = c(i, j, 0) = u_3(j, 0) + v_3(i, 0) + w_3(i, j) = w_3(i, j)$. Hence $w_3 \equiv 0$ everywhere on $[P] \times [Q]$.

Therefore $c = u_3 + v_3 + w_3 \equiv 0$, so $b = \lambda A$. $\square$

*Proof of (4) and closed-form counts in Theorem 3.* In Octant 1, the signed coefficients $\sigma(w) A(w) = (Y(w)) A(w)$ include $(0,0,5) \mapsto (+1)(+1) = +1$ (proving $\gcd(a) = 1$), $(1,2,6) \mapsto (+1)(+2) = +2$, and $(1,0,1) \mapsto (+1)(-2) = -2$, $(2,0,5) \mapsto (-1)(+2) = -2$. In Octant 2, each $i \ge 3$ has two even entries $(0, 1)$ and $(2, 6)$ whose signed values are $(-1)^{i-3} (+2)$ each; since $P - 3$ is even, half contribute $+2$ and half contribute $-2$, yielding exactly $1 + (P - 3)$ entries equal to $+2$ and $2 + (P - 3)$ entries equal to $-2$. Summing the nonzero counts across Octants 1, 2, 3, 4, and 8 gives $|S| = 31 + 10(P - 3) + 6(Q - 5) + 4(R - 7) + 2(P - 3)(R - 7)$. Subtracting the $3 + 2(P - 3)$ even entries and dividing by $2$ gives $h = 14 + 4(P - 3) + 3(Q - 5) + 2(R - 7) + (P - 3)(R - 7)$. By Theorem 2, $C_{2PQR}$ is not normal. $\square$

# Even free-sum and tensor-lifting theorem {#sec.lifting}

In the odd regime [Per26a, Lemma T], tensor lifting from $C_{pqr}$ to $C_{pqr \cdot n}$ required $p$ to be the smallest prime factor of $m$, because an odd face functional can fall below $-1$ and must be kept strictly below $1$ when multiplied by $-1/(s-1)$ for extra primes $s \mid n$. In the even regime, our face functional already satisfies $|Y| \le 1$ symmetrically on all roots of unity, so **no smallest-prime restriction is needed at all**: every extra prime factor $s \ge 3$ contracts the dual value by at least $1/2$.

**Theorem 4 (Even Free-Sum and Tensor-Lifting Theorem).** *Let $m$ be any even integer divisible by three distinct odd primes $3 \le P < Q < R$. Then $C_m$ is not normal.*

*Proof.* Write $m = m_1 \cdot n$, where $m_1 = r \cdot k_0$ with $k_0 = 2 P Q R$ and $\mathrm{rad}(r) \mid k_0$ (absorbing arbitrary powers $2^a P^b Q^c R^d$ with $a, b, c, d \ge 1$), and where $n \ge 1$ is odd and coprime to $k_0$. Let $\ell_Y : \mathbb{Q}(\zeta_{k_0}) \to \mathbb{Q}$, $S_{k_0} \subset \mu_{k_0}$, $a$, $h$, and $\alpha \in h C_{k_0} \cap L_{k_0}$ be the Signed Lemma E face and non-decomposable lattice point of $C_{k_0}$ constructed in Theorem 3.

**Step 1 (Free-sum prime-power lift from $k_0$ to $m_1 = r k_0$).** Since $\mathrm{rad}(r) \mid k_0$, the cyclotomic polynomial satisfies the exact identity
$$
\Phi_{m_1}(x) = \Phi_{k_0}(x^r),
$$
which is the algebraic basis of the free-sum decomposition in [BH06, Theorem 7]. Consequently, the cyclotomic ring of integers splits as the direct sum
$$
L_{m_1} = \mathbb{Z}[\zeta_{m_1}] = \bigoplus_{j=0}^{r-1} \zeta_{m_1}^j \mathbb{Z}[\zeta_{k_0}],
$$
where the $j = 0$ summand identifies canonically with $L_{k_0} = \mathbb{Z}[\zeta_{k_0}]$ via $\zeta_{m_1}^{r t} = \zeta_{k_0}^t$. Every $m_1$-th root of unity $u = \zeta_{m_1}^{r t + j}$ ($0 \le j < r$) lies in the $j$-th summand $\zeta_{m_1}^j L_{k_0}$. Define $h_1 : \mathbb{Q}(\zeta_{m_1}) \to \mathbb{Q}$ by setting $h_1 = \ell_Y$ on the $j = 0$ summand and $h_1 = 0$ on every $j \ne 0$ summand. Then for every $u \in \mu_{m_1}$,
- if $j = 0$, $u \in \mu_{k_0}$, so $|h_1(u)| = |\ell_Y(u)| \le 1$, with $h_1(u) = 1$ iff $u \in S_{k_0}$;
- if $j \ne 0$, $h_1(u) = 0$.

Thus $|h_1(u)| \le 1$ on all of $\mu_{m_1}$, with tight set $S_{k_0} \subset \mu_{k_0} \subset \mu_{m_1}$.

**Step 2 (Odd-prime tensor lift from $m_1$ to $m = m_1 \cdot n$).** If $n = 1$, set $H = h_1$. Otherwise, write $n = r_n \cdot \mathrm{rad}(n)$ with $\mathrm{rad}(r_n) \mid \mathrm{rad}(n)$ and $\mathrm{rad}(n) = s_1 \cdots s_t$ a product of distinct odd primes ($s_\ell \ge 3$). For each $\ell \in \{1, \dots, t\}$, define $g_{s_\ell} : \mathbb{Q}(\zeta_{s_\ell}) \to \mathbb{Q}$ by $g_{s_\ell}(1) = 1$ and $g_{s_\ell}(w) = -1/(s_\ell - 1)$ for $w \in \mu_{s_\ell} \setminus \{1\}$; its sum over $\mu_{s_\ell}$ vanishes and $|g_{s_\ell}(w)| \le 1/2$ for $w \ne 1$. Taking the tensor product $g_{\mathrm{rad}(n)} = \bigotimes_{\ell=1}^t g_{s_\ell}$ on $\mathbb{Q}(\zeta_{\mathrm{rad}(n)})$ and extending by $0$ on all non-zero summands of $L_n = \bigoplus_{j=0}^{r_n-1} \zeta_n^j L_{\mathrm{rad}(n)}$ produces a $\mathbb{Q}$-linear functional $g : \mathbb{Q}(\zeta_n) \to \mathbb{Q}$ with $g(1) = 1$ and $|g(w)| \le 1/2$ for every $w \in \mu_n \setminus \{1\}$.

Since $\gcd(m_1, n) = 1$, $\mathbb{Q}(\zeta_m) \cong \mathbb{Q}(\zeta_{m_1}) \otimes_{\mathbb{Q}} \mathbb{Q}(\zeta_n)$ and $\mu_m = \mu_{m_1} \cdot \mu_n$. Define $H := h_1 \otimes g : \mathbb{Q}(\zeta_m) \to \mathbb{Q}$. For every $u \in \mu_{m_1}$ and $w \in \mu_n$:
- if $w = 1$, $H(u \cdot 1) = h_1(u) \le 1$, with equality if and only if $u \in S_{k_0}$;
- if $w \ne 1$, $|H(u \cdot w)| = |h_1(u)| \cdot |g(w)| \le 1 \cdot \frac{1}{2} = \frac{1}{2} < 1$.

**Step 3 (Preservation of face, relations, and non-normality).** Therefore $F_m := \{x \in C_m : H(x) = 1\}$ is a proper face of $C_m$ whose exact vertex set is $S_{k_0} \subset \mu_{k_0} \subset \mu_m$. By Corollary 9 of [BH06], $C_m \cap L_m = \mu_m \cup \{0\}$, and since $H(0) = 0 < 1$, we have $F_m \cap L_m = S_{k_0}$. Because the field inclusion $\mathbb{Q}(\zeta_{k_0}) \hookrightarrow \mathbb{Q}(\zeta_m)$ is $\mathbb{Q}$-linear and injective, the $\mathbb{Q}$-linear relations among $S_{k_0}$ in $\mathbb{Q}(\zeta_m)$ are identical to those in $\mathbb{Q}(\zeta_{k_0})$, namely the 1-dimensional line spanned by $a$. The same lattice point $\alpha \in h F_m \cap L_{k_0} \subset h F_m \cap L_m$ therefore has no decomposition as a sum of $h$ lattice points of $C_m$ by the identical argument of Theorem 2. $\square$

# Machine verification and exact $\mathbb{Q}(\zeta_m)$ ladder {#sec.verification}

To eliminate any possibility of arithmetic slips in the finite tables, octant boundary cases, rank elimination, or cyclotomic lifting, we provide two completely independent machine verifications in this repository.

## Standalone Lean 4 formalization {#sec.lean}

The directory `lean/` contains a self-contained Lean 4 (`v4.36.0`) formalization (`lean/EvenBeckHosten/Core.lean`, zero external dependencies, zero `sorry`) verified with `lake build && lake env lean AxiomCheck.lean` (0 errors, 0 warnings, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only). The Lean development covers the combinatorial core of the proof (the finite table identities, the 8-octant box relation, zero line sums, tightness and uniform margin, 1-dimensional rank uniqueness for all $a, b, c \in \mathbb{N}$, orthogonality, integrality, the Signed Lemma E decomposition obstruction, and the tensor-lift contraction bound). The CRT box-model equivalence connecting tables on $[P] \times [Q] \times [R]$ to $\mathbb{Q}(\zeta_{2PQR})$ and Beck and Hoşten's Corollary 9 ($C_m \cap L_m = \mu_m \cup \{0\}$) remain in the written paper (Sections 2 and 5). All 18 machine-checked theorems are listed in Table 2.

| Theorem in `EvenBeckHosten.Core` | Content verified |
|---|---|
| `A0_decomp` | Exact 3-axis decomposition $A_0 = B_U + B_V + B_W + q_{\mathrm{tot}}$. |
| `Y0_line_sums_zero` | All 1D line sums of $7 Y_0$ vanish on $[3] \times [5] \times [7]$. |
| `extenders_line_sums_zero` | All 1D line sums of $3 E_U$, $4 E_V$, $3 E_W$, and $3 z$ vanish. |
| `base_and_extenders_tight_margin` | Exact tightness and off-support bounds ($6/7$, $2/3$, $3/4$). |
| `potential_zero_on_TU` | Complement bipartite graph $G_{T_U}$ is connected over $\mathbb{Z}$. |
| `potential_zero_on_TV` | Complement bipartite graph $G_{T_V}$ is connected over $\mathbb{Z}$. |
| `potential_zero_on_TW` | Complement bipartite graph $G_{T_W}$ is connected over $\mathbb{Z}$. |
| `A0_rank_uniqueness` | 32-step triangular rank uniqueness on $[3] \times [5] \times [7]$. |
| `eight_octant_box_relation` | $A = \tilde{u} + \tilde{v} + \tilde{w}$ across all 8 octants. |
| `eight_octant_line_sums_zero` | All 1D line sums of $84 Y$ vanish for all odd $P, Q, R$. |
| `eight_octant_tight_and_margin` | Tightness $|84 Y| = 84$ iff $A \ne 0$, off-support $|84 Y| \le 72$. |
| `eight_octant_rank_uniqueness` | Unique box relation on $\mathrm{supp}(A)$ for all $P \ge 3, Q \ge 5, R \ge 7$. |
| `eight_octant_primitive_and_pm2` | Signed relation has entries $+1$ (primitive), $+2$, and $-2$. |
| `box_orthogonality_zero` | Exact orthogonality $\sum Y \cdot A = 0$ for any $Y \in K^\perp, A \in K$. |
| `eight_octant_signed_sum_zero` | Exact vanishing $\sum_S \sigma A = 0$ for all $a, b, c \in \mathbb{N}$. |
| `signed_lemma_e_integrality` | Integrality $\sum_{a_v \text{ odd}} v \in 2 L_{2k}$ (so $\alpha \in L_{2k}$). |
| `signed_lemma_e_obstruction` | Impossibility of nonnegative decomposition in Signed Lemma E. |
| `even_tensor_lift_strict_bound` | Strict contraction $|h_1 / (s-1)| < 1$ for all odd $s \ge 3$. |

## Exact zero-float $\mathbb{Q}(\zeta_m)$ verification ladder {#sec.ladder}

Independently of the CRT box model, `code/verify_even_universal.py` (pure integer and exact rational arithmetic via `sympy.polys.matrices.DomainMatrix` over $\mathbb{Q}$, zero floating-point operations) constructs the explicit cyclotomic polynomial $\Phi_m(x)$, evaluates the face functional $H$ on all $m$ roots of unity $\zeta_m^t \bmod \Phi_m(x)$, checks $H \le 1$ with exact tight set $S_{2k}$ and off-support maximum $6/7$, computes the exact $\mathbb{Q}$-rank of $S_{2k}$ in the power basis $\{1, \zeta_m, \dots, \zeta_m^{\varphi(m)-1}\}$, verifies $\mathrm{rank} = |S| - 1$, $\gcd(a) = 1$, $\sum a_v = 0$, opposite-sign even entries, and verifies $\alpha \in \mathbb{Z}[\zeta_m]$ with $H(\alpha) = h$. All 12/12 cases in Table 3 and Figure 3 pass (saved in `code/even_verification_results.json`).

| $m$ | Factorization | $\varphi(m)$ | $\lvert S \rvert$ | Rank | $h$ | $+2/-2$ | $\max_{S^c} Y$ | Kind |
|---:|---|---:|---:|---:|---:|---|---:|---|
| 210 | $2 \cdot 3 \cdot 5 \cdot 7$ | 48 | 31 | 30 | 14 | 1/2 | $6/7$ | 8-octant base |
| 330 | $2 \cdot 3 \cdot 5 \cdot 11$ | 80 | 47 | 46 | 22 | 1/2 | $6/7$ | 8-octant (axis 3) |
| 390 | $2 \cdot 3 \cdot 5 \cdot 13$ | 96 | 55 | 54 | 26 | 1/2 | $6/7$ | 8-octant (axis 3) |
| 462 | $2 \cdot 3 \cdot 7 \cdot 11$ | 120 | 59 | 58 | 28 | 1/2 | $6/7$ | 8-octant (axes 2, 3) |
| 770 | $2 \cdot 5 \cdot 7 \cdot 11$ | 240 | 95 | 94 | 44 | 3/4 | $6/7$ | 8-octant (3 axes) |
| 910 | $2 \cdot 5 \cdot 7 \cdot 13$ | 288 | 111 | 110 | 52 | 3/4 | $6/7$ | 8-octant (3 axes) |
| 2002 | $2 \cdot 7 \cdot 11 \cdot 13$ | 720 | 179 | 178 | 84 | 5/6 | $6/7$ | 8-octant ($P \ge 7$) |
| 420 | $2^2 \cdot 3 \cdot 5 \cdot 7$ | 96 | 31 | 30 | 14 | 1/2 | $6/7$ | Free-sum ($2^2$) |
| 630 | $2 \cdot 3^2 \cdot 5 \cdot 7$ | 144 | 31 | 30 | 14 | 1/2 | $6/7$ | Free-sum ($3^2$) |
| 1050 | $2 \cdot 3 \cdot 5^2 \cdot 7$ | 240 | 31 | 30 | 14 | 1/2 | $6/7$ | Free-sum ($5^2$) |
| 1260 | $2^2 \cdot 3^2 \cdot 5 \cdot 7$ | 288 | 31 | 30 | 14 | 1/2 | $6/7$ | Free-sum ($2^2 3^2$) |
| 2310 | $2 \cdot 3 \cdot 5 \cdot 7 \cdot 11$ | 480 | 31 | 30 | 14 | 1/2 | $6/7$ | Tensor (4 primes) |

Across all twelve rows of Table 3, the exact $\mathbb{Q}(\zeta_m)$ verifier confirms the predicted tight support size $|S|$, rank $|S| - 1$, witness degree $h$, signed even-entry multiplicities, and uniform off-support bound $6/7$. Figure 3 presents the complete classification diagram alongside this verification ladder.

![Complete characterization of normal cyclotomic polytopes across all positive integers and the 12/12 exact zero-float verification ladder.](figures/fig3_even_verification_ladder.pdf){width=98%}

Figure 3 summarizes both the complete classification of all cyclotomic polytopes $C_m$ ($m \ge 1$) and the verified ladder spanning direct 8-octant triples up to $C_{2002}$ ($\varphi = 720$), even and odd prime-power free-sum lifts ($2^2$, $3^2$, $5^2$, and $2^2 \cdot 3^2$), and the four-odd-prime tensor lift $C_{2310}$ ($\varphi = 480$). Every case hits the exact predicted values of $|S|$, rank, $h$, and uniform off-support bound $6/7$.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Matthias Beck and Serkan Hoşten, whose study of cyclotomic polytopes in *Cyclotomic polytopes and growth series of cyclotomic lattices* [BH06] introduced these polytopes, proved normality for at most two distinct odd prime factors, and motivated this work.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for exploration, formalization in Lean 4, figure generation, verification scripts, and manuscript drafting.

# References {#sec.refs .unnumbered}

- [BG09] W. Bruns and J. Gubeladze, *Polytopes, Rings, and K-Theory*, Springer Monographs in Mathematics, Springer, New York, 2009, doi:10.1007/b105283.
- [BH06] M. Beck and S. Hoşten, "Cyclotomic polytopes and growth series of cyclotomic lattices", *Math. Res. Lett.* 13 (2006), no. 4, 607 to 622, doi:10.48550/arXiv.math/0508136.
- [Per26a] M. Perreault, "Non-normal cyclotomic polytopes for odd $m$ with at least three distinct primes and $3 \mid m$ or $385 \mid m$", Zenodo preprint, 2026, doi:10.5281/zenodo.24940663.
- [Per26b] M. Perreault, "Non-normality of all odd cyclotomic polytopes with at least three distinct prime factors", Zenodo preprint, 2026, doi:10.5281/zenodo.24962130.

# Version history {#sec.version-history .unnumbered}

**Version 1.1 (19 December 2026).** Corrected the minimum value cited for the $C_{105}$ face functional of [Per26a] in the Introduction from $Y = -3$ to $\min Y = -2$, and updated the range noted for the uniform odd family of [Per26b] to $[-3.375, -2.5]$. Replaced "the Beck and Hosten normality problem" in the metadata and framing with "the normality question raised by Beck and Hosten in connection with Parker's conjecture". Clarified in the Abstract and Section 6.1 that the standalone Lean 4 development covers the combinatorial core (including 1-dimensional rank uniqueness for all $a, b, c \in \mathbb{N}$), while the CRT box-model equivalence and Beck and Hoşten's Corollary 9 remain in the written paper. Standardized page-1 front matter, added explanatory prose separating Tables 1 and 3 from Figures 1 and 3, and formatted reference DOIs for automated bibliography checks. No theorem, constant, or certificate changed.

**Version 1.0.1 (8 December 2026).** Added the Zenodo Concept DOI (`10.5281/zenodo.24963996`) to the manuscript, companion introduction, and metadata.

**Version 1.0 (8 December 2026).** Initial public release.
