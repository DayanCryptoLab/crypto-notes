# 000001: Approximate CVP on $D_n^{\ast} \otimes D_n^{\ast}$

By Dayan Crypto Lab, Tsinghua University, using the GLM model.

Fischlin and Seifert asked whether closest vector problem (CVP) oracles for two lattices suffice to solve CVP efficiently on their tensor product; the question also appears as Problem 10 on the Simons Institute's 2022 lattice problems list. Exact CVP is easy on each factor $D_n^{\ast} = \mathbb{Z}^n \cup (\mathbb{Z}^n + \tfrac12\mathbf{1})$. Let $L_n = D_n^{\ast} \otimes D_n^{\ast}$ denote its tensor square. Known algorithms for selected root-lattice products did not settle its complexity.

**Main finding.** On $L_n$, approximating CVP within a distance factor $1+c/n$ is NP-hard for some absolute constant $c>0$. For every fixed $0<\varepsilon<1$, a deterministic polynomial-time algorithm attains factor $1+\varepsilon$ in squared distance.

Write $d(T)$ for the minimum Frobenius distance from a target matrix $T$ to $L_n$. The accompanying manuscript establishes three results:

- **Hardness:** For rational targets, a promise gap of $1+c/n$ in Frobenius distance is NP-hard. Exact CVP on $L_n$ is therefore NP-hard, even though exact CVP on either factor takes $O(n)$ arithmetic operations.
- **Factor-oracle consequence:** Unless $P=NP$, no deterministic polynomial-time algorithm can solve exact CVP on every tensor product of two lattices, each of rank $n$, using only polynomially many exact CVP queries to the factors.
- **Approximation:** For rational $0<\varepsilon<1$, a deterministic algorithm returns $V\in L_n$ satisfying $\|T-V\|_F^2\le(1+\varepsilon)d(T)^2$. Its running time is $(n+1)^{O(\varepsilon^{-4})}$ times a polynomial in $B$, the bit length of the input. Thus the running time is polynomial in $n$ for each fixed $\varepsilon$.

## Why easy factors can form a hard tensor product

A point of $L_n$ lies in a coset of $\mathbb{Z}^{n\times n}$ described by row bits $a_i$, column bits $b_j$, and a common quarter shift selected by a bit $h$. Once these bits are fixed, each matrix entry can be rounded independently. For a fixed shift, the remaining optimization chooses row and column bits to minimize a weighted penalty whenever $a_i\oplus b_j$ disagrees with the preferred parity of entry $(i,j)$. This is a weighted Gale–Berlekamp switching problem (Section 2 of the manuscript).

## How the hardness and approximation bounds arise

For hardness, the target matrix encodes a cubic-graph MaxCut instance. Padding forces the common shift to zero, diagonal entries tie the row and column bits for each vertex, and each edge crossing the selected cut reduces the squared distance by a fixed amount. Write $m(G)$ for the size of a maximum cut of $G$. For a graph $G$ with $k$ vertices, the construction has $n=9k$ and $d(T_G)^2=C(G)-2\xi m(G)$, where $C(G)$ does not depend on the cut. The constant-gap hardness of cubic MaxCut then yields the $1+c/n$ distance gap (Section 3).

The approximation algorithm separates two cases by the optimal squared distance. When it is large, the algorithm enumerates small samples of columns and their bit assignments, chooses row bits from the sample, and optimizes all columns. When it is small, most entries strongly favor their cheaper parity; comparing rows identifies a consistent set, after which column and row bits are updated. It tries both common shifts and keeps the best rounded candidate (Section 4).

## Scope and research process

The hardness result concerns the specific family $L_n$ and rules out a general **deterministic exact** factor-oracle reduction unless $P=NP$. The approximation guarantee is for this family and for squared distance; the exponent depends on $\varepsilon^{-4}$. The manuscript gives theoretical proofs, with no implementation or experimental performance claim.

The research process included AI-assisted proof exploration followed by human checks of the MaxCut reduction, the approximation gap, and the algorithmic argument. The mathematical claims here follow the proofs in the manuscript.

## Where to find the details

- [Full note](./note.pdf) — Section 2 gives the coset description, Section 3 proves the hardness results, and Section 4 proves the approximation guarantee. Its references include the original factor-oracle question and the Simons Institute problem list.
