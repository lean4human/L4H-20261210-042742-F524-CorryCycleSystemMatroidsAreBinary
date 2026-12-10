# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Corry et al.’s Conjecture 6.2 on binary matroids and cycle systems

## Original statement

    Every finite matroid that admits a cycle system is binary.

## Source or original work

    Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson, and Lixing Yi. Cycle Systems, Coparking Functions, and h-Vectors of Matroids. arXiv:2509.11460v1, 14 September 2025. DOI 10.48550/arXiv.2509.11460. §6.1, Conjecture 6.2, p. 22 (printed and PDF page). Matroids, corank and cycles are defined in §2.1, pp. 5–6. Unique unions and cycle systems are defined in §3, Definitions 3.1 and 3.3, pp. 7–8. Anton Dochtermann, Evan Huang, Kai Mawhinney, Suho Oh, and Yuchen Xu proved the full conjecture in Matroids with Cycle Systems Are Regular, arXiv:2609.13361v1 (11 September 2026), §4, Theorem 4.3, p. 14 (printed and PDF page).

## Definitions and assumptions

    Let $M$ be a matroid on a finite ground set $E$ with rank $r(M)$. A circuit is an inclusion-minimal dependent subset of $E$, and a cycle is a union of circuits. A cycle system is a set $\mathcal C$ of $|E|-r(M)$ cycles such that, for every nonempty subfamily $\mathcal S\subseteq\mathcal C$, its unique union is dependent in $M$. The unique union consists of the elements of $E$ that belong to exactly one member of $\mathcal S$. A matroid is binary if there are a nonnegative integer $d$ and vectors $v_e\in\mathbb F_2^d$ indexed by $e\in E$ such that, for every $I\subseteq E$, $I$ is independent in $M$ if and only if the family $(v_e)_{e\in I}$ is linearly independent over $\mathbb F_2$.
