# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ku's Conjecture 5.6 on maximum density in ordinary hypercubes

## Original statement

    For every integer $k\ge 2$ and every positive integer dimension $d$, the maximum density of a saturated configuration for monochromatic $k$-in-a-row on the ordinary board $[k]^d$ is conjectured to satisfy $D(k,[k]^d)=1-\frac{2}{k}$.

## Source or original work

    Kuo-Han Ku, Monochromatic k in a row, arXiv:2606.12880v1 (11 June 2026). §5.1.2, Conjecture 5.6, printed and PDF p. 21.

## Definitions and assumptions

    Write $B=[k]^d=\{1,\ldots,k\}^d$. A full $k$-line is $\{p+tv: t=0,\ldots,k-1\}\subseteq B$, with $p\in B$ and $v\in\{-1,0,1\}^d\setminus\{0\}$, using integer coordinates. A near $k$-line is any $(k-1)$-element subset of a full $k$-line. A configuration $S\subseteq B$ contains no such subset, so every full line has at least two points outside $S$. A configuration is saturated if it is maximal under inclusion. If $\mathcal S_k(B)$ is the family of saturated configurations, then $D(k,B)=\max_{S\in\mathcal S_k(B)}\frac{|S|}{k^d}$.
