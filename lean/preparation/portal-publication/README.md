# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum internal arc count of a generalized DDMOG ornament (Question 1.11)

## Original statement

    For each pair of positive integers $s,k$, determine the fewest internal arcs of a generalized $s$-node ornament on $k$ vertices. Prove that no such ornament exists for $k<4$. For $k\ge 4$, prove that the minimum is $4$ for $s=1$, $3$ for $(s,k)=(2,4)$, $2$ for $s=2$ and $k\ge 5$, and $0$ for $s\ge 3$. Each asserted minimum must be attained and be a lower bound for every feasible attachment.

## Source or original work

    Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher (2026), Questions of minimality for DDMOGs and cycle ornaments, arXiv:2611.10196v1. Question 1.11, p. 4, in the generalized attachment setting of §4, Definition 4.1 and equation (7), p. 16.

## Definitions and assumptions

    All graphs are finite orientations of simple graphs. The base has arbitrary order $n$ and carries a given difference distance magic (DDM) labeling by $1,\ldots,n$. The ornament has $k$ vertices and is labeled bijectively by $n+1,\ldots,n+k$. Use the generalized attachment of Definition 4.1. Preserve both internal arc sets and both labelings, and choose any set of directed arcs between the two vertex sets that makes the joined graph an orientation and the combined labeling DDM. A DDM labeling has zero weight at every vertex, where the weight is the incoming neighbor label sum minus the outgoing neighbor label sum. Exactly $s$ distinct base vertices must be incident to cross arcs. Isolated vertices are allowed. Count only arcs with both ends in the ornament.
