# Great-circle arrangements (opg-3-colourability-of-arrangements-of-great-circles): notes, 29 Nov 2026

---

CHECKER + SCOUT: the Lean statement is faithful; no counterexample in 2752 random arrangements up to k = 80.

1. Statement check. I implemented OnCircle / IsVertex / IsArc literally (numerically: no vertex r on circle i with r = a p + b q, a, b > 0) and compared with the standard arrangement graph (consecutive intersection points around each circle) on 60 random simple arrangements, k = 3..7. Edge sets identical every time; k(k-1) vertices; 4-regular. The hypothesis (any three normals linearly independent) is exactly simplicity. No mistranslation found.

2. Experiments (SAT, CaDiCaL): random simple arrangements with Gaussian normals, 200 per k for k = 3..12, 40 per k for k = 13..30, 8 each for k = 40, 50, 60, 80: all 2752 are 3-colourable. (Random instances are weak evidence: a counterexample would be special.)

3. Literature (Nov 2026): still open. Verified for k <= 11 by Aichholzer, Aurenhammer and Krasser (cited in Chiu, Felsner, Scheucher, Schroder, Steiner, Vogtenhuber, Coloring circle arrangements: new 4-chromatic planar graphs, arXiv:2205.08181, which proves the triangle-saturated case and gives 4-chromatic examples for non-great and pseudocircle variants). Cahit, arXiv:math/0408363 claims a proof; it is not accepted. Equivalent form (Wagon): faces of every zonohedron are 3-colourable as a planar map.

---

DEAD END: antipodally symmetric colourings (reduction to the projective arrangement graph).

Idea: find c with c(-x) = c(x); this is a 3-colouring of the projective line-arrangement graph, which lifts to the sphere. It fails: SAT finds no such colouring for every random arrangement with k = 5 (60/60) and for 21/60 with k = 6 (no failures in samples for k = 3, 4 and 7..25).

Twisted version c(-x) = s(c(x)) with s a transposition of two colours (s must be an involution): fails for all k = 3 (in the octahedron each colour class is an antipodal pair), all k = 5, and some k = 6, 7.

So a proof cannot go through colourings with a fixed antipodal structure, at least not for small k.

---

PLAN (height sweep; reduces the difficulty to k cap vertices).

Pick a generic pole N (not on any circle, no two vertices at the same height) and order vertices by height h(v) = <v, N>. Along a great circle h is a sinusoid with one maximum and one minimum. On circle C call cap(C) the higher endpoint of the arc of C containing the maximum, and cup(C) the lower endpoint of the arc containing the minimum. Then every vertex of C other than cap(C) and cup(C) has exactly one lower neighbour on C; cap(C) has two; cup(C) has none.

Consequence: a vertex has at most 2 lower neighbours unless it is a cap of one of its circles, so at most k vertices have 3 or 4 lower neighbours, and greedy colouring in increasing height gets stuck only at caps. Experiment: greedy with smallest free colour gets stuck at about k/4 caps on average (k = 40: 9.7), succeeds fully in 37/40 random cases for k = 4 but 0/40 for k >= 20. So the whole difficulty is fixing the caps.

Open subgoals: (a) choose N so that the caps are harmless (e.g. N near a vertex makes two caps coincide); (b) colour caps first, then sweep; (c) Kempe-chain repair at each stuck cap along its circles.
Lean lemmas this needs: lemma cap_unique (one maximum of h on a great circle), lemma lower_nbr_count (exactly one lower neighbour on C off the cap and cup), lemma degenerate_greedy (an order in which every vertex has <= 2 earlier neighbours gives a 3-colouring).

---

DEAD END + LEAD: single Kempe swaps at the caps (continues the height-sweep PLAN note).

Sweep in increasing height, smallest free colour; at a stuck cap v try every colour pair (a, b) and every neighbour s of v coloured a, swap a and b on the (a, b)-component of s among coloured vertices, accept if a becomes free at v.

1. For a fixed random pole this is not enough: runs with an unrepairable cap were 4/30 (k = 6), 2/30 (k = 10), 5/30 (k = 15), 5/30 (k = 20), 9/30 (k = 30), 10/30 (k = 40), 11/30 (k = 60). One Kempe swap per cap fails, as in Kempe's 1879 argument for four colours.

2. But some pole always worked: for 125 random arrangements (25 each for k = 6, 10, 20, 30, 40) a pole with a complete sweep + repair was found within at most 4 random poles (mean 1.1 to 1.4).

Possible next step: find what distinguishes good poles (position of the caps relative to each other, e.g. caps pairwise far apart along the circles), and state that as a lemma. The sweep facts themselves are provable now and could be formalised first: one cap and one cup per circle, every other vertex has exactly one lower neighbour on each of its circles.

---

PLAN (new sharper conjecture, with exhaustive evidence for k = 7, 8): antipodally symmetric colourings exist for k >= 7.

Claim P: for every simple arrangement of k >= 7 great circles there is a proper 3-colouring with c(-x) = c(x). Equivalently, the arrangement graph of every simple arrangement of k >= 7 lines in the projective plane (wrap-around edges included) is 3-colourable. P lifts to the sphere, so P implies the conjecture for k >= 7. The conjecture is already verified for k <= 11, so P for k >= 12 would suffice.

P is false for k = 5 and 6: the unique simple 5-line arrangement (diagonals of a regular pentagon) needs 4 colours, as noted in Eppstein's Geometry Junkyard page on line-arrangement colouring, and 2 of the 4 simple 6-line types need 4 colours.

Exhaustive check (SAT, CaDiCaL), types told apart by graph isomorphism of the projective arrangement graph. Random sampling recovered all simple projective line arrangement types of each size, matching the known counts 1, 4, 11, 135 for k = 5, 6, 7, 8:
- k = 5: 1 type, not 3-colourable;
- k = 6: 4 types, 2 not 3-colourable;
- k = 7: all 11 types 3-colourable;
- k = 8: all 135 types 3-colourable.
Random samples for k = 9..15 (1,920 arrangements) and regular n-gon side arrangements (n = 7..13): no failure.

Why this may be easier: the projective graph is the plane line-arrangement graph (greedy 3-colourable by an x-sweep, each vertex has <= 2 left neighbours) plus one wrap edge per line joining its two extreme vertices. Only the k right-extreme vertices get a third earlier neighbour. Next step: a parity or flexibility argument showing that for k >= 7 the sweep can be arranged so the k wrap constraints hold.
