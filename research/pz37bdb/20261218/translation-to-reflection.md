# PZ37BDB research note · 2026-12-18 JST

## Scope and evidence

The source snapshot for the following checks is BCZ R2, commit
`5faf43fc68e43be19b40b9c45748b9bef4dab747`. The finite audit can be
replayed with `python3 check_orientation.py`. Its standard and optimized
Python outputs agree with `orientation.json`. The proposed infinite-volume
steps below have no Lean certification in this note.

## Orientation of links and faces

Use a signed permutation S with S e_i = s_i e_{p(i)}. A stored positive
edge (x,i) maps to the stored edge (Sx + b_i, p(i)), where b_i is zero
if s_i is positive and is -e_{p(i)} otherwise. A negatively oriented image
also inverts the group letter. A square in directions i < j maps to a
positive representative based at Sx + b_i + b_j with its target directions
sorted. The oriented word starts at Sx. Its orientation sign is
s_i s_j times the sign of p(j)-p(i).

The test follows the four letters of `p4Q2PZ37AYE_holonomy` and
`p4Q2PZ37BCO_face`. At base point zero, it checks the endpoints and inverse
map of each letter, and compares the complete word with the predicted
cyclic rotation or a rotation of the inverse word. The 384 signed
permutations and six coordinate planes give 2,304 words. Each orientation
occurs 1,152 times. Removing either the base correction or the inversion
from a reflected time link fails the corresponding endpoint check.

The first Lean obligations are the vertex and edge inverse maps for all
integer base points, the eight word identities, and invariance of the
Wilson energy under cyclic rotation and inversion. Use
`p4Q2PZ37AYE_incident_mem` for the incident set and the structure of
`p4Q2PZ37BCX_action`, `p4Q2PZ37BCX_haar` and `p4Q2PZ37BCX_finite` for
transport of the finite specification. Inverting a link also requires
Haar invariance under inversion. Preserve the boundary configuration under
the full signed transformation. Verify infinite-volume invariance by
`p4Q2PZ37BCE_static` on a common exhausting sequence, or by
`p4Q2PZ37BCE_identify` after proving kernel invariance.

## A route from periodic reflection to the BCZ measure

Here is a separate candidate argument to avoid assuming that an arbitrary
periodic weak subsequence contains even side lengths. Let nu_k denote the
periodic pushforward `p4Q2PZ37AYA_push (k+1) beta`. Fix a continuous
F-local f with |f| bounded by M, q = 72 |beta|, and |beta| ≤ 1/6912.

1. Take D = Ball F d and apply `p4Q2PZ37AYG_eventual_identity` with
   exterior support empty and exterior test 1. For fixed d and all
   sufficiently large k, the integral of f under nu_k equals that of
   its D-conditional average. The locality definitions in AXY and AZE
   have identical pointwise clauses. Use `p4Q2PZ37AYY_single_expectation`
   to identify the AYF average with the integral against the single
   kernel at each boundary condition.
2. `p4Q2PZ37BBS_uniform` bounds the difference between this average and
   a scalar x by 2 M |F| q^(d+1)/(1-q), for every boundary condition.
   Integrate the bound under nu_k and separately under the BCZ measure.
   For BCZ use `p4Q2PZ37BBZ_invariant` and the kernel-invariance conjunct.
   The triangle inequality gives an eventual bound
   4 M |F| q^(d+1)/(1-q) on the difference of the two expectations.
   Use `p4Q2PZ37BBS_vanish` to choose d first, then k. This would cover
   in particular k = 2H+1, hence side length 2(H+1).
3. For 0 ≤ beta ≤ 1/6912, identify the finite AYA tilted law with
   the exact normalized periodic Wilson system used in
   `periodicHypercubicSpecialUnitaryWilsonSystem_gibbs_reflection_measurePreserving`
   and `periodicHypercubicEvenBoundaryPositiveWilsonGibbs_reflectionPositive_boundedMeasurable`.
   Match the action, Haar normalization, time axis 0 and positive test
   domain. Check absence of wraparound for each fixed finite positive
   support and its reflected support. Retain the fixed spatial boundary
   links. Prove that reduction carries the reflected product of the
   infinite cylinder to the literal finite observable. Only then apply
   Step 2 to that product and pass nonnegativity to the limit.
4. This is site reflection. Link reflection has different fixed data.
   For transfer, prove invariance of the null space and boundedness of
   positive-time shifts in the OS seminorm before taking the quotient
   and completion. Establish an independent positive OS norm for a
   vacuum-orthogonal vector. The nonzero ordinary L² vector in BCU
   does not settle this. BCZ heat-bath time remains auxiliary.

The finite word test establishes none of those measure or operator claims.
No area law, Hamiltonian gap, weak-coupling or continuum conclusion follows.
