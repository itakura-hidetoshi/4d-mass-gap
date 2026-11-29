# ASN R1A failure / R2A notation and monotonicity repair — TEST_REQUIRED

R1A #46208264067 job 141176110086; direct Lean 45.831s, exit 1, 30 diagnostics, MCP not called. Candidate blob 9fb2b5e6b679e48a628947f6587b1f97d4c1b5bc, SHA256 0385feca4114f785b3f4cdaad8e45dab8c62593d4c84f5637d9dbd96a5318405. Six public printed axiom lists standard-only (gaugeDifferences, rawFactor, rawSpan, raw_finite, raw_le_count, rawGaugeDifferences), eight contain sorryAx, five declarations missing. Exact ASM base 49b1cc22431fa61ab541cc35e5544a7c2aa5b2a6; canonical relay #46208023024 SUCCESS, 11668 jobs up to date, receipt artifact 15288353975. Candidate artifacts: [{"id":15288683060,"name":"warm-lean-reusable-evidence","expired":false}].

Three directly observed causes: (1) local X notation quotation contains unsupported coeSortNotation; remove notation and inline the literal subtype at all five uses, matching ASH's certified type, no quotPrecheck suppression. (2) inherited F notation for ZMod 2 collides with abstract type binder F, causing parser failures; remove unused F and Pat notations. (3) add_le_add_right in pinned API adds on the left, while goal adds gauge discount on right; use add_le_add hc le_rfl, which has the required two-argument monotonicity. Most other diagnostics are downstream of the failed types or missing declarations; further proof errors may become visible only after these repairs. Full candidate, actual ASH and ARZ proof structures and prior pinned API signatures inspected. Public mathematical statements preserved, no imports/assumptions/heartbeat/lint policy changes. R1A retained, excluded from new pack. R2A requires fresh direct Lean and real MCP before independent CI.

Exact diagnostic lines:
2026-11-29T00:53:49.4674059Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:103:64: error: no macro or `[quot_precheck]` instance for syntax kind `coeSortNotation` found
2026-11-29T00:53:49.4678093Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:106:6: error: unexpected token 'F'; expected '}'
2026-11-29T00:53:49.4679320Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:112:6: error: unexpected token 'F'; expected '}'
2026-11-29T00:53:49.4681632Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:128:51: error: elaboration function for `_private.codeai_candidates.WarmV1.ASN.R1A.Candidate.0.MGAP4D.MathlibAnalytic.termX` has not been implemented
2026-11-29T00:53:49.4684575Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:134:9: error(lean.unknownIdentifier): Unknown identifier `p4Q2PZ37ASN_adjointAux`
2026-11-29T00:53:49.4685939Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:140:8: error: declaration uses `sorry`
2026-11-29T00:53:49.4687800Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:149:9: error: elaboration function for `_private.codeai_candidates.WarmV1.ASN.R1A.Candidate.0.MGAP4D.MathlibAnalytic.termX` has not been implemented
2026-11-29T00:53:49.4690304Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:164:9: error(lean.unknownIdentifier): Unknown identifier `p4Q2PZ37ASN_adjointAux_gauge`
2026-11-29T00:53:49.4691706Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:169:8: error: declaration uses `sorry`
2026-11-29T00:53:49.4693084Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:181:10: error: typeclass instance problem is stuck
2026-11-29T00:53:49.4732757Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:213:24: error: elaboration function for `_private.codeai_candidates.WarmV1.ASN.R1A.Candidate.0.MGAP4D.MathlibAnalytic.termX` has not been implemented
2026-11-29T00:53:49.4734101Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:219:6: error: unexpected token 'F'; expected '}'
2026-11-29T00:53:49.4734746Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:228:2: error: this tactic is never executed
2026-11-29T00:53:49.4736204Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:229:2: error: this tactic is never executed
2026-11-29T00:53:49.4737357Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:251:2: error: this tactic is never executed
2026-11-29T00:53:49.4738513Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:252:2: error: this tactic is never executed
2026-11-29T00:53:49.4739631Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:253:2: error: this tactic is never executed
2026-11-29T00:53:49.4740756Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:254:2: error: this tactic is never executed
2026-11-29T00:53:49.4741867Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:261:2: error: this tactic is never executed
2026-11-29T00:53:49.4743445Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:262:2: error: this tactic is never executed
2026-11-29T00:53:49.4744565Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:263:2: error: this tactic is never executed
2026-11-29T00:53:49.4745670Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:264:2: error: this tactic is never executed
2026-11-29T00:53:49.4746962Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:271:37: error(lean.unknownIdentifier): Unknown identifier `p4Q2PZ37ASN_rawDifferences_le_ker`
2026-11-29T00:53:49.4747703Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:269:39: error: unsolved goals
2026-11-29T00:53:49.4750437Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:295:51: error: Type mismatch
2026-11-29T00:53:49.4756422Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:306:14: error(lean.unknownIdentifier): Unknown constant `MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_project_gauge`
2026-11-29T00:53:49.4759508Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:309:14: error(lean.unknownIdentifier): Unknown constant `MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_differences_le_ker`
2026-11-29T00:53:49.4764711Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:315:14: error(lean.unknownIdentifier): Unknown constant `MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_range_eq`
2026-11-29T00:53:49.4766811Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:317:14: error(lean.unknownIdentifier): Unknown constant `MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_rawDifferences_le_ker`
2026-11-29T00:53:49.4767887Z codeai_candidates/WarmV1/ASN/R1A/Candidate.lean:318:14: error(lean.unknownIdentifier): Unknown constant `MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_rank_nullity`
