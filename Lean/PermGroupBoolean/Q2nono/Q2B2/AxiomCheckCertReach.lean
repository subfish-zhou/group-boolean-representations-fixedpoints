/-
# AxiomCheckCertReach — checks which theorems reach Certificates axioms.

Prints axiom cones for theorems that could reach Certificates axioms. If Cert.*
enter the main chain anywhere, cones will list them.
-/
import PermGroupBoolean.Q2nono.Q2B2

open PermGroupBoolean.Q2nono.Q2B2

-- Explicit test: A49 concrete cut-side witness — must be standard-only.
#print axioms ConcreteV4MatchingBlock.concrete_yields_cut
#print axioms ConcreteV4MatchingBlock.concrete_cutsToG
#print axioms ConcreteV4MatchingBlock.blockData
#print axioms ConcreteV4MatchingBlock.blockLocalData

-- Explicit test: A56 end-to-end capstone.
#print axioms ConcreteStrongerNoNoEndToEnd.stronger_no_no_from_transport_closure

-- The Cert.* axiom/theorem reach checks (namespaced
-- PermGroupBoolean.Q2nono.Q2B2.Cert.*).  The former borderline routed
-- declarations are now conditional theorems.  Round 53c also makes
-- `DMH_exception_list_B2_external` theorem-level.  Round 54b does the same for
-- `GK_exception_B2_external` and demotes `GK_primitive_bool_relation_dichotomy`
-- to theorem-level from an explicit hypothesis; remaining external declarations
-- may be either actual axiom constants or explicit theorem-hypothesis wrappers.
-- Round 53a
-- makes the smaller-Mathieu tail membership theorem concrete as a finite tag,
-- so `Mathieu_tail_B2_external` should no longer print itself as an axiom.
-- Round 54a demotes `Cert.Babai_DRR` to theorem-level from an explicit
-- `Cert.BabaiDRRHypothesis`, so it should not print itself as an axiom either.
-- Round 55a demotes `Cert.DMH_primitive_trichotomy` to theorem-level from an
-- explicit `Cert.DMHPrimitiveTrichotomyHypothesis`, so it should not print
-- itself as an axiom either.
-- Round 55b demotes `Cert.Whitney_line_graph` to theorem-level from an explicit
-- `Cert.WhitneyLineGraphHypothesis`, so it should not print itself as an axiom
-- either.
#print axioms Cert.Q8_exception_cert
#print axioms Cert.C2_3_exception_cert
#print axioms Cert.C3_2_exception_cert
#print axioms Cert.C2_4_exception_cert_pending
#print axioms Cert.affineA6_exactSubsetCertificate
#print axioms Cert.affineA7_exactSubsetCertificate
#print axioms Cert.DMH_primitive_trichotomy
#print axioms Cert.DMH_exception_list_B2_external
#print axioms Cert.DMH_exception_list_B2_routed
#print axioms Cert.Babai_DRR
#print axioms Cert.GK_primitive_bool_relation_dichotomy
#print axioms Cert.GK_exception_B2_external
#print axioms Cert.GK_exception_B2_routed
#print axioms Cert.MathieuM24_concrete
#print axioms Cert.MathieuM23_concrete
#print axioms Cert.MathieuM22_concrete
#print axioms Cert.MathieuM12_concrete
#print axioms Cert.MathieuM11_concrete
#print axioms Cert.MathieuM24
#print axioms Cert.MathieuM23
#print axioms Cert.MathieuM22
#print axioms Cert.MathieuM12
#print axioms Cert.MathieuM11
#print axioms Cert.Witt24_block_sizes
#print axioms Cert.Witt23_block_sizes
#print axioms Cert.Witt22_block_sizes
#print axioms Cert.Mathieu_tail_B2_external
#print axioms Cert.Mathieu_tail_B2_certificates
#print axioms Cert.Whitney_line_graph
