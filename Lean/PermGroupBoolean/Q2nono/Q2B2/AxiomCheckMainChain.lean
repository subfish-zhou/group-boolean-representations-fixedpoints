/-
# AxiomCheckMainChain — targeted axiom cone for main-theorem dependency chain.

Prints the axiom cones for the 5-way branch projectors + the two terminal
capstones (`stronger_no_no_from_transport_closure`, `concrete_yields_cut`),
plus `B2_reserveCover1_main`. This surfaces which external axioms are actually
loaded by the main chain.
-/
import PermGroupBoolean.Q2nono.Q2B2.A06_LocalFactor
import PermGroupBoolean.Q2nono.Q2B2.Integration
import PermGroupBoolean.Q2nono.Q2B2.A35_Classification5Way
import PermGroupBoolean.Q2nono.Q2B2.A47_V4MatchingBlockWitness
import PermGroupBoolean.Q2nono.Q2B2.A49_ConcreteV4MatchingBlock
import PermGroupBoolean.Q2nono.Q2B2.A56_ConcreteStrongerNoNoEndToEnd

open PermGroupBoolean.Q2nono.Q2B2

-- Main-theorem entry points
#print axioms B2_reserveCover1_of_localNormalForm
#print axioms B2_reserveCover1_of_classification
#print axioms B2_reserveCover1_main

-- 5-way branch projectors: WHAT actually enters via each classification branch
#print axioms LocalFactor_NaturalOrGK.projects
#print axioms LocalFactor_AffineExceptions.projects
#print axioms LocalFactor_RegularOrDRR.projects
#print axioms LocalFactor_ProductOrDiagonal.projects
#print axioms LocalFactor_MatchingTriangle.projects

-- Concrete stronger-no-no terminal capstones (A47/A49/A56 chain)
#print axioms V4MatchingBlockData.cutsToG
#print axioms V4MatchingBlockData.toWitness
#print axioms V4MatchingBlockData.yields_cut
#print axioms ConcreteV4MatchingBlock.concrete_yields_cut
#print axioms ConcreteStrongerNoNoEndToEnd.stronger_no_no_from_transport_closure
#print axioms ConcreteStrongerNoNoEndToEnd.transport_noFixed
#print axioms ConcreteStrongerNoNoEndToEnd.transport_noSelector
