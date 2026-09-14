import PermGroupBoolean.Q2nono.DanusQ2NonoConditional

/-!
# Published literature inputs for the final Q2nono theorem

This module is the only external boundary of the formalization. Each axiom is
an exact mathematical theorem from the cited literature; no project-owned
construction or compiler obligation is axiomatized.
-/

namespace BooleanQ2.PublishedLiterature

open DanusIntransitive DanusTransitive

/-- The strict subgroup-chain bound for symmetric groups.

Source: L. Babai, *On the length of subgroup chains in the symmetric group*,
Communications in Algebra 14(9), 1729–1736 (1986), DOI
`10.1080/00927878608823393`; used in the precise form stated in H. A.
Helfgott, arXiv:1804.03049, Lemma 4.5. -/
axiom helfgottBabaiSymmetricChainBound_published :
  HelfgottBabaiSymmetricChainBound

/-- Primitive relation-group classification away from the alternating boundary.

Source: F. Dalla Volta and J. Siemons, *Orbit equivalence and permutation
groups defined by unordered relations*, Journal of Algebraic Combinatorics 35,
547–564 (2012), Theorem 4.2 and the immediately preceding `L_ST ∪ L_OE`
lists, DOI `10.1007/s10801-011-0313-5`, arXiv:1010.3536.  The conclusion is
expressed on `Fin m` using an explicit same-ground conjugacy to one of the ten
listed actions. -/
axiom dallaVoltaSiemons_published : DallaVoltaSiemonsInput

/-- Final Q2nono theorem: every nontrivial Boolean-representable permutation
group has a Boolean representation in which every fixed row is moved by a
nonidentity group element. -/
theorem q2nono_theorem_final :
    PermGroupBoolean.Q2nono.Q2NonoConjecture :=
  DanusQ2NonoConditional.q2nono_of_literatureInputs
    helfgottBabaiSymmetricChainBound_published
    dallaVoltaSiemons_published

end BooleanQ2.PublishedLiterature
