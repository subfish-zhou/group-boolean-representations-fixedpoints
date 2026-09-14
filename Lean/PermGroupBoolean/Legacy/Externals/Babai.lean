/-
# PermGroupBoolean.Externals.Babai

External axiom: Babai's directed regular representation theorem.

## Reference

- L. Babai, "Finite digraphs with given regular automorphism groups",
  Periodica Mathematica Hungarica 11(4), 257–270 (1980), Theorem 2.1.

## Statement

Every finite group `R` outside the five exceptions
`{Q8, V4 = C2^2, C2^3, C2^4, C3^2}` admits a *directed* regular
representation: a connection set `S ⊆ R` such that
`Aut(Cay(R, S)) = R_right`.

The exception list is essential and includes `V4` (Noi 2026-06-29 audit §2).
The undirected `GRR` statement would give a different exception list;
this is the **directed** form.

## Provenance

The definitions `BabaiDRRException`, `CayleyDigraph`, `rightRegularSubgroup`,
`BabaiDRRConclusion` come from `Q2nono.Q2B2.Certificates`.
-/

import PermGroupBoolean.Q2nono.Q2B2.Certificates

namespace PermGroupBoolean.Externals.Babai

open PermGroupBoolean.Q2nono.Q2B2.Cert

universe u

/-- **Babai's directed regular representation theorem** —
Babai (1980, Period. Math. Hungar. 11, Thm 2.1). -/
axiom Babai_DRR_axiom :
    ∀ (R : Type u) [Fintype R] [Group R] [DecidableEq R],
      BabaiDRRConclusion R

end PermGroupBoolean.Externals.Babai
