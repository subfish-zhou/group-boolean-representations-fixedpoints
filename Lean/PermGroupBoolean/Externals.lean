/-
# PermGroupBoolean.Externals

Umbrella file re-exporting the five external published-literature
axioms used across Q2nono / Q2fpf.

## Axiom census (7 real axioms)

External classification / structural theorems (5):

1. `DMH.DMH_primitive_trichotomy_axiom` — Devillers–Morgan–Harper (2019)
   + Seress (1997)
2. `Babai.Babai_DRR_axiom` — Babai (1980, Period. Math. Hungar. 11,
   Thm 2.1)
3. `GK.GK_primitive_bool_relation_dichotomy_axiom` — Grech–Kisielewicz
   (2019, arXiv:1907.06549v3) + Dalla Volta–Siemons (2012)
4. `Whitney.Whitney_line_graph_axiom` — Whitney (1932, Amer. J. Math. 54)

Sage/nauty side-computation tables (3):

5. `DMH.DMH_exception_list_B2_routing_axiom` — 43 published DMH
   exceptions have B2 routing certificates
6. `GK.GK_exception_list_B2_routing_axiom` — published GK exceptions
   have B2 routing certificates
7. `Mathieu.Mathieu_tail_B2_routing_axiom` — Witt/Steiner Mathieu tail
   `M11`, `M12`, `M22` have B2 routing certificates

Each axiom cites a published source or a documented Sage/nauty side
table. Q2nono and Q2fpf discharge every downstream obligation to one
of these seven axioms so that the internal consumer files can
maintain **zero project axioms and zero sorry** inside `Q2nono/` and
`Q2fpf/`.
-/

import PermGroupBoolean.Externals.DMH
import PermGroupBoolean.Externals.Babai
import PermGroupBoolean.Externals.GK
import PermGroupBoolean.Externals.Mathieu
import PermGroupBoolean.Externals.Whitney
import PermGroupBoolean.Externals.QCert
