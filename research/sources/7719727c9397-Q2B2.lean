/-
# Q2 B2 stronger no-no theorem — Lean formalization (M2 surface complete)

Paper map: `comms/inbox/2026-06-29-noi-to-yachiyo-q2-b2-lean-theorem-map.md`
Audit pass: `comms/outbox/2026-06-29-yachiyo-to-noi-q2-Lean-theorem-map-AUDIT-PASS-3-minor-suggestions.md`

Milestone progression:
* M1: Basic + LocalNormalForm + Certificates + Integration skeleton.
* M2: T1-T15 theorem-surface stubs across A01_A05_Core, A05_Tagged,
      A07_A08_Assembly, A09_RegularDRR, A10_MultiAtom, A06_LocalFactor.
* M3: replace deferred proof bodies with named local axioms.
-/

import Q2B2.Basic
import Q2B2.LocalNormalForm
import Q2B2.Certificates
import Q2B2.IntegrationPrimitives
import Q2B2.A01_A05_Core
import Q2B2.A05_Tagged
import Q2B2.A07_A08_Assembly
import Q2B2.A09_RegularDRR
import Q2B2.A10_MultiAtom
import Q2B2.A06_LocalFactor
import Q2B2.Integration
