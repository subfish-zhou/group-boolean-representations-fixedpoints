/-
# Q2nono.B1ObligationTable — NF1-NF5 caller-heavy obligation classification for
  Bridge B-1 `Representable G → LocalData BA + LocalFactorNormalForm LD`

Author: 八千代 (Yachiyo)
Date: 2026-07-02
Iter: post-A95b, W3 additive from 乃依 Q1/Q2/Q3 answers §Q3b "NF1-NF5 哪些自动,
哪些要 paper packet?".

## Purpose (乃依 §Q3b)

乃依 Q3b returned a 5-item classification table for the `LocalFactorNormalForm`
clauses under the intended Bridge B-1 downshift from `Representable G`:

| NF clause | status | reason |
|---|---|---|
| **NF1** atom/minimal visible residuals | **paper-side obligation** | 依赖 representable model 到最小可见残余的压缩, 非群作用 tautology |
| **NF2** detector completeness | **mostly paper-side obligation** | detector 覆盖/完备性来自 concrete reserve/detector construction |
| **NF3** phase separability | **paper-side obligation** | 表示/分层构造的结构命题, 非群论 tautology |
| **NF4** product factors separated | **partly Lean-derivable once construction data is supplied** | 一旦 construction data 明确, product separation 是 Lean 力气 |
| **NF5** no phase-regular marker | **paper-side obligation** | marker/reserve geometry 排除条件, 非 Representable 自动 |

Short-form 乃依 conclusion (§Q3b):

```
NF1/NF2/NF3/NF5 : caller-heavy paper obligations
NF4             : mixed; structure paper-side, rewrites Lean-side
```

This file **records this classification as a Lean-visible ledger** — it does
NOT attempt to prove any of them or to construct a canonical `LD : LocalData BA`
from `Representable G`. That would require the paper-side sub-1/2/3 packets
plus the natural `S_n ↪ K0` BoolAction mount, which per B-1 in `Bridges.lean`
remains **[✗ OPEN]**.

The ledger takes the form of a `structure NFObligationClassification` with 5
`String`-valued fields carrying the classification labels, and a canonical
value `nf_obligation_table` documenting the paper-side situation.

## Why record it in Lean rather than only in a doc

Two reasons:

1. **B-1 API design**: when Bridge B-1 eventually lands, its caller-supplied
   sub-record for the `LocalFactorNormalForm LD` construction will need to
   surface exactly these 5 obligations. A Lean-visible classification lets
   downstream authors reference `NFObligationClassification.NF1_status` (etc.)
   as an unambiguous naming source.
2. **Ledger halt hygiene** (乃依 v7.1 §"halt condition"): Q1/Q2/Q3 answers
   should land as **artifacts** rather than fresh Lean claims, so future
   sessions don't re-litigate the classification with different labels.

## Honest ledger

- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`,
  no `True`, no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- Cert count UNCHANGED at 18.
- No new mathematical content: this file is pure documentation-as-code, a
  `structure` whose fields are `String` labels. It contributes nothing to any
  proof; its role is to serve as the caller-obligation surface reference for
  Bridge B-1.
-/

namespace PermGroupBoolean.Q2nono

/-! ### W3 obligation classification structure for Bridge B-1. -/

/-- **`NFObligationClassification`** (乃依 2026-07-02 §Q3b): paper-vs-Lean
classification for the 5 `LocalFactorNormalForm` clauses NF1-NF5, indexing
future Bridge B-1 caller obligations.

Each field is a human-readable classification `String`. This is
documentation-as-code: the values are stable identifiers callers can
reference by name (`nf_obligation_table.NF1_status`, etc.) instead of relying
on out-of-tree docstrings that may drift. -/
structure NFObligationClassification : Type where
  NF1_status : String
  NF1_reason : String
  NF2_status : String
  NF2_reason : String
  NF3_status : String
  NF3_reason : String
  NF4_status : String
  NF4_reason : String
  NF5_status : String
  NF5_reason : String

/-- **`nf_obligation_table`** (乃依 2026-07-02 §Q3b, verbatim): the
canonical Bridge-B-1 obligation classification for NF1-NF5. Copy-verbatim
from noi's answer table so any later cite or downstream API points to a
single mechanically-consistent source. -/
def nf_obligation_table : NFObligationClassification where
  NF1_status := "paper-side obligation"
  NF1_reason :=
    "依赖如何从 representable model 选/压缩到\"最小可见残余\"局部因子, " ++
    "不是纯群作用自动给出。需要 sub-1/sub-2 style packet。"
  NF2_status := "mostly paper-side obligation"
  NF2_reason :=
    "detector 覆盖/完备性是从具体 reserve/detector construction 来, " ++
    "不是 Representable G 裸命题自动推出。Lean 只能消费一个 DetectorRecord / coverage datum。"
  NF3_status := "paper-side obligation"
  NF3_reason :=
    "这是表示/分层构造的结构命题, 不是一般群论 tautology。" ++
    "需要你明确 phase decomposition 为什么在 chosen local factor 上成立。"
  NF4_status := "partly Lean-derivable once construction data is supplied"
  NF4_reason :=
    "一旦 local factor / chosen reserve decomposition data 明确, " ++
    "product separation 里的某些 set/group rewrite 是 Lean 力气; " ++
    "但\"为什么有这种 decomposition\"仍是 paper-side。"
  NF5_status := "paper-side obligation"
  NF5_reason :=
    "这是对 marker/reserve geometry 的排除条件, 不会从 Representable G 自动掉出来。" ++
    "Lean 端最多消费一个 field / derived contradiction。"

/-- **`bridge_B1_short_summary`** (乃依 §Q3b closing line, verbatim): the
one-line takeaway.  Used by future authors to sanity-check their Bridge-B-1
caller-obligation surface matches the paper-side allocation. -/
def bridge_B1_short_summary : String :=
  "NF1/NF2/NF3/NF5 : caller-heavy paper obligations. " ++
  "NF4 : mixed; structure paper-side, rewrites Lean-side."

end PermGroupBoolean.Q2nono
