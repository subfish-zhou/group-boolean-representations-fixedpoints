/-
# RelationConstruction.A77_DetectorReindex — DetectorCompletenessRecord → DetectorRecord reindex producer

Iter 20 §F4 (Noi CATCH 2026-07-01 iter 20 direction, narrowed): the smallest possible
producer turning a nonempty finite detecting family (`Fin n` with `0 < n`) into A73's
`DetectorRecord` shape (`Fin (r+1)`) via a straightforward `finCongr` reindex.

Per Noi's iter 20 narrowing:

> "iter 20 做 A77 finite minimization，但请把目标收窄：不要一开始证明'minimal by all
> families'的强 theorem。先做可消费的 DetectorRecord producer：
> `DetectorCompletenessRecord LD → DetectorRecord LD`（不含 hNoSingle，已由 hNoTier1
> derive）。允许 `DetectorCompletenessRecord` 自带 nonempty finite family..."

Cardinal-minimal descent (choosing the smallest subfamily among all subfamilies with
`MeetStabFamily = LD.G`) is deferred to A78 — this file only closes the `Fin n` /
`Fin (r+1)` shape mismatch so A73 can consume a paper-side completeness record without
going through Finset descent.

## Design

`DetectorCompletenessRecord LD` bundles:
- `n : ℕ`
- `hn : 0 < n`
- `F : Fin n → HomLabel BA`
- `hAll : ∀ i, Admissible LD (F i)`
- `hMeet : MeetStabFamily LD F = LD.G`

`DetectorCompletenessRecord.toDetectorRecord (hNF : LocalFactorNormalForm LD)` returns
`DetectorRecord LD` with:
- `r := n - 1`
- `F' := F ∘ finCongr h_eq` where `h_eq : r + 1 = n` (via `Nat.succ_pred_eq_of_pos`).
- `hAll'` and `hMeet'` follow by transport under the `finCongr` bijection.

The transport step uses `Equiv.iInf_comp` for `MeetStabFamily`, since
`MeetStabFamily := ⨅ i, HomOrbitalStab LD (F i)` and reindexing under an equiv leaves
the indexed meet invariant.

## Honest ledger

- Every field caller-supplied via `DetectorCompletenessRecord`; the record itself is a
  paper-facing packaging of the "there exists a finite family detecting G" input.
- `hNF` is passed explicitly to the producer (not a field of the record) because A73's
  `DetectorRecord` carries `LocalFactorNormalForm` for §1 pipeline reasons, but the
  completeness record itself is agnostic to normal-form data.
- The reindex proof is pure `finCongr` / `Equiv.iInf_comp` — no paper primitive.
- Full cardinal-minimal subfamily descent (F4 in Noi's CATCH §4) is explicitly deferred
  to A78.
- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`, no `True`,
  no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- Downstream unchanged: A73 `DetectorRecord` unchanged, A74 hidden-seams unchanged.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A73_FinalPaperRecordConstruction
import Mathlib.Data.Fin.SuccPred

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open MultiTagFusion FinalPaperRecord

/-! ### A77.1 : the caller-packed detector completeness record. -/

/-- **A77.1 — `DetectorCompletenessRecord`** (Noi CATCH iter 20 §F4): a paper-side
"there exists a finite detecting family for `LD.G`" record. Deliberately positive
(`0 < n`) so that reindexing to A73's `Fin (r+1)` shape is trivial. -/
structure DetectorCompletenessRecord {BA : BoolAction} (LD : LocalData BA) : Type where
  /-- Family length. -/
  n : ℕ
  /-- The family is nonempty. -/
  hn : 0 < n
  /-- The detecting family. -/
  F : Fin n → HomLabel BA
  /-- Full-family admissibility. -/
  hAll : ∀ i, Admissible LD (F i)
  /-- Detector meet identity: the indexed H-relative stabilizer meet equals `LD.G`. -/
  hMeet : MeetStabFamily LD F = LD.G

namespace DetectorCompletenessRecord

variable {BA : BoolAction} {LD : LocalData BA} (C : DetectorCompletenessRecord LD)

/-! ### A77.2 : the reindex identity `(n-1) + 1 = n`. -/

/-- **A77.2 (private)** — the reindex equation `C.n.pred + 1 = C.n` derived from
`0 < C.n`. -/
private theorem succ_pred : C.n.pred + 1 = C.n := Nat.succ_pred_eq_of_pos C.hn

/-! ### A77.3 : the reindexed family. -/

/-- **A77.3 — `reindexedFamily`**: the family reindexed to `Fin ((n-1) + 1)` via
`finCongr`. -/
private def reindexedFamily : Fin (C.n.pred + 1) → HomLabel BA :=
  C.F ∘ finCongr C.succ_pred

/-! ### A77.4 : reindexed family preserves admissibility. -/

/-- **A77.4 (private)** — full-family admissibility transfers to the reindexed family. -/
private theorem reindexed_hAll : ∀ i, Admissible LD (C.reindexedFamily i) :=
  fun i => C.hAll (finCongr C.succ_pred i)

/-! ### A77.5 : reindexed family preserves the meet identity. -/

/-- **A77.5 (private)** — the meet identity transfers to the reindexed family. Uses
`Equiv.iInf_comp` to reindex the `⨅` under the `finCongr` equivalence. -/
private theorem reindexed_hMeet :
    MeetStabFamily LD C.reindexedFamily = LD.G := by
  have hreindex :
      (⨅ i : Fin (C.n.pred + 1), HomOrbitalStab LD (C.F (finCongr C.succ_pred i)))
        = ⨅ j : Fin C.n, HomOrbitalStab LD (C.F j) :=
    Equiv.iInf_comp (g := fun j => HomOrbitalStab LD (C.F j)) (finCongr C.succ_pred)
  show ⨅ i : Fin (C.n.pred + 1),
        HomOrbitalStab LD (C.reindexedFamily i) = LD.G
  unfold reindexedFamily
  simp only [Function.comp_apply]
  rw [hreindex]
  exact C.hMeet

/-! ### A77.6 : the DetectorRecord producer. -/

/-- **A77.6 — `toDetectorRecord`**: produce A73's `DetectorRecord` from the caller-packed
`DetectorCompletenessRecord` by `finCongr` reindex. Takes an explicit
`LocalFactorNormalForm` (A73's `DetectorRecord` carries it as an §1 pipeline field, but
detector completeness itself doesn't depend on normal-form data). -/
def toDetectorRecord (hNF : LocalFactorNormalForm LD) : DetectorRecord LD where
  hNF := hNF
  r := C.n.pred
  F := C.reindexedFamily
  hAll := C.reindexed_hAll
  hMeet := C.reindexed_hMeet

end DetectorCompletenessRecord

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
