import Mathlib.GroupTheory.GroupAction.Primitive
import PermGroupBoolean.Q2fpf.LiteralConjugacyTransport
import PermGroupBoolean.Q2fpf.Consumer
import PermGroupBoolean.Q2fpf.EndClRepresentability
import PermGroupBoolean.Q2fpf.AGL5PairSpiralFPF
import PermGroupBoolean.Q2fpf.L02PGL25EndCl
import PermGroupBoolean.Q2fpf.L03PSL28EndCl
import PermGroupBoolean.Q2fpf.L04PGammaL28DirectFPF
import PermGroupBoolean.Q2fpf.FiniteCerts.RegularCyclic
import PermGroupBoolean.Q2fpf.FiniteCerts.AGammaL18
import PermGroupBoolean.Q2fpf.FiniteCerts.AGL18RootedPacket
import PermGroupBoolean.Q2fpf.L08AGL19PairSpiralFPF
import PermGroupBoolean.Q2fpf.L09ASL23OrientedDirectFPF
import PermGroupBoolean.Q2fpf.L10PGL29EndClClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

/-! ## Typed DVS exception endpoint bank -/

/-- The ten Dalla Volta--Siemons primitive exceptions, with stable row labels. -/
inductive DVSRow where
  | L01_F20_AGL15
  | L02_PGL25
  | L03_PSL28
  | L04_PGammaL28
  | L05_C5
  | L06_AGL18
  | L07_AGammaL18
  | L08_AGL19
  | L09_ASL23
  | L10_PGL29
  deriving DecidableEq, Repr

namespace DVSRow

/-- Natural permutation degree of each listed row. -/
def degree : DVSRow → Nat
  | L01_F20_AGL15 => 5
  | L02_PGL25 => 6
  | L03_PSL28 => 9
  | L04_PGammaL28 => 9
  | L05_C5 => 5
  | L06_AGL18 => 8
  | L07_AGammaL18 => 8
  | L08_AGL19 => 9
  | L09_ASL23 => 9
  | L10_PGL29 => 10

/-- Literal canonical subgroup used by each endpoint. -/
noncomputable def canonical :
    (r : DVSRow) → Subgroup (Equiv.Perm (Fin r.degree))
  | L01_F20_AGL15 => Q2nono.AGL1 5
  | L02_PGL25 => L02PGL25EndCl.G
  | L03_PSL28 => l03_psl28_G
  | L04_PGammaL28 => l04_pgammal28_G
  | L05_C5 => FiniteCerts.regularCyclic 5
  | L06_AGL18 => FiniteCerts.canonicalAGL18Natural
  | L07_AGammaL18 => FiniteCerts.canonicalAGammaL18Natural
  | L08_AGL19 => AGL19Natural
  | L09_ASL23 => l09_asl23_G
  | L10_PGL29 => L10PGL29EndCl.G

inductive Polarity where
  | positive
  | negative
  deriving DecidableEq, Repr

/-- Positive/negative polarity of each row's mathematical endpoint. -/
def polarity : DVSRow → Polarity
  | L02_PGL25 | L03_PSL28 | L10_PGL29 => .negative
  | _ => .positive

/-- Typed terminal: positive rows retain `FPFRepresentable`, while negative
rows retain `¬ Representable`; the two conclusions are never erased to a
common untyped proposition. -/
def Terminal (p : Polarity) {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  match p with
  | .positive => FPFRepresentable G
  | .negative => ¬ Representable G

/-- The complete typed endpoint bank. -/
noncomputable def endpointBank :
    (r : DVSRow) → Terminal r.polarity r.canonical
  | L01_F20_AGL15 => canonicalAGL15_FPFRepresentable
  | L02_PGL25 => L02PGL25EndCl.l02_pgl25_not_representable
  | L03_PSL28 => l03_psl28_not_representable
  | L04_PGammaL28 => l04_pgammal28_fpfRepresentable
  | L05_C5 => by
      change FPFRepresentable (FiniteCerts.regularCyclic 5)
      letI : NeZero 5 := inferInstance
      exact fpfRepresentable_of_recoverableActiveBaseSelection
        (FiniteCerts.regularCyclic_recoverable (n := 5) (by decide))
  | L06_AGL18 => FiniteCerts.canonicalAGL18_fixedPointFreeRepresentable
  | L07_AGammaL18 =>
      FiniteCerts.canonicalAGammaL18_fixedPointFreeRepresentable
  | L08_AGL19 => canonicalAGL19_FPFRepresentable
  | L09_ASL23 => l09_asl23_fpfRepresentable
  | L10_PGL29 => L10PGL29EndCl.l10_pgl29_not_representable

end DVSRow

/-- Primitive action predicate used by the consumer interface. The subgroup
acts on its literal `Fin n` carrier by evaluation. -/
abbrev PrimitiveOn {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  MulAction.IsPreprimitive G (Fin n)

/-- Consume one externally selected DVS row. The primitive hypothesis is
intentionally present in the public interface but the exhaustive classifier
that would produce the row and conjugacy certificate is outside this module. -/
theorem fpfRepresentable_of_primitive_dvsRow
    (r : DVSRow)
    (G : Subgroup (Equiv.Perm (Fin r.degree)))
    (_hPrimitive : PrimitiveOn G)
    (hRepresentable : Representable G)
    (hConjugacy : SameCarrierConjugacy G r.canonical) :
    FPFRepresentable G := by
  cases r with
  | L01_F20_AGL15 =>
      exact hConjugacy.fpf_actual (DVSRow.endpointBank .L01_F20_AGL15)
  | L02_PGL25 =>
      exact False.elim
        ((DVSRow.endpointBank .L02_PGL25)
          (hConjugacy.representable_canonical hRepresentable))
  | L03_PSL28 =>
      exact False.elim
        ((DVSRow.endpointBank .L03_PSL28)
          (hConjugacy.representable_canonical hRepresentable))
  | L04_PGammaL28 =>
      exact hConjugacy.fpf_actual (DVSRow.endpointBank .L04_PGammaL28)
  | L05_C5 =>
      exact hConjugacy.fpf_actual (DVSRow.endpointBank .L05_C5)
  | L06_AGL18 =>
      exact hConjugacy.fpf_actual (DVSRow.endpointBank .L06_AGL18)
  | L07_AGammaL18 =>
      exact hConjugacy.fpf_actual (DVSRow.endpointBank .L07_AGammaL18)
  | L08_AGL19 =>
      exact hConjugacy.fpf_actual (DVSRow.endpointBank .L08_AGL19)
  | L09_ASL23 =>
      exact hConjugacy.fpf_actual (DVSRow.endpointBank .L09_ASL23)
  | L10_PGL29 =>
      exact False.elim
        ((DVSRow.endpointBank .L10_PGL29)
          (hConjugacy.representable_canonical hRepresentable))

end PermGroupBoolean.Q2fpf
