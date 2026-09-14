import PermGroupBoolean.Q2fpf.LiteralConjugacyTransport
import PermGroupBoolean.Q2fpf.ProductDirectFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.StructuralProduct

/-- Honest actual-to-canonical data for a two-block product subgroup on the
same carrier.

The relabeling `relabel` is explicit, and the subgroup equality
`G ~ A.blockDiag B` is derived from the elementwise transport laws rather than
stored as a field. -/
structure TwoBlockProductActionData
    {m n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin (m + n))))
    (A : Subgroup (Equiv.Perm (Fin m)))
    (B : Subgroup (Equiv.Perm (Fin n))) where
  relabel : Equiv.Perm (Fin (m + n))
  factor_of_mem :
    ∀ {g : Equiv.Perm (Fin (m + n))}, g ∈ G →
      ∃ a : Equiv.Perm (Fin m), a ∈ A ∧
        ∃ b : Equiv.Perm (Fin n), b ∈ B ∧
          relabel.permCongr g = blockDiagPerm a b
  mem_of_factors :
    ∀ {a : Equiv.Perm (Fin m)} {b : Equiv.Perm (Fin n)},
      a ∈ A → b ∈ B →
      ∃ g : Equiv.Perm (Fin (m + n)), g ∈ G ∧
        relabel.permCongr g = blockDiagPerm a b

namespace TwoBlockProductActionData

variable {m n : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin (m + n)))}
variable {A : Subgroup (Equiv.Perm (Fin m))}
variable {B : Subgroup (Equiv.Perm (Fin n))}

/-- The supplied elementwise data identifies the relabeled actual subgroup with
the canonical block-diagonal product. -/
theorem relabelSubgroup_eq_blockDiag
    (d : TwoBlockProductActionData G A B) :
    relabelSubgroup d.relabel G = A.blockDiag B := by
  ext ρ
  constructor
  · rintro ⟨g, hg, rfl⟩
    rcases d.factor_of_mem hg with ⟨a, ha, b, hb, hfactor⟩
    rw [mem_blockDiag_iff]
    exact ⟨a, ha, b, hb, hfactor⟩
  · intro hρ
    rw [mem_blockDiag_iff] at hρ
    rcases hρ with ⟨a, ha, b, hb, hρbd⟩
    rcases d.mem_of_factors ha hb with ⟨g, hg, hgρ⟩
    exact ⟨g, hg, by simpa [hρbd] using hgρ⟩

/-- Same-carrier conjugacy from the actual subgroup `G` to the canonical
two-block product `A.blockDiag B`. -/
def sameCarrierConjugacy
    (d : TwoBlockProductActionData G A B) :
    SameCarrierConjugacy G (A.blockDiag B) where
  relabel := d.relabel
  canonical_eq := d.relabelSubgroup_eq_blockDiag.symm

/-- The existing two-block direct-FPF compiler yields an FPF representative for
the canonical block-diagonal product once the factor actions are transitive and
already FPF-representable. -/
theorem blockDiag_fpfRepresentable
    [NeZero m] [NeZero n]
    (hA : FPFRepresentable A) (hB : FPFRepresentable B)
    (hTransA : MulAction.IsPretransitive A (Fin m))
    (hTransB : MulAction.IsPretransitive B (Fin n)) :
    FPFRepresentable (A.blockDiag B) := by
  rcases hA with ⟨fA, hSymA, hfpfA⟩
  rcases hB with ⟨fB, hSymB, hfpfB⟩
  have hSymA' := hSymA
  have hSymB' := hSymB
  have hTransSymA : MulAction.IsPretransitive (Sym fA) (Fin m) := by
    cases hSymA'
    simpa using hTransA
  have hTransSymB : MulAction.IsPretransitive (Sym fB) (Fin n) := by
    cases hSymB'
    simpa using hTransB
  rcases ProductDirectFPF.twoBlock_productDirectFPF_compiler
      (fG := fA) (fH := fB) hTransSymA hTransSymB hfpfA hfpfB with
    ⟨F, hFfpf, hFSym⟩
  refine ⟨F, ?_, hFfpf⟩
  simpa [hSymA, hSymB] using hFSym

/-- Transport the canonical block-diagonal FPF witness back to the actual
subgroup `G`. -/
theorem toFPFRepresentable
    [NeZero m] [NeZero n]
    (d : TwoBlockProductActionData G A B)
    (hA : FPFRepresentable A) (hB : FPFRepresentable B)
    (hTransA : MulAction.IsPretransitive A (Fin m))
    (hTransB : MulAction.IsPretransitive B (Fin n)) :
    FPFRepresentable G :=
  d.sameCarrierConjugacy.fpf_actual
    (blockDiag_fpfRepresentable
      (A := A) (B := B) hA hB hTransA hTransB)

/-- Q2-facing wrapper for actual two-block products.

The `G ≠ ⊥ ∧ Representable G` premise is carried only to match the usual Q2
branch interface: this route proves `FPFRepresentable G` directly from the
actual product transport data plus factor-side FPF/transitivity hypotheses. -/
theorem q2fpf
    [NeZero m] [NeZero n]
    (d : TwoBlockProductActionData G A B)
    (hA : FPFRepresentable A) (hB : FPFRepresentable B)
    (hTransA : MulAction.IsPretransitive A (Fin m))
    (hTransB : MulAction.IsPretransitive B (Fin n)) :
    G ≠ ⊥ ∧ Representable G → FPFRepresentable G := by
  intro _
  exact d.toFPFRepresentable hA hB hTransA hTransB

end TwoBlockProductActionData

end PermGroupBoolean.Q2fpf
