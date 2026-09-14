import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4Channels
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2Final

/-! # Omitted full-rank-profile identity insertion (`d ≥ 4`) -/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq

variable {n d : Nat}

/-- Actual full-rank fibres determine their bounded index uniquely. -/
theorem indexedDGe4Profile_eq_index_of_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    {u v : DGe4ProfileIndex G himp d} {x : BoolSeq n}
    (hu : x ∈ indexedDGe4Profile G himp d u)
    (hv : x ∈ indexedDGe4Profile G himp d v) : u = v := by
  funext r
  apply Fin.ext
  exact (hu r).symm.trans (hv r)

/-- Insert the identity exactly on one actual full-rank fibre. -/
noncomputable def dGe4ProfileIdentityInsertion
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat)
    (base : BoolSeq n → BoolSeq n) (t : DGe4ProfileIndex G himp d) :
    BoolSeq n → BoolSeq n := by
  classical
  exact fun x => if x ∈ indexedDGe4Profile G himp d t then x else base x

/-- Full-rank profile insertion is equivariant for `G`. -/
theorem dGe4ProfileIdentityInsertion_isGMap
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (hbase : IsGMap G base)
    (t : DGe4ProfileIndex G himp d) :
    IsGMap G (dGe4ProfileIdentityInsertion G himp d base t) := by
  classical
  intro σ hσG x
  have hσW : σ ∈ blockSystemStabilizer G himp :=
    le_blockSystemStabilizer G himp hσG
  have hm := mem_indexedDGe4Profile_rightAct_iff G himp σ hσW t x
  by_cases hx : x ∈ indexedDGe4Profile G himp d t
  · have hxσ := hm.2 hx
    simp [dGe4ProfileIdentityInsertion, hx, hxσ]
  · have hxσ : x.rightAct σ ∉ indexedDGe4Profile G himp d t :=
      fun h => hx (hm.1 h)
    simp [dGe4ProfileIdentityInsertion, hx, hxσ, hbase σ hσG x]

/-- With an FPF base, the fixed set is precisely the inserted actual fibre. -/
theorem dGe4ProfileIdentityInsertion_fixed_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (hfpf : FixedPointFree base)
    (t : DGe4ProfileIndex G himp d) (x : BoolSeq n) :
    dGe4ProfileIdentityInsertion G himp d base t x = x ↔
      x ∈ indexedDGe4Profile G himp d t := by
  classical
  by_cases hx : x ∈ indexedDGe4Profile G himp d t
  · simp [dGe4ProfileIdentityInsertion, hx]
  · simp [dGe4ProfileIdentityInsertion, hx, hfpf x]

/-- Away from the inserted fibre, an insertion symmetry in `W` remains a
symmetry of the corresponding actual full-rank channel. -/
theorem mem_Sym_dGe4ProfileChannel_of_insertion
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (t u : DGe4ProfileIndex G himp d)
    (htu : t ≠ u) (τ : Equiv.Perm (Fin n))
    (hτW : τ ∈ blockSystemStabilizer G himp)
    (hτq : τ ∈ Sym (dGe4ProfileIdentityInsertion G himp d base t)) :
    τ ∈ Sym (dGe4ProfileChannel G himp d base u) := by
  classical
  intro x
  have hu := mem_indexedDGe4Profile_rightAct_iff G himp τ hτW u x
  have ht := mem_indexedDGe4Profile_rightAct_iff G himp τ hτW t x
  by_cases hxu : x ∈ indexedDGe4Profile G himp d u
  · have hxuτ := hu.2 hxu
    have hxt : x ∉ indexedDGe4Profile G himp d t := by
      intro h
      exact htu (indexedDGe4Profile_eq_index_of_mem G himp h hxu)
    have hxtτ : x.rightAct τ ∉ indexedDGe4Profile G himp d t :=
      fun h => hxt (ht.1 h)
    simpa [dGe4ProfileChannel, dGe4ProfileIdentityInsertion,
      hxu, hxuτ, hxt, hxtτ] using hτq x
  · have hxuτ : x.rightAct τ ∉ indexedDGe4Profile G himp d u :=
      fun h => hxu (hu.1 h)
    simp only [dGe4ProfileChannel, if_neg hxuτ, if_neg hxu]
    funext i
    rfl

end BooleanQ2.DanusTransitive
