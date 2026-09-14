import PermGroupBoolean.Next.MiddleFolded
import Mathlib.Data.Finset.Powerset

namespace MiddleThree
open PermGroupBoolean LayerRepair

abbrev AnchoredSource := {A : RankSource 4 2 // A.val 0 = true}

def canonicalSource (A : RankSource 4 2) : AnchoredSource :=
  if h : A.val 0 = true then ⟨A, h⟩
  else ⟨complementSource (by decide) A, by
    change (!(A.val 0)) = true
    simp [Bool.eq_false_of_not_eq_true h]⟩

theorem canonicalSource_class (G : Subgroup (Equiv.Perm (Fin 4)))
    (A : RankSource 4 2) :
    foldedClass G 2 (canonicalSource A).val = foldedClass G 2 A := by
  unfold canonicalSource
  split
  · rfl
  · exact foldedClass_complement G (by decide) A

abbrev SingletonsAway :=
  {s : Finset (Fin 4) // s ∈ ((Finset.univ : Finset (Fin 4)).erase 0).powersetCard 1}

def eraseAnchor (A : AnchoredSource) : SingletonsAway :=
  ⟨A.val.val.lambda.erase 0, Finset.mem_powersetCard.mpr ⟨
    Finset.erase_subset_erase 0 (Finset.subset_univ _), by
      have hmem : (0 : Fin 4) ∈ A.val.val.lambda := by
        simpa only [BoolSeq.mem_lambda] using A.property
      rw [Finset.card_erase_of_mem hmem, A.val.property]⟩⟩

theorem eraseAnchor_injective : Function.Injective eraseAnchor := by
  intro A B h
  have he := congrArg Subtype.val h
  have hmemA : (0 : Fin 4) ∈ A.val.val.lambda := by
    simpa only [BoolSeq.mem_lambda] using A.property
  have hmemB : (0 : Fin 4) ∈ B.val.val.lambda := by
    simpa only [BoolSeq.mem_lambda] using B.property
  have hi := congrArg (fun s : Finset (Fin 4) => insert 0 s) he
  change insert 0 (A.val.val.lambda.erase 0) = insert 0 (B.val.val.lambda.erase 0) at hi
  rw [Finset.insert_erase hmemA, Finset.insert_erase hmemB] at hi
  exact Subtype.ext (Subtype.ext (BoolSeq.ext_lambda hi))

theorem card_singletonsAway : Fintype.card SingletonsAway = 3 := by
  classical
  rw [Fintype.card_coe, Finset.card_powersetCard]
  simp

/-- Quotient representatives are oriented toward coordinate zero, then lose that coordinate.
No middle source or subgroup enumeration is used. -/
theorem fourPoint_foldedSourceOrbit_le_three (G : Subgroup (Equiv.Perm (Fin 4))) :
    Fintype.card (FoldedSourceOrbit G 2) ≤ 3 := by
  classical
  let anchor : FoldedSourceOrbit G 2 → AnchoredSource :=
    fun q => canonicalSource q.out
  have hclass (q : FoldedSourceOrbit G 2) :
      foldedClass G 2 (anchor q).val = q :=
    (canonicalSource_class G q.out).trans (Quotient.out_eq q)
  have hinj : Function.Injective anchor := by
    intro q r h
    have hc := congrArg (fun A : AnchoredSource => foldedClass G 2 A.val) h
    exact (hclass q).symm.trans (hc.trans (hclass r))
  have hcard := Fintype.card_le_of_injective (eraseAnchor ∘ anchor)
    (eraseAnchor_injective.comp hinj)
  rwa [card_singletonsAway] at hcard

end MiddleThree
