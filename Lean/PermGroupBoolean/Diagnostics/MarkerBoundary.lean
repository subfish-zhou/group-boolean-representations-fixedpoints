import PermGroupBoolean.Q2fpf.MarkerMarkerSubdirectFPF
import PermGroupBoolean.Q2fpf.FiniteCerts.S3

open PermGroupBoolean
open PermGroupBoolean.Q2fpf

-- Audit-only: no single Boolean subset has a free orbit under natural S3.
-- Structural pigeonhole proof, not enumeration of subsets/permutations.
theorem audit_S3_no_free_boolean_marker (x : BoolSeq 3) :
    ¬ Function.Injective (fun g : (⊤ : Subgroup (Equiv.Perm (Fin 3))) =>
      x.rightAct (g : Equiv.Perm (Fin 3))) := by
  classical
  have hNot : ¬ Function.Injective x := by
    intro h
    have hc := Fintype.card_le_of_injective x h
    norm_num at hc
  obtain ⟨i,j,hEq,hNe⟩ := Function.not_injective_iff.mp hNot
  let s : (⊤ : Subgroup (Equiv.Perm (Fin 3))) := ⟨Equiv.swap i j, by trivial⟩
  have hsFix : x.rightAct (s : Equiv.Perm (Fin 3)) = x := by
    funext k
    simp only [BoolSeq.rightAct, s, Equiv.swap_apply_def]
    split_ifs with hk hi
    · simpa [hk] using hEq.symm
    · simpa [hi] using hEq
    · rfl
  intro hInjective
  have hOne : s = 1 := hInjective (by simpa using hsFix)
  have hperm : Equiv.swap i j = (1 : Equiv.Perm (Fin 3)) := congrArg Subtype.val hOne
  have hp := Equiv.ext_iff.mp hperm i
  simp at hp
  exact hNe hp.symm

theorem audit_S3_no_marker_datum :
    ¬ Nonempty (MarkerEndpointFPFDatum (⊤ : Subgroup (Equiv.Perm (Fin 3)))) := by
  rintro ⟨d⟩
  exact audit_S3_no_free_boolean_marker d.marker d.markerOrbit_injective

#print axioms audit_S3_no_marker_datum
#check PermGroupBoolean.Q2fpf.FiniteCerts.S3_recoverable
#print axioms PermGroupBoolean.Q2fpf.FiniteCerts.S3_recoverable
