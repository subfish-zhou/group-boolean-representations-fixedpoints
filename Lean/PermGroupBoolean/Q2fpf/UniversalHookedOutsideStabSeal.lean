import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.GroundOrbitFinPartitionData
import PermGroupBoolean.Q2fpf.HookedOutsideStabSeal

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open HookedOutsideStabSealData

variable {n : ℕ}

/-- Canonical hooked outside-stabilizer seal data obtained by reusing the finite
ground-orbit partition of `G`. -/
noncomputable def groundOrbitHookedOutsideStabSealData
    (G : Subgroup (Equiv.Perm (Fin n))) :
    HookedOutsideStabSealData (n := n) G := by
  classical
  let d := groundOrbitFinPartitionData G
  exact
    { m := d.m
      blockIndex := d.blockIndex
      block_nonempty := by
        intro b
        rcases d.block_nonempty b with ⟨i, hi⟩
        exact ⟨i, (d.mem_block_iff b i).1 hi⟩
      block_stable := d.block_stable
      blockPreserving_mem_outsideStab := d.blockPreserving_mem_outsideStab }

/-- In positive degree, the canonical ground-orbit block count is nonzero. -/
theorem groundOrbitHookedOutsideStabSealData_m_ne_zero
    (G : Subgroup (Equiv.Perm (Fin n))) (hn : 1 ≤ n) :
    (groundOrbitHookedOutsideStabSealData (n := n) G).m ≠ 0 := by
  cases n with
  | zero =>
      cases hn
  | succ n' =>
      let i : Fin (Nat.succ n') := ⟨0, Nat.succ_pos _⟩
      intro hm
      have hlt :
          ((groundOrbitHookedOutsideStabSealData
              (n := Nat.succ n') G).blockIndex i).val < 0 := by
        simpa [hm] using
          ((groundOrbitHookedOutsideStabSealData
              (n := Nat.succ n') G).blockIndex i).isLt
      omega

/-- Exact outside-stabilizer FPF endpoint attached canonically to the ground
orbit partition, with no caller-supplied partition or FPF premise. -/
noncomputable def universalHookedOutsideStabSealEndpoint
    (G : Subgroup (Equiv.Perm (Fin n))) (hn : 1 ≤ n) :
    HookedOutsideStabSealEndpoint (n := n) G := by
  by_cases h1 : n = 1
  · subst n
    simpa using buildSingletonCoordinateEndpoint (G := G)
  · let d : HookedOutsideStabSealData (n := n) G :=
      groundOrbitHookedOutsideStabSealData G
    have hn2 : 2 ≤ n := by omega
    by_cases hm1 : d.m = 1
    · exact d.buildSingleBlockEndpoint hm1 hn2
    · have hm0 : d.m ≠ 0 := by
        simpa [d] using groundOrbitHookedOutsideStabSealData_m_ne_zero (G := G) hn
      have hm2 : 2 ≤ d.m := by omega
      exact d.buildEndpoint hm2

end PermGroupBoolean.Q2fpf
