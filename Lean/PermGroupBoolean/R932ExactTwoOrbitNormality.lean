import PermGroupBoolean.Core

namespace PermGroupBoolean

/-- Exact-two orbit exhaustion plus generation by the two shore stabilizers
forces the acting subgroup to be normal in the ambient group.

The equal-cardinality hypotheses often available in applications are not needed:
once an ambient conjugate of a shore stabilizer fixes a point, orbit exhaustion
moves that point back to one of the two representatives, where the *ambient*
stabilizer identity already puts the conjugate inside `G`.
-/
theorem normal_of_exactTwo_orbits_of_shore_generation
    {M X : Type*} [Group M] [MulAction M X]
    (G Splus Sminus : Subgroup M) (xplus xminus : X)
    (hSplus_le : Splus ≤ G) (hSminus_le : Sminus ≤ G)
    (hstab_plus : MulAction.stabilizer M xplus = Splus)
    (hstab_minus : MulAction.stabilizer M xminus = Sminus)
    (horbits : ∀ y : X,
      (∃ g : G, (g : M) • xplus = y) ∨
      (∃ g : G, (g : M) • xminus = y))
    (hgenerate : Splus ⊔ Sminus = G) : G.Normal := by
  let T : M → Subgroup M := fun m =>
    Subgroup.comap (MulAut.conj m).toMonoidHom G
  have shore_conj_le (S : Subgroup M) (x : X)
      (hS_le : S ≤ G) (hstab : MulAction.stabilizer M x = S) :
      ∀ m : M, S ≤ T m := by
    intro m s hs
    change m * s * m⁻¹ ∈ G
    let t : M := m * s * m⁻¹
    have hsfix : s • x = x := by
      exact MulAction.mem_stabilizer_iff.mp (hstab.symm ▸ hs)
    have htfix : t • (m • x) = m • x := by
      calc
        t • (m • x) = (t * m) • x := smul_smul t m x
        _ = (m * s) • x := by simp [t, mul_assoc]
        _ = m • (s • x) := (smul_smul m s x).symm
        _ = m • x := by rw [hsfix]
    rcases horbits (m • x) with ⟨g, hg⟩ | ⟨g, hg⟩
    · have hconjfix : ((g : M)⁻¹ * t * (g : M)) • xplus = xplus := by
        calc
          ((g : M)⁻¹ * t * (g : M)) • xplus =
              (g : M)⁻¹ • (t • ((g : M) • xplus)) := by
                rw [show (g : M)⁻¹ * t * (g : M) =
                  (g : M)⁻¹ * (t * (g : M)) by simp [mul_assoc]]
                rw [← smul_smul, ← smul_smul]
          _ = (g : M)⁻¹ • (t • (m • x)) := by rw [hg]
          _ = (g : M)⁻¹ • (m • x) := by rw [htfix]
          _ = (g : M)⁻¹ • ((g : M) • xplus) := by rw [hg]
          _ = xplus := inv_smul_smul (g : M) xplus
      have hconjS : (g : M)⁻¹ * t * (g : M) ∈ Splus := by
        rw [← hstab_plus]
        exact MulAction.mem_stabilizer_iff.mpr hconjfix
      have hconjG : (g : M)⁻¹ * t * (g : M) ∈ G := hSplus_le hconjS
      have hgG : (g : M) ∈ G := g.property
      have := G.mul_mem (G.mul_mem hgG hconjG) (G.inv_mem hgG)
      simpa [t, mul_assoc] using this
    · have hconjfix : ((g : M)⁻¹ * t * (g : M)) • xminus = xminus := by
        calc
          ((g : M)⁻¹ * t * (g : M)) • xminus =
              (g : M)⁻¹ • (t • ((g : M) • xminus)) := by
                rw [show (g : M)⁻¹ * t * (g : M) =
                  (g : M)⁻¹ * (t * (g : M)) by simp [mul_assoc]]
                rw [← smul_smul, ← smul_smul]
          _ = (g : M)⁻¹ • (t • (m • x)) := by rw [hg]
          _ = (g : M)⁻¹ • (m • x) := by rw [htfix]
          _ = (g : M)⁻¹ • ((g : M) • xminus) := by rw [hg]
          _ = xminus := inv_smul_smul (g : M) xminus
      have hconjS : (g : M)⁻¹ * t * (g : M) ∈ Sminus := by
        rw [← hstab_minus]
        exact MulAction.mem_stabilizer_iff.mpr hconjfix
      have hconjG : (g : M)⁻¹ * t * (g : M) ∈ G := hSminus_le hconjS
      have hgG : (g : M) ∈ G := g.property
      have := G.mul_mem (G.mul_mem hgG hconjG) (G.inv_mem hgG)
      simpa [t, mul_assoc] using this
  refine ⟨?_⟩
  intro n hn m
  have hplus : Splus ≤ T m := shore_conj_le Splus xplus hSplus_le hstab_plus m
  have hminus : Sminus ≤ T m := shore_conj_le Sminus xminus hSminus_le hstab_minus m
  have hGT : G ≤ T m := by
    rw [← hgenerate]
    exact sup_le hplus hminus
  exact hGT hn

end PermGroupBoolean
