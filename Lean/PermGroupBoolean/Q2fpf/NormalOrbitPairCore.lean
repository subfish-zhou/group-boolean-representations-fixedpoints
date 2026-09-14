import PermGroupBoolean.Q2fpf.SignSlack
import PermGroupBoolean.Q2fpf.NormalElementary2OrientationSplice

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

section OrbitPairCore

variable {G : Subgroup (Equiv.Perm (Fin n))}

private theorem orbitPairGraph_pairRightAct_mem_of_mem
    {x y : BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ G) {p : BoolSeq n × BoolSeq n}
    (hp : p ∈ orbitPairGraph G x y) :
    pairRightAct p σ ∈ orbitPairGraph G x y := by
  rcases hp with ⟨g, rfl⟩
  refine ⟨⟨(g : Equiv.Perm (Fin n)) * σ, G.mul_mem g.property hσ⟩, ?_⟩
  ext <;> simp [pairRightAct]

private theorem orbitPairGraph_pairRightAct_inv_mem_of_mem
    {x y : BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ G) {p : BoolSeq n × BoolSeq n}
    (hp : p ∈ orbitPairGraph G x y) :
    pairRightAct p σ⁻¹ ∈ orbitPairGraph G x y :=
  orbitPairGraph_pairRightAct_mem_of_mem (G := G) (x := x) (y := y)
    (G.inv_mem hσ) hp

/-- Elements of `G`, viewed inside `outsideStab G`, stabilize their own
ordered orbit-pair graph. -/
theorem subgroupOf_le_graphStabilizer_orbitPairGraph
    (x y : BoolSeq n) :
    G.subgroupOf (outsideStab G) ≤
      graphStabilizer (G := G) (orbitPairGraph G x y) := by
  intro u hu
  rw [MulAction.mem_stabilizer_iff]
  ext p
  constructor
  · intro hp
    change pairRightAct p (u : Equiv.Perm (Fin n)) ∈ orbitPairGraph G x y at hp
    have h := orbitPairGraph_pairRightAct_inv_mem_of_mem (G := G) (x := x) (y := y)
      hu hp
    have hundo : pairRightAct (pairRightAct p (u : Equiv.Perm (Fin n)))
        ((u : Equiv.Perm (Fin n))⁻¹) = p := by
      ext <;> simp [pairRightAct]
    simpa [hundo] using h
  · intro hp
    change pairRightAct p (u : Equiv.Perm (Fin n)) ∈ orbitPairGraph G x y
    exact orbitPairGraph_pairRightAct_mem_of_mem (G := G) (x := x) (y := y)
      hu hp

private theorem pairStab_pairRightAct_mem_of_mem
    [hGnormal : (G.subgroupOf (outsideStab G)).Normal]
    {x y : BoolSeq n} {u : outsideStab G}
    (hu : u ∈ pairStab G x y) {p : BoolSeq n × BoolSeq n}
    (hp : p ∈ orbitPairGraph G x y) :
    pairRightAct p (u : Equiv.Perm (Fin n)) ∈ orbitPairGraph G x y := by
  rcases hp with ⟨g, rfl⟩
  let gu : outsideStab G := ⟨(g : Equiv.Perm (Fin n)), le_outsideStab G g.property⟩
  have hconj : u⁻¹ * gu * u ∈ G.subgroupOf (outsideStab G) :=
    hGnormal.conj_mem gu (show gu ∈ G.subgroupOf (outsideStab G) from g.property) u⁻¹
  refine ⟨⟨(u⁻¹ * gu * u : outsideStab G), hconj⟩, ?_⟩
  rcases hu with ⟨hux, huy⟩
  apply Prod.ext
  · calc
      (x.rightAct (g : Equiv.Perm (Fin n))).rightAct (u : Equiv.Perm (Fin n))
          = x.rightAct ((g : Equiv.Perm (Fin n)) * (u : Equiv.Perm (Fin n))) := by
            rw [← BoolSeq.rightAct_mul]
      _ = x.rightAct ((u : Equiv.Perm (Fin n)) *
            ((u : Equiv.Perm (Fin n))⁻¹ * (g : Equiv.Perm (Fin n)) *
              (u : Equiv.Perm (Fin n)))) := by
            congr 1
            symm
            rw [mul_assoc (u : Equiv.Perm (Fin n))⁻¹ (g : Equiv.Perm (Fin n))
              (u : Equiv.Perm (Fin n)),
              ← mul_assoc (u : Equiv.Perm (Fin n)) (u : Equiv.Perm (Fin n))⁻¹
              ((g : Equiv.Perm (Fin n)) * (u : Equiv.Perm (Fin n))),
              mul_inv_cancel, one_mul]
      _ = (x.rightAct (u : Equiv.Perm (Fin n))).rightAct
            (((u⁻¹ * gu * u : outsideStab G) : Equiv.Perm (Fin n))) := by
            rw [BoolSeq.rightAct_mul]
            rfl
      _ = x.rightAct (((u⁻¹ * gu * u : outsideStab G) : Equiv.Perm (Fin n))) := by
            rw [hux]
  · calc
      (y.rightAct (g : Equiv.Perm (Fin n))).rightAct (u : Equiv.Perm (Fin n))
          = y.rightAct ((g : Equiv.Perm (Fin n)) * (u : Equiv.Perm (Fin n))) := by
            rw [← BoolSeq.rightAct_mul]
      _ = y.rightAct ((u : Equiv.Perm (Fin n)) *
            ((u : Equiv.Perm (Fin n))⁻¹ * (g : Equiv.Perm (Fin n)) *
              (u : Equiv.Perm (Fin n)))) := by
            congr 1
            symm
            rw [mul_assoc (u : Equiv.Perm (Fin n))⁻¹ (g : Equiv.Perm (Fin n))
              (u : Equiv.Perm (Fin n)),
              ← mul_assoc (u : Equiv.Perm (Fin n)) (u : Equiv.Perm (Fin n))⁻¹
              ((g : Equiv.Perm (Fin n)) * (u : Equiv.Perm (Fin n))),
              mul_inv_cancel, one_mul]
      _ = (y.rightAct (u : Equiv.Perm (Fin n))).rightAct
            (((u⁻¹ * gu * u : outsideStab G) : Equiv.Perm (Fin n))) := by
            rw [BoolSeq.rightAct_mul]
            rfl
      _ = y.rightAct (((u⁻¹ * gu * u : outsideStab G) : Equiv.Perm (Fin n))) := by
            rw [huy]

/-- Elements fixing the base pair stabilize the `G`-orbit-pair graph when
`G ≤ outsideStab G` is normal. -/
theorem pairStab_le_graphStabilizer_orbitPairGraph
    [hGnormal : (G.subgroupOf (outsideStab G)).Normal]
    (x y : BoolSeq n) :
    pairStab G x y ≤ graphStabilizer (G := G) (orbitPairGraph G x y) := by
  intro u hu
  rw [MulAction.mem_stabilizer_iff]
  ext p
  constructor
  · intro hp
    change pairRightAct p (u : Equiv.Perm (Fin n)) ∈ orbitPairGraph G x y at hp
    have huinv : u⁻¹ ∈ pairStab G x y := (pairStab G x y).inv_mem hu
    have h := pairStab_pairRightAct_mem_of_mem (G := G) (x := x) (y := y)
      huinv hp
    have hundo : pairRightAct (pairRightAct p (u : Equiv.Perm (Fin n)))
        ((u : Equiv.Perm (Fin n))⁻¹) = p := by
      ext <;> simp [pairRightAct]
    simpa [hundo] using h
  · intro hp
    change pairRightAct p (u : Equiv.Perm (Fin n)) ∈ orbitPairGraph G x y
    exact pairStab_pairRightAct_mem_of_mem (G := G) (x := x) (y := y)
      hu hp

private theorem graphStabilizer_orbitPairGraph_le_sup
    (x y : BoolSeq n) :
    graphStabilizer (G := G) (orbitPairGraph G x y) ≤
      G.subgroupOf (outsideStab G) ⊔ pairStab G x y := by
  intro u hu
  have huSet : u • orbitPairGraph G x y = orbitPairGraph G x y :=
    MulAction.mem_stabilizer_iff.mp hu
  have hbase : (x, y) ∈ orbitPairGraph G x y := by
    refine ⟨1, ?_⟩
    simp
  have hbaseMoved : pairRightAct (x, y) (u : Equiv.Perm (Fin n)) ∈
      orbitPairGraph G x y := by
    have : (x, y) ∈ u • orbitPairGraph G x y := by
      rwa [huSet]
    exact this
  rcases hbaseMoved with ⟨g, hg⟩
  let gu : outsideStab G := ⟨(g : Equiv.Perm (Fin n)), le_outsideStab G g.property⟩
  let s : outsideStab G := u * gu⁻¹
  have hsPair : s ∈ pairStab G x y := by
    have hxug : x.rightAct (u : Equiv.Perm (Fin n)) =
        x.rightAct (g : Equiv.Perm (Fin n)) := by
      simpa [pairRightAct] using congrArg Prod.fst hg
    have hyug : y.rightAct (u : Equiv.Perm (Fin n)) =
        y.rightAct (g : Equiv.Perm (Fin n)) := by
      simpa [pairRightAct] using congrArg Prod.snd hg
    constructor
    · calc
        x.rightAct (s : Equiv.Perm (Fin n))
            = (x.rightAct (u : Equiv.Perm (Fin n))).rightAct
                ((g : Equiv.Perm (Fin n))⁻¹) := by
              simp [s, gu, BoolSeq.rightAct_mul]
        _ = (x.rightAct (g : Equiv.Perm (Fin n))).rightAct
                ((g : Equiv.Perm (Fin n))⁻¹) := by rw [hxug]
        _ = x := by
              rw [← BoolSeq.rightAct_mul, mul_inv_cancel,
                BoolSeq.rightAct_one_perm]
    · calc
        y.rightAct (s : Equiv.Perm (Fin n))
            = (y.rightAct (u : Equiv.Perm (Fin n))).rightAct
                ((g : Equiv.Perm (Fin n))⁻¹) := by
              simp [s, gu, BoolSeq.rightAct_mul]
        _ = (y.rightAct (g : Equiv.Perm (Fin n))).rightAct
                ((g : Equiv.Perm (Fin n))⁻¹) := by rw [hyug]
        _ = y := by
              rw [← BoolSeq.rightAct_mul, mul_inv_cancel,
                BoolSeq.rightAct_one_perm]
  have hs_mem : s ∈ pairStab G x y := hsPair
  have hg_mem : gu ∈ G.subgroupOf (outsideStab G) := g.property
  rw [sup_comm]
  have hm : s * gu ∈ pairStab G x y ⊔ G.subgroupOf (outsideStab G) :=
    Subgroup.mul_mem_sup hs_mem hg_mem
  simpa [s, gu, mul_assoc] using hm

/-- Actual orbit-pair stabilizer formula inside `outsideStab G`:
the setwise stabilizer of the real ordered `G`-orbit of `(x,y)` is generated
by `G` and the actual base-pair stabilizer. -/
theorem graphStabilizer_orbitPairGraph_eq_sup_pairStab
    [hGnormal : (G.subgroupOf (outsideStab G)).Normal]
    (x y : BoolSeq n) :
    graphStabilizer (G := G) (orbitPairGraph G x y) =
      G.subgroupOf (outsideStab G) ⊔ pairStab G x y := by
  apply le_antisymm
  · exact graphStabilizer_orbitPairGraph_le_sup (G := G) x y
  · exact sup_le (subgroupOf_le_graphStabilizer_orbitPairGraph (G := G) x y)
      (pairStab_le_graphStabilizer_orbitPairGraph (G := G) x y)

/-- If the pair stabilizer lies in the sign kernel and the sign kernel is
`G`, the actual orbit-pair graph stabilizer in `outsideStab G` is exactly `G`. -/
theorem graphStabilizer_orbitPairGraph_eq_subgroupOf_of_pairStab_le_ker
    (x y : BoolSeq n) (χ : SignMap G)
    (hχker : χ.ker = G.subgroupOf (outsideStab G))
    (hpairKer : pairStab G x y ≤ χ.ker) :
    graphStabilizer (G := G) (orbitPairGraph G x y) =
      G.subgroupOf (outsideStab G) := by
  letI : (G.subgroupOf (outsideStab G)).Normal := by
    rw [← hχker]
    infer_instance
  calc
    graphStabilizer (G := G) (orbitPairGraph G x y)
        = G.subgroupOf (outsideStab G) ⊔ pairStab G x y :=
          graphStabilizer_orbitPairGraph_eq_sup_pairStab (G := G) x y
    _ = G.subgroupOf (outsideStab G) := by
          exact sup_eq_left.mpr (by simpa [hχker] using hpairKer)

/-- Trivial image of the actual pair stabilizer under a sign map is the same
as containment in the sign kernel, in the direction needed by exactness. -/
theorem pairStab_le_ker_of_map_eq_bot
    (x y : BoolSeq n) (χ : SignMap G)
    (hmap : (pairStab G x y).map χ = ⊥) :
    pairStab G x y ≤ χ.ker := by
  intro u hu
  rw [MonoidHom.mem_ker]
  have hχu : χ u ∈ (pairStab G x y).map χ := ⟨u, hu, rfl⟩
  rw [hmap] at hχu
  simpa using hχu

/-- Production-facing exactness from a trivial pair-stabilizer sign image:
no graph-stabilizer exactness is assumed. -/
theorem graphStabilizer_orbitPairGraph_eq_subgroupOf_of_pairStab_map_eq_bot
    (x y : BoolSeq n) (χ : SignMap G)
    (hχker : χ.ker = G.subgroupOf (outsideStab G))
    (hmap : (pairStab G x y).map χ = ⊥) :
    graphStabilizer (G := G) (orbitPairGraph G x y) =
      G.subgroupOf (outsideStab G) :=
  graphStabilizer_orbitPairGraph_eq_subgroupOf_of_pairStab_le_ker
    (G := G) x y χ hχker
    (pairStab_le_ker_of_map_eq_bot (G := G) x y χ hmap)

private theorem graphStabIn_orbitPairGraph_le_G_of_graphStabilizer_eq_subgroupOf
    {x y : BoolSeq n}
    (hstab : graphStabilizer (G := G) (orbitPairGraph G x y) =
      G.subgroupOf (outsideStab G)) :
    graphStabIn (outsideStab G) (orbitPairGraph G x y) ≤ G := by
  intro σ hσ
  rcases hσ with ⟨hσU, hσPres, hσInvPres⟩
  let u : outsideStab G := ⟨σ, hσU⟩
  have hu : u ∈ graphStabilizer (G := G) (orbitPairGraph G x y) := by
    rw [MulAction.mem_stabilizer_iff]
    ext p
    constructor
    · intro hp
      change pairRightAct p (u : Equiv.Perm (Fin n)) ∈ orbitPairGraph G x y at hp
      have hback := hσInvPres (pairRightAct p σ) hp
      have hundo : pairRightAct (pairRightAct p σ) σ⁻¹ = p := by
        ext <;> simp [pairRightAct]
      change pairRightAct (pairRightAct p σ) σ⁻¹ ∈ orbitPairGraph G x y at hback
      simpa [u, hundo] using hback
    · intro hp
      change pairRightAct p (u : Equiv.Perm (Fin n)) ∈ orbitPairGraph G x y
      exact hσPres p hp
  have huG : u ∈ G.subgroupOf (outsideStab G) := by
    simpa [hstab] using hu
  exact huG

private theorem G_le_graphStabIn_orbitPairGraph (x y : BoolSeq n) :
    G ≤ graphStabIn (outsideStab G) (orbitPairGraph G x y) := by
  intro σ hσ
  refine ⟨le_outsideStab G hσ, ?_, ?_⟩
  · intro p hp
    exact orbitPairGraph_pairRightAct_mem_of_mem (G := G) (x := x) (y := y)
      hσ hp
  · intro p hp
    exact orbitPairGraph_pairRightAct_inv_mem_of_mem (G := G) (x := x) (y := y)
      hσ hp

/-- Raw `Equiv.Perm` stabilizer exactness corresponding to the ambient
`outsideStab` stabilizer statement. -/
theorem graphStabIn_orbitPairGraph_eq_of_pairStab_le_ker
    (x y : BoolSeq n) (χ : SignMap G)
    (hχker : χ.ker = G.subgroupOf (outsideStab G))
    (hpairKer : pairStab G x y ≤ χ.ker) :
    graphStabIn (outsideStab G) (orbitPairGraph G x y) = G := by
  apply le_antisymm
  · exact graphStabIn_orbitPairGraph_le_G_of_graphStabilizer_eq_subgroupOf
      (G := G)
      (graphStabilizer_orbitPairGraph_eq_subgroupOf_of_pairStab_le_ker
        (G := G) x y χ hχker hpairKer)
  · exact G_le_graphStabIn_orbitPairGraph (G := G) x y

/-- Raw `Equiv.Perm` stabilizer exactness from a trivial actual
pair-stabilizer sign image. -/
theorem graphStabIn_orbitPairGraph_eq_of_pairStab_map_eq_bot
    (x y : BoolSeq n) (χ : SignMap G)
    (hχker : χ.ker = G.subgroupOf (outsideStab G))
    (hmap : (pairStab G x y).map χ = ⊥) :
    graphStabIn (outsideStab G) (orbitPairGraph G x y) = G :=
  graphStabIn_orbitPairGraph_eq_of_pairStab_le_ker
    (G := G) x y χ hχker
    (pairStab_le_ker_of_map_eq_bot (G := G) x y χ hmap)

end OrbitPairCore

end PermGroupBoolean.Q2fpf
