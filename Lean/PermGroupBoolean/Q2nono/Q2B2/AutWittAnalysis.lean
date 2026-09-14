/-
# AutWittAnalysis — status of the Witt automorphism axioms

This file records what the current concrete Witt-block files are strong enough
to prove, without adding axioms and without asserting the hard reverse
stabilizer computation.

Summary:
* `Certificates.lean` now defines the published groups `MathieuM24/MathieuM23`
  as the concrete generator closures
  `Mathieu_M24_subgroup` and `Mathieu_M23_subgroup`.
* `ConcreteBaseCases_Mathieu7` and `ConcreteBaseCases_Mathieu6` define concrete
  generator closures `Mathieu_M24_subgroup`, `Mathieu_M23_subgroup` and prove
  that these generators preserve the listed Witt reserves.
* The support sets of those Boolean reserves are definitionally the concrete
  `Witt24Blocks` and `Witt23Blocks` lists, checked below by `native_decide`.
* Therefore the concrete generator closures are subgroups of the corresponding
  `BlockFamilyAut`s.  Equality still requires the reverse stabilizer
  computation, or an equivalent order/cardinality certificate.

The usual literature provenance for the external theorem is Witt's construction
of the Witt designs, in the standard form `Aut(S(5,8,24)) = M24` and residual
`Aut(S(4,7,23)) = M23` as recorded in references such as Conway--Sloane,
`Sphere Packings, Lattices and Groups`, Ch. 10.
-/

import PermGroupBoolean.Q2nono.Q2B2.Certificates
import PermGroupBoolean.Q2nono.ConcreteBaseCases_Mathieu7
import PermGroupBoolean.Q2nono.Mathieu_M23_ReverseCardBound

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono.Q2B2

namespace AutWittAnalysis

/-- Concrete degree-24 Mathieu generator closure already present in
`ConcreteBaseCases_Mathieu`. -/
abbrev MathieuM24Concrete : Subgroup (Equiv.Perm (Fin 24)) :=
  PermGroupBoolean.Q2nono.Mathieu_M24_subgroup

/-- Concrete degree-23 Mathieu generator closure already present in
`ConcreteBaseCases_Mathieu`. -/
abbrev MathieuM23Concrete : Subgroup (Equiv.Perm (Fin 23)) :=
  PermGroupBoolean.Q2nono.Mathieu_M23_subgroup

/-- The block family obtained by taking supports of a Boolean reserve. -/
def supportFamily {n : Nat} (A : Finset (BoolSeq n)) :
    Finset (Finset (Fin n)) :=
  A.image (fun x => x.lambda)

theorem M24_supportFamily_eq_Witt24Blocks :
    supportFamily PermGroupBoolean.Q2nono.M24WittOrbit =
      Cert.Witt24Blocks := by
  native_decide

theorem M23_supportFamily_eq_Witt23Blocks :
    supportFamily PermGroupBoolean.Q2nono.M23WittOrbit =
      Cert.Witt23Blocks := by
  native_decide

private theorem finset_image_perm_eq_map {n : Nat}
    (S : Finset (Fin n)) (φ : Equiv.Perm (Fin n)) :
    S.image φ = S.map φ.toEmbedding := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, hax⟩
    exact Finset.mem_map.mpr ⟨a, ha, hax⟩
  · intro hx
    rcases Finset.mem_map.mp hx with ⟨a, ha, hax⟩
    exact Finset.mem_image.mpr ⟨a, ha, hax⟩

private theorem finset_image_perm_image_symm {n : Nat}
    (S : Finset (Fin n)) (φ : Equiv.Perm (Fin n)) :
    (S.image φ).image φ.symm = S := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, hzy⟩, hyx⟩
    have hz_eq : z = x := by
      rw [← hyx, ← hzy]
      exact (Equiv.symm_apply_apply φ z).symm
    exact hz_eq ▸ hz
  · intro hx
    exact ⟨φ x, ⟨x, hx, rfl⟩, Equiv.symm_apply_apply φ x⟩

private theorem support_mem_of_lambda_mem {n : Nat}
    {A : Finset (BoolSeq n)} {x : BoolSeq n}
    (hx : x.lambda ∈ supportFamily A) :
    x ∈ A := by
  rcases Finset.mem_image.mp hx with ⟨y, hyA, hy⟩
  have hxy : x = y := BoolSeq.ext_lambda hy.symm
  exact hxy.symm ▸ hyA

/--
Generic bridge from a right-action-stable Boolean reserve to the block-family
automorphism group of its support family.

The inverse in the first half is forced by the repository's convention:
`lambda (x.rightAct σ) = lambda x` mapped by `σ⁻¹`, while
`BlockFamilyAut` is stated with `S.image φ`.
-/
theorem subgroup_le_BlockFamilyAut_of_rightAct_stable_supportFamily
    {n : Nat} (G : Subgroup (Equiv.Perm (Fin n)))
    (A : Finset (BoolSeq n)) (B : Finset (Finset (Fin n)))
    (hstab : ∀ σ : Equiv.Perm (Fin n), σ ∈ G → rightActImage σ A = A)
    (hB : supportFamily A = B) :
    G ≤ Cert.BlockFamilyAut B := by
  intro φ hφ
  change ∀ S : Finset (Fin n), S ∈ B ↔ S.image φ ∈ B
  intro S
  constructor
  · intro hS
    have hSin : S ∈ supportFamily A := by
      simpa [hB] using hS
    rcases Finset.mem_image.mp hSin with ⟨x, hxA, hxS⟩
    have hxA' : x.rightAct φ⁻¹ ∈ A := by
      have hxImage : x.rightAct φ⁻¹ ∈ rightActImage φ⁻¹ A :=
        Finset.mem_image.mpr ⟨x, hxA, rfl⟩
      simpa [hstab φ⁻¹ (G.inv_mem hφ)] using hxImage
    rw [← hB]
    refine Finset.mem_image.mpr ⟨x.rightAct φ⁻¹, hxA', ?_⟩
    calc
      (x.rightAct φ⁻¹).lambda =
          x.lambda.map ((φ⁻¹).symm.toEmbedding) :=
        BoolSeq.lambda_rightAct x φ⁻¹
      _ = x.lambda.map φ.toEmbedding := by rfl
      _ = S.map φ.toEmbedding := by rw [hxS]
      _ = S.image φ := by rw [← finset_image_perm_eq_map]
  · intro hS
    have hSin : S.image φ ∈ supportFamily A := by
      simpa [hB] using hS
    rcases Finset.mem_image.mp hSin with ⟨x, hxA, hxS⟩
    have hxA' : x.rightAct φ ∈ A := by
      have hxImage : x.rightAct φ ∈ rightActImage φ A :=
        Finset.mem_image.mpr ⟨x, hxA, rfl⟩
      simpa [hstab φ hφ] using hxImage
    rw [← hB]
    refine Finset.mem_image.mpr ⟨x.rightAct φ, hxA', ?_⟩
    calc
      (x.rightAct φ).lambda = x.lambda.map φ.symm.toEmbedding :=
        BoolSeq.lambda_rightAct x φ
      _ = (S.image φ).map φ.symm.toEmbedding := by rw [hxS]
      _ = (S.image φ).image φ.symm := by rw [← finset_image_perm_eq_map]
      _ = S := finset_image_perm_image_symm S φ

theorem MathieuM24Concrete_le_BlockFamilyAut_Witt24Blocks :
    MathieuM24Concrete ≤ Cert.BlockFamilyAut Cert.Witt24Blocks :=
  subgroup_le_BlockFamilyAut_of_rightAct_stable_supportFamily
    MathieuM24Concrete
    PermGroupBoolean.Q2nono.M24WittOrbit
    Cert.Witt24Blocks
    (fun σ hσ =>
      PermGroupBoolean.Q2nono.M24WittOrbit_stabilized_by_Mathieu_M24 σ hσ)
    M24_supportFamily_eq_Witt24Blocks

theorem MathieuM23Concrete_le_BlockFamilyAut_Witt23Blocks :
    MathieuM23Concrete ≤ Cert.BlockFamilyAut Cert.Witt23Blocks :=
  subgroup_le_BlockFamilyAut_of_rightAct_stable_supportFamily
    MathieuM23Concrete
    PermGroupBoolean.Q2nono.M23WittOrbit
    Cert.Witt23Blocks
    (fun σ hσ =>
      PermGroupBoolean.Q2nono.M23WittOrbit_stabilized_by_Mathieu_M23 σ hσ)
    M23_supportFamily_eq_Witt23Blocks

/-- A block-family automorphism of a support family stabilizes the underlying
Boolean reserve after applying the inverse right action. -/
theorem rightActImage_inv_eq_of_mem_BlockFamilyAut_supportFamily
    {n : Nat} (A : Finset (BoolSeq n)) (B : Finset (Finset (Fin n)))
    (hB : supportFamily A = B) {φ : Equiv.Perm (Fin n)}
    (hφ : φ ∈ Cert.BlockFamilyAut B) :
    rightActImage φ⁻¹ A = A := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hyA, rfl⟩
    apply support_mem_of_lambda_mem
    rw [hB]
    have hySupport : y.lambda ∈ B := by
      rw [← hB]
      exact Finset.mem_image.mpr ⟨y, hyA, rfl⟩
    have hyImage : y.lambda.image φ ∈ B := (hφ y.lambda).mp hySupport
    have hLam :
        (y.rightAct φ⁻¹).lambda = y.lambda.image φ := by
      calc
        (y.rightAct φ⁻¹).lambda =
          y.lambda.map ((φ⁻¹).symm.toEmbedding) :=
          BoolSeq.lambda_rightAct y φ⁻¹
        _ = y.lambda.map φ.toEmbedding := by rfl
        _ = y.lambda.image φ := by rw [← finset_image_perm_eq_map]
    rwa [hLam]
  · intro hxA
    have hzA : x.rightAct φ ∈ A := by
      apply support_mem_of_lambda_mem
      rw [hB]
      have hxSupport : x.lambda ∈ B := by
        rw [← hB]
        exact Finset.mem_image.mpr ⟨x, hxA, rfl⟩
      have hφinv : φ⁻¹ ∈ Cert.BlockFamilyAut B :=
        (Cert.BlockFamilyAut B).inv_mem hφ
      have hxImage : x.lambda.image φ.symm ∈ B :=
        (hφinv x.lambda).mp hxSupport
      have hLam :
          (x.rightAct φ).lambda = x.lambda.image φ.symm := by
        calc
          (x.rightAct φ).lambda = x.lambda.map φ.symm.toEmbedding :=
            BoolSeq.lambda_rightAct x φ
          _ = x.lambda.image φ.symm := by rw [← finset_image_perm_eq_map]
      rwa [hLam]
    refine Finset.mem_image.mpr ⟨x.rightAct φ, hzA, ?_⟩
    rw [← BoolSeq.rightAct_mul]
    simp

theorem BlockFamilyAut_Witt24_eq_concrete_of_reverse
    (hrev : PermGroupBoolean.Q2nono.M24WittOrbit_stabilizer_reverse_statement) :
    Cert.BlockFamilyAut Cert.Witt24Blocks = MathieuM24Concrete := by
  apply le_antisymm
  · intro φ hφ
    have hstab :
        rightActImage φ⁻¹ PermGroupBoolean.Q2nono.M24WittOrbit =
          PermGroupBoolean.Q2nono.M24WittOrbit :=
      rightActImage_inv_eq_of_mem_BlockFamilyAut_supportFamily
        PermGroupBoolean.Q2nono.M24WittOrbit
        Cert.Witt24Blocks
        M24_supportFamily_eq_Witt24Blocks
        hφ
    have hinv : φ⁻¹ ∈ MathieuM24Concrete := hrev φ⁻¹ hstab
    simpa using MathieuM24Concrete.inv_mem hinv
  · exact MathieuM24Concrete_le_BlockFamilyAut_Witt24Blocks

theorem BlockFamilyAut_Witt23_eq_concrete_of_reverse
    (hrev : PermGroupBoolean.Q2nono.M23WittOrbit_stabilizer_reverse_statement) :
    Cert.BlockFamilyAut Cert.Witt23Blocks = MathieuM23Concrete := by
  apply le_antisymm
  · intro φ hφ
    have hstab :
        rightActImage φ⁻¹ PermGroupBoolean.Q2nono.M23WittOrbit =
          PermGroupBoolean.Q2nono.M23WittOrbit :=
      rightActImage_inv_eq_of_mem_BlockFamilyAut_supportFamily
        PermGroupBoolean.Q2nono.M23WittOrbit
        Cert.Witt23Blocks
        M23_supportFamily_eq_Witt23Blocks
        hφ
    have hinv : φ⁻¹ ∈ MathieuM23Concrete := hrev φ⁻¹ hstab
    simpa using MathieuM23Concrete.inv_mem hinv
  · exact MathieuM23Concrete_le_BlockFamilyAut_Witt23Blocks

/-- The published `Cert.MathieuM24` name is definitionally the concrete closure. -/
def MathieuM24OpaqueMatchesConcrete : Prop :=
  Cert.MathieuM24 = MathieuM24Concrete

/-- The published `Cert.MathieuM23` name is definitionally the concrete closure. -/
def MathieuM23OpaqueMatchesConcrete : Prop :=
  Cert.MathieuM23 = MathieuM23Concrete

theorem MathieuM24_matches_concrete : MathieuM24OpaqueMatchesConcrete := by
  unfold MathieuM24OpaqueMatchesConcrete
  rfl

theorem MathieuM23_matches_concrete : MathieuM23OpaqueMatchesConcrete := by
  unfold MathieuM23OpaqueMatchesConcrete
  rfl

theorem Aut_Witt24_eq_M24_of_concrete_reverse_and_identification
    (hrev : PermGroupBoolean.Q2nono.M24WittOrbit_stabilizer_reverse_statement)
    (hid : MathieuM24OpaqueMatchesConcrete) :
    Cert.BlockFamilyAut Cert.Witt24Blocks = Cert.MathieuM24 := by
  unfold MathieuM24OpaqueMatchesConcrete at hid
  rw [hid]
  exact BlockFamilyAut_Witt24_eq_concrete_of_reverse hrev

theorem Aut_Witt23_eq_M23_of_concrete_reverse_and_identification
    (hrev : PermGroupBoolean.Q2nono.M23WittOrbit_stabilizer_reverse_statement)
    (hid : MathieuM23OpaqueMatchesConcrete) :
    Cert.BlockFamilyAut Cert.Witt23Blocks = Cert.MathieuM23 := by
  unfold MathieuM23OpaqueMatchesConcrete at hid
  rw [hid]
  exact BlockFamilyAut_Witt23_eq_concrete_of_reverse hrev

theorem Aut_Witt24_eq_M24_of_concrete_reverse
    (hrev : PermGroupBoolean.Q2nono.M24WittOrbit_stabilizer_reverse_statement) :
    Cert.BlockFamilyAut Cert.Witt24Blocks = Cert.MathieuM24 :=
  Aut_Witt24_eq_M24_of_concrete_reverse_and_identification
    hrev MathieuM24_matches_concrete

theorem Aut_Witt23_eq_M23_of_concrete_reverse
    (hrev : PermGroupBoolean.Q2nono.M23WittOrbit_stabilizer_reverse_statement) :
    Cert.BlockFamilyAut Cert.Witt23Blocks = Cert.MathieuM23 :=
  Aut_Witt23_eq_M23_of_concrete_reverse_and_identification
    hrev MathieuM23_matches_concrete

noncomputable instance : Fintype MathieuM24Concrete := by
  classical
  exact Subtype.fintype _

noncomputable instance : Fintype PermGroupBoolean.Q2nono.M24WittOrbitStabilizer := by
  classical
  exact Subtype.fintype
    (fun σ : Equiv.Perm (Fin 24) =>
      σ ∈ PermGroupBoolean.Q2nono.M24WittOrbitStabilizer)

noncomputable instance : Fintype MathieuM23Concrete := by
  classical
  exact Subtype.fintype _

/--
Cardinality route for the remaining M24 reverse direction.

This theorem is intentionally conditional: the repository does not currently
contain an executable proof of either displayed cardinal fact for the degree-24
generator closure/stabilizer pair.
-/
theorem M24_reverse_of_card_bounds
    (hstabilizer :
      Fintype.card PermGroupBoolean.Q2nono.M24WittOrbitStabilizer ≤ 244823040)
    (hgroup : 244823040 ≤ Fintype.card MathieuM24Concrete) :
    PermGroupBoolean.Q2nono.M24WittOrbit_stabilizer_reverse_statement := by
  have hEq :
      MathieuM24Concrete = PermGroupBoolean.Q2nono.M24WittOrbitStabilizer := by
    apply Subgroup.eq_of_le_of_card_ge
      PermGroupBoolean.Q2nono.Mathieu_M24_le_M24WittOrbitStabilizer
    have hcard :
        Fintype.card PermGroupBoolean.Q2nono.M24WittOrbitStabilizer ≤
          Fintype.card MathieuM24Concrete :=
      hstabilizer.trans hgroup
    simpa only [Nat.card_eq_fintype_card] using hcard
  intro σ hσ
  change σ ∈ PermGroupBoolean.Q2nono.M24WittOrbitStabilizer at hσ
  rw [← hEq] at hσ
  exact hσ

/--
Cardinality route for the remaining M23 reverse direction.

`Mathieu_M23_ReverseCardBound` already reduces the stabilizer bound
`≤ 10200960` to a finite `≤ 48` fiber-count statement; the concrete group
order lower bound is still a separate certificate if one wants a pure
cardinality proof.
-/
theorem M23_reverse_of_card_bounds
    (hstabilizer :
      Fintype.card PermGroupBoolean.Q2nono.M23WittOrbitStabilizer ≤ 10200960)
    (hgroup : 10200960 ≤ Fintype.card MathieuM23Concrete) :
    PermGroupBoolean.Q2nono.M23WittOrbit_stabilizer_reverse_statement := by
  have hEq :
      MathieuM23Concrete = PermGroupBoolean.Q2nono.M23WittOrbitStabilizer := by
    apply Subgroup.eq_of_le_of_card_ge
      PermGroupBoolean.Q2nono.Mathieu_M23_le_M23WittOrbitStabilizer
    have hcard :
        Fintype.card PermGroupBoolean.Q2nono.M23WittOrbitStabilizer ≤
          Fintype.card MathieuM23Concrete :=
      hstabilizer.trans hgroup
    simpa only [Nat.card_eq_fintype_card] using hcard
  intro σ hσ
  change σ ∈ PermGroupBoolean.Q2nono.M23WittOrbitStabilizer at hσ
  rw [← hEq] at hσ
  exact hσ

theorem M23_reverse_of_fiber_bound_and_group_card
    (hfiber : PermGroupBoolean.Q2nono.M23StabilizerFiber_card_le_48_statement)
    (hgroup : 10200960 ≤ Fintype.card MathieuM23Concrete) :
    PermGroupBoolean.Q2nono.M23WittOrbit_stabilizer_reverse_statement :=
  M23_reverse_of_card_bounds
    (PermGroupBoolean.Q2nono.M23WittOrbitStabilizer_card_le_10200960_of_fiber_bound
      hfiber)
    hgroup

/-!
Conclusion for this round:

The forward direction is Lean-proved for the concrete generator closures, and
the published names `Cert.MathieuM24/Cert.MathieuM23` now reduce to those
closures.  The formerly external equality axioms in `Certificates.lean` have
therefore been removed rather than restated.  Exact equality with
`BlockFamilyAut` is available from
`Aut_Witt2*_eq_M2*_of_concrete_reverse` once the corresponding reverse
stabilizer/order certificate is supplied.
-/

end AutWittAnalysis

end PermGroupBoolean.Q2nono.Q2B2
