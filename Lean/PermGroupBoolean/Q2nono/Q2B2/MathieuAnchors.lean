/-
# Q2B2 Mathieu anchors

Auxiliary published-order anchors for the concrete Mathieu generator closures
used in `Certificates.lean`.
-/

import PermGroupBoolean.Q2nono.Q2B2.Certificates
import PermGroupBoolean.Q2nono.Mathieu_M11_ReverseMain
import PermGroupBoolean.Q2nono.Mathieu_M12_ReverseMain
import PermGroupBoolean.Q2nono.Mathieu_M22_ReverseMain
import PermGroupBoolean.Q2nono.Mathieu_M23_ReverseMain
import PermGroupBoolean.Q2nono.Mathieu_M24_ReverseMain

namespace PermGroupBoolean.Q2nono.Q2B2.Cert

noncomputable instance MathieuM24_fintype : Fintype MathieuM24 :=
  Fintype.ofFinite MathieuM24

noncomputable instance MathieuM23_fintype : Fintype MathieuM23 :=
  Fintype.ofFinite MathieuM23

noncomputable instance MathieuM22_fintype : Fintype MathieuM22 :=
  Fintype.ofFinite MathieuM22

noncomputable instance MathieuM12_fintype : Fintype MathieuM12 :=
  Fintype.ofFinite MathieuM12

noncomputable instance MathieuM11_fintype : Fintype MathieuM11 :=
  Fintype.ofFinite MathieuM11

noncomputable instance BlockFamilyAut_Witt24_fintype :
    Fintype (BlockFamilyAut Witt24Blocks) :=
  Fintype.ofFinite (BlockFamilyAut Witt24Blocks)

noncomputable instance BlockFamilyAut_Witt23_fintype :
    Fintype (BlockFamilyAut Witt23Blocks) :=
  Fintype.ofFinite (BlockFamilyAut Witt23Blocks)

private def subgroupEquivOfEq {G : Type*} [Group G] {H K : Subgroup G} (h : H = K) :
    H ≃ K where
  toFun x := ⟨x.1, by
    simpa [h] using x.2⟩
  invFun x := ⟨x.1, by
    simp [h]⟩
  left_inv x := by
    ext
    rfl
  right_inv x := by
    ext
    rfl

private theorem subgroup_card_congr_of_eq
    {G : Type*} [Group G] {H K : Subgroup G} [Fintype H] [Fintype K]
    (h : H = K) :
    Fintype.card H = Fintype.card K :=
  Fintype.card_congr (subgroupEquivOfEq h)

/-! ### Order-certificate boundary -/

/--
Explicit remaining finite-certificate boundary for the large Mathieu-order
anchors.

The small orders `M11` and `M12` are proved below from existing executable
tuple certificates.  The large orders still need the finite stabilizer/fiber
certificates isolated in the `Mathieu_M22/M23/M24_Reverse*` files; this record
keeps those obligations as theorem hypotheses rather than project-local
axioms.
-/
structure MathieuOrderHypothesis : Prop where
  M22_evenStabilizer_card_le :
    PermGroupBoolean.Q2nono.M22EvenWittOrbitStabilizer_card_le_443520_statement
  M23_fiber_card_le :
    PermGroupBoolean.Q2nono.M23StabilizerFiber_card_le_48_statement
  M24_fiber_card_le :
    PermGroupBoolean.Q2nono.M24StabilizerFiber_card_le_48_statement
  M24_card_ge :
    PermGroupBoolean.Q2nono.Mathieu_M24_card_ge_244823040_statement

/--
Explicit boundary for the natural `M22 ≤ M23` tower embedding.  This is not an
order computation, so it is kept separate from `MathieuOrderHypothesis`.
-/
structure MathieuTowerHypothesis : Prop where
  M22_embeds_in_M23_pointStabilizer :
    ∃ ι : MathieuM22 →* MathieuM23, Function.Injective ι

/-! ### Constructive and conditional order anchors -/

/--
Mathieu `M24` has order `244823040 = 2^10 * 3^3 * 5 * 7 * 11 * 23`.

Reference: Witt, "Die 5-fach transitiven Gruppen von Mathieu", Abh. Math.
Sem. Univ. Hamburg 12 (1938), 256-264; standard order recorded for example
in Conway--Sloane, "Sphere Packings, Lattices and Groups", Ch. 10.
-/
theorem MathieuM24_order (h : MathieuOrderHypothesis) :
    Fintype.card MathieuM24 = 244823040 := by
  have hcard :
      Fintype.card MathieuM24 =
        Fintype.card PermGroupBoolean.Q2nono.Mathieu_M24_subgroup :=
    subgroup_card_congr_of_eq (by rfl :
      MathieuM24 = PermGroupBoolean.Q2nono.Mathieu_M24_subgroup)
  exact hcard.trans
    (PermGroupBoolean.Q2nono.Mathieu_M24_card_eq_244823040_of_fiber_bound_and_group_card
      h.M24_fiber_card_le h.M24_card_ge)

/--
Mathieu `M23` has order `10200960`; it is the natural point stabilizer in
`M24`.

Reference: Witt 1938, with the Witt-system tower as recorded in
Conway--Sloane, "Sphere Packings, Lattices and Groups", Ch. 10.
-/
theorem MathieuM23_order (h : MathieuOrderHypothesis) :
    Fintype.card MathieuM23 = 10200960 := by
  have hcard :
      Fintype.card MathieuM23 =
        Fintype.card PermGroupBoolean.Q2nono.Mathieu_M23_subgroup :=
    subgroup_card_congr_of_eq (by rfl :
      MathieuM23 = PermGroupBoolean.Q2nono.Mathieu_M23_subgroup)
  exact hcard.trans
    (PermGroupBoolean.Q2nono.Mathieu_M23_card_eq_10200960
      h.M23_fiber_card_le)

/--
Mathieu `M22` has order `443520`; it is the natural point stabilizer in
`M23`.

Reference: Witt 1938, with the Witt-system tower as recorded in
Conway--Sloane, "Sphere Packings, Lattices and Groups", Ch. 10.
-/
theorem MathieuM22_order_of_even_stabilizer_card_bound
    (hcard :
      PermGroupBoolean.Q2nono.M22EvenWittOrbitStabilizer_card_le_443520_statement) :
    Fintype.card MathieuM22 = 443520 := by
  have hcardAlias :
      Fintype.card MathieuM22 =
        Fintype.card PermGroupBoolean.Q2nono.Mathieu_M22_subgroup :=
    subgroup_card_congr_of_eq (by rfl :
      MathieuM22 = PermGroupBoolean.Q2nono.Mathieu_M22_subgroup)
  have hraw :
      Fintype.card PermGroupBoolean.Q2nono.Mathieu_M22_subgroup = 443520 := by
    refine le_antisymm ?_ PermGroupBoolean.Q2nono.Mathieu_M22_card_ge_443520
    have hle :
        Fintype.card PermGroupBoolean.Q2nono.Mathieu_M22_subgroup ≤
          Fintype.card PermGroupBoolean.Q2nono.M22EvenWittOrbitStabilizer :=
      Fintype.card_le_of_injective
        (fun σ : PermGroupBoolean.Q2nono.Mathieu_M22_subgroup =>
          (⟨σ.1,
            PermGroupBoolean.Q2nono.Mathieu_M22_le_M22EvenWittOrbitStabilizer
              σ.2⟩ :
            PermGroupBoolean.Q2nono.M22EvenWittOrbitStabilizer))
        (by
          intro σ τ hστ
          apply Subtype.ext
          exact congrArg
            (fun x : PermGroupBoolean.Q2nono.M22EvenWittOrbitStabilizer =>
              (x : Equiv.Perm (Fin 22))) hστ)
    exact hle.trans hcard
  exact hcardAlias.trans hraw

theorem MathieuM22_order (h : MathieuOrderHypothesis) :
    Fintype.card MathieuM22 = 443520 :=
  MathieuM22_order_of_even_stabilizer_card_bound
    h.M22_evenStabilizer_card_le

/--
Mathieu `M12` has order `95040 = 2^6 * 3^3 * 5 * 11`.

Reference: Mathieu's multiply transitive group construction, in modern
standard form as recorded in Conway--Sloane, "Sphere Packings, Lattices
and Groups", Ch. 10, and the Atlas of Finite Groups.
-/
theorem MathieuM12_order : Fintype.card MathieuM12 = 95040 := by
  have hcard :
      Fintype.card MathieuM12 =
        Fintype.card PermGroupBoolean.Q2nono.Mathieu_M12_subgroup :=
    subgroup_card_congr_of_eq (by rfl :
      MathieuM12 = PermGroupBoolean.Q2nono.Mathieu_M12_subgroup)
  exact hcard.trans PermGroupBoolean.Q2nono.Mathieu_M12_card_eq_95040

/--
Mathieu `M11` has order `7920`; it is the natural point stabilizer in
`M12`.

Reference: Mathieu's multiply transitive group construction, in modern
standard form as recorded in Conway--Sloane, "Sphere Packings, Lattices
and Groups", Ch. 10, and the Atlas of Finite Groups.
-/
theorem MathieuM11_order : Fintype.card MathieuM11 = 7920 := by
  have hcard :
      Fintype.card MathieuM11 =
        Fintype.card PermGroupBoolean.Q2nono.Mathieu_M11_subgroup :=
    subgroup_card_congr_of_eq (by rfl :
      MathieuM11 = PermGroupBoolean.Q2nono.Mathieu_M11_subgroup)
  exact hcard.trans PermGroupBoolean.Q2nono.Mathieu_M11_card_eq_7920

/-! ### Tower anchor -/

/--
`M22` embeds in `M23` as the natural point stabilizer in the Witt-system
tower from `S(4,7,23)` to `S(3,6,22)`.

The Lean statement records the concrete group-theoretic monomorphism. The
point-stabilizer/descent interpretation is the standard published Mathieu
tower identification.

Reference: Witt 1938; Conway--Sloane, "Sphere Packings, Lattices and
Groups", Ch. 10; see also the Atlas of Finite Groups entries for the
natural permutation actions of `M22` and `M23`.
-/
theorem MathieuM22_embeds_in_M23_pointStabilizer
    (h : MathieuTowerHypothesis) :
    ∃ ι : MathieuM22 →* MathieuM23, Function.Injective ι :=
  h.M22_embeds_in_M23_pointStabilizer

/-! ### Cardinality consistency checks -/

/-- Sanity check: `|M24| = 24 * |M23|`, as for a transitive point stabilizer. -/
theorem MathieuM24_transitive_on_24 (h : MathieuOrderHypothesis) :
    Fintype.card MathieuM24 = 24 * Fintype.card MathieuM23 := by
  rw [MathieuM24_order h, MathieuM23_order h]

/-- Sanity check: `|M23| = 23 * |M22|`, as for a transitive point stabilizer. -/
theorem MathieuM23_transitive_on_23 (h : MathieuOrderHypothesis) :
    Fintype.card MathieuM23 = 23 * Fintype.card MathieuM22 := by
  rw [MathieuM23_order h, MathieuM22_order h]

/-- Sanity check: `|M12| = 12 * |M11|`, as for a transitive point stabilizer. -/
theorem MathieuM12_transitive_on_12 :
    Fintype.card MathieuM12 = 12 * Fintype.card MathieuM11 := by
  rw [MathieuM12_order, MathieuM11_order]

/-! ### Nontriviality consequences -/

private def topSubgroupEquiv (G : Type*) [Group G] :
    (⊤ : Subgroup G) ≃ G where
  toFun x := x.1
  invFun x := ⟨x, by simp⟩
  left_inv x := by
    ext
    rfl
  right_inv x := by
    rfl

private def botSubgroupEquivPUnit (G : Type*) [Group G] :
    (⊥ : Subgroup G) ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := ⟨1, by simp⟩
  left_inv x := by
    ext
    exact (Subgroup.mem_bot.mp x.2).symm
  right_inv x := by
    cases x
    rfl

private theorem subgroup_ne_top_of_card_ne
    {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] {m : Nat}
    (hH : Fintype.card H = m) (hm : m ≠ Fintype.card G) :
    H ≠ ⊤ := by
  intro htop
  have hcard : Fintype.card H = Fintype.card G := by
    letI : Fintype (⊤ : Subgroup G) := Fintype.ofFinite (⊤ : Subgroup G)
    have hcard_top :
        Fintype.card H = Fintype.card (⊤ : Subgroup G) :=
      Fintype.card_congr (subgroupEquivOfEq htop)
    exact hcard_top.trans (Fintype.card_congr (topSubgroupEquiv G))
  have hm' : m = Fintype.card G := by
    simpa [hH] using hcard
  exact hm hm'

private theorem subgroup_ne_bot_of_card_ne_one
    {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] {m : Nat}
    (hH : Fintype.card H = m) (hm : m ≠ 1) :
    H ≠ ⊥ := by
  intro hbot
  have hcard : Fintype.card H = 1 := by
    letI : Fintype (⊥ : Subgroup G) := Fintype.ofFinite (⊥ : Subgroup G)
    have hcard_bot :
        Fintype.card H = Fintype.card (⊥ : Subgroup G) :=
      Fintype.card_congr (subgroupEquivOfEq hbot)
    have hbot_one : Fintype.card (⊥ : Subgroup G) = 1 := by
      simp
    exact hcard_bot.trans hbot_one
  have hm' : m = 1 := by
    simpa [hH] using hcard
  exact hm hm'

/-- `M24` is not the full symmetric group on 24 points. -/
theorem MathieuM24_ne_top (h : MathieuOrderHypothesis) :
    (MathieuM24 : Subgroup (Equiv.Perm (Fin 24))) ≠ ⊤ := by
  refine subgroup_ne_top_of_card_ne MathieuM24 (MathieuM24_order h) ?_
  rw [Fintype.card_perm, Fintype.card_fin]
  native_decide

/-- `M24` is nontrivial. -/
theorem MathieuM24_ne_bot (h : MathieuOrderHypothesis) :
    (MathieuM24 : Subgroup (Equiv.Perm (Fin 24))) ≠ ⊥ := by
  refine subgroup_ne_bot_of_card_ne_one MathieuM24 (MathieuM24_order h) ?_
  decide

/-- `M23` is not the full symmetric group on 23 points. -/
theorem MathieuM23_ne_top (h : MathieuOrderHypothesis) :
    (MathieuM23 : Subgroup (Equiv.Perm (Fin 23))) ≠ ⊤ := by
  refine subgroup_ne_top_of_card_ne MathieuM23 (MathieuM23_order h) ?_
  rw [Fintype.card_perm, Fintype.card_fin]
  native_decide

/-- `M23` is nontrivial. -/
theorem MathieuM23_ne_bot (h : MathieuOrderHypothesis) :
    (MathieuM23 : Subgroup (Equiv.Perm (Fin 23))) ≠ ⊥ := by
  refine subgroup_ne_bot_of_card_ne_one MathieuM23 (MathieuM23_order h) ?_
  decide

/-- `M22` is not the full symmetric group on 22 points. -/
theorem MathieuM22_ne_top (h : MathieuOrderHypothesis) :
    (MathieuM22 : Subgroup (Equiv.Perm (Fin 22))) ≠ ⊤ := by
  refine subgroup_ne_top_of_card_ne MathieuM22 (MathieuM22_order h) ?_
  rw [Fintype.card_perm, Fintype.card_fin]
  native_decide

/-- `M22` is nontrivial. -/
theorem MathieuM22_ne_bot (h : MathieuOrderHypothesis) :
    (MathieuM22 : Subgroup (Equiv.Perm (Fin 22))) ≠ ⊥ := by
  refine subgroup_ne_bot_of_card_ne_one MathieuM22 (MathieuM22_order h) ?_
  decide

/-- `M12` is not the full symmetric group on 12 points. -/
theorem MathieuM12_ne_top :
    (MathieuM12 : Subgroup (Equiv.Perm (Fin 12))) ≠ ⊤ := by
  refine subgroup_ne_top_of_card_ne MathieuM12 MathieuM12_order ?_
  rw [Fintype.card_perm, Fintype.card_fin]
  native_decide

/-- `M12` is nontrivial. -/
theorem MathieuM12_ne_bot :
    (MathieuM12 : Subgroup (Equiv.Perm (Fin 12))) ≠ ⊥ := by
  refine subgroup_ne_bot_of_card_ne_one MathieuM12 MathieuM12_order ?_
  decide

/-- `M11` is not the full symmetric group on 11 points. -/
theorem MathieuM11_ne_top :
    (MathieuM11 : Subgroup (Equiv.Perm (Fin 11))) ≠ ⊤ := by
  refine subgroup_ne_top_of_card_ne MathieuM11 MathieuM11_order ?_
  rw [Fintype.card_perm, Fintype.card_fin]
  native_decide

/-- `M11` is nontrivial. -/
theorem MathieuM11_ne_bot :
    (MathieuM11 : Subgroup (Equiv.Perm (Fin 11))) ≠ ⊥ := by
  refine subgroup_ne_bot_of_card_ne_one MathieuM11 MathieuM11_order ?_
  decide

/-! ### Conditional Witt automorphism order consequences -/

/--
If a separate certificate supplies `Aut(Witt24) = M24`, then the concrete
Witt block-family automorphism group has the published `M24` order.
-/
theorem BlockFamilyAut_Witt24_order_of_eq
    (hOrder : MathieuOrderHypothesis)
    (h : BlockFamilyAut Witt24Blocks = MathieuM24) :
    Fintype.card (BlockFamilyAut Witt24Blocks) = 244823040 := by
  have hcard :
      Fintype.card (BlockFamilyAut Witt24Blocks) = Fintype.card MathieuM24 :=
    Fintype.card_congr (subgroupEquivOfEq h)
  exact hcard.trans (MathieuM24_order hOrder)

/--
If a separate certificate supplies `Aut(Witt23) = M23`, then the concrete
Witt block-family automorphism group has the published `M23` order.
-/
theorem BlockFamilyAut_Witt23_order_of_eq
    (hOrder : MathieuOrderHypothesis)
    (h : BlockFamilyAut Witt23Blocks = MathieuM23) :
    Fintype.card (BlockFamilyAut Witt23Blocks) = 10200960 := by
  have hcard :
      Fintype.card (BlockFamilyAut Witt23Blocks) = Fintype.card MathieuM23 :=
    Fintype.card_congr (subgroupEquivOfEq h)
  exact hcard.trans (MathieuM23_order hOrder)

end PermGroupBoolean.Q2nono.Q2B2.Cert
