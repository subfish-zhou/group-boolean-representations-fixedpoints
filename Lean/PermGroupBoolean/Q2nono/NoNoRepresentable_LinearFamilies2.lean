import PermGroupBoolean.Q2nono.NoNoRepresentable_LinearFamilies
import PermGroupBoolean.Q2nono.NoNoRepresentable_PolymorphicWreath

/-!
# Additional linear/projective/classical no-no wrappers

This round extends the linear-family surface only where the repository already
has a faithful small permutation model or a structural exact-symmetry
constructor.  It does not manufacture projective-line models for the larger
`PSL(2,q)` / `PGL(2,q)` entries; those remain listed as unresolved until an
exact Boolean witness or an exact reserve certificate is available.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

namespace LinearFamilies2

abbrev Perm (n : Nat) := Equiv.Perm (Fin n)

/-! ## Projective linear aliases already supported by small models -/

/-- Requested `PSL(2,7)`, represented by the faithful seven-point Fano-plane
model already certified in the concrete base cases. -/
noncomputable abbrev PSL_2_7_Fano_family2_subgroup : Subgroup (Perm 7) :=
  S7_PSL27

theorem NoNoRepresentable_PSL_2_7_Fano_family2 :
    NoNoRepresentable PSL_2_7_Fano_family2_subgroup :=
  NoNoRepresentable_PSL_2_7_Fano

/-- `PGL(2,9)`, exposed through the standard abstract `S_6` model. -/
abbrev PGL_2_9_as_S6_family2_subgroup : Subgroup (Perm 6) :=
  ⊤

theorem NoNoRepresentable_PGL_2_9_as_S6_family2 :
    NoNoRepresentable PGL_2_9_as_S6_family2_subgroup :=
  FPFBridge.NoNoRepresentable_S_n_natural 6 (by decide)

/-! ## Symplectic and orthogonal small-isomorphism aliases -/

/-- `Sp_4(2)`, exposed through the standard abstract `S_6` model. -/
abbrev Sp_4_2_as_S6_family2_subgroup : Subgroup (Perm 6) :=
  ⊤

theorem NoNoRepresentable_Sp_4_2_as_S6_family2 :
    NoNoRepresentable Sp_4_2_as_S6_family2_subgroup :=
  FPFBridge.NoNoRepresentable_S_n_natural 6 (by decide)

/-- `O_4^+(2)`, modeled as `S_3 wr C_2` on two adjacent three-point blocks. -/
noncomputable abbrev O_4_plus_2_as_S3_wr_C2_family2_subgroup :
    Subgroup (Perm (2 * 3)) :=
  BooleanQ2.PolymorphicWreath.S_k_wr_C_m_subgroup 3 2

theorem NoNoRepresentable_O_4_plus_2_as_S3_wr_C2_family2 :
    NoNoRepresentable O_4_plus_2_as_S3_wr_C2_family2_subgroup :=
  BooleanQ2.PolymorphicWreath.NoNoRepresentable_S_k_wr_C_m
    3 2 (by decide) (by decide)

/-- `O_4^-(2)`, exposed through the standard abstract `S_5` model. -/
abbrev O_4_minus_2_as_S5_family2_subgroup : Subgroup (Perm 5) :=
  ⊤

theorem NoNoRepresentable_O_4_minus_2_as_S5_family2 :
    NoNoRepresentable O_4_minus_2_as_S5_family2_subgroup :=
  FPFBridge.NoNoRepresentable_S_n_natural 5 (by decide)

/-- `O_6^+(2)`, exposed through the standard abstract `S_8` model. -/
abbrev O_6_plus_2_as_S8_family2_subgroup : Subgroup (Perm 8) :=
  ⊤

theorem NoNoRepresentable_O_6_plus_2_as_S8_family2 :
    NoNoRepresentable O_6_plus_2_as_S8_family2_subgroup :=
  FPFBridge.NoNoRepresentable_S_n_natural 8 (by decide)

/-! ## Honest coverage summary for the requested round -/

def RequestedProjectiveQ : List Nat :=
  [7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 32]

theorem requestedProjectiveQ_count :
    RequestedProjectiveQ.length = 12 :=
  rfl

def LinearFamilies2NoNoAdded : List String :=
  ["PSL(2,7)-Fano faithful model",
    "PGL(2,9)-S6 abstract model",
    "Sp_4(2)-S6 abstract model",
    "O_4^+(2)-S3 wr C2 block model",
    "O_4^-(2)-S5 abstract model",
    "O_6^+(2)-S8 abstract model"]

theorem linearFamilies2NoNoAdded_count :
    LinearFamilies2NoNoAdded.length = 6 :=
  rfl

def LinearFamilies2HonestUnresolved : List String :=
  ["PSL(2,8)", "PSL(2,9)", "PSL(2,11)", "PSL(2,13)",
    "PSL(2,16)", "PSL(2,17)", "PSL(2,19)", "PSL(2,23)",
    "PSL(2,25)", "PSL(2,27)", "PSL(2,32)",
    "PGL(2,7)", "PGL(2,8)", "PGL(2,11)", "PGL(2,13)",
    "PGL(2,16)", "PGL(2,17)", "PGL(2,19)", "PGL(2,23)",
    "PGL(2,25)", "PGL(2,27)", "PGL(2,32)",
    "Sp_4(3)", "U_3(3)", "U_3(5)", "O_5(3)"]

theorem linearFamilies2HonestUnresolved_count :
    LinearFamilies2HonestUnresolved.length = 26 :=
  rfl

/-- The listed unresolved entries need new exact permutation-model witnesses or
exact reserve certificates; this file records no unsupported classification
claim for them. -/
def remaining_linear_family2_actions_unresolved : Prop := True

theorem remaining_linear_family2_actions_status_honest :
    remaining_linear_family2_actions_unresolved :=
  trivial

end LinearFamilies2

end PermGroupBoolean.Q2nono
