import PermGroupBoolean.Q2fpf.GroundOrbitFinPartitionData
import PermGroupBoolean.Q2fpf.InvariantBinaryPartitionCoordinates
import PermGroupBoolean.Q2fpf.ArbitraryRegularActionFPF

open Function
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

abbrev GroundPerm (n : ℕ) := Equiv.Perm (Fin n)

variable {N : ℕ}

/-- The union of the first `k` blocks in the canonical numbering of the
`G`-ground orbits.  Values `k ≥ m` are harmless and give the whole carrier. -/
noncomputable def groundOrbitPrefix
    (G : Subgroup (GroundPerm N)) (k : ℕ) : Set (Fin N) :=
  {i | ((groundOrbitFinPartitionData G).blockIndex i).val < k}

@[simp] theorem mem_groundOrbitPrefix_iff
    (G : Subgroup (GroundPerm N)) (k : ℕ) (i : Fin N) :
    i ∈ groundOrbitPrefix G k ↔
      ((groundOrbitFinPartitionData G).blockIndex i).val < k :=
  Iff.rfl

/-- Every canonical orbit prefix is setwise stable under the actual group. -/
theorem groundOrbitPrefix_stable
    (G : Subgroup (GroundPerm N)) (k : ℕ) :
    ∀ g : G, ∀ i : Fin N,
      i ∈ groundOrbitPrefix G k ↔ g.1 i ∈ groundOrbitPrefix G k := by
  intro g i
  change
    ((groundOrbitFinPartitionData G).blockIndex i).val < k ↔
      ((groundOrbitFinPartitionData G).blockIndex (g.1 i)).val < k
  rw [groundOrbitFinPartitionData_block_stable G g.2 i]

/-- The exact block at a canonical ground-orbit label. -/
noncomputable def canonicalGroundOrbit
    (G : Subgroup (GroundPerm N))
    (b : Fin (groundOrbitFinPartitionData G).m) : Set (Fin N) :=
  (groundOrbitFinPartitionData G).block b

/-- Every individual canonical ground orbit is stable. -/
theorem canonicalGroundOrbit_stable
    (G : Subgroup (GroundPerm N))
    (b : Fin (groundOrbitFinPartitionData G).m) :
    ∀ g : G, ∀ i : Fin N,
      i ∈ canonicalGroundOrbit G b ↔ g.1 i ∈ canonicalGroundOrbit G b := by
  intro g i
  change
    i ∈ (groundOrbitFinPartitionData G).block b ↔
      g.1 i ∈ (groundOrbitFinPartitionData G).block b
  rw [(groundOrbitFinPartitionData G).mem_block_iff,
    (groundOrbitFinPartitionData G).mem_block_iff]
  rw [groundOrbitFinPartitionData_block_stable G g.2 i]

/-- The complement of an individual orbit is stable as well. -/
theorem canonicalGroundOrbit_compl_stable
    (G : Subgroup (GroundPerm N))
    (b : Fin (groundOrbitFinPartitionData G).m) :
    ∀ g : G, ∀ i : Fin N,
      i ∈ (canonicalGroundOrbit G b)ᶜ ↔
        g.1 i ∈ (canonicalGroundOrbit G b)ᶜ := by
  intro g i
  simpa using not_congr (canonicalGroundOrbit_stable G b g i)

/-- Restriction image on one canonical ground orbit.  It is expressed as the
right restriction to the complement of that orbit so that its carrier is
literally the orbit subtype used by the binary closure API. -/
noncomputable def groundOrbitRestrictionImage
    (G : Subgroup (GroundPerm N))
    (b : Fin (groundOrbitFinPartitionData G).m) :
    Subgroup (GroundPerm (rightCard (canonicalGroundOrbit G b)ᶜ)) :=
  B G (canonicalGroundOrbit G b)ᶜ
    (canonicalGroundOrbit_compl_stable G b)

/-- Source-side hypothesis saying that every actual ground-orbit restriction
image is regular.  This is a plain proposition, not nested compiler data. -/
def AllGroundOrbitRestrictionsRegular
    (G : Subgroup (GroundPerm N)) : Prop :=
  ∀ b : Fin (groundOrbitFinPartitionData G).m,
    IsRegularPermutationSubgroup (groundOrbitRestrictionImage G b)

/-- A nonempty coordinate carrier has at least one canonical ground orbit. -/
theorem groundOrbitPartition_m_pos [NeZero N]
    (G : Subgroup (GroundPerm N)) :
    0 < (groundOrbitFinPartitionData G).m := by
  let i : Fin N := ⟨0, NeZero.pos N⟩
  exact Nat.zero_lt_of_lt ((groundOrbitFinPartitionData G).blockIndex i).isLt

/-- The last canonical ground-orbit label. -/
noncomputable def lastGroundOrbitIndex [NeZero N]
    (G : Subgroup (GroundPerm N)) :
    Fin (groundOrbitFinPartitionData G).m :=
  ⟨(groundOrbitFinPartitionData G).m - 1, by
    exact Nat.sub_lt (groundOrbitPartition_m_pos G) Nat.one_pos⟩

/-- Splitting before the last quotient label leaves exactly the last orbit. -/
theorem groundOrbitPrefix_pred_compl_eq_last [NeZero N]
    (G : Subgroup (GroundPerm N)) :
    (groundOrbitPrefix G ((groundOrbitFinPartitionData G).m - 1))ᶜ =
      canonicalGroundOrbit G (lastGroundOrbitIndex G) := by
  ext i
  change
    ¬ ((groundOrbitFinPartitionData G).blockIndex i).val <
        (groundOrbitFinPartitionData G).m - 1 ↔
      i ∈ (groundOrbitFinPartitionData G).block (lastGroundOrbitIndex G)
  rw [(groundOrbitFinPartitionData G).mem_block_iff]
  constructor
  · intro h
    apply Fin.ext
    simp only [lastGroundOrbitIndex]
    have hi := ((groundOrbitFinPartitionData G).blockIndex i).isLt
    have hm := groundOrbitPartition_m_pos G
    omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [lastGroundOrbitIndex] at hv
    omega

/-- Regularity of a restriction image is independent of the presentation of an
equal stable subset (and of the proof of stability). -/
theorem isRegular_B_congr
    (G : Subgroup (GroundPerm N)) {U V : Set (Fin N)}
    (hU : ∀ g : G, ∀ i : Fin N, i ∈ U ↔ g.1 i ∈ U)
    (hV : ∀ g : G, ∀ i : Fin N, i ∈ V ↔ g.1 i ∈ V)
    (hUV : U = V) :
    IsRegularPermutationSubgroup (B G U hU) ↔
      IsRegularPermutationSubgroup (B G V hV) := by
  subst V
  have hp : hU = hV := Subsingleton.elim _ _
  subst hp
  rfl

/-- The last-orbit right restriction required by the binary compiler is regular
under `AllGroundOrbitRestrictionsRegular`. -/
theorem lastGroundOrbit_rightRestriction_regular [NeZero N]
    (G : Subgroup (GroundPerm N))
    (hreg : AllGroundOrbitRestrictionsRegular G) :
    IsRegularPermutationSubgroup
      (B G
        (groundOrbitPrefix G ((groundOrbitFinPartitionData G).m - 1))
        (groundOrbitPrefix_stable G _)) := by
  let b := lastGroundOrbitIndex G
  have hb := hreg b
  have hcompl := groundOrbitPrefix_pred_compl_eq_last G
  have hpref :
      groundOrbitPrefix G ((groundOrbitFinPartitionData G).m - 1) =
        (canonicalGroundOrbit G b)ᶜ := by
    apply compl_injective
    simpa [b] using hcompl
  exact (isRegular_B_congr G
    (groundOrbitPrefix_stable G _)
    (canonicalGroundOrbit_compl_stable G b) hpref).2 hb

/-- If there are at least two ground orbits, the prefix before the last orbit is
nonempty.  This supplies the recursive call's `NeZero` instance. -/
theorem leftCard_groundOrbitPrefix_pred_pos [NeZero N]
    (G : Subgroup (GroundPerm N))
    (hm : 2 ≤ (groundOrbitFinPartitionData G).m) :
    0 < leftCard
      (groundOrbitPrefix G ((groundOrbitFinPartitionData G).m - 1)) := by
  let b : Fin (groundOrbitFinPartitionData G).m := ⟨0, by omega⟩
  rcases (groundOrbitFinPartitionData G).block_nonempty b with ⟨x, hx⟩
  have hindex : (groundOrbitFinPartitionData G).blockIndex x = b :=
    ((groundOrbitFinPartitionData G).mem_block_iff b x).1 hx
  have hxprefix : x ∈ groundOrbitPrefix G ((groundOrbitFinPartitionData G).m - 1) := by
    change ((groundOrbitFinPartitionData G).blockIndex x).val <
      (groundOrbitFinPartitionData G).m - 1
    rw [hindex]
    simp only [b]
    omega
  rw [leftCard]
  exact Fintype.card_pos_iff.mpr ⟨⟨x, hxprefix⟩⟩

/-- The last ground orbit is nonempty, so the right side of the last-orbit split
has positive cardinality. -/
theorem rightCard_groundOrbitPrefix_pred_pos [NeZero N]
    (G : Subgroup (GroundPerm N)) :
    0 < rightCard
      (groundOrbitPrefix G ((groundOrbitFinPartitionData G).m - 1)) := by
  let b := lastGroundOrbitIndex G
  rcases (groundOrbitFinPartitionData G).block_nonempty b with ⟨x, hx⟩
  have hxlast : x ∈ canonicalGroundOrbit G b := hx
  have hxnot : x ∉ groundOrbitPrefix G ((groundOrbitFinPartitionData G).m - 1) := by
    have hcompl := groundOrbitPrefix_pred_compl_eq_last G
    have : x ∈ (groundOrbitPrefix G ((groundOrbitFinPartitionData G).m - 1))ᶜ := by
      rw [hcompl]
      exact hxlast
    exact this
  rw [rightCard]
  exact Fintype.card_pos_iff.mpr ⟨⟨x, hxnot⟩⟩

/-- Splitting off a nonempty last orbit strictly decreases the coordinate
cardinality of the recursive left restriction. -/
theorem leftCard_groundOrbitPrefix_pred_lt [NeZero N]
    (G : Subgroup (GroundPerm N)) :
    leftCard (groundOrbitPrefix G ((groundOrbitFinPartitionData G).m - 1)) < N := by
  let U := groundOrbitPrefix G ((groundOrbitFinPartitionData G).m - 1)
  have hcard := Fintype.card_congr (combinedChart U)
  have hright : 0 < rightCard U := rightCard_groundOrbitPrefix_pred_pos G
  change leftCard U < N
  simp only [Fintype.card_fin] at hcard
  omega

end

end PermGroupBoolean.Q2fpf
