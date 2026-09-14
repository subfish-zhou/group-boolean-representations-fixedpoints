/-
# FixedColorXorCapacity

The nonzero fully-fixed XOR reservoir has one fewer element than the
fully-fixed set.  Consequently it cannot injectively encode every used fixed
colour together with a diagonal class: in the worst case there are two more
classes than codes.

Source Hamming weight supplies an independent invariant.  Thus an actual
component image can only land in a component with both the same XOR code and
the same source weight.  Complement replication changes weight `k` to `n-k`;
for an isolated conflicting pair this separates the weights unless it lies in
the self-complementary middle layer.  This does not by itself prove that all
complement choices are globally source-compatible.
-/
import PermGroupBoolean.FixedPointFree.FixedColorXorEncoding
import PermGroupBoolean.FixedPointFree.ComplementLabelReplication

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry BoolSeq
open scoped BigOperators

variable {n : ℕ}

noncomputable section

/-- A fully-fixed colour, regarded as a finite code alphabet. -/
def FullyFixedCode (G : Subgroup (Equiv.Perm (Fin n))) :=
  {c : BoolSeq n // c ∈ fullyFixed G}

instance (G : Subgroup (Equiv.Perm (Fin n))) : Zero (FullyFixedCode G) :=
  ⟨⟨BoolSeq.zero, by intro σ hσ; rfl⟩⟩

instance : Finite (BoolSeq n) :=
  Finite.of_injective (fun x : BoolSeq n => fun i => x i)
    (fun _ _ h => funext (congrFun h))

instance (G : Subgroup (Equiv.Perm (Fin n))) : Finite (FullyFixedCode G) :=
  Finite.of_injective (fun c : FullyFixedCode G => c.val) Subtype.val_injective

noncomputable instance (G : Subgroup (Equiv.Perm (Fin n))) :
    Fintype (FullyFixedCode G) := Fintype.ofFinite _

/-- The actual XOR translation reservoir: zero is unavailable because it is
not fixed-point-free. -/
abbrev NonzeroFullyFixedCode (G : Subgroup (Equiv.Perm (Fin n))) :=
  {c : FullyFixedCode G // c ≠ 0}

instance (G : Subgroup (Equiv.Perm (Fin n))) :
    Finite (NonzeroFullyFixedCode G) :=
  Finite.of_injective (fun c : NonzeroFullyFixedCode G => c.val)
    Subtype.val_injective

noncomputable instance (G : Subgroup (Equiv.Perm (Fin n))) :
    Fintype (NonzeroFullyFixedCode G) := Fintype.ofFinite _

private theorem card_eq_zero_subtype
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Fintype.card {c : FullyFixedCode G // c = 0} = 1 := by
  classical
  let e : {c : FullyFixedCode G // c = 0} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨0, rfl⟩
      left_inv := by
        rintro ⟨c, hc⟩
        apply Subtype.ext
        exact hc.symm
      right_inv := by intro u; cases u; rfl }
  rw [Fintype.card_congr e]
  simp

/-- If `q` is the number of fully-fixed colours, exactly `q-1` nonzero XOR
translations are available. -/
theorem card_nonzeroFullyFixedCode
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Fintype.card (NonzeroFullyFixedCode G) =
      Fintype.card (FullyFixedCode G) - 1 := by
  classical
  change Fintype.card {c : FullyFixedCode G // c ≠ 0} =
    Fintype.card (FullyFixedCode G) - 1
  rw [Fintype.card_subtype_compl (fun c : FullyFixedCode G => c = 0),
    card_eq_zero_subtype]

/-- `Option` models all used fixed-colour classes plus one diagonal class.
An assignment is globally usable only when it is injective into the nonzero
reservoir; merely choosing some fresh-looking residual codes is insufficient. -/
def InjectiveFixedXorAssignment
    (G : Subgroup (Equiv.Perm (Fin n))) (Class : Type*) :=
  ∃ encode : Class → NonzeroFullyFixedCode G, Function.Injective encode

/-- The cardinal form of the injective-assignment capacity condition. -/
theorem injectiveFixedXorAssignment_iff_card_le
    (G : Subgroup (Equiv.Perm (Fin n))) (Class : Type*) [Fintype Class] :
    InjectiveFixedXorAssignment G Class ↔
      Fintype.card Class ≤ Fintype.card (NonzeroFullyFixedCode G) := by
  constructor
  · rintro ⟨encode, hencode⟩
    exact Fintype.card_le_of_injective encode hencode
  · intro hcard
    let eClass := Fintype.equivFin Class
    let eCode := Fintype.equivFin (NonzeroFullyFixedCode G)
    let embedding : Class ↪ NonzeroFullyFixedCode G :=
      eClass.toEmbedding.trans
        ((Fin.castLEEmb hcard).trans eCode.symm.toEmbedding)
    exact ⟨embedding, embedding.injective⟩

/-- Worst-case capacity is exactly two short: `q+1` fixed/diagonal classes
versus `q-1` nonzero fully-fixed XOR codes. -/
theorem fixedXor_worstCase_deficit_exactly_two
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Fintype.card (Option (FullyFixedCode G)) -
      Fintype.card (NonzeroFullyFixedCode G) = 2 := by
  classical
  rw [Fintype.card_option, card_nonzeroFullyFixedCode]
  have hpos : 1 ≤ Fintype.card (FullyFixedCode G) :=
    Fintype.card_pos_iff.mpr ⟨0⟩
  omega

/-- Therefore no purely nonzero-XOR assignment can encode all `q` fully-fixed
colours and the diagonal class simultaneously.  In particular, residual codes
can collide with codes already used by nonresidual classes. -/
theorem no_global_fixedXor_assignment_allFixed_plus_diagonal
    (G : Subgroup (Equiv.Perm (Fin n))) :
    ¬ InjectiveFixedXorAssignment G (Option (FullyFixedCode G)) := by
  rw [injectiveFixedXorAssignment_iff_card_le]
  have hdef := fixedXor_worstCase_deficit_exactly_two G
  omega

/-- Hamming weight of a Boolean source point. -/
def sourceWeight (x : BoolSeq n) : ℕ :=
  ∑ i : Fin n, if x i then 1 else 0

/-- Coordinate permutations preserve source Hamming weight. -/
@[simp] theorem sourceWeight_rightAct
    (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    sourceWeight (x.rightAct σ) = sourceWeight x := by
  unfold sourceWeight BoolSeq.rightAct
  exact Equiv.sum_comp σ (fun i => if x i then 1 else 0)

/-- A transitive source orbit has a single source weight. -/
theorem activeLabel_sourceWeight_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) {x y : BoolSeq n}
    (hx : x ∈ α.source) (hy : y ∈ α.source) :
    sourceWeight x = sourceWeight y := by
  obtain ⟨σ, rfl⟩ := α.source_transitive x hx y hy
  simp

/-- A source set is concentrated in one Hamming layer. -/
def HasSourceWeight (O : Set (BoolSeq n)) (k : ℕ) : Prop :=
  ∀ x ∈ O, sourceWeight x = k

/-- If a moved XOR edge actually belongs to another component, then source
weights agree.  Hence components of different source weights cannot be
exchanged, independently of their XOR codes. -/
theorem xor_component_image_sourceWeight_eq
    (O₁ O₂ : Set (BoolSeq n)) (c : BoolSeq n)
    (x : BoolSeq n) (σ : Equiv.Perm (Fin n))
    (k₁ k₂ : ℕ) (hweight₁ : HasSourceWeight O₁ k₁)
    (hweight₂ : HasSourceWeight O₂ k₂) (hx : x ∈ O₁)
    (himage : (x.rightAct σ, (BoolSeq.xor x c).rightAct σ) ∈
      orbitComponentGraph O₂ (fun z => BoolSeq.xor z c)) :
    k₁ = k₂ := by
  rw [← hweight₁ x hx, ← hweight₂ (x.rightAct σ) himage.1]
  simp

/-- Combined necessary invariant for an actual component image: its target
component has the same fully-fixed XOR code and the same source weight. -/
theorem xor_component_image_code_and_weight_eq
    (G : Subgroup (Equiv.Perm (Fin n))) (O₁ O₂ : Set (BoolSeq n))
    (c d x : BoolSeq n) (hc : c ∈ fullyFixed G)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ outsideStab G)
    (k₁ k₂ : ℕ) (hweight₁ : HasSourceWeight O₁ k₁)
    (hweight₂ : HasSourceWeight O₂ k₂) (hx : x ∈ O₁)
    (himage : (x.rightAct σ, (BoolSeq.xor x c).rightAct σ) ∈
      orbitComponentGraph O₂ (fun z => BoolSeq.xor z d)) :
    c = d ∧ k₁ = k₂ := by
  refine ⟨fixed_xor_component_image_code_eq G O₂ c d x hc σ hσ himage, ?_⟩
  rw [← hweight₁ x hx, ← hweight₂ (x.rightAct σ) himage.1]
  simp

/-- Complement sends layer `k` to layer `n-k`. -/
@[simp] theorem sourceWeight_complement (x : BoolSeq n) :
    sourceWeight x.complement = n - sourceWeight x := by
  have hsum : sourceWeight x.complement + sourceWeight x = n := by
    unfold sourceWeight BoolSeq.complement
    rw [← Finset.sum_add_distrib]
    have hone : ∀ i : Fin n,
        (if !x i then 1 else 0) + (if x i then 1 else 0) = 1 := by
      intro i
      cases x i <;> rfl
    simp_rw [hone]
    simp
  omega

/-- The complement replica moves a constant-weight source from `k` to `n-k`.
Its coverage and full ambient label stabilizer are unchanged by
`actualLabelCovers_complementReplica_iff` and
`preservesLabel_complementReplica_iff`. -/
theorem complementReplica_hasSourceWeight
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (k : ℕ)
    (hweight : HasSourceWeight α.source k) :
    HasSourceWeight (complementReplica α).source (n - k) := by
  intro x hx
  have hc := hweight x.complement hx
  calc
    sourceWeight x = sourceWeight x.complement.complement := by simp
    _ = n - sourceWeight x.complement := sourceWeight_complement x.complement
    _ = n - k := by rw [hc]

/-- Honest residual descriptor: a normalized XOR component carries only a
code and a constant source weight.  It contains no global closure claim. -/
structure WeightedXorComponent
    (G : Subgroup (Equiv.Perm (Fin n))) where
  source : Set (BoolSeq n)
  code : BoolSeq n
  code_fixed : code ∈ fullyFixed G
  code_nonzero : code ≠ BoolSeq.zero
  weight : ℕ
  source_weight : HasSourceWeight source weight

/-- The genuine middle-layer hard core consists of distinct component
descriptors with equal code, equal source weight, and `2k=n`.  XOR and
complement/source-weight separation alone cannot distinguish such a pair. -/
structure MiddleLayerResidual
    (G : Subgroup (Equiv.Perm (Fin n))) where
  left : WeightedXorComponent G
  right : WeightedXorComponent G
  distinct : left ≠ right
  same_code : left.code = right.code
  same_weight : left.weight = right.weight
  middle_layer : 2 * left.weight = n

/-- Bit-mask convention used only for the closed V4 audit check. -/
def v4BitSeq (m : ℕ) : BoolSeq 4 :=
  fun i => decide (m.testBit i)

/-- The three V4 residual source orbits from the audit are
`{3,12}`, `{5,10}`, and `{6,9}`.  Every listed point has weight two, hence lies
in the self-complementary middle layer `2k=4`. -/
theorem v4_threeResidualOrbits_are_middleLayer :
    (∀ m ∈ ([3, 12] : List ℕ), sourceWeight (v4BitSeq m) = 2) ∧
    (∀ m ∈ ([5, 10] : List ℕ), sourceWeight (v4BitSeq m) = 2) ∧
    (∀ m ∈ ([6, 9] : List ℕ), sourceWeight (v4BitSeq m) = 2) ∧
    2 * 2 = 4 := by
  decide

end

end PermGroupBoolean.FixedPointFree
