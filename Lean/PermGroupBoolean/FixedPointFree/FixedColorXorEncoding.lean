/-
# FixedColorXorEncoding

Fully-fixed XOR codes retain the fixed colour of a representation component.
Distinct nonzero codes cannot be exchanged by an element of `outsideStab G`.
The canonical code sends fixed zero, fixed one, and diagonal to the all-ones
code; these are exactly the remaining possible collisions.
-/
import PermGroupBoolean.FixedPointFree.RepresentationCoherentNormalization
import PermGroupBoolean.FixedPointFree.XorCommon

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry BoolSeq

variable {n : ℕ}

/- Shared XOR declarations now come from XorCommon. -/

/-- Translation by a fully-fixed code preserves, and reflects, membership in
`fullyFixed G`. -/
theorem xor_mem_fullyFixed_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (x c : BoolSeq n)
    (hc : c ∈ fullyFixed G) :
    BoolSeq.xor x c ∈ fullyFixed G ↔ x ∈ fullyFixed G := by
  constructor
  · intro hxc σ hσ
    funext i
    have hcode := congrFun (hc σ hσ) i
    have htranslated := congrFun (hxc σ hσ) i
    cases hxσ : x (σ i) <;> cases hxi : x i <;>
      cases hcσ : c (σ i) <;> cases hci : c i <;>
      simp_all [BoolSeq.xor, BoolSeq.rightAct]
  · intro hx σ hσ
    rw [BoolSeq.xor_rightAct, hx σ hσ, hc σ hσ]

/-- The active label `x ↦ x XOR c` on an outside transitive source orbit.
Nonzero is precisely the fixed-point-free condition; fully-fixedness of `c`
gives equivariance and preserves outside targets. -/
def xorFixedColorActiveLabel
    (G : Subgroup (Equiv.Perm (Fin n))) (O : Set (BoolSeq n))
    (c : BoolSeq n) (hc : c ∈ fullyFixed G) (hc0 : c ≠ BoolSeq.zero)
    (hout : O ⊆ (fullyFixed G)ᶜ)
    (hinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (htrans : ∀ x ∈ O, ∀ y ∈ O,
      ∃ σ : G, y = x.rightAct (σ : Equiv.Perm (Fin n)))
    (hne : O.Nonempty) : ActiveFixedPointFreeLabel G where
  source := O
  label := fun x => BoolSeq.xor x c
  source_outside := hout
  source_invariant := hinv
  source_transitive := htrans
  equivariant := by
    intro σ hσ x hx
    rw [BoolSeq.xor_rightAct, hc σ hσ]
  fixedPointFree := by
    intro x hx heq
    exact hc0 ((BoolSeq.xor_eq_left_iff x c).mp heq)
  active := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, fun hxc => hout hx ((xor_mem_fullyFixed_iff G x c hc).mp hxc)⟩

/-- An outside-stabilizer element fixes every fully-fixed XOR code, so its
image of a `c`-edge is again a `c`-edge. -/
theorem xor_fixedCode_equivariant
    (G : Subgroup (Equiv.Perm (Fin n))) (c x : BoolSeq n)
    (hc : c ∈ fullyFixed G) (σ : Equiv.Perm (Fin n))
    (hσ : σ ∈ outsideStab G) :
    (BoolSeq.xor x c).rightAct σ = BoolSeq.xor (x.rightAct σ) c := by
  rw [BoolSeq.xor_rightAct, hσ c hc]

/-- Core no-swap identity. If the image of one `c`-edge has the target of a
`d`-edge over the moved source, then the fully-fixed colours are equal. -/
theorem fixed_xor_edge_code_eq
    (G : Subgroup (Equiv.Perm (Fin n))) (c d x : BoolSeq n)
    (hc : c ∈ fullyFixed G) (σ : Equiv.Perm (Fin n))
    (hσ : σ ∈ outsideStab G)
    (hedge : (BoolSeq.xor x c).rightAct σ =
      BoolSeq.xor (x.rightAct σ) d) :
    c = d := by
  apply BoolSeq.xor_left_cancel (x := x.rightAct σ)
  rw [← hedge, xor_fixedCode_equivariant G c x hc σ hσ]

/-- Actual component formulation: membership of the moved edge in a
`d`-component forces its code to equal the original `c` code. No coloured
union or exactness field is used. -/
theorem fixed_xor_component_image_code_eq
    (G : Subgroup (Equiv.Perm (Fin n))) (O : Set (BoolSeq n))
    (c d x : BoolSeq n) (hc : c ∈ fullyFixed G)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ outsideStab G)
    (himage : (x.rightAct σ, (BoolSeq.xor x c).rightAct σ) ∈
      orbitComponentGraph O (fun z => BoolSeq.xor z d)) :
    c = d := by
  exact fixed_xor_edge_code_eq G c d x hc σ hσ himage.2

/-- Fixed/diagonal classes to which representation normalization applies. -/
inductive FixedDiagonalClass (n : ℕ) where
  | fixedColor (y : BoolSeq n)
  | diagonal
  deriving DecidableEq

/-- Canonical code: preserve every nonzero fixed colour; fixed zero and the
diagonal use all ones (complement). -/
def fixedDiagonalXorCode : FixedDiagonalClass n → BoolSeq n
  | .fixedColor y => if y = BoolSeq.zero then BoolSeq.one else y
  | .diagonal => BoolSeq.one

/-- Representation-orbit normalization using the fully-fixed code rather than
 erasing every replaced class to complement. -/
def xorNormalizedOrbitLabel (f : BoolSeq n → BoolSeq n) :
    RepresentationOrbitClass n → BoolSeq n → BoolSeq n
  | .fixedColor y => fun x =>
      BoolSeq.xor x (fixedDiagonalXorCode (.fixedColor y))
  | .diagonal => fun x =>
      BoolSeq.xor x (fixedDiagonalXorCode .diagonal)
  | .outsideNonDiagonal => f

@[simp] theorem xorNormalizedOrbitLabel_fixedColor_nonzero
    (f : BoolSeq n → BoolSeq n) (y : BoolSeq n) (hy : y ≠ BoolSeq.zero) :
    xorNormalizedOrbitLabel f (.fixedColor y) = fun x => BoolSeq.xor x y := by
  simp [xorNormalizedOrbitLabel, fixedDiagonalXorCode, hy]

@[simp] theorem xorNormalizedOrbitLabel_fixedZero
    (f : BoolSeq n → BoolSeq n) :
    xorNormalizedOrbitLabel f (.fixedColor BoolSeq.zero) = BoolSeq.complement := by
  funext x
  simp [xorNormalizedOrbitLabel, fixedDiagonalXorCode]

@[simp] theorem xorNormalizedOrbitLabel_diagonal
    (f : BoolSeq n → BoolSeq n) :
    xorNormalizedOrbitLabel f .diagonal = BoolSeq.complement := by
  funext x
  simp [xorNormalizedOrbitLabel, fixedDiagonalXorCode]

theorem one_mem_fullyFixed (G : Subgroup (Equiv.Perm (Fin n))) :
    (BoolSeq.one : BoolSeq n) ∈ fullyFixed G := by
  intro σ hσ
  rfl

/-- Every code emitted for a representation fixed colour is itself
 fully-fixed, so it is a genuine invariant component colour. -/
theorem fixedColorXorCode_mem_fullyFixed
    (G : Subgroup (Equiv.Perm (Fin n))) (y : BoolSeq n)
    (hy : y ∈ fullyFixed G) :
    fixedDiagonalXorCode (.fixedColor y) ∈ fullyFixed G := by
  by_cases hy0 : y = BoolSeq.zero
  · simpa [fixedDiagonalXorCode, hy0] using one_mem_fullyFixed G
  · simpa [fixedDiagonalXorCode, hy0] using hy

/-- The three and only three residual class forms. -/
def FixedDiagonalResidual : FixedDiagonalClass n → Prop
  | .fixedColor y => y = BoolSeq.zero ∨ y = BoolSeq.one
  | .diagonal => True

/-- The residual really is the advertised three-way set. -/
theorem fixedDiagonalResidual_iff (k : FixedDiagonalClass n) :
    FixedDiagonalResidual k ↔
      k = .fixedColor BoolSeq.zero ∨
      k = .fixedColor BoolSeq.one ∨
      k = .diagonal := by
  cases k with
  | fixedColor y =>
      simp [FixedDiagonalResidual]
  | diagonal =>
      simp [FixedDiagonalResidual]

/-- Outside the three residual forms, the XOR code is injective. Equivalently,
any code collision is either equality of representation classes or a collision
entirely inside `{fixed0, fixed1, diagonal}`. -/
theorem fixedDiagonalXorCode_collision
    (a b : FixedDiagonalClass n)
    (h : fixedDiagonalXorCode a = fixedDiagonalXorCode b) :
    a = b ∨ (FixedDiagonalResidual a ∧ FixedDiagonalResidual b) := by
  cases a with
  | diagonal =>
      right
      constructor
      · trivial
      · cases b with
        | diagonal => trivial
        | fixedColor y =>
            simp only [fixedDiagonalXorCode] at h
            by_cases hy0 : y = BoolSeq.zero
            · exact Or.inl hy0
            · exact Or.inr (by simpa [hy0] using h.symm)
  | fixedColor x =>
      cases b with
      | diagonal =>
          right
          constructor
          · simp only [fixedDiagonalXorCode] at h
            by_cases hx0 : x = BoolSeq.zero
            · exact Or.inl hx0
            · exact Or.inr (by simpa [hx0] using h)
          · trivial
      | fixedColor y =>
          by_cases hx0 : x = BoolSeq.zero
          · right
            refine ⟨Or.inl hx0, ?_⟩
            simp only [fixedDiagonalXorCode, if_pos hx0] at h
            by_cases hy0 : y = BoolSeq.zero
            · exact Or.inl hy0
            · exact Or.inr (by simpa [hy0] using h.symm)
          · by_cases hy0 : y = BoolSeq.zero
            · right
              refine ⟨?_, Or.inl hy0⟩
              simp only [fixedDiagonalXorCode, if_neg hx0, if_pos hy0] at h
              exact Or.inr h
            · left
              simp only [fixedDiagonalXorCode, if_neg hx0, if_neg hy0] at h
              exact congrArg FixedDiagonalClass.fixedColor h

/-- In particular, distinct non-residual representation classes have distinct
fully-fixed XOR colours and therefore cannot be component-swapped. -/
theorem fixedDiagonalXorCode_ne_of_distinct_nonresidual
    {a b : FixedDiagonalClass n} (hab : a ≠ b)
    (ha : ¬ FixedDiagonalResidual a) :
    fixedDiagonalXorCode a ≠ fixedDiagonalXorCode b := by
  intro h
  rcases fixedDiagonalXorCode_collision a b h with heq | hres
  · exact hab heq
  · exact ha hres.1

/-- Closed V4 normalization check: in degree four the old fixed-zero,
fixed-one, and diagonal classes are distinct, and precisely share the all-ones
XOR code. This is the three-way collision seen in the V4 audit. -/
theorem v4_fixedZero_fixedOne_diagonal_threeWayCollision :
    let z : BoolSeq 4 := BoolSeq.zero
    let o : BoolSeq 4 := BoolSeq.one
    fixedDiagonalXorCode (.fixedColor z) = o ∧
    fixedDiagonalXorCode (.fixedColor o) = o ∧
    fixedDiagonalXorCode (.diagonal : FixedDiagonalClass 4) = o ∧
    (.fixedColor z : FixedDiagonalClass 4) ≠ .fixedColor o ∧
    (.fixedColor z : FixedDiagonalClass 4) ≠ .diagonal ∧
    (.fixedColor o : FixedDiagonalClass 4) ≠ .diagonal := by
  decide

/-- A *local descriptor* saying that three pairwise-distinct nonzero fully-fixed
codes have been named.  It does not require freshness against codes of
nonresidual components and therefore is not a global marker-supply theorem. -/
def ThreeLocalResidualCodeDescriptor
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ c0 c1 cd : BoolSeq n,
    c0 ∈ fullyFixed G ∧ c1 ∈ fullyFixed G ∧ cd ∈ fullyFixed G ∧
    c0 ≠ BoolSeq.zero ∧ c1 ≠ BoolSeq.zero ∧ cd ≠ BoolSeq.zero ∧
    c0 ≠ c1 ∧ c0 ≠ cd ∧ c1 ≠ cd

/-- Compatibility name from the earlier route.  Despite its historical name,
this is only `ThreeLocalResidualCodeDescriptor`: it does not avoid codes
already assigned to nonresidual fixed-colour classes, and cannot imply global
closure (see `no_global_fixedXor_assignment_allFixed_plus_diagonal` in
`FixedColorXorCapacity`). -/
abbrev ThreeResidualMarkerSupply
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ThreeLocalResidualCodeDescriptor G

end PermGroupBoolean.FixedPointFree
