/-
# PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.CellLayer — separated first faithful Q-layer.

**M7 infrastructure milestone (2026-06-30 八千代):**
Paper-faithful Lean structure for the cell-layer machinery underlying
sub-3 (CellLayerReductionLemma), sub-4 (AtomActionLift), sub-5
(RelationPlusMarkerLift). NO `True` placeholders, NO `opaque` evasion.

Source: noi 2026-06-29 sub-3 §1-§4. The Lean structure exposes:

- `Ω0` : a finite Q-set (Q = H/G);
- a faithful H-action factoring through Q = H/G (G acts trivially and
  the kernel is exactly G; no quotient object is constructed);
- cells `C` : `Ω0 → BSet BA`, pairwise disjoint, nonempty, each a union
  of G-orbits;
- `h(C ω) = C (q · ω)` equivariance for `h ∈ LD.H`, `q = h * LD.GinH ∈ Q`.

The encoding `Enc(S) := ⋃_{ω∈S} C_ω` is then `H`-equivariant and
injective modulo `G`-orbits (proved as lemmas below).
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.LocalNormalForm

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-! ### `SeparatedFirstFaithfulLayer` — paper sub-3 structure. -/

/--
A **separated first faithful Q-layer** for the local data `LD` (paper
sub-3 §1). Carries the Ω0 type with its faithful Q = H/G action, the
cell assignment, and the four paper conditions.

Fields:
- `Ω0` : finite Q-set;
- `act` : Q ↷ Ω0 (using H-cosets);
- `faithful` : action faithfulness;
- `C` : cell assignment Ω0 → BSet BA;
- `C_disjoint` : pairwise disjoint cells;
- `C_nonempty` : each cell is nonempty;
- `C_G_invariant` : each cell is a union of G-orbits (i.e. G fixes C ω setwise);
- `C_equivariant` : `h · C ω = C (qω)` for `h ∈ H`, `q = hG`.
-/
structure SeparatedFirstFaithfulLayer {BA : BoolAction} (LD : LocalData BA)
    : Type _ where
  /-- The finite Q-set Ω0 on which `Q = H/G` acts faithfully. -/
  Ω0 : Type
  [fintypeΩ0 : Fintype Ω0]
  [decEqΩ0 : DecidableEq Ω0]
  /-- The Q-action on Ω0, encoded as an action of `H` on Ω0 that
  factors through `H/G` (i.e. G acts trivially). -/
  qAct : LD.H → Ω0 → Ω0
  /-- Identity acts as identity. -/
  qAct_one : ∀ x, qAct 1 x = x
  /-- Composition law. -/
  qAct_mul : ∀ h₁ h₂ : LD.H, ∀ x, qAct (h₁ * h₂) x = qAct h₁ (qAct h₂ x)
  /-- G-coset triviality: elements of G (as a subgroup of H) act trivially. -/
  qAct_G_trivial : ∀ h : LD.H, (h : BA.K0) ∈ LD.G → ∀ x, qAct h x = x
  /-- Faithfulness on `Q = H/G`: if `qAct h = id` then `h ∈ G`. -/
  qAct_faithful : ∀ h : LD.H, (∀ x, qAct h x = x) → (h : BA.K0) ∈ LD.G
  /-- Cell assignment Ω0 → BSet BA. -/
  C : Ω0 → BSet BA
  /-- Cells are pairwise disjoint. -/
  C_disjoint : ∀ ω₁ ω₂ : Ω0, ω₁ ≠ ω₂ → Disjoint (C ω₁) (C ω₂)
  /-- Each cell is nonempty. -/
  C_nonempty : ∀ ω : Ω0, (C ω).Nonempty
  /-- Each cell is a union of G-orbits (G fixes each cell setwise). -/
  C_G_invariant : ∀ ω : Ω0, ∀ g : BA.K0, g ∈ LD.G → BA.smulSet g (C ω) = C ω
  /-- H-equivariance: `h(C ω) = C (qω)`. -/
  C_equivariant : ∀ (h : LD.H) (ω : Ω0),
    BA.smulSet (h : BA.K0) (C ω) = C (qAct h ω)

attribute [instance] SeparatedFirstFaithfulLayer.fintypeΩ0
                    SeparatedFirstFaithfulLayer.decEqΩ0

namespace SeparatedFirstFaithfulLayer

variable {BA : BoolAction} {LD : LocalData BA} (L : SeparatedFirstFaithfulLayer LD)

/-- The Boolean encoding `Enc(S) := ⋃_{ω ∈ S} C_ω`. -/
def Enc (S : Finset L.Ω0) : BSet BA :=
  S.biUnion L.C

@[simp]
lemma mem_Enc {S : Finset L.Ω0} {x : BA.Ω} :
    x ∈ L.Enc S ↔ ∃ ω ∈ S, x ∈ L.C ω := by
  unfold Enc
  rw [Finset.mem_biUnion]

/-- `qSetwise L h S` is the image of `S` under the Q-action induced by `h ∈ H`. -/
def qSetwise (h : LD.H) (S : Finset L.Ω0) : Finset L.Ω0 :=
  S.image (L.qAct h)

@[simp]
lemma mem_qSetwise {h : LD.H} {S : Finset L.Ω0} {ω : L.Ω0} :
    ω ∈ L.qSetwise h S ↔ ∃ ω' ∈ S, L.qAct h ω' = ω := by
  unfold qSetwise; rw [Finset.mem_image]

/-! ### H-equivariance of Enc (paper §2). -/

/-- `Enc` is `H`-equivariant: `h · Enc(S) = Enc(h · S)`. -/
lemma Enc_equivariant (h : LD.H) (S : Finset L.Ω0) :
    BA.smulSet (h : BA.K0) (L.Enc S) = L.Enc (L.qSetwise h S) := by
  apply Finset.ext
  intro x
  simp only [BoolAction.smulSet, Finset.mem_image, mem_Enc, mem_qSetwise]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨ω, hω, hyω⟩ := hy
    refine ⟨L.qAct h ω, ⟨ω, hω, rfl⟩, ?_⟩
    have heq : BA.smulSet (h : BA.K0) (L.C ω) = L.C (L.qAct h ω) :=
      L.C_equivariant h ω
    have hy_in : BA.smul (h : BA.K0) y ∈ BA.smulSet (h : BA.K0) (L.C ω) := by
      unfold BoolAction.smulSet
      exact Finset.mem_image.mpr ⟨y, hyω, rfl⟩
    rw [heq] at hy_in
    exact hy_in
  · rintro ⟨ω, ⟨ω', hω', hωeq⟩, hx⟩
    -- ω = qAct h ω', x ∈ C ω = C (qAct h ω') = smulSet h (C ω').
    have heq : BA.smulSet (h : BA.K0) (L.C ω') = L.C ω := by
      rw [L.C_equivariant h ω', hωeq]
    rw [← heq] at hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
    refine ⟨y, ⟨ω', hω', hy⟩, hyx⟩

/-! ### Injectivity of Enc modulo G-orbits (paper §3). -/

/-- `Enc` is injective: distinct subsets of Ω0 give distinct encodings. -/
lemma Enc_injective : Function.Injective L.Enc := by
  intro S T hST
  apply Finset.ext
  intro ω
  -- Case split on membership in S; in each case deduce membership in T using
  -- the encoding and disjointness.
  constructor
  · intro hωS
    by_contra hωT
    obtain ⟨x, hx⟩ := L.C_nonempty ω
    have hxS : x ∈ L.Enc S := L.mem_Enc.mpr ⟨ω, hωS, hx⟩
    have hxT : x ∈ L.Enc T := hST ▸ hxS
    obtain ⟨ω', hω'T, hxω'⟩ := L.mem_Enc.mp hxT
    have hωω' : ω ≠ ω' := fun h => hωT (h ▸ hω'T)
    exact (Finset.disjoint_left.mp (L.C_disjoint ω ω' hωω')) hx hxω'
  · intro hωT
    by_contra hωS
    obtain ⟨x, hx⟩ := L.C_nonempty ω
    have hxT : x ∈ L.Enc T := L.mem_Enc.mpr ⟨ω, hωT, hx⟩
    have hxS : x ∈ L.Enc S := hST ▸ hxT
    obtain ⟨ω', hω'S, hxω'⟩ := L.mem_Enc.mp hxS
    have hωω' : ω ≠ ω' := fun h => hωS (h ▸ hω'S)
    exact (Finset.disjoint_left.mp (L.C_disjoint ω ω' hωω')) hx hxω'

/-- G-invariance: every `g ∈ LD.G` fixes `Enc S` setwise. -/
lemma Enc_G_invariant (S : Finset L.Ω0) :
    ∀ g : BA.K0, g ∈ LD.G → BA.smulSet g (L.Enc S) = L.Enc S := by
  intro g hg
  apply Finset.ext
  intro x
  simp only [BoolAction.smulSet, Finset.mem_image, mem_Enc]
  constructor
  · rintro ⟨y, ⟨ω, hω, hy⟩, rfl⟩
    refine ⟨ω, hω, ?_⟩
    have hCω : BA.smulSet g (L.C ω) = L.C ω := L.C_G_invariant ω g hg
    -- BA.smul g y ∈ Finset.image (BA.smul g) (L.C ω) = BA.smulSet g (L.C ω) = L.C ω.
    have h1 : BA.smul g y ∈ BA.smulSet g (L.C ω) :=
      Finset.mem_image.mpr ⟨y, hy, rfl⟩
    rwa [hCω] at h1
  · rintro ⟨ω, hω, hx⟩
    have hCω : BA.smulSet g⁻¹ (L.C ω) = L.C ω := L.C_G_invariant ω g⁻¹ (LD.G.inv_mem hg)
    have hx_inv : BA.smul g⁻¹ x ∈ L.C ω := by
      have h1 : BA.smul g⁻¹ x ∈ BA.smulSet g⁻¹ (L.C ω) :=
        Finset.mem_image.mpr ⟨x, hx, rfl⟩
      rwa [hCω] at h1
    refine ⟨BA.smul g⁻¹ x, ⟨ω, hω, hx_inv⟩, ?_⟩
    rw [← BA.mul_smul, mul_inv_cancel, BA.one_smul]

end SeparatedFirstFaithfulLayer

/-! ### T3. CellLayerReductionLemma (paper sub-3 §4 main conclusion). -/

namespace SeparatedFirstFaithfulLayer

variable {BA : BoolAction} {LD : LocalData BA} (L : SeparatedFirstFaithfulLayer LD)

/-- The source=target Hom-label associated to a subset `S ⊂ Ω0`:
`β_S := (Enc S, Enc S)`. -/
def labelOfSubset (S : Finset L.Ω0) : HomLabel BA :=
  ⟨L.Enc S, L.Enc S⟩

/-- `labelOfSubset S` is admissible: G-elements that fix `Enc S` setwise
trivially also fix it as a Y-target. (Source = target labels are always
admissible.) -/
lemma labelOfSubset_admissible (S : Finset L.Ω0) :
    Admissible LD (L.labelOfSubset S) :=
  admissible_source_eq LD (L.Enc S)

/-- **T3 (CellLayerReductionLemma, paper sub-3 §4 conclusion).**

For an `h ∈ LD.H`, `h ∈ LabelStab (β_S)` iff `h · S = S` in the
Q-action on Ω0.

This is the **direct Lean equivalent** of paper's

```text
(H ∩ L(β_S)) / G = St_Q(S)
```

with the quotient `H/G` understood as: an element of `H` represents an
element of `Q`, and `h ∈ H ∩ L(β_S)` iff its `Q`-class fixes `S`. We
phrase it on `h ∈ LD.H` directly to avoid setting up the full coset
quotient machinery here.

Proof (paper §4): use `Enc_equivariant` and `Enc_injective`:
```text
h ∈ LabelStab β_S
⇔ h · Enc(S) = Enc(S)       (source = target)
⇔ Enc(qSetwise h S) = Enc(S) (equivariance)
⇔ qSetwise h S = S           (injectivity)
```
-/
theorem cellLayerReduction (h : LD.H) (S : Finset L.Ω0) :
    (h : BA.K0) ∈ LabelStab (L.labelOfSubset S) ↔ L.qSetwise h S = S := by
  unfold LabelStab labelOfSubset
  simp only [Subgroup.mem_inf, BoolAction.mem_stab]
  constructor
  · rintro ⟨hX, _⟩
    -- BA.smulSet h (Enc S) = Enc S, but also = Enc (qSetwise h S) by equivariance.
    have heq : L.Enc (L.qSetwise h S) = L.Enc S := by
      rw [← L.Enc_equivariant h S]; exact hX
    exact L.Enc_injective heq
  · intro hqS
    -- qSetwise h S = S ⇒ h · Enc(S) = Enc(S).
    have heq : BA.smulSet (h : BA.K0) (L.Enc S) = L.Enc S := by
      rw [L.Enc_equivariant h S, hqS]
    exact ⟨heq, heq⟩

end SeparatedFirstFaithfulLayer

/-! ### T4. AtomActionLift (paper sub-4 §1 specialization to regular set). -/

namespace SeparatedFirstFaithfulLayer

variable {BA : BoolAction} {LD : LocalData BA} (L : SeparatedFirstFaithfulLayer LD)

/-- A subset `S ⊂ Ω0` is **Q-regular** if its Q-stabilizer is trivial,
i.e. only `Q`-elements with G-coset (i.e. `h ∈ LD.G ⊆ LD.H`) fix `S`. -/
def IsQRegular (S : Finset L.Ω0) : Prop :=
  ∀ h : LD.H, L.qSetwise h S = S → (h : BA.K0) ∈ LD.G

/-- **T4 (AtomActionLift, paper sub-4 §1, regular case).**

If `S ⊂ Ω0` is `Q`-regular (its `Q`-stabilizer is trivial), then the
residual stabilizer of the source=target label `β_S` is exactly `G`:

```text
LD.H ⊓ LabelStab β_S = LD.G   (paper: H ∩ L(β_S) = G)
```

i.e. `β_S` is a tier-1 cut. This is `CutsToG LD β_S`.

Paper proof (noi sub-4 §2): follows from T3 (cellLayerReduction):
`H ∩ L(β_S) = π⁻¹(St_Q(S))` and `St_Q(S) = 1` gives `H ∩ L(β_S) = π⁻¹(1) = G`. -/
theorem atomActionLift_regular (S : Finset L.Ω0) (hReg : L.IsQRegular S) :
    CutsToG LD (L.labelOfSubset S) := by
  unfold CutsToG
  apply Subgroup.ext
  intro k
  constructor
  · -- k ∈ LD.H ⊓ LabelStab β_S ⇒ k ∈ LD.G.
    intro hk
    rw [Subgroup.mem_inf] at hk
    obtain ⟨hkH, hkβ⟩ := hk
    -- Lift k to `(k : LD.H)`.
    have hqS : L.qSetwise ⟨k, hkH⟩ S = S :=
      (L.cellLayerReduction ⟨k, hkH⟩ S).mp hkβ
    exact hReg ⟨k, hkH⟩ hqS
  · -- k ∈ LD.G ⇒ k ∈ LD.H ⊓ LabelStab β_S.
    intro hkG
    have hkH : k ∈ LD.H := LD.hGsubH hkG
    refine Subgroup.mem_inf.mpr ⟨hkH, ?_⟩
    -- LabelStab β_S = stab (Enc S) ⊓ stab (Enc S) = stab (Enc S).
    -- We need: BA.smulSet k (Enc S) = Enc S. Use Enc_G_invariant.
    unfold labelOfSubset LabelStab
    rw [Subgroup.mem_inf]
    have hGE : BA.smulSet k (L.Enc S) = L.Enc S :=
      L.Enc_G_invariant S k hkG
    exact ⟨BoolAction.mem_stab.mpr hGE, BoolAction.mem_stab.mpr hGE⟩

end SeparatedFirstFaithfulLayer

/-! ### T5. RelationPlusMarkerLift (paper sub-5 §1) — k-arity infrastructure deferred.

Paper sub-5 §1 main theorem:

```text
Aut_Q(R) ∩ St_Q(W) = 1 ⇒ H ∩ L(R_lift) ∩ L(W_lift) = G
```

where `R ⊂ Ω0^k` is a finite relation and `W ⊂ Ω0` is a marker. The
Lean encoding requires:
- a Lean type for `R : Finset (Ω0^k)` (or `Vector Ω0 k`);
- a Q-action on tuples induced from the Q-action on Ω0;
- a relation-lift `R_lift : Set (BA.Ω^k)` (or a tagged single-label form
  via `TaggedToOneHomCoding`).

Each of these is straightforward but adds ~80 LOC of arity / tuple-action
infrastructure. We defer the full T5 statement until either (a) the
arity-tuple Lean infrastructure is built (M8), or (b) the `TaggedToOne-
HomCoding` route from sub-5.1 reduces it to a single-label form.

**The regular-marker / single-label case used by T5-style routing**
is already covered by `atomActionLift_regular` above: with `R := W`
viewed as a single marker, the regular-set hypothesis `IsQRegular W`
yields the same `CutsToG` conclusion. (This is morally a T5 corner;
the full T5 carries extra relation-arity infrastructure, so it is not
literally the T5 specialization.)
-/

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
