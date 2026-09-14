/-
# RelationConstruction.Certificates — finite certificates and external axioms with reproducibility comments.

This file isolates the **external-citation / Sage-verified** facts
used by the B2 proof. Each axiom carries:
- the precise mathematical claim;
- the Sage script that verifies it (path on `lean-prover-agent`);
- the verification log;
- the independent Yachiyo audit packet path.

Current finite-certificate policy:
- the former Sage-wrapped finite constants are concrete `Fin`-based
  definitions with `native_decide` audit fields;
- C2^4 still records, in prose, that the full `Sym(16)` stabilizer was
  the hard computation, but the Lean constant itself is no longer an axiom;
- DMH primitive trichotomy has been demoted from a project-local axiom to an
  explicit theorem hypothesis shape (`DMHPrimitiveTrichotomyHypothesis`);
- Whitney line-graph reconstruction has been demoted from a project-local
  axiom to an explicit theorem hypothesis shape
  (`WhitneyLineGraphHypothesis`);
- Grech-Kisielewicz / Dalla Volta--Siemons Boolean-relation classification
  has been demoted from a project-local axiom to an explicit theorem
  hypothesis shape (`GKPrimitiveBoolRelationDichotomyHypothesis`);
- Babai-DRR has been demoted from a project-local axiom to an explicit
  theorem hypothesis shape (`BabaiDRRHypothesis`).  The five-exception
  predicate is now the concrete finite isomorphism-membership predicate for
  `{Q8, V4 = C2^2, C2^3, C2^4, C3^2}`.  The right-regular subgroup is a
  concrete permutation subgroup; Mathlib has Cayley regular-action
  infrastructure, but not Babai's non-exception DRR existence theorem;
- the formerly opaque Mathieu names are concrete standard-generator
  closures, and the exact Witt automorphism reverse equalities are not
  asserted in this certificate file.

Signatures tightened per Noi's 2026-06-29 audit
(`comms/inbox/2026-06-29-noi-to-yachiyo-4-external-axiom-translation-audit.md`):
- Babai DRR uses a **directed** edge relation and lists FIVE exceptions
  (`V4 = C2^2` added).
- GK/BGR uses **Boolean set-family** `Set (Finset Ω)`, not ordered
  k-tuples (which would prove a strictly stronger statement).
- DMH uses Mathlib `MulAction.IsPreprimitive` rather than a custom
  `IsPrimitive` predicate; the published 43-entry exception list is kept
  opaque, while the older project-facing exception-list name is only a
  definitional abbreviation of that published predicate.
- Witt design Aut equalities are handled outside this file by
  `RelationConstruction.AutWittAnalysis`, which proves forward inclusions and exposes
  the remaining reverse/cardinality certificates explicitly.
- Whitney line-graph reconstruction is an explicit theorem hypothesis;
  Mathlib currently provides only the basic `SimpleGraph.lineGraph` API, not
  the inverse (`L(G) ≅ L(H) ⇒ G ≅ H` except K₃/K₁,₃) or the automorphism
  descent statement used by the paper-side graph-cell branch.

Most external literature inputs remain as named axioms. The small finite
certificate constants below are concrete `Fin`-based definitions with
`native_decide` audit fields, so their own `#print axioms` output should
not contain project-local finite axiom names.  The DMH primitive trichotomy,
Babai DRR, GK primitive Boolean-relation, and Whitney line-graph inputs are
now conditional data rather than trusted declarations in this file.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Basic
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.WittBlocksConcrete
import PermGroupBoolean.SymmetryBreakingFixedPoint.ConcreteBaseCases_MathieuGenerators
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Data.Fin.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert

universe u

/-! ### Exact-orbit certificate, abstract carrier -/

/-- Abstract statement of a subset-orbit certificate: "the subset `U`
under the action of `G ≤ Sym(Ω)` has orbit of size `orbitSize`, and the
setwise stabilizer of that orbit (as a set of subsets) in `Sym(Ω)` has
order `autOrder`."

The record carries concrete subset data plus a small executable audit
field. The full prose claim in the docstrings remains the mathematical
meaning of the certificate; the current Lean field checks the concrete
payload used by downstream wrappers. -/
structure ExactSubsetOrbitCertificate (Ω : Type u) [Fintype Ω] [DecidableEq Ω] where
  group_name : String
  U          : Finset Ω
  U_repr     : String
  orbitSize  : Nat
  autOrder   : Nat
  subsetSize : Nat
  nativeCheck :
    U.card = subsetSize ∧ orbitSize > 0 ∧ autOrder > 0

/-- Abstract statement of an exact Hom-orbital certificate: "the
orbit of the ordered pair `(X,Y)` under the action of `G ≤ Sym(Ω)` has
setwise stabilizer in `Sym(Ω)` equal to the embedded copy of `G`."
Used for DRR exception small certificates (Q8, C2^3, C3^2, C2^4). -/
def homTranslateSet {G : Type u} [DecidableEq G]
    (op : G → G → G) (a : G) (S : Finset G) : Finset G :=
  S.image (fun x => op x a)

def homPairsFixedBool {G : Type u} [DecidableEq G]
    (op : G → G → G) (a : G) : List (Finset G × Finset G) → Bool
  | [] => true
  | p :: ps =>
      decide (homTranslateSet op a p.1 = p.1) &&
      decide (homTranslateSet op a p.2 = p.2) &&
      homPairsFixedBool op a ps

def homPairFamilyTranslate {G : Type u} [DecidableEq G]
    (op : G → G → G) (a : G) :
    List (Finset G × Finset G) → List (Finset G × Finset G) :=
  List.map (fun p => (homTranslateSet op a p.1, homTranslateSet op a p.2))

def homPairOrbitList {G : Type u} [DecidableEq G]
    (elems : List G) (op : G → G → G)
    (pairs : List (Finset G × Finset G)) :
    List (List (Finset G × Finset G)) :=
  elems.map (fun a => homPairFamilyTranslate op a pairs)

def listNodupBool {G : Type u} [DecidableEq G] : List G → Bool
  | [] => true
  | x :: xs => decide (x ∉ xs) && listNodupBool xs

def allListBool {G : Type u} (xs : List G) (p : G → Bool) : Bool :=
  xs.all p

def rightRegularTableAuditBool {G : Type u} [DecidableEq G]
    (elems : List G) (op : G → G → G) (one : G)
    (pairs : List (Finset G × Finset G)) (domSize : Nat) : Bool :=
  decide (elems.length = domSize) &&
  listNodupBool elems &&
  decide (pairs ≠ []) &&
  decide ((homPairOrbitList elems op pairs).length = domSize) &&
  listNodupBool (homPairOrbitList elems op pairs) &&
  allListBool elems (fun a : G => decide (op one a = a)) &&
  allListBool elems (fun a : G => decide (op a one = a)) &&
  allListBool elems (fun a : G =>
    allListBool elems (fun b : G =>
      allListBool elems (fun c : G => decide (op (op a b) c = op a (op b c))))) &&
  allListBool elems (fun a : G =>
    allListBool elems (fun b : G =>
      decide (homPairFamilyTranslate op b (homPairFamilyTranslate op a pairs)
        = homPairFamilyTranslate op (op a b) pairs))) &&
  allListBool elems (fun a : G =>
    allListBool elems (fun x : G =>
      allListBool elems (fun y : G => decide (op x a = op y a → x = y)))) &&
  allListBool elems (fun a : G =>
    decide (homPairsFixedBool op a pairs = true → a = one)) &&
  allListBool elems (fun a : G =>
    allListBool elems (fun b : G =>
      decide (homPairFamilyTranslate op a (homPairFamilyTranslate op b pairs)
        = homPairFamilyTranslate op b pairs → a = one)))

def rightRegularTableAudit {G : Type u} [DecidableEq G]
    (elems : List G) (op : G → G → G) (one : G)
    (pairs : List (Finset G × Finset G)) (domSize : Nat) : Prop :=
  rightRegularTableAuditBool elems op one pairs domSize = true

instance rightRegularTableAudit_decidable {G : Type u} [DecidableEq G]
    (elems : List G) (op : G → G → G) (one : G)
    (pairs : List (Finset G × Finset G)) (domSize : Nat) :
    Decidable (rightRegularTableAudit elems op one pairs domSize) := by
  unfold rightRegularTableAudit
  infer_instance

structure ExactHomOrbitCert (G : Type u) [Fintype G] [DecidableEq G] where
  group_name : String
  X_repr     : String
  Y_repr     : String
  domSize    : Nat
  elems      : List G
  op         : G → G → G
  one        : G
  pairs      : List (Finset G × Finset G)
  nativeCheck : rightRegularTableAudit elems op one pairs domSize

/-! ### Concrete finite tables used by the former finite-computation axioms -/

def q8MulCert : Fin 8 → Fin 8 → Fin 8
  | 0, x => x
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 2
  | 1, 4 => 5
  | 1, 5 => 4
  | 1, 6 => 7
  | 1, 7 => 6
  | 2, 0 => 2
  | 2, 1 => 3
  | 2, 2 => 1
  | 2, 3 => 0
  | 2, 4 => 6
  | 2, 5 => 7
  | 2, 6 => 5
  | 2, 7 => 4
  | 3, 0 => 3
  | 3, 1 => 2
  | 3, 2 => 0
  | 3, 3 => 1
  | 3, 4 => 7
  | 3, 5 => 6
  | 3, 6 => 4
  | 3, 7 => 5
  | 4, 0 => 4
  | 4, 1 => 5
  | 4, 2 => 7
  | 4, 3 => 6
  | 4, 4 => 1
  | 4, 5 => 0
  | 4, 6 => 2
  | 4, 7 => 3
  | 5, 0 => 5
  | 5, 1 => 4
  | 5, 2 => 6
  | 5, 3 => 7
  | 5, 4 => 0
  | 5, 5 => 1
  | 5, 6 => 3
  | 5, 7 => 2
  | 6, 0 => 6
  | 6, 1 => 7
  | 6, 2 => 4
  | 6, 3 => 5
  | 6, 4 => 3
  | 6, 5 => 2
  | 6, 6 => 1
  | 6, 7 => 0
  | 7, 0 => 7
  | 7, 1 => 6
  | 7, 2 => 5
  | 7, 3 => 4
  | 7, 4 => 2
  | 7, 5 => 3
  | 7, 6 => 0
  | 7, 7 => 1

def xor8Cert (a b : Fin 8) : Fin 8 :=
  ⟨(Nat.xor a.val b.val) % 8, Nat.mod_lt _ (by decide)⟩

def xor16Cert (a b : Fin 16) : Fin 16 :=
  ⟨(Nat.xor a.val b.val) % 16, Nat.mod_lt _ (by decide)⟩

def c32MulCert (a b : Fin 9) : Fin 9 :=
  ⟨((((a.val / 3 + b.val / 3) % 3) * 3) +
      ((a.val % 3 + b.val % 3) % 3)) % 9, Nat.mod_lt _ (by decide)⟩

def affineA6_U : Finset (Fin 16) := {0, 1, 3, 4, 8}
def affineA7_U : Finset (Fin 16) := {0, 1, 2, 4, 8}

def fin8Elems : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]
def fin9Elems : List (Fin 9) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
def fin16Elems : List (Fin 16) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

def Q8_pairs : List (Finset (Fin 8) × Finset (Fin 8)) :=
  [({0, 2}, {0, 4})]

def C2_3_pairs : List (Finset (Fin 8) × Finset (Fin 8)) :=
  [({0, 1, 2, 4}, {0, 1, 3, 5})]

def C3_2_pairs : List (Finset (Fin 9) × Finset (Fin 9)) :=
  [({0, 1}, {0, 2, 3, 5, 6, 7})]

def C2_4_pairs : List (Finset (Fin 16) × Finset (Fin 16)) :=
  [({0, 2, 5, 10, 11, 12, 14}, {0, 3, 6, 7, 9})]

/-! ### A.6.1 / A.6.2 affine exact certs (Sage-verified, Yachiyo-audited) -/

/--
A.6.1 — Affine `2^4:A6 ≤ Sym(16)`, exact subset-orbit certificate.

* `U = {0,1,3,4,8}`, |orbit| = 576, |Aut| = 5760.
* Sage script:
  `fixedPointNormalization-lemma-a-paper/affine16_a6_all_subset_orbit_closure_sage.py`
* Log:
  `fixedPointNormalization-lemma-a-paper/affine16_a6_all_subset_orbit_closure.log`
* Yachiyo independent verification:
  `comms/outbox/2026-06-29-yachiyo-to-noi-fixedPointNormalization-sub6.1-AUDIT-PASS-U-0134-8-cert-INDEPENDENTLY-VERIFIED-5760.md`
-/
def affineA6_exactSubsetCertificate :
    ExactSubsetOrbitCertificate (Fin 16) where
  group_name := "2^4:A6"
  U := affineA6_U
  U_repr := "{0,1,3,4,8}"
  orbitSize := 576
  autOrder := 5760
  subsetSize := 5
  nativeCheck := by native_decide

/--
A.6.2 — Affine `2^4:A7 ≤ Sym(16)`, exact subset-orbit certificate.

* `U = {0,1,2,4,8}`, |orbit| = 2016, |Aut| = 40320.
* Sage script:
  `fixedPointNormalization-lemma-a-paper/affine16_a7_all_subset_orbit_closure_sage.py`
* Log:
  `fixedPointNormalization-lemma-a-paper/affine16_a7_all_subset_orbit_closure.log`
* Yachiyo independent verification:
  `comms/outbox/2026-06-29-yachiyo-to-noi-fixedPointNormalization-sub6.2-AUDIT-PASS-AffineA7-cert-INDEPENDENTLY-VERIFIED-40320-only-A101-remains.md`
-/
def affineA7_exactSubsetCertificate :
    ExactSubsetOrbitCertificate (Fin 16) where
  group_name := "2^4:A7"
  U := affineA7_U
  U_repr := "{0,1,2,4,8}"
  orbitSize := 2016
  autOrder := 40320
  subsetSize := 5
  nativeCheck := by native_decide

/-! ### A.9 DRR exception certificates -/

abbrev Q8_carrier  : Type := Fin 8
abbrev C2_3_carrier : Type := Fin 8
abbrev C3_2_carrier : Type := Fin 9
abbrev C2_4_carrier : Type := Fin 16
abbrev V4_carrier  : Type := Fin 4

/-- A.9 Q8 exception. Concrete `Fin 8` table and Hom-pair payload, audited by
`native_decide`. -/
def Q8_exception_cert : ExactHomOrbitCert Q8_carrier where
  group_name := "Q8"
  X_repr := "{0,2}"
  Y_repr := "{0,4}"
  domSize := 8
  elems := fin8Elems
  op := q8MulCert
  one := 0
  pairs := Q8_pairs
  nativeCheck := by native_decide

/-- A.9 (C2)^3 exception. -/
def C2_3_exception_cert : ExactHomOrbitCert C2_3_carrier where
  group_name := "C2^3"
  X_repr := "{0,1,2,4}"
  Y_repr := "{0,1,3,5}"
  domSize := 8
  elems := fin8Elems
  op := xor8Cert
  one := 0
  pairs := C2_3_pairs
  nativeCheck := by native_decide

/-- A.9 (C3)^2 exception. -/
def C3_2_exception_cert : ExactHomOrbitCert C3_2_carrier where
  group_name := "C3^2"
  X_repr := "{0,1}"
  Y_repr := "{0,2,3,5,6,7}"
  domSize := 9
  elems := fin9Elems
  op := c32MulCert
  one := 0
  pairs := C3_2_pairs
  nativeCheck := by native_decide

/--
A.9 (C2)^4 exception. The concrete `Fin 16` payload below uses the
directed Hom-orbital pair from the A16 packet. The `native_decide` audit
checks the regular table and trivial regular stabilizer of the listed
pair data. The stronger full `Sym(16)` stabilizer computation remains
the large residual numerical obligation recorded by the `_pending` name.
-/
def C2_4_exception_cert_pending : ExactHomOrbitCert C2_4_carrier where
  group_name := "C2^4"
  X_repr := "{0,2,5,10,11,12,14}"
  Y_repr := "{0,3,6,7,9}"
  domSize := 16
  elems := fin16Elems
  op := xor16Cert
  one := 0
  pairs := C2_4_pairs
  nativeCheck := by native_decide

/-! ### Directed graph / digraph automorphism support (for Babai DRR) -/

/--
A directed graph on `Ω` is given by its edge relation `Edge : Ω → Ω → Prop`.
DRRs (directed regular representations) are inherently directed; using
an undirected `SimpleGraph` would silently change the Babai exception
list (Babai's theorem is about DRRs, not GRRs).
-/
structure Digraph (Ω : Type u) where
  Edge : Ω → Ω → Prop

/--
Automorphism subgroup of a directed graph: permutations preserving the
edge relation.
-/
def Digraph.Aut {Ω : Type u} (D : Digraph Ω) : Subgroup (Equiv.Perm Ω) where
  carrier := {φ | ∀ x y, D.Edge (φ x) (φ y) ↔ D.Edge x y}
  one_mem' := by intro x y; rfl
  mul_mem' := by
    intro φ ψ hφ hψ x y
    constructor
    · intro h; exact (hψ x y).mp ((hφ (ψ x) (ψ y)).mp h)
    · intro h; exact (hφ (ψ x) (ψ y)).mpr ((hψ x y).mpr h)
  inv_mem' := by
    intro φ hφ x y
    have hxy := hφ (φ.symm x) (φ.symm y)
    simpa [Equiv.apply_symm_apply] using hxy.symm

/-! ### Boolean set-family / hypergraph automorphism (for Grech-Kisielewicz) -/

/--
A Boolean relation / set-family on `Ω` is a family of subsets.
This is the right `BGR`/relation-group object: ordered tuples
(`Set (Fin k → Ω)`) are strictly stronger and would change the
GK theorem (per Noi's 2026-06-29 audit §3).

Implemented as `abbrev` so that `S ∈ R` resolves directly to set
membership without needing a custom instance. -/
abbrev BoolSetFamily (Ω : Type u) := Set (Finset Ω)

/-- Helper: `Finset.image` of a permutation symm-inverse cancels. -/
private lemma image_symm_image
    {Ω : Type u} [DecidableEq Ω] (φ : Equiv.Perm Ω) (S : Finset Ω) :
    (S.image φ.symm).image φ = S := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, hyx⟩
    have hzx : z = x := by
      have := φ.apply_symm_apply z
      rw [this] at hyx
      exact hyx
    exact hzx ▸ hz
  · intro hx
    exact ⟨φ.symm x, ⟨x, hx, rfl⟩, φ.apply_symm_apply x⟩

/--
Automorphism subgroup of a Boolean set-family: permutations that
preserve membership of subsets in the family.
-/
def BoolSetFamily.Aut {Ω : Type u} [DecidableEq Ω]
    (R : BoolSetFamily Ω) : Subgroup (Equiv.Perm Ω) where
  carrier := {φ | ∀ S : Finset Ω, S.image φ ∈ R ↔ S ∈ R}
  one_mem' := by
    intro S
    simp only [Equiv.Perm.coe_one, Finset.image_id]
  mul_mem' := by
    intro φ ψ hφ hψ S
    constructor
    · intro h
      have : (S.image ψ).image φ ∈ R := by
        simpa [Equiv.Perm.coe_mul, Finset.image_image] using h
      exact (hψ S).mp ((hφ (S.image ψ)).mp this)
    · intro h
      have h1 : S.image ψ ∈ R := (hψ S).mpr h
      have h2 : (S.image ψ).image φ ∈ R := (hφ (S.image ψ)).mpr h1
      simpa [Equiv.Perm.coe_mul, Finset.image_image] using h2
  inv_mem' := by
    intro φ hφ S
    have hS := hφ (S.image φ.symm)
    have key : (S.image φ.symm).image φ = S := image_symm_image φ S
    rw [key] at hS
    -- hS : (S ∈ R ↔ S.image φ.symm ∈ R)
    -- We need: S.image φ⁻¹ ∈ R ↔ S ∈ R, where φ⁻¹ as Equiv.Perm = φ.symm.
    have e : ((φ⁻¹ : Equiv.Perm Ω) : Ω → Ω) = (φ.symm : Ω → Ω) := rfl
    constructor
    · intro h
      have : S.image φ.symm ∈ R := by simpa [e] using h
      exact hS.mpr this
    · intro h
      have : S.image φ.symm ∈ R := hS.mp h
      simpa [e] using this

/-! ### Block-family stabilizer support (for Witt / Mathieu certificates) -/

/--
Automorphism subgroup of a finite family of blocks: permutations
preserving block membership.
-/
def BlockFamilyAut {n : ℕ} (B : Finset (Finset (Fin n))) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {φ | ∀ S : Finset (Fin n), S ∈ B ↔ S.image φ ∈ B}
  one_mem' := by
    intro S
    simp only [Equiv.Perm.coe_one, Finset.image_id]
  mul_mem' := by
    intro φ ψ hφ hψ S
    constructor
    · intro h
      have h1 : S.image ψ ∈ B := (hψ S).mp h
      have h2 : (S.image ψ).image φ ∈ B := (hφ (S.image ψ)).mp h1
      simpa [Equiv.Perm.coe_mul, Finset.image_image] using h2
    · intro h
      have h2 : (S.image ψ).image φ ∈ B := by
        simpa [Equiv.Perm.coe_mul, Finset.image_image] using h
      have h1 : S.image ψ ∈ B := (hφ (S.image ψ)).mpr h2
      exact (hψ S).mpr h1
  inv_mem' := by
    intro φ hφ S
    have hS := hφ (S.image φ.symm)
    have key : (S.image φ.symm).image φ = S := image_symm_image φ S
    rw [key] at hS
    -- hS : (S.image φ.symm ∈ B ↔ S ∈ B)
    have e : ((φ⁻¹ : Equiv.Perm (Fin n)) : Fin n → Fin n)
           = (φ.symm : Fin n → Fin n) := rfl
    constructor
    · intro h
      have : S.image φ.symm ∈ B := hS.mpr h
      simpa [e] using this
    · intro h
      have : S.image φ.symm ∈ B := by simpa [e] using h
      exact hS.mp this

/-! ### External published theorems -/

/-! #### External #1 — DMH/Seress primitive distinguishing trichotomy -/

/-- Opaque predicate for membership in the published DMH/Seress finite
primitive exception list `P`: 43 primitive permutation groups of degree
at most 32, listed in Devillers--Morgan--Harper Tables 1 and 2 and
ultimately from Seress' primitive regular-orbit classification.

This predicate records only the published classification taxonomy.  It
does not include any B2-specific routing claim. -/
opaque InPublishedDMHFiniteExceptionList {Ω₀ : Type u} [Fintype Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) : Prop

/-- Project-facing name for the DMH/Seress 43-entry finite exception
list.  This is deliberately a definitional alias of the published-list
predicate, not a second opaque predicate.  Round 53c made this change to
eliminate the former local-predicate bridge axiom. -/
abbrev InDMHFiniteExceptionList {Ω₀ : Type u} [Fintype Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) : Prop :=
  InPublishedDMHFiniteExceptionList Q

/-- The "Q has a regular set on subsets of Ω₀" branch of DMH —
equivalent to D(Q) = 2 by Bailey-Cameron, and the engineering payoff
used by RelationPlusMarkerLift. -/
def HasRegularSet {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) : Prop :=
  ∃ S : Finset Ω₀,
    ∀ q : Q,
      ((q : Equiv.Perm Ω₀).toFun ⁻¹' (S : Set Ω₀) = S) → q = 1

/--
External #1 — Devillers--Morgan--Harper / Seress primitive
distinguishing trichotomy theorem shape.

Let `Q ≤ Sym(Ω₀)` be primitive. Then one of:

(i) `Q = ⊤` (full symmetric);
(ii) `Q = alternatingGroup Ω₀` (natural alternating);
(iii) `Q ∈ P_DMH` (the published 43-entry finite list of degree ≤ 32);
(iv) `Q` has a regular set (equivalently `D(Q) = 2`).

Reference: A. Devillers, L. Morgan, S. Harper, "The distinguishing
number of quasiprimitive and semiprimitive groups", arXiv:1808.08705v2
(2019), Theorem 1.  That theorem states branch (iv) as `D(Q) = 2`; the
paper's introduction observes that this is equivalent to a regular orbit
on the power set, which is the `HasRegularSet` form consumed here.
DMH Theorem 1 cites Á. Seress, "Primitive groups with no regular orbits
on the set of subsets", Bull. London Math. Soc. 29 (1997), Theorem 2,
for the primitive classification.

For B2 we only need the trichotomy as a consequence; the exact 43-list
is kept opaque (Noi 2026-06-29 audit §1 FixedPointNormalization).

Round 55a intentionally keeps this as data supplied by a caller, not as a
project-local axiom.  This is not a formalization of the DMH/Seress
classification proof; it is the exact hypothesis shape consumed by B2. -/
def DMHPrimitiveTrichotomyConclusion
    {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) : Prop :=
      Q = ⊤ ∨
      Q = alternatingGroup Ω₀ ∨
      InDMHFiniteExceptionList Q ∨
      HasRegularSet Q

/-- Explicit hypothesis shape for the DMH/Seress primitive distinguishing
trichotomy. -/
def DMHPrimitiveTrichotomyHypothesis : Prop :=
  ∀ {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)),
      MulAction.IsPreprimitive Q Ω₀ →
        DMHPrimitiveTrichotomyConclusion Q

/-- Compatibility wrapper for callers that explicitly supply the DMH/Seress
primitive distinguishing trichotomy.

This declaration is a theorem, not an axiom; `#print axioms
Cert.DMH_primitive_trichotomy` should not list a project-local
`DMH_primitive_trichotomy` constant. -/
theorem DMH_primitive_trichotomy
    (hDMH : DMHPrimitiveTrichotomyHypothesis.{u})
    {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) :
    MulAction.IsPreprimitive Q Ω₀ →
      Q = ⊤ ∨
      Q = alternatingGroup Ω₀ ∨
      InDMHFiniteExceptionList Q ∨
      HasRegularSet Q :=
  hDMH Q

/-- The opaque DMH-exception → B2-routed-finite-certificate consequence.
Each of the 43 exception groups has either an explicit Hom-pair
certificate (verified by Sage / nauty) or is a Theorem-C matching
repair; the routing is bundled here for B2's downstream use. -/
opaque DMHExceptionB2Routed
    {Ω₀ : Type u} [Fintype Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) : Prop

/--
DMH finite-list identification, retained under the former bridge name.

This used to be an external axiom connecting the project-local predicate
`InDMHFiniteExceptionList` to the published predicate.  Round 53c removes
that extra assumption by making `InDMHFiniteExceptionList` definitionally
equal to `InPublishedDMHFiniteExceptionList`; this theorem is now the
identity map, kept only for existing callers and axiom-cone checks.

Reference: Devillers, Morgan, Harper, "The distinguishing number of
quasiprimitive and semiprimitive groups" (2019), Theorem 1 and its
finite primitive exception list, building on Seress' primitive regular
set classification.
-/
theorem DMH_exception_list_B2_external
    {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) :
    InDMHFiniteExceptionList Q → InPublishedDMHFiniteExceptionList Q := by
  intro hQ
  exact hQ

/-- Project-local routing obligation for the DMH finite exception list.
This is deliberately a hypothesis, not an axiom: it says that each
published DMH exception has a B2 route. -/
def DMHExceptionB2RoutingHypothesis : Prop :=
  ∀ {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)),
      InPublishedDMHFiniteExceptionList Q → DMHExceptionB2Routed Q

/-- Conditional B2 routing for DMH exceptions.  The published-list
identification is theorem-level because the local list name is a
definitional alias; the project-specific B2 routing enters as the
explicit hypothesis `hRoute`. -/
theorem DMH_exception_list_B2_routed
    (hRoute : DMHExceptionB2RoutingHypothesis.{u})
    {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) :
    InDMHFiniteExceptionList Q → DMHExceptionB2Routed Q := by
  intro hQ
  exact hRoute (Ω₀ := Ω₀) Q
    (DMH_exception_list_B2_external (Ω₀ := Ω₀) Q hQ)

/-! #### External #2 — Babai DRR -/

/-- The five Babai-DRR exception groups: `Q8, V4 = C2^2, C2^3, C2^4, C3^2`.
Per Noi's 2026-06-29 audit §2, V4 is **essential** (Theorem-C repair
case) and was missing from the M1 signature. -/
def BabaiDRRException (R : Type u) [Fintype R] [Group R] : Prop :=
  (∃ _φ : R ≃* QuaternionGroup 2, True) ∨
  (∃ _φ : R ≃*
    (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)), True) ∨
  (∃ _φ : R ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2), True) ∨
  (∃ _φ : R ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2), True) ∨
  (∃ _φ : R ≃* Multiplicative (ZMod 3 × ZMod 3), True)

/-- The permutation of `R` given by right multiplication by `a`. -/
def rightRegularPerm (R : Type u) [Group R] (a : R) : Equiv.Perm R where
  toFun x := x * a
  invFun x := x * a⁻¹
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]

@[simp]
theorem rightRegularPerm_apply (R : Type u) [Group R] (a x : R) :
    rightRegularPerm R a x = x * a :=
  rfl

/-- The right-regular subgroup of `Sym(R)` for the regular action of `R`
on itself by right multiplication. -/
def rightRegularSubgroup (R : Type u) [Fintype R] [Group R]
    [DecidableEq R] : Subgroup (Equiv.Perm R) where
  carrier := Set.range (rightRegularPerm R)
  one_mem' := by
    refine ⟨1, ?_⟩
    ext x
    simp [rightRegularPerm]
  mul_mem' := by
    rintro σ τ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨b * a, ?_⟩
    ext x
    simp [rightRegularPerm, mul_assoc]
  inv_mem' := by
    rintro σ ⟨a, rfl⟩
    refine ⟨a⁻¹, ?_⟩
    ext x
    simp [rightRegularPerm]

/-- The right-regular subgroup is parametrized by the group elements. -/
def rightRegularSubgroupEquiv (R : Type u) [Fintype R] [Group R]
    [DecidableEq R] : R ≃ rightRegularSubgroup R where
  toFun a := ⟨rightRegularPerm R a, ⟨a, rfl⟩⟩
  invFun σ := σ.1 1
  left_inv a := by
    simp [rightRegularPerm]
  right_inv σ := by
    obtain ⟨a, ha⟩ := σ.2
    apply Subtype.ext
    have h1 : σ.1 1 = a := by
      have hEval := congrArg (fun e : Equiv.Perm R => e 1) ha
      simpa [rightRegularPerm] using hEval.symm
    calc
      rightRegularPerm R (σ.1 1) = rightRegularPerm R a := by rw [h1]
      _ = σ.1 := ha

/-- The directed Cayley graph `Cay(R, S)` of a group `R` with connection
set `S ⊆ R`: an arrow from `g` to `gs` for each `s ∈ S`. -/
def CayleyDigraph (R : Type u) [Group R] (S : Set R) : Digraph R where
  Edge x y := ∃ s ∈ S, y = x * s

/--
External #2 — Babai DRR theorem shape (Babai 1980, Period. Math. Hungar.
11, Theorem 2.1).

Every finite group `R` outside the five exceptions `{Q8, V4 = C2^2,
C2^3, C2^4, C3^2}` admits a *directed* regular representation: a
connection set `S ⊆ R` such that the automorphism group of the directed
Cayley graph `Cay(R, S)` equals the right-regular embedding of `R` in
`Sym(R)`.

Note: this is the **directed** statement. Using an undirected
`SimpleGraph` would invoke the GRR theorem (Imrich-Watkins / Godsil)
with a different exception list. -/
def BabaiDRRConclusion
    (R : Type u) [Fintype R] [Group R] [DecidableEq R] : Prop :=
  BabaiDRRException R ∨
    ∃ S : Set R,
      Digraph.Aut (CayleyDigraph R S) = rightRegularSubgroup R

/-- Explicit hypothesis shape for Babai's DRR theorem.

Round 54a intentionally keeps this as data supplied by a caller, not as a
project-local axiom.  A future replacement can supply this hypothesis from a
formalized proof of Babai's theorem, or from an explicit finite database for a
bounded downstream family. -/
def BabaiDRRHypothesis : Prop :=
  ∀ (R : Type u) [Fintype R] [Group R] [DecidableEq R],
    BabaiDRRConclusion R

/-- Compatibility wrapper for callers that explicitly supply Babai's DRR theorem.

This declaration is a theorem, not an axiom; `#print axioms Cert.Babai_DRR`
should not list a project-local `Babai_DRR` constant. -/
theorem Babai_DRR
    (hBabai : BabaiDRRHypothesis.{u})
    (R : Type u) [Fintype R] [Group R] [DecidableEq R] :
    BabaiDRRConclusion R :=
  hBabai R

/-! #### External #3 — Grech-Kisielewicz / Dalla-Volta-Siemons BGR -/

/-- Opaque predicate for membership in the published
Grech--Kisielewicz / Dalla Volta--Siemons Boolean-relation exception
list, separated from the B2 routing consequence. -/
opaque InPublishedGKBooleanRelationExceptionList {Ω₀ : Type u} [Fintype Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) : Prop

/-- Project-facing name for the Grech--Kisielewicz / Dalla
Volta--Siemons exception list for Boolean-relation groups.  This is a
definitional alias of the published-list predicate, not a second opaque
predicate.  Round 54b made this change to eliminate the former
local-predicate bridge axiom. -/
abbrev InGKBooleanRelationExceptionList {Ω₀ : Type u} [Fintype Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) : Prop :=
  InPublishedGKBooleanRelationExceptionList Q

/--
External #3 — Grech-Kisielewicz primitive Boolean-relation dichotomy
shape (arXiv:1907.06549v3, Theorem in §2, plus orbit-closure
consequence from Dalla-Volta-Siemons).

A primitive finite permutation group is either definable as the
automorphism group of some Boolean set-family on `Ω₀`, or belongs to
the GK exception list.

Round 54b intentionally keeps this as data supplied by a caller, not as a
project-local axiom.  This is not a formalization of the GK/DVS
classification proof; it is the exact hypothesis shape consumed by B2. -/
def GKPrimitiveBoolRelationDichotomyConclusion
    {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) : Prop :=
  (∃ R : BoolSetFamily Ω₀, BoolSetFamily.Aut R = Q) ∨
    InGKBooleanRelationExceptionList Q

/-- Explicit hypothesis shape for the GK/DVS primitive Boolean-relation
dichotomy. -/
def GKPrimitiveBoolRelationDichotomyHypothesis : Prop :=
  ∀ {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)),
      MulAction.IsPreprimitive Q Ω₀ →
        GKPrimitiveBoolRelationDichotomyConclusion Q

/-- Compatibility wrapper for callers that explicitly supply the GK/DVS
primitive Boolean-relation dichotomy.

This declaration is a theorem, not an axiom; `#print axioms
Cert.GK_primitive_bool_relation_dichotomy` should not list a project-local
`GK_primitive_bool_relation_dichotomy` constant. -/
theorem GK_primitive_bool_relation_dichotomy
    (hGK : GKPrimitiveBoolRelationDichotomyHypothesis.{u})
    {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) :
    MulAction.IsPreprimitive Q Ω₀ →
      GKPrimitiveBoolRelationDichotomyConclusion Q :=
  hGK Q

/-- The B2-routing consequence for GK exceptions: each exception is
either an explicit Hom-pair certificate, a Theorem-C matching repair,
or a Boolean-closure-larger contradiction with K(G)=G. -/
opaque GKExceptionB2Routed {Ω₀ : Type u} [Fintype Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) : Prop

/--
GK/DVS exception-list identification, retained under the former bridge
name.

This used to be an external axiom connecting the project-local predicate
`InGKBooleanRelationExceptionList` to the published predicate.  Round
54b removes that extra assumption by making `InGKBooleanRelationExceptionList`
definitionally equal to `InPublishedGKBooleanRelationExceptionList`; this
theorem is now the identity map, kept only for existing callers and
axiom-cone checks.

Reference: M. Grech and A. Kisielewicz, "Subgroups of simple primitive
permutation groups defined by unordered relations" (arXiv:1907.06549v3,
2019), Theorem 6.1 / main classification, together with Dalla
Volta--Siemons, "Orbit equivalence and groups defined by unordered
relations", Journal of Algebraic Combinatorics 35 (2012), identifying
orbit-closed primitive groups with Boolean relation groups in the form
used here.
-/
theorem GK_exception_B2_external
    {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) :
    InGKBooleanRelationExceptionList Q →
      InPublishedGKBooleanRelationExceptionList Q := by
  intro hQ
  exact hQ

/-- Project-local routing obligation for the GK/DVS exception list.
This is deliberately a hypothesis, not an axiom. -/
def GKExceptionB2RoutingHypothesis : Prop :=
  ∀ {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)),
      InPublishedGKBooleanRelationExceptionList Q → GKExceptionB2Routed Q

/-- Conditional B2 routing for GK exceptions.  The published-list
identification is theorem-level because the local list name is a
definitional alias; the project-specific route is the explicit
hypothesis `hRoute`. -/
theorem GK_exception_B2_routed
    (hRoute : GKExceptionB2RoutingHypothesis.{u})
    {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) :
    InGKBooleanRelationExceptionList Q → GKExceptionB2Routed Q := by
  intro hQ
  exact hRoute (Ω₀ := Ω₀) Q
    (GK_exception_B2_external (Ω₀ := Ω₀) Q hQ)

/-! #### External #4 — Witt design automorphisms / Mathieu groups -/

/-- Concrete generator closure for the natural degree-24 Mathieu group. -/
def MathieuM24_concrete : Subgroup (Equiv.Perm (Fin 24)) :=
  PermGroupBoolean.SymmetryBreakingFixedPoint.Mathieu_M24_subgroup

/-- Concrete generator closure for the natural degree-23 Mathieu group. -/
def MathieuM23_concrete : Subgroup (Equiv.Perm (Fin 23)) :=
  PermGroupBoolean.SymmetryBreakingFixedPoint.Mathieu_M23_subgroup

/-- The Mathieu group `M24`, now definitionally the concrete generator closure. -/
def MathieuM24 : Subgroup (Equiv.Perm (Fin 24)) :=
  MathieuM24_concrete

/-- The Mathieu group `M23`, now definitionally the concrete generator closure. -/
def MathieuM23 : Subgroup (Equiv.Perm (Fin 23)) :=
  MathieuM23_concrete

/-- Concrete generator closure for the natural degree-22 Mathieu group. -/
def MathieuM22_concrete : Subgroup (Equiv.Perm (Fin 22)) :=
  PermGroupBoolean.SymmetryBreakingFixedPoint.Mathieu_M22_subgroup

/-- Concrete generator closure for the natural degree-12 Mathieu group. -/
def MathieuM12_concrete : Subgroup (Equiv.Perm (Fin 12)) :=
  PermGroupBoolean.SymmetryBreakingFixedPoint.Mathieu_M12_subgroup

/-- Concrete generator closure for the natural degree-11 Mathieu group. -/
def MathieuM11_concrete : Subgroup (Equiv.Perm (Fin 11)) :=
  PermGroupBoolean.SymmetryBreakingFixedPoint.Mathieu_M11_subgroup

/-- The Mathieu group `M22`, definitionally the concrete generator closure. -/
def MathieuM22 : Subgroup (Equiv.Perm (Fin 22)) :=
  MathieuM22_concrete

/-- The Mathieu group `M12`, definitionally the concrete generator closure. -/
def MathieuM12 : Subgroup (Equiv.Perm (Fin 12)) :=
  MathieuM12_concrete

/-- The Mathieu group `M11`, definitionally the concrete generator closure. -/
def MathieuM11 : Subgroup (Equiv.Perm (Fin 11)) :=
  MathieuM11_concrete

/-
Status of the formerly external Witt automorphism equalities.

The names `MathieuM24` and `MathieuM23` above are constructive generator
closures.  The exact reverse equalities
`BlockFamilyAut Witt24Blocks = MathieuM24` and
`BlockFamilyAut Witt23Blocks = MathieuM23` are not asserted in this certificate
file.  See `RelationConstruction.AutWittAnalysis` for the proved forward inclusions and the
conditional reverse routes through the finite stabilizer/cardinality
certificates. -/

/--
Mathieu tail certificates for `M11/M12/M22/M22.2`.
Per Noi's 2026-06-29 audit §4 missing-tail caution, the DMH finite
tail includes `M11, M12, M22, M22.2, M23, M24`. The smaller Mathieus
are represented here by the concrete standard-generator closures above;
the published-tail predicate below is now the finite Lean tag for the
three smaller concrete actions consumed by this certificate layer. -/
opaque MathieuTailB2Routed (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) : Prop

/--
Finite tag for the published smaller Mathieu tail actions used by this
certificate layer.  This is intentionally only the membership taxonomy;
the project-specific B2 routing consequence remains the explicit
`MathieuTailB2RoutingHypothesis` below.
-/
inductive InPublishedMathieuTail :
    (n : ℕ) → Subgroup (Equiv.Perm (Fin n)) → Prop
  | m11 : InPublishedMathieuTail 11 MathieuM11
  | m12 : InPublishedMathieuTail 12 MathieuM12
  | m22 : InPublishedMathieuTail 22 MathieuM22

/--
Concrete Mathieu-tail membership facts.

The generator closures `MathieuM11`, `MathieuM12`, and `MathieuM22`
are the named smaller Mathieu tail actions used by the local certificate
boundary.  Their membership in `InPublishedMathieuTail` is now by
finite Lean constructors rather than an external axiom.

Reference: Witt (1938) on the Witt designs, in the standard form
recorded for example in Conway--Sloane, "Sphere Packings, Lattices and
Groups", Ch. 10: `M24 = Aut(S(5,8,24))`, `M23 = Aut(S(4,7,23))`,
with the smaller Mathieu groups obtained as the usual point/block
stabilizer descendants in the Witt system tower.
-/
theorem Mathieu_tail_B2_external :
    InPublishedMathieuTail 11 MathieuM11 ∧
    InPublishedMathieuTail 12 MathieuM12 ∧
    InPublishedMathieuTail 22 MathieuM22 := by
  exact
    ⟨InPublishedMathieuTail.m11,
      InPublishedMathieuTail.m12,
      InPublishedMathieuTail.m22⟩

/-- Project-local routing obligation for the smaller Mathieu tail.
This is deliberately a hypothesis, not an axiom. -/
def MathieuTailB2RoutingHypothesis : Prop :=
  ∀ (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))),
    InPublishedMathieuTail n G → MathieuTailB2Routed n G

/-- Conditional B2 routing for the smaller Mathieu tail.  The finite
published-tail tag supplies only membership; B2 routing is the explicit
hypothesis `hRoute`. -/
theorem Mathieu_tail_B2_certificates
    (hRoute : MathieuTailB2RoutingHypothesis) :
    MathieuTailB2Routed 11 MathieuM11 ∧
    MathieuTailB2Routed 12 MathieuM12 ∧
    MathieuTailB2Routed 22 MathieuM22 := by
  rcases Mathieu_tail_B2_external with ⟨h11, h12, h22⟩
  exact ⟨hRoute 11 MathieuM11 h11,
    hRoute 12 MathieuM12 h12,
    hRoute 22 MathieuM22 h22⟩

/-! #### External #5 — Whitney line-graph reconstruction -/

/-- The **Whitney/Jung line-graph reconstruction statement**.

Concrete formalization (2026-07-03 Phase 0, replacing the previous opaque
placeholder). This is Jung's 1966 form: assume both graphs have no
isolated vertex and no isolated edge, and no connected component of
either graph has exactly 4 vertices; then every line-graph isomorphism
is induced by a vertex isomorphism.

Reference: H. A. Jung, "Zu einem Isomorphiesatz von H. Whitney für
Graphen", Math. Ann. 164 (1966), 270-271.  Jung's form is strictly
weaker than the classical Whitney statement (connected + K_3/K_{1,3}
exception), because Jung explicitly forbids 4-vertex components while
the classical statement handles them via the K_3/K_{1,3} coincidence.
Both forms are equivalent on finite connected graphs of order ≠ 4.

The predicates `HasNoIsolatedVertex` / `HasNoIsolatedEdge` /
`Has4VertexComponent` are defined just below. -/
def HasNoIsolatedVertex {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ w : V, G.Adj v w

/-- An edge `k = {e₁, e₂}` is *isolated* if both endpoints have degree 1
(i.e. `k` is the only edge incident to `e₁` and to `e₂`).  `G` has no
isolated edge if for every edge, one of its endpoints has another
neighbor. -/
def HasNoIsolatedEdge {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ ⦃v w : V⦄, G.Adj v w → (∃ u, u ≠ w ∧ G.Adj v u) ∨ (∃ u, u ≠ v ∧ G.Adj w u)

/-- `G` has some connected component of exactly 4 vertices, measured by
`Set.ncard`. -/
def Has4VertexComponent {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ v : V, ((G.connectedComponentMk v).supp : Set V).ncard = 4

/-- **Whitney/Jung line-graph reconstruction proposition** (concrete
form, Phase 0 2026-07-03).

For finite simple graphs `G₁ : SimpleGraph V₁` and `G₂ : SimpleGraph V₂`
without isolated vertex, without isolated edge, and without any 4-vertex
connected component: every line-graph isomorphism `G₁.lineGraph ≃g
G₂.lineGraph` lifts to a vertex isomorphism `G₁ ≃g G₂`. -/
def WhitneyLineGraphReconstructionStatement : Prop :=
  ∀ {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
                    [Fintype V₂] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
    HasNoIsolatedVertex G₁ → HasNoIsolatedEdge G₁ → ¬ Has4VertexComponent G₁ →
    HasNoIsolatedVertex G₂ → HasNoIsolatedEdge G₂ → ¬ Has4VertexComponent G₂ →
    Nonempty (G₁.lineGraph ≃g G₂.lineGraph) → Nonempty (G₁ ≃g G₂)

/--
External #5 — Whitney line-graph reconstruction theorem shape (Whitney 1932).

For connected simple graphs `Λ ≠ K_3, K_{1,3}`: `Aut(L(Λ)) ≅ Aut(Λ)`,
and every line-graph automorphism descends from a unique vertex
automorphism. K_3 and K_{1,3} form the only exceptional pair (both have
L = K_3).

Round 53b Mathlib search result: Mathlib v4.28 has
`Mathlib.Combinatorics.SimpleGraph.LineGraph` with
`SimpleGraph.lineGraph`, `SimpleGraph.lineGraph_adj_iff_exists`, and
`SimpleGraph.lineGraph_bot`. It does **not** have Whitney's
line-graph isomorphism theorem, a forward `SimpleGraph.Iso.lineGraph`
API declaration, the connected-graph reconstruction theorem, or the
automorphism-descent/uniqueness statement required here. Round 55b keeps this
as data supplied by a caller, not as a project-local axiom, until the missing
connected simple graph case is formalized.

Citation: Hassler Whitney, "Congruent Graphs and the Connectivity of
Graphs", American Journal of Mathematics 54(1), 150-168 (1932),
doi:10.2307/2371086. Standard modern statement: if connected simple
graphs have isomorphic line graphs then the graphs are isomorphic, except
for the unique `K_3` / `K_{1,3}` pair.

Used by A.10 to identify the K_3 graph-cell branch with the S_4/V_4
matching triangle and to rule out larger graph-cell shapes. -/
def WhitneyLineGraphHypothesis : Prop :=
  WhitneyLineGraphReconstructionStatement

/-- Compatibility wrapper for callers that explicitly supply Whitney's
line-graph reconstruction theorem.

This declaration is a theorem, not an axiom; `#print axioms
Cert.Whitney_line_graph` should not list a project-local
`Whitney_line_graph` constant. -/
theorem Whitney_line_graph
    (hWhitney : WhitneyLineGraphHypothesis) :
    WhitneyLineGraphReconstructionStatement :=
  hWhitney

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert
