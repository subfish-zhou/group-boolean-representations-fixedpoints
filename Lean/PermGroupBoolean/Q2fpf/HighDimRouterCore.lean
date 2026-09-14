import PermGroupBoolean.Q2fpf.GroundOrbitBlocks
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.CompleteLattice.Finset

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

variable {n : ℕ}

section QuotientInterface

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- The explicit high-dimensional sign interface required by the router core:
an actual homomorphism from `outsideStab G` into the multiplicative presentation
of an `𝔽₂`-vector space. -/
abbrev OutsideSignMap :=
  outsideStab G →* Multiplicative V

omit [Module (ZMod 2) V] in
theorem outsideSignMap_range_eq_top_of_surjective
    (χ : OutsideSignMap (G := G) (V := V))
    (hχsurj : Function.Surjective χ) :
    χ.range = ⊤ :=
  MonoidHom.range_eq_top.2 hχsurj

/-- The explicit quotient interface consumed downstream: once the kernel is
exactly `G` inside `outsideStab G` and the sign map is surjective, the quotient
identifies with the target multiplicative `𝔽₂`-vector space. -/
noncomputable def outsideStabQuotientEquivMulV
    (χ : OutsideSignMap (G := G) (V := V))
    (hχker : χ.ker = G.subgroupOf (outsideStab G))
    (hχsurj : Function.Surjective χ) :
    letI : (G.subgroupOf (outsideStab G)).Normal := by
      rw [← hχker]
      infer_instance
    outsideStab G ⧸ G.subgroupOf (outsideStab G) ≃* Multiplicative V := by
  letI : (G.subgroupOf (outsideStab G)).Normal := by
    rw [← hχker]
    infer_instance
  exact
    (QuotientGroup.quotientMulEquivOfEq (G := outsideStab G) (M := G.subgroupOf (outsideStab G))
      (N := χ.ker) hχker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (φ := χ) hχsurj)

end QuotientInterface

section MinimalNamedMeetLedger

variable {ι α : Type*} [DecidableEq ι] [CompleteLattice α]

/-- Finite named meet written transparently as the finite-indexed `iInf`
requested by the router ledger. -/
def namedFamilyMeet (s : Finset ι) (L : ι → α) : α :=
  ⨅ i ∈ s, L i

/-- Exact finite minimality ledger: the full named meet is `⊥`, and deleting
any named member makes the meet strictly larger than `⊥`. -/
def IsMinimalExactNamedFamily (s : Finset ι) (L : ι → α) : Prop :=
  namedFamilyMeet s L = ⊥ ∧ ∀ i ∈ s, namedFamilyMeet (s.erase i) L ≠ ⊥

omit [DecidableEq ι] in
theorem namedFamilyMeet_le_of_mem {s : Finset ι} {L : ι → α} {i : ι}
    (hi : i ∈ s) :
    namedFamilyMeet s L ≤ L i := by
  exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)

theorem namedFamilyMeet_eq_inf_namedFamilyMeet_erase
    {s : Finset ι} {L : ι → α} {i : ι} (hi : i ∈ s) :
    namedFamilyMeet s L = L i ⊓ namedFamilyMeet (s.erase i) L := by
  rw [show s = insert i (s.erase i) by exact (Finset.insert_erase hi).symm]
  simpa [namedFamilyMeet] using
    (Finset.iInf_insert (a := i) (s := s.erase i) (t := L))

theorem minimalExactNamedFamily_not_le_of_ne
    {s : Finset ι} {L : ι → α} (hminimal : IsMinimalExactNamedFamily s L)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    ¬ L i ≤ L j := by
  intro hijLe
  have hmeetLeI : namedFamilyMeet (s.erase j) L ≤ L i :=
    namedFamilyMeet_le_of_mem (s := s.erase j) (L := L) (Finset.mem_erase.mpr ⟨hij, hi⟩)
  have hmeetLeJ : namedFamilyMeet (s.erase j) L ≤ L j :=
    hmeetLeI.trans hijLe
  have hreplace :
      namedFamilyMeet s L = namedFamilyMeet (s.erase j) L := by
    calc
      namedFamilyMeet s L = L j ⊓ namedFamilyMeet (s.erase j) L :=
        namedFamilyMeet_eq_inf_namedFamilyMeet_erase (s := s) (L := L) hj
      _ = namedFamilyMeet (s.erase j) L := inf_eq_right.mpr hmeetLeJ
  have hbot : namedFamilyMeet (s.erase j) L = ⊥ := by
    rw [← hreplace, hminimal.1]
  exact hminimal.2 j hj hbot

theorem minimalExactNamedFamily_incomparable
    {s : Finset ι} {L : ι → α} (hminimal : IsMinimalExactNamedFamily s L)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    ¬ L i ≤ L j ∧ ¬ L j ≤ L i := by
  refine ⟨minimalExactNamedFamily_not_le_of_ne hminimal hi hj hij, ?_⟩
  exact minimalExactNamedFamily_not_le_of_ne hminimal hj hi hij.symm

theorem minimalExactNamedFamily_ne_of_ne
    {s : Finset ι} {L : ι → α} (hminimal : IsMinimalExactNamedFamily s L)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    L i ≠ L j := by
  intro hEq
  exact (minimalExactNamedFamily_not_le_of_ne hminimal hi hj hij) <| hEq.le

theorem minimalExactNamedFamily_eq_singleton_of_member_eq_bot
    {s : Finset ι} {L : ι → α} (hminimal : IsMinimalExactNamedFamily s L)
    {i : ι} (hi : i ∈ s) (hLi : L i = ⊥) :
    s = {i} := by
  ext j
  constructor
  · intro hj
    by_cases hji : j = i
    · subst hji
      simp
    · exfalso
      have hij : i ≠ j := fun h => hji h.symm
      exact
        (minimalExactNamedFamily_not_le_of_ne hminimal hi hj hij)
          (by simp [hLi])
  · intro hj
    rcases Finset.mem_singleton.mp hj with rfl
    exact hi

noncomputable def minimalExactNamedFamily_uniqueSubtype_of_member_eq_bot
    {s : Finset ι} {L : ι → α} (hminimal : IsMinimalExactNamedFamily s L)
    {i : ι} (hi : i ∈ s) (hLi : L i = ⊥) :
    Unique {j // j ∈ s} := by
  classical
  have hs : s = {i} :=
    minimalExactNamedFamily_eq_singleton_of_member_eq_bot hminimal hi hLi
  subst hs
  refine
    { default := ⟨i, by simp⟩
      uniq := ?_ }
  intro a
  apply Subtype.ext
  exact Finset.mem_singleton.mp a.property

theorem blockMeet_lt_member_of_nontrivial
    {s B : Finset ι} {L : ι → α} (hminimal : IsMinimalExactNamedFamily s L)
    (hBsubset : B ⊆ s) (hBnontrivial : B.Nontrivial)
    {i : ι} (hi : i ∈ B) :
    namedFamilyMeet B L < L i := by
  rw [lt_iff_le_not_ge]
  refine ⟨namedFamilyMeet_le_of_mem (s := B) (L := L) hi, ?_⟩
  intro hiLe
  obtain ⟨j, hj, hji⟩ := hBnontrivial.exists_ne i
  have hij : i ≠ j := fun h => hji h.symm
  have hiS : i ∈ s := hBsubset hi
  have hjS : j ∈ s := hBsubset hj
  have hiLeJ : L i ≤ L j :=
    hiLe.trans (namedFamilyMeet_le_of_mem (s := B) (L := L) hj)
  exact
    (minimalExactNamedFamily_not_le_of_ne hminimal hiS hjS hij) hiLeJ

theorem blockMeet_lt_of_nontrivial_of_le
    {s B : Finset ι} {L : ι → α} (hminimal : IsMinimalExactNamedFamily s L)
    (hBsubset : B ⊆ s) (hBnontrivial : B.Nontrivial)
    {P : α} (hBP : ∀ i ∈ B, L i ≤ P) :
    namedFamilyMeet B L < P := by
  obtain ⟨i, hi⟩ := hBnontrivial.nonempty
  have hlt : namedFamilyMeet B L < L i :=
    blockMeet_lt_member_of_nontrivial hminimal hBsubset hBnontrivial hi
  rw [lt_iff_le_not_ge]
  refine ⟨(namedFamilyMeet_le_of_mem (s := B) (L := L) hi).trans (hBP i hi), ?_⟩
  intro hPLe
  have hiLeMeet : L i ≤ namedFamilyMeet B L := (hBP i hi).trans hPLe
  exact hlt.not_ge hiLeMeet

end MinimalNamedMeetLedger

section LinearLedger

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module (ZMod 2) V]

/-- `𝔽₂`-linear named meet ledger: transparent alias of the generic finite
named meet, specialized to `Submodule (ZMod 2) V`. -/
abbrev submoduleFamilyMeet (s : Finset ι) (L : ι → Submodule (ZMod 2) V) :=
  namedFamilyMeet s L

/-- `𝔽₂`-linear exact minimal family ledger. -/
abbrev IsMinimalExactSubmoduleFamily
    (s : Finset ι) (L : ι → Submodule (ZMod 2) V) :=
  IsMinimalExactNamedFamily s L

theorem minimalExactSubmoduleFamily_incomparable
    {s : Finset ι} {L : ι → Submodule (ZMod 2) V}
    (hminimal : IsMinimalExactSubmoduleFamily s L)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    ¬ L i ≤ L j ∧ ¬ L j ≤ L i :=
  minimalExactNamedFamily_incomparable
    (s := s) (L := L) hminimal hi hj hij

theorem minimalExactSubmoduleFamily_eq_singleton_of_member_eq_bot
    {s : Finset ι} {L : ι → Submodule (ZMod 2) V}
    (hminimal : IsMinimalExactSubmoduleFamily s L)
    {i : ι} (hi : i ∈ s) (hLi : L i = ⊥) :
    s = {i} :=
  minimalExactNamedFamily_eq_singleton_of_member_eq_bot
    (s := s) (L := L) hminimal hi hLi

theorem submoduleBlockMeet_lt_of_nontrivial_of_le
    {s B : Finset ι} {L : ι → Submodule (ZMod 2) V}
    (hminimal : IsMinimalExactSubmoduleFamily s L)
    (hBsubset : B ⊆ s) (hBnontrivial : B.Nontrivial)
    {P : Submodule (ZMod 2) V} (hBP : ∀ i ∈ B, L i ≤ P) :
    submoduleFamilyMeet B L < P :=
  blockMeet_lt_of_nontrivial_of_le
    (s := s) (B := B) (L := L) hminimal hBsubset hBnontrivial hBP

end LinearLedger

section OrbitStabilizers

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {A : Type*} [CommGroup A]
variable {X : Type*} [MulAction (outsideStab G) X]

/-- Transparent graph-stabilizer wrapper: this is the actual
`MulAction.stabilizer` inside `outsideStab G`. -/
abbrev graphStabilizer (x : X) : Subgroup (outsideStab G) :=
  MulAction.stabilizer (outsideStab G) x

theorem subgroup_normal_of_ker_le_of_commutativeTarget
    (χ : outsideStab G →* A) {H : Subgroup (outsideStab G)} (hker : χ.ker ≤ H) :
    H.Normal := by
  rw [← Subgroup.comap_map_eq_self hker]
  infer_instance

theorem graphStabilizer_eq_map_conj_of_smul (u : outsideStab G) (x : X) :
    graphStabilizer (G := G) (u • x) =
      (graphStabilizer (G := G) x).map (MulAut.conj u).toMonoidHom := by
  simpa [graphStabilizer] using
    (MulAction.stabilizer_smul_eq_stabilizer_map_conj u x)

theorem graphStabilizers_conjugate_of_mem_orbit
    {x y : X} (hy : y ∈ MulAction.orbit (outsideStab G) x) :
    ∃ u : outsideStab G,
      graphStabilizer (G := G) y =
        (graphStabilizer (G := G) x).map (MulAut.conj u).toMonoidHom := by
  rcases MulAction.mem_orbit_iff.mp hy with ⟨u, rfl⟩
  exact ⟨u, graphStabilizer_eq_map_conj_of_smul (G := G) u x⟩

theorem Subgroup.Normal.map_conj_eq_self
    {H : Subgroup (outsideStab G)} (hH : H.Normal) (u : outsideStab G) :
    H.map (MulAut.conj u).toMonoidHom = H := by
  ext g
  constructor
  · intro hg
    rcases hg with ⟨h, hh, rfl⟩
    exact hH.conj_mem h hh u
  · intro hg
    refine ⟨MulAut.conj u⁻¹ g, hH.conj_mem _ hg u⁻¹, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

theorem graphStabilizer_eq_of_mem_orbit_of_ker_le_left
    (χ : outsideStab G →* A)
    (hχker : χ.ker = G.subgroupOf (outsideStab G))
    {x y : X} (hy : y ∈ MulAction.orbit (outsideStab G) x)
    (hxker : G.subgroupOf (outsideStab G) ≤ graphStabilizer (G := G) x) :
    graphStabilizer (G := G) x = graphStabilizer (G := G) y := by
  rcases graphStabilizers_conjugate_of_mem_orbit (G := G) hy with ⟨u, hu⟩
  have hnormal : (graphStabilizer (G := G) x).Normal := by
    apply subgroup_normal_of_ker_le_of_commutativeTarget (χ := χ)
    simpa [hχker] using hxker
  calc
    graphStabilizer (G := G) x =
      (graphStabilizer (G := G) x).map (MulAut.conj u).toMonoidHom := by
        symm
        exact Subgroup.Normal.map_conj_eq_self hnormal u
    _ = graphStabilizer (G := G) y := hu.symm

/-- Same-orbit graph objects have conjugate stabilizers, and once both
stabilizers contain the kernel of an abelian quotient they are literally equal. -/
theorem conjugate_graphs_stab_eq_of_abelianQuotient
    (χ : outsideStab G →* A)
    (hχker : χ.ker = G.subgroupOf (outsideStab G))
    {x y : X} (hy : y ∈ MulAction.orbit (outsideStab G) x)
    (hxker : G.subgroupOf (outsideStab G) ≤ graphStabilizer (G := G) x)
    (_hyker : G.subgroupOf (outsideStab G) ≤ graphStabilizer (G := G) y) :
    graphStabilizer (G := G) x = graphStabilizer (G := G) y :=
  graphStabilizer_eq_of_mem_orbit_of_ker_le_left (G := G) (χ := χ) hχker hy hxker

end OrbitStabilizers

section OrbitDedup

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {A : Type*} [CommGroup A]
variable {ι X : Type*} [MulAction (outsideStab G) X]

/-- Deduplicating a finite named graph family by actual orbit representatives
does not change the stabilizer meet: coverage plus the abelian-quotient kernel
condition forces same-orbit stabilizers to be equal automatically. -/
theorem graphOrbitDedup_iInf_eq
    (Γ : ι → X) (s reps : Finset ι)
    (hreps : reps ⊆ s)
    (hcover : ∀ i ∈ s, ∃ r ∈ reps, Γ i ∈ MulAction.orbit (outsideStab G) (Γ r))
    (χ : outsideStab G →* A)
    (hχker : χ.ker = G.subgroupOf (outsideStab G))
    (hker : ∀ i ∈ s, G.subgroupOf (outsideStab G) ≤ graphStabilizer (G := G) (Γ i)) :
    (⨅ i ∈ s, graphStabilizer (G := G) (Γ i)) =
      ⨅ r ∈ reps, graphStabilizer (G := G) (Γ r) := by
  ext u
  constructor
  · intro hu
    rw [Subgroup.mem_iInf]
    intro r
    rw [Subgroup.mem_iInf]
    intro hr
    exact
      Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hu r) (hreps hr)
  · intro hu
    rw [Subgroup.mem_iInf]
    intro i
    rw [Subgroup.mem_iInf]
    intro hi
    obtain ⟨r, hr, hir⟩ := hcover i hi
    have hur : u ∈ graphStabilizer (G := G) (Γ r) :=
      Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hu r) hr
    have hEq :
        graphStabilizer (G := G) (Γ r) =
          graphStabilizer (G := G) (Γ i) :=
      conjugate_graphs_stab_eq_of_abelianQuotient
        (G := G) (χ := χ) hχker hir (hker r (hreps hr)) (hker i hi)
    simpa [hEq] using hur

end OrbitDedup

end PermGroupBoolean.Q2fpf
