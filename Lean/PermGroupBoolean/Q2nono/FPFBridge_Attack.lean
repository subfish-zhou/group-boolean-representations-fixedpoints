import PermGroupBoolean.Q2nono.FPFBridge
import PermGroupBoolean.Q2nono.NoNoRepresentable_Closure
import PermGroupBoolean.Q2nono.CyclicNoNo_Polymorphic
import PermGroupBoolean.Q2nono.NoNoRepresentable_Uniform
import Mathlib.Tactic

/-!
# Round 28a: FPF-to-NoNo bridge attack

This file formalizes the orbit-surgery version of the attempted
`FPFRepresentable → NoNoRepresentable` bridge.

Given an exact fpf representative `f` for `G`, choose a right `G`-orbit `A` and
overwrite `f` by the identity on `A`.  The lower symmetry inclusion
`G ≤ Sym(surgery)` is formal: `A` is `G`-invariant and `f` was already
`G`-equivariant.  The no-no fixed-point condition is also formal when the
chosen orbit is moved by a nonidentity element of `G`.

The remaining missing input is exactly the upper cut
`Sym(surgery) ≤ G`: after overwriting an orbit, no outside permutation may
become a new symmetry.  The current API has this in concrete atoms and closure
families, but not uniformly for arbitrary fpf witnesses.
-/

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

namespace FPFBridge

open BoolSeq

variable {n : ℕ}

/-! ## Orbit-fixed surgery -/

/-- Overwrite an fpf representative by the identity on the right orbit of `a`.

This is the constructive core of Approach 2. -/
noncomputable def orbitFixedSurgery
    (G : Subgroup (Equiv.Perm (Fin n))) (a : BoolSeq n)
    (f : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n := by
  classical
  exact fun x =>
    if x ∈ BoolSeq.RightOrbit G a then x else f x

/-- The exact missing cut certificate for orbit-fixed surgery. -/
def OrbitSurgeryUpperBound
    (G : Subgroup (Equiv.Perm (Fin n))) (a : BoolSeq n)
    (f : BoolSeq n → BoolSeq n) : Prop :=
  Sym (orbitFixedSurgery G a f) ≤ G

/-- A fixed fpf witness admits the orbit-surgery cut when some moved orbit can
be overwritten without introducing any new symmetry outside `G`. -/
def OrbitSurgeryCutForFPFWitness
    (G : Subgroup (Equiv.Perm (Fin n))) (f : BoolSeq n → BoolSeq n) : Prop :=
  ∃ a : BoolSeq n,
    (∃ σ : Equiv.Perm (Fin n),
      σ ∈ G ∧ σ ≠ 1 ∧ a.rightAct σ ≠ a) ∧
    OrbitSurgeryUpperBound G a f

@[simp] theorem orbitFixedSurgery_apply_mem
    {G : Subgroup (Equiv.Perm (Fin n))} {a x : BoolSeq n}
    {f : BoolSeq n → BoolSeq n}
    (hx : x ∈ BoolSeq.RightOrbit G a) :
    orbitFixedSurgery G a f x = x := by
  classical
  simp [orbitFixedSurgery, hx]

@[simp] theorem orbitFixedSurgery_apply_not_mem
    {G : Subgroup (Equiv.Perm (Fin n))} {a x : BoolSeq n}
    {f : BoolSeq n → BoolSeq n}
    (hx : x ∉ BoolSeq.RightOrbit G a) :
    orbitFixedSurgery G a f x = f x := by
  classical
  simp [orbitFixedSurgery, hx]

private theorem rightAct_mem_rightOrbit_iff
    {G : Subgroup (Equiv.Perm (Fin n))} {a x : BoolSeq n}
    (σ : G) :
    x.rightAct (σ : Equiv.Perm (Fin n)) ∈ BoolSeq.RightOrbit G a ↔
      x ∈ BoolSeq.RightOrbit G a := by
  constructor
  · intro hxσ
    have hx_mem :
        x ∈ BoolSeq.RightOrbit G (x.rightAct (σ : Equiv.Perm (Fin n))) :=
      BoolSeq.rightOrbit_symm
        (⟨σ, rfl⟩ :
          x.rightAct (σ : Equiv.Perm (Fin n)) ∈ BoolSeq.RightOrbit G x)
    exact BoolSeq.rightOrbit_trans hxσ hx_mem
  · intro hx
    exact BoolSeq.rightOrbit_trans hx
      (⟨σ, rfl⟩ :
        x.rightAct (σ : Equiv.Perm (Fin n)) ∈ BoolSeq.RightOrbit G x)

/-- The formal lower half of the symmetry equality: every element of `G`
remains a symmetry after identity-overwriting one right `G`-orbit. -/
theorem le_Sym_orbitFixedSurgery_of_exact
    {G : Subgroup (Equiv.Perm (Fin n))} {a : BoolSeq n}
    {f : BoolSeq n → BoolSeq n}
    (hSym : Sym f = G) :
    G ≤ Sym (orbitFixedSurgery G a f) := by
  classical
  intro σ hσ x
  have hσf : σ ∈ Sym f := by
    rw [hSym]
    exact hσ
  by_cases hx : x ∈ BoolSeq.RightOrbit G a
  · have hxσ :
        x.rightAct σ ∈ BoolSeq.RightOrbit G a :=
      (rightAct_mem_rightOrbit_iff (G := G) (a := a) (x := x)
        ⟨σ, hσ⟩).2 hx
    simp [orbitFixedSurgery, hx, hxσ]
  · have hxσ :
        x.rightAct σ ∉ BoolSeq.RightOrbit G a := by
      intro hmem
      exact hx ((rightAct_mem_rightOrbit_iff (G := G) (a := a) (x := x)
        ⟨σ, hσ⟩).1 hmem)
    simp [orbitFixedSurgery, hx, hxσ, hσf x]

/-- For fpf `f`, the fixed points of the surgery are exactly the overwritten
orbit. -/
theorem orbitFixedSurgery_fixed_iff_of_fpf
    {G : Subgroup (Equiv.Perm (Fin n))} {a x : BoolSeq n}
    {f : BoolSeq n → BoolSeq n}
    (hfpf : FixedPointFree f) :
    orbitFixedSurgery G a f x = x ↔ x ∈ BoolSeq.RightOrbit G a := by
  classical
  constructor
  · intro hxfix
    by_contra hx
    have hfx : f x = x := by
      simpa [orbitFixedSurgery, hx] using hxfix
    exact (hfpf x) hfx
  · intro hx
    exact orbitFixedSurgery_apply_mem hx

private theorem moved_point_transport_in_rightOrbit
    {G : Subgroup (Equiv.Perm (Fin n))} {a x : BoolSeq n}
    (hx : x ∈ BoolSeq.RightOrbit G a)
    (hmove : ∃ σ : Equiv.Perm (Fin n),
      σ ∈ G ∧ σ ≠ 1 ∧ a.rightAct σ ≠ a) :
    ∃ τ : Equiv.Perm (Fin n),
      τ ∈ G ∧ τ ≠ 1 ∧ x.rightAct τ ≠ x := by
  classical
  rcases hx with ⟨γ, rfl⟩
  rcases hmove with ⟨σ, hσG, hσne, hσmove⟩
  let σG : G := ⟨σ, hσG⟩
  let τG : G := γ⁻¹ * σG * γ
  refine ⟨(τG : Equiv.Perm (Fin n)), τG.property, ?_, ?_⟩
  · intro hτ
    apply hσne
    have hτcoe :
        (τG : Equiv.Perm (Fin n)) =
          ((γ : Equiv.Perm (Fin n))⁻¹ * σ * (γ : Equiv.Perm (Fin n))) := rfl
    calc
      σ = (γ : Equiv.Perm (Fin n)) * (τG : Equiv.Perm (Fin n)) *
          (γ : Equiv.Perm (Fin n))⁻¹ := by
            rw [hτcoe]
            group
      _ = 1 := by
            rw [hτ]
            group
  · intro hfixed
    apply hσmove
    have hτcoe :
        (τG : Equiv.Perm (Fin n)) =
          ((γ : Equiv.Perm (Fin n))⁻¹ * σ * (γ : Equiv.Perm (Fin n))) := rfl
    have hxτ :
        (a.rightAct (γ : Equiv.Perm (Fin n))).rightAct
            (τG : Equiv.Perm (Fin n)) =
          (a.rightAct σ).rightAct (γ : Equiv.Perm (Fin n)) := by
      rw [← BoolSeq.rightAct_mul, ← BoolSeq.rightAct_mul, hτcoe]
      congr 1
      group
    rw [hxτ] at hfixed
    have hcancel :=
      congrArg (fun y : BoolSeq n =>
        y.rightAct ((γ : Equiv.Perm (Fin n))⁻¹)) hfixed
    simp only [← BoolSeq.rightAct_mul] at hcancel
    simpa using hcancel

/-- The no-no part of orbit-fixed surgery, assuming the lower symmetry
inclusion already proved above. -/
theorem orbitFixedSurgery_noNoType
    {G : Subgroup (Equiv.Perm (Fin n))} {a : BoolSeq n}
    {f : BoolSeq n → BoolSeq n}
    (hSym : Sym f = G) (hfpf : FixedPointFree f)
    (hmove : ∃ σ : Equiv.Perm (Fin n),
      σ ∈ G ∧ σ ≠ 1 ∧ a.rightAct σ ≠ a) :
    NoNoType (orbitFixedSurgery G a f) := by
  constructor
  · exact ⟨a, orbitFixedSurgery_apply_mem (BoolSeq.self_mem_rightOrbit G a)⟩
  · intro x hxfix
    have hxOrbit :
        x ∈ BoolSeq.RightOrbit G a :=
      (orbitFixedSurgery_fixed_iff_of_fpf (G := G) (a := a)
        (f := f) hfpf).1 hxfix
    obtain ⟨τ, hτG, hτne, hτmove⟩ :=
      moved_point_transport_in_rightOrbit hxOrbit hmove
    refine ⟨τ, ?_, hτne, hτmove⟩
    exact le_Sym_orbitFixedSurgery_of_exact (G := G) (a := a)
      (f := f) hSym hτG

/-- Conditional success theorem for Approach 2 on one exact fpf witness.  The
only nonformal input is `hupper`, the upper symmetry cut after surgery. -/
theorem noNoRepresentable_of_FPF_witness_orbitSurgeryUpperBound
    {G : Subgroup (Equiv.Perm (Fin n))} {a : BoolSeq n}
    {f : BoolSeq n → BoolSeq n}
    (hSym : Sym f = G) (hfpf : FixedPointFree f)
    (hmove : ∃ σ : Equiv.Perm (Fin n),
      σ ∈ G ∧ σ ≠ 1 ∧ a.rightAct σ ≠ a)
    (hupper : OrbitSurgeryUpperBound G a f) :
    NoNoRepresentable G := by
  refine ⟨orbitFixedSurgery G a f, ?_, ?_⟩
  · apply le_antisymm
    · exact hupper
    · exact le_Sym_orbitFixedSurgery_of_exact (G := G) (a := a)
        (f := f) hSym
  · exact orbitFixedSurgery_noNoType (G := G) (a := a)
      (f := f) hSym hfpf hmove

/-- FPF-representable groups collapse to no-no representatives whenever every
chosen fpf witness has an orbit-surgery cut certificate. -/
theorem noNoRepresentable_of_FPFRepresentable_of_orbitSurgeryCut
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hFPF : FPFRepresentable G)
    (hcut : ∀ f : BoolSeq n → BoolSeq n,
      Sym f = G → FixedPointFree f →
      OrbitSurgeryCutForFPFWitness G f) :
    NoNoRepresentable G := by
  rcases hFPF with ⟨f, hSym, hfpf⟩
  rcases hcut f hSym hfpf with ⟨a, hmove, hupper⟩
  exact noNoRepresentable_of_FPF_witness_orbitSurgeryUpperBound
    (G := G) (a := a) (f := f) hSym hfpf hmove hupper

/-! ## Nontrivial groups have moved Boolean orbits -/

private theorem exists_perm_ne_one_of_subgroup_ne_bot
    {G : Subgroup (Equiv.Perm (Fin n))} (hG : G ≠ ⊥) :
    ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 := by
  classical
  by_contra hnone
  push_neg at hnone
  apply hG
  apply le_antisymm
  · intro σ hσ
    have hσone : σ = 1 := hnone σ hσ
    rw [hσone]
    exact Subgroup.one_mem ⊥
  · exact bot_le

private theorem exists_moved_index_of_perm_ne_one
    (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
    ∃ i : Fin n, σ i ≠ i := by
  classical
  by_contra hnone
  push_neg at hnone
  apply hσ
  ext i
  exact congrArg Fin.val (hnone i)

private theorem singleton_rightAct_moves_of_perm_moves_index
    {σ : Equiv.Perm (Fin n)} {i : Fin n}
    (hi : σ i ≠ i) :
    BoolSeq.rightAct (fun j : Fin n => decide (j = i) : BoolSeq n) σ ≠
      (fun j : Fin n => decide (j = i) : BoolSeq n) := by
  intro hfixed
  have hisymm : σ.symm i ≠ i := by
    intro h
    apply hi
    calc
      σ i = σ (σ.symm i) := by rw [h]
      _ = i := Equiv.apply_symm_apply σ i
  have hval := congrFun hfixed (σ.symm i)
  simp [BoolSeq.rightAct, hisymm] at hval

/-- Any nontrivial coordinate subgroup moves some Boolean string by a
nonidentity element.  Thus the *moved orbit* part of Approach 2 is not the
obstruction. -/
theorem exists_boolSeq_moved_of_subgroup_ne_bot
    {G : Subgroup (Equiv.Perm (Fin n))} (hG : G ≠ ⊥) :
    ∃ a : BoolSeq n, ∃ σ : Equiv.Perm (Fin n),
      σ ∈ G ∧ σ ≠ 1 ∧ a.rightAct σ ≠ a := by
  rcases exists_perm_ne_one_of_subgroup_ne_bot (G := G) hG with
    ⟨σ, hσG, hσne⟩
  rcases exists_moved_index_of_perm_ne_one σ hσne with ⟨i, hi⟩
  refine ⟨(fun j : Fin n => decide (j = i)), σ, hσG, hσne, ?_⟩
  exact singleton_rightAct_moves_of_perm_moves_index hi

/-- Nontrivial FPF-representable groups would be no-no representable if the
orbit-surgery upper cut were available for the canonical moved orbit choice.

This theorem isolates the exact API gap: `hupperChoice`. -/
theorem noNoRepresentable_of_nontrivial_FPFRepresentable_of_orbitSurgeryUpperChoice
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hG : G ≠ ⊥) (hFPF : FPFRepresentable G)
    (hupperChoice : ∀ f : BoolSeq n → BoolSeq n,
      Sym f = G → FixedPointFree f →
      ∀ a : BoolSeq n,
        (∃ σ : Equiv.Perm (Fin n),
          σ ∈ G ∧ σ ≠ 1 ∧ a.rightAct σ ≠ a) →
        OrbitSurgeryUpperBound G a f) :
    NoNoRepresentable G := by
  rcases hFPF with ⟨f, hSym, hfpf⟩
  rcases exists_boolSeq_moved_of_subgroup_ne_bot (G := G) hG with
    ⟨a, hmove⟩
  exact noNoRepresentable_of_FPF_witness_orbitSurgeryUpperBound
    (G := G) (a := a) (f := f) hSym hfpf hmove
    (hupperChoice f hSym hfpf a hmove)

/-! ## Structural closure actually available in round 28a -/

private theorem top_ne_bot_of_two_le (hn : 2 ≤ n) :
    (⊤ : Subgroup (Equiv.Perm (Fin n))) ≠ ⊥ := by
  classical
  intro htop
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hval := congrArg Fin.val h
    norm_num [i, j] at hval
  have hswap_mem_bot : (Equiv.swap i j : Equiv.Perm (Fin n)) ∈
      (⊥ : Subgroup (Equiv.Perm (Fin n))) := by
    rw [← htop]
    trivial
  have hswap_one : (Equiv.swap i j : Equiv.Perm (Fin n)) = 1 := by
    simpa using hswap_mem_bot
  have hval := congrArg (fun σ : Equiv.Perm (Fin n) => σ i) hswap_one
  simp at hval
  exact hij hval.symm

/-- The round-28a structural no-no closure generated by the existing library,
the all-degree top fallback, the polymorphic cyclic rotation family, and the
round-27c structural closure lemmas.

This is intentionally a no-no closure, not a classification of all
fpf-representable groups. -/
inductive Round28StructuralNoNoClosure :
    {n : ℕ} → Subgroup (Equiv.Perm (Fin n)) → Prop where
  | library {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))} :
      InLibraryClosure G → Round28StructuralNoNoClosure G
  | top {n : ℕ} (hn : 2 ≤ n) :
      Round28StructuralNoNoClosure
        (⊤ : Subgroup (Equiv.Perm (Fin n)))
  | cyclic {n : ℕ} (hn : 3 ≤ n) :
      Round28StructuralNoNoClosure
        (Subgroup.closure ({finRotate n} : Set (Equiv.Perm (Fin n))))
  | product {m k : ℕ}
      {G₁ : Subgroup (Equiv.Perm (Fin m))}
      {G₂ : Subgroup (Equiv.Perm (Fin k))} :
      Round28StructuralNoNoClosure G₁ →
      Round28StructuralNoNoClosure G₂ →
      Round28StructuralNoNoClosure
        (G₁.blockDiag G₂ : Subgroup (Equiv.Perm (Fin (m + k))))
  | conjugate {n : ℕ}
      {G : Subgroup (Equiv.Perm (Fin n))}
      (π : Equiv.Perm (Fin n)) :
      Round28StructuralNoNoClosure G →
      Round28StructuralNoNoClosure
        (G.map ((MulAut.conj π⁻¹ : MulAut (Equiv.Perm (Fin n))) :
          Equiv.Perm (Fin n) →* Equiv.Perm (Fin n)))
  | equiv_relabeling {n m : ℕ}
      {G : Subgroup (Equiv.Perm (Fin n))}
      (e : Fin n ≃ Fin m) :
      Round28StructuralNoNoClosure G →
      Round28StructuralNoNoClosure
        (G.map (Equiv.permCongrHom e :
          Equiv.Perm (Fin n) →* Equiv.Perm (Fin m)))
  | relabeling {n : ℕ}
      {G : Subgroup (Equiv.Perm (Fin n))}
      (π : Equiv.Perm (Fin n)) :
      Round28StructuralNoNoClosure G →
      Round28StructuralNoNoClosure
        (G.map (Equiv.permCongrHom π :
          Equiv.Perm (Fin n) →* Equiv.Perm (Fin n)))

/-- Every group in the round-28a structural closure has a no-no representative. -/
theorem noNoRepresentable_of_round28StructuralNoNoClosure
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hG : Round28StructuralNoNoClosure G) :
    NoNoRepresentable G := by
  induction hG with
  | library hLib =>
      exact noNoRepresentable_of_inLibraryClosure hLib
  | top hn =>
      exact NoNoRepresentable_S_n_natural _ hn
  | cyclic hn =>
      exact BooleanQ2.NoNoRepresentable_C_n_polymorphic _ hn
  | product hG₁ hG₂ ih₁ ih₂ =>
      exact BooleanQ2.NoNoRepresentable_of_product _ _ ih₁ ih₂
  | conjugate π _ ih =>
      exact BooleanQ2.NoNoRepresentable_of_conjugate _ π ih
  | equiv_relabeling e _ ih =>
      exact BooleanQ2.NoNoRepresentable_of_equiv_relabeling _ e ih
  | relabeling π _ ih =>
      exact BooleanQ2.NoNoRepresentable_of_relabeling _ π ih

/-- On the structural no-no closure, the fpf branch closes trivially because
the closure supplies an independent no-no representative. -/
theorem fpfRepresentable_implies_noNoRepresentable_of_round28StructuralNoNoClosure
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hG : Round28StructuralNoNoClosure G)
    (_hFPF : FPFRepresentable G) :
    NoNoRepresentable G :=
  noNoRepresentable_of_round28StructuralNoNoClosure hG

end FPFBridge

end PermGroupBoolean.Q2nono
