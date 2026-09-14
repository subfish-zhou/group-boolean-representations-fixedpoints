import PermGroupBoolean.Q2.Q2
import PermGroupBoolean.Q2.TailFSurgeryAssemble
import PermGroupBoolean.Q2nono.Statement
import Mathlib.Tactic.FinCases

/-!
# Semantic guard for the Danus endpoint

The corrected Danus endpoint is deliberately kept distinct from
`BooleanQ2.NoNoRepresentable`: it only asks for an exact representative with
one moved row whose image is the empty Boolean row.

The last section proves a reusable orbit-insertion theorem.  Its control
family explicitly detects every permutation outside the desired group, and is
disjoint from the orbit on which identity values are inserted.
-/

open PermGroupBoolean

namespace BooleanQ2

open BoolSeq

variable {n : Nat}

/-- The endpoint actually proved by the corrected Danus argument: exact
symmetry, together with a row moved by the group and mapped to the empty row. -/
def MovedToEmptyRepresentable
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ f : BoolSeq n → BoolSeq n,
    Sym f = G ∧
      ∃ x : BoolSeq n, ∃ σ : Equiv.Perm (Fin n),
        σ ∈ G ∧ x.rightAct σ ≠ x ∧ f x = zero

/-- Concrete transitivity predicate for the given permutation action. -/
def PointTransitive (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ i j : Fin n, ∃ σ : G, (σ : Equiv.Perm (Fin n)) i = j

/-- Honest top-level assembly of the corrected Danus conclusion.  Both branch
results are explicit hypotheses; this theorem does not silently identify the
moved-to-empty endpoint with `NoNoRepresentable`. -/
theorem movedToEmpty_of_transitive_intransitive_branches
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hG : G ≠ ⊥) (hRep : Representable G)
    (hTransitive : PointTransitive G → G ≠ ⊥ → Representable G →
      MovedToEmptyRepresentable G)
    (hIntransitive : ¬ PointTransitive G → G ≠ ⊥ → Representable G →
      MovedToEmptyRepresentable G) :
    MovedToEmptyRepresentable G := by
  by_cases htr : PointTransitive G
  · exact hTransitive htr hG hRep
  · exact hIntransitive htr hG hRep

/-! ## `Fin 2`: moved-to-empty is not a witness-level no-no condition -/

/-- The constant-empty Boolean transition map. -/
def fin2ConstantEmpty : BoolSeq 2 → BoolSeq 2 := fun _ => zero

/-- A singleton row on `Fin 2`. -/
def fin2Singleton : BoolSeq 2 := fun i => decide (i = 0)

/-- The transposition of the two coordinates. -/
def fin2Swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

@[simp] theorem Sym_fin2ConstantEmpty :
    Sym fin2ConstantEmpty = (⊤ : Subgroup (Equiv.Perm (Fin 2))) := by
  apply top_unique
  intro σ _ x
  funext i
  rfl

/-- The constant-empty map has the corrected Danus endpoint witness for the
full group on two points. -/
theorem fin2ConstantEmpty_movedToEmpty :
    MovedToEmptyRepresentable (⊤ : Subgroup (Equiv.Perm (Fin 2))) := by
  refine ⟨fin2ConstantEmpty, Sym_fin2ConstantEmpty, fin2Singleton, fin2Swap,
    Subgroup.mem_top _, ?_, rfl⟩
  decide

/-- Nevertheless that same function is not no-no: the empty row is a fixed
point of the function and is fixed by every coordinate permutation.  This is
only a witness-level counterexample, not a group-level counterexample. -/
theorem fin2ConstantEmpty_not_noNoType :
    ¬ NoNoType fin2ConstantEmpty := by
  rintro ⟨_, hmove⟩
  obtain ⟨σ, _, _, hzero⟩ := hmove zero rfl
  apply hzero
  funext i
  rfl

/-- The precise witness-level separation, packaged without any group-level
claim: one function has the moved-to-empty data but fails `NoNoType`. -/
theorem exists_movedToEmpty_witness_not_noNoType :
    ∃ f : BoolSeq 2 → BoolSeq 2,
      Sym f = (⊤ : Subgroup (Equiv.Perm (Fin 2))) ∧
      (∃ x : BoolSeq 2, ∃ σ : Equiv.Perm (Fin 2),
        σ ∈ (⊤ : Subgroup (Equiv.Perm (Fin 2))) ∧
        x.rightAct σ ≠ x ∧ f x = zero) ∧
      ¬ NoNoType f := by
  refine ⟨fin2ConstantEmpty, Sym_fin2ConstantEmpty, ?_,
    fin2ConstantEmpty_not_noNoType⟩
  refine ⟨fin2Singleton, fin2Swap, Subgroup.mem_top _, ?_, rfl⟩
  decide

/-! ## Controlled orbit insertion

`insertIdentityOn O f` replaces `f` by the identity exactly on `O`.  Exact
symmetry is retained if:

* `O` is `G`-invariant;
* every row of `O` is moved by a nonidentity element of `G`;
* a nonempty control family `C`, disjoint from `O`, supplies an equivariance
  failure for every permutation outside `G`, with both rows of that failure
  still in `C`.

The final condition is the genuine symmetry-control input.  It is stronger
than merely saying that `f` has exact symmetry: it ensures that none of the
outsider-breaking witnesses are overwritten by insertion.
-/

/-- Replace the values on `O` by identity values. -/
noncomputable def insertIdentityOn (O : Set (BoolSeq n))
    (f : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  fun x => @ite (BoolSeq n) (x ∈ O) (Classical.propDecidable _) x (f x)

/-- `C` contains a surviving equivariance counterexample for every permutation
outside `G`. Requiring both ends to lie in `C` is the useful interface for
local modifications away from `C`. -/
def BreaksOutside (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n) (C : Set (BoolSeq n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), σ ∉ G →
    ∃ x ∈ C, x.rightAct σ ∈ C ∧
      f (x.rightAct σ) ≠ (f x).rightAct σ

/-- An exact representative breaks every outsider on the unrestricted control
set. -/
theorem breaksOutside_univ_of_exact
    {G : Subgroup (Equiv.Perm (Fin n))} {f : BoolSeq n → BoolSeq n}
    (hSym : Sym f = G) : BreaksOutside G f Set.univ := by
  intro σ hσ
  have hnot : σ ∉ Sym f := by simpa [hSym]
  have hnot' : ¬ ∀ x, f (x.rightAct σ) = (f x).rightAct σ := hnot
  push_neg at hnot'
  obtain ⟨x, hx⟩ := hnot'
  exact ⟨x, Set.mem_univ x, Set.mem_univ _, hx⟩

/-- Outsider breakers transfer across a modification which agrees with the old
function throughout the control family. -/
theorem BreaksOutside.congrOn
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f q : BoolSeq n → BoolSeq n} {C : Set (BoolSeq n)}
    (hbreak : BreaksOutside G f C)
    (heq : Set.EqOn q f C) : BreaksOutside G q C := by
  intro σ hσ
  obtain ⟨x, hxC, hxσC, hx⟩ := hbreak σ hσ
  refine ⟨x, hxC, hxσC, ?_⟩
  simpa [heq hxσC, heq hxC] using hx

/-- Orbit/control insertion preserves exact symmetry and creates a no-no
representative.  All control assumptions, including nonemptiness and
separation of the control family, are explicit. -/
theorem noNoRepresentable_of_controlled_orbit_insertion
    (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n)
    (O C : Set (BoolSeq n))
    (hSym : Sym f = G)
    (hFPF : FixedPointFree f)
    (hOneO : O.Nonempty)
    (hDisjoint : Disjoint C O)
    (hOInvariant : ∀ σ ∈ G, ∀ x, x ∈ O ↔ x.rightAct σ ∈ O)
    (hOMoved : ∀ x ∈ O, ∃ σ : Equiv.Perm (Fin n),
      σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x)
    (hControl : BreaksOutside G f C) :
    NoNoRepresentable G := by
  let q := insertIdentityOn O f
  have hGq : G ≤ Sym q := by
    intro σ hσ x
    rw [show q = insertIdentityOn O f from rfl]
    by_cases hx : x ∈ O
    · have hxσ : x.rightAct σ ∈ O := (hOInvariant σ hσ x).mp hx
      simp [insertIdentityOn, hx, hxσ]
    · have hxσ : x.rightAct σ ∉ O := by
        intro hxσ
        exact hx ((hOInvariant σ hσ x).mpr hxσ)
      simp only [insertIdentityOn, if_neg hx, if_neg hxσ]
      have hfσ : σ ∈ Sym f := by rw [hSym]; exact hσ
      exact hfσ x
  have hqG : Sym q ≤ G := by
    intro σ hσ
    by_contra hnot
    obtain ⟨x, hxC, hxσC, hbreak⟩ := hControl σ hnot
    have hxO : x ∉ O := fun hx => Set.disjoint_left.1 hDisjoint hxC hx
    have hxσO : x.rightAct σ ∉ O :=
      fun hx => Set.disjoint_left.1 hDisjoint hxσC hx
    have hcov := hσ x
    simp only [q, insertIdentityOn, if_neg hxO, if_neg hxσO] at hcov
    exact hbreak hcov
  have hqSym : Sym q = G := le_antisymm hqG hGq
  refine ⟨q, hqSym, ?_⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hxO⟩ := hOneO
    refine ⟨x, ?_⟩
    simp [q, insertIdentityOn, hxO]
  · intro x hxfix
    have hxO : x ∈ O := by
      by_contra hxnot
      have : f x = x := by
        simpa [q, insertIdentityOn, hxnot] using hxfix
      exact hFPF x this
    obtain ⟨σ, hσG, hσne, hxmove⟩ := hOMoved x hxO
    refine ⟨σ, ?_, hσne, hxmove⟩
    rw [hqSym]
    exact hσG

/-! ## The actual Danus-to-no-no bridge

The moved row selects an orbit on which identity is inserted. The only extra
semantic input needed in the FPF branch is a family of outsider breakers away
from that orbit. -/

/-- The Boolean-row orbit of `x` under `G`. -/
def rowOrbit (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    Set (BoolSeq n) :=
  {y | ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ y = x.rightAct σ}

@[simp] theorem mem_rowOrbit_self (G : Subgroup (Equiv.Perm (Fin n)))
    (x : BoolSeq n) : x ∈ rowOrbit G x := by
  exact ⟨1, G.one_mem, (rightAct_one_perm x).symm⟩

theorem rowOrbit_invariant (G : Subgroup (Equiv.Perm (Fin n)))
    (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ G) (y : BoolSeq n) :
    y ∈ rowOrbit G x ↔ y.rightAct σ ∈ rowOrbit G x := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ * σ, G.mul_mem hτ hσ, (rightAct_mul x τ σ).symm⟩
  · rintro ⟨τ, hτ, hy⟩
    refine ⟨τ * σ⁻¹, G.mul_mem hτ (G.inv_mem hσ), ?_⟩
    have h := congrArg (fun z : BoolSeq n => z.rightAct σ⁻¹) hy
    simpa [← rightAct_mul] using h

/-- Motion of one row propagates to every row in its group orbit, using a
conjugate element. -/
theorem rowOrbit_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n)
    (ρ : Equiv.Perm (Fin n)) (hρG : ρ ∈ G) (hρmove : x.rightAct ρ ≠ x) :
    ∀ y ∈ rowOrbit G x, ∃ σ : Equiv.Perm (Fin n),
      σ ∈ G ∧ σ ≠ 1 ∧ y.rightAct σ ≠ y := by
  rintro y ⟨τ, hτG, rfl⟩
  let σ := τ⁻¹ * ρ * τ
  have hσG : σ ∈ G := G.mul_mem (G.mul_mem (G.inv_mem hτG) hρG) hτG
  have hmove : (x.rightAct τ).rightAct σ ≠ x.rightAct τ := by
    intro h
    apply hρmove
    apply TailFSurgery.rightAct_left_injective τ
    simpa [σ, ← rightAct_mul, mul_assoc] using h
  exact ⟨σ, hσG, fun h1 => hmove (by rw [h1, rightAct_one_perm]), hmove⟩

/-- Exact witness-level insertion bridge: a moved row, an exact FPF
representative, and outsider breakers disjoint from the moved row's orbit
produce an actual `NoNoRepresentable` witness. -/
theorem noNoRepresentable_of_moved_witness_and_control
    (G : Subgroup (Equiv.Perm (Fin n)))
    (p : BoolSeq n → BoolSeq n) (x : BoolSeq n)
    (ρ : Equiv.Perm (Fin n)) (C : Set (BoolSeq n))
    (hρG : ρ ∈ G) (hρmove : x.rightAct ρ ≠ x)
    (hpSym : Sym p = G) (hpFPF : FixedPointFree p)
    (hDisjoint : Disjoint C (rowOrbit G x))
    (hBreak : BreaksOutside G p C) :
    NoNoRepresentable G := by
  exact noNoRepresentable_of_controlled_orbit_insertion G p (rowOrbit G x) C
    hpSym hpFPF ⟨x, mem_rowOrbit_self G x⟩ hDisjoint
    (rowOrbit_invariant G x) (rowOrbit_moved G x ρ hρG hρmove) hBreak

/-- Q2-tail-surgery consumer for the corrected Danus endpoint. If Q2 already
returns no-no there is nothing to do. In its exact-FPF branch, it suffices to
preserve outsider breakers away from the orbit selected by the Danus witness. -/
theorem noNoRepresentable_of_movedToEmpty_and_fpf_control
    (G : Subgroup (Equiv.Perm (Fin n)))
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))] [NeZero n]
    (hDanus : MovedToEmptyRepresentable G)
    (hControl : ∀ (x : BoolSeq n) (ρ : Equiv.Perm (Fin n)),
      ρ ∈ G → x.rightAct ρ ≠ x →
      ∀ p : BoolSeq n → BoolSeq n, Sym p = G → FixedPointFree p →
        ∃ C : Set (BoolSeq n),
          Disjoint C (rowOrbit G x) ∧ BreaksOutside G p C) :
    NoNoRepresentable G := by
  obtain ⟨f, hfSym, x, ρ, hρG, hρmove, _⟩ := hDanus
  rcases TailFSurgery.representable_imp_fpf_or_nono_representable
      (show Representable G from ⟨f, hfSym⟩) with
    hFPF | hNoNo
  · obtain ⟨p, hpSym, hpFPF⟩ := hFPF
    obtain ⟨C, hdisj, hbreak⟩ := hControl x ρ hρG hρmove p hpSym hpFPF
    exact noNoRepresentable_of_moved_witness_and_control G p x ρ C
      hρG hρmove hpSym hpFPF hdisj hbreak
  · exact hNoNo

/-! ## Actual top-level assembly -/

/-- For one fixed group, explicit actual-no-no transitive and intransitive
branches assemble without weakening the conclusion to the Danus endpoint. -/
theorem noNoRepresentable_of_transitive_intransitive_branches
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hG : G ≠ ⊥) (hRep : Representable G)
    (hTransitive : PointTransitive G → G ≠ ⊥ → Representable G →
      NoNoRepresentable G)
    (hIntransitive : ¬ PointTransitive G → G ≠ ⊥ → Representable G →
      NoNoRepresentable G) :
    NoNoRepresentable G := by
  by_cases htr : PointTransitive G
  · exact hTransitive htr hG hRep
  · exact hIntransitive htr hG hRep

/-- Final actual-Q2nono assembly from uniform transitive and intransitive
actual-no-no branch theorems. -/
theorem q2NonoConjecture_of_transitive_intransitive_branches
    (hTransitive : ∀ (n : ℕ) [NeZero n]
      (G : Subgroup (Equiv.Perm (Fin n))),
      PointTransitive G → G ≠ ⊥ → Representable G → NoNoRepresentable G)
    (hIntransitive : ∀ (n : ℕ) [NeZero n]
      (G : Subgroup (Equiv.Perm (Fin n))),
      ¬ PointTransitive G → G ≠ ⊥ → Representable G → NoNoRepresentable G) :
    PermGroupBoolean.Q2nono.Q2NonoConjecture := by
  intro n _ G hG hRep
  exact noNoRepresentable_of_transitive_intransitive_branches G hG hRep
    (hTransitive n G) (hIntransitive n G)

end BooleanQ2
