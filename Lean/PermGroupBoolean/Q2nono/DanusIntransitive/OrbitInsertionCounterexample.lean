import PermGroupBoolean.Q2nono.DanusIntransitive.RealizableProfiles

/-!
# Concrete obstruction to the proposed cumulative-anchor step

An exact fixed-point-free representative for the intransitive diagonal `C₂` on
four coordinates is given below.  Its moved seed orbit is `{0110,1001}`.  After
inserting identity on precisely that orbit, the permutation swapping the two
point orbits becomes a symmetry.  It is not in `pointOrbitYoung`.

Thus a moved realizable profile, obtained merely by the corrected pigeonhole
step, does not imply brief step 7 (that every symmetry of the modified map
preserves the point-orbit partition).  Some extra property of the chosen seed
or extra modifications to the map would be needed; neither follows from
`MovedProfile`.
-/

open PermGroupBoolean
namespace BooleanQ2.DanusIntransitive
open BoolSeq

abbrev B4 := BoolSeq 4

def diagSwap : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3

example : diagSwap * diagSwap = 1 := by native_decide

def diagGroup : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | σ = 1 ∨ σ = diagSwap}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul diagSwap)
    · exact Or.inr (mul_one diagSwap)
    · exact Or.inl (by native_decide)
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl (inv_one)
    · exact Or.inr (by native_decide)

def row4 (k : Nat) : B4 := fun i => k.testBit i.val

def f4 (x : B4) : B4 :=
  if x = row4 0 then row4 15 else
  if x = row4 8 then row4 9 else
  if x = row4 4 then row4 6 else
  if x = row4 12 then row4 15 else
  if x = row4 2 then row4 6 else
  if x = row4 10 then row4 15 else
  if x = row4 6 then row4 11 else
  if x = row4 14 then row4 4 else
  if x = row4 1 then row4 9 else
  if x = row4 9 then row4 7 else
  if x = row4 5 then row4 15 else
  if x = row4 13 then row4 8 else
  if x = row4 3 then row4 15 else
  if x = row4 11 then row4 1 else
  if x = row4 7 then row4 2 else
  row4 0

example : ∀ x : B4, f4 x ≠ x := by native_decide
theorem diagGroup_ne_bot : diagGroup ≠ ⊥ := by
  intro h
  have hg : diagSwap ∈ diagGroup := Or.inr rfl
  rw [h] at hg
  have : diagSwap = 1 := hg
  have hne : diagSwap ≠ 1 := by native_decide
  exact hne this

theorem diagGroup_intransitive : ActionIntransitive diagGroup := by
  intro hpre
  obtain ⟨σ, hσ⟩ := hpre.exists_smul_eq (0 : Fin 4) (2 : Fin 4)
  change (σ : Equiv.Perm (Fin 4)) (0 : Fin 4) = 2 at hσ
  rcases σ.property with hone | hdiag
  · rw [hone] at hσ
    have hne : ((1 : Equiv.Perm (Fin 4)) (0 : Fin 4)) ≠ 2 := by native_decide
    exact hne hσ
  · rw [hdiag] at hσ
    have hne : diagSwap (0 : Fin 4) ≠ 2 := by native_decide
    exact hne hσ

theorem f4_fixedPointFree : FixedPointFree f4 := by
  intro x
  native_decide +revert
def isSymB (σ : Equiv.Perm (Fin 4)) : Bool :=
  decide (∀ x ∈ (Finset.univ : Finset B4),
    f4 (x.rightAct σ) = (f4 x).rightAct σ)

theorem mem_sym_f4_iff (σ : Equiv.Perm (Fin 4)) : σ ∈ Sym f4 ↔ isSymB σ := by
  simp [Sym, isSymB]

theorem sym_f4_eq : Sym f4 = diagGroup := by
  have hall : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))),
      isSymB σ ↔ σ = 1 ∨ σ = diagSwap := by native_decide
  ext σ
  rw [mem_sym_f4_iff]
  exact hall σ (Finset.mem_univ σ)

def seed4 : B4 := row4 6

def blockSwap : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3

def q4 (x : B4) : B4 :=
  if x = row4 6 ∨ x = row4 9 then x else f4 x

def isQSymB (σ : Equiv.Perm (Fin 4)) : Bool :=
  decide (∀ x ∈ (Finset.univ : Finset B4),
    q4 (x.rightAct σ) = (q4 x).rightAct σ)

theorem mem_sym_q4_iff (σ : Equiv.Perm (Fin 4)) : σ ∈ Sym q4 ↔ isQSymB σ := by
  simp [Sym, isQSymB]

theorem blockSwap_mem_sym_q4 : blockSwap ∈ Sym q4 := by
  rw [mem_sym_q4_iff]
  native_decide

theorem seed4_moved : seed4.rightAct diagSwap ≠ seed4 := by native_decide

noncomputable def seed4MovedProfile : MovedProfile diagGroup :=
  ⟨⟨pointOrbitIntersectionProfile diagGroup seed4, ⟨seed4, rfl⟩⟩,
    seed4, ⟨diagSwap, Or.inr rfl⟩, rfl, seed4_moved⟩

theorem rightOrbit_seed4_iff (x : B4) :
    x ∈ RightOrbit diagGroup seed4 ↔ x = row4 6 ∨ x = row4 9 := by
  constructor
  · rintro ⟨σ, rfl⟩
    rcases σ.property with hσ | hσ
    · left
      simpa [hσ, seed4]
    · right
      rw [hσ]
      native_decide
  · rintro (rfl | rfl)
    · exact ⟨⟨1, Or.inl rfl⟩, by simp [seed4]⟩
    · refine ⟨⟨diagSwap, Or.inr rfl⟩, ?_⟩
      native_decide

theorem q4_eq_insertFixedOrbit :
    q4 = insertFixedOrbit diagGroup seed4 f4 := by
  funext x
  simp only [q4, insertFixedOrbit]
  rw [rightOrbit_seed4_iff]
  by_cases h : x = row4 6 ∨ x = row4 9 <;> simp [h]

theorem blockSwap_mem_inserted_sym :
    blockSwap ∈ Sym (insertFixedOrbit diagGroup seed4 f4) := by
  rw [← q4_eq_insertFixedOrbit]
  exact blockSwap_mem_sym_q4

theorem blockSwap_not_young : blockSwap ∉ pointOrbitYoung diagGroup := by
  intro h
  have h0 := h (0 : Fin 4)
  obtain ⟨σ, hσ⟩ := h0
  rcases σ.property with hσone | hσdiag
  · have hne : ((1 : Equiv.Perm (Fin 4)) (0 : Fin 4)) ≠
        blockSwap (0 : Fin 4) := by native_decide
    exact hne (by simpa [hσone] using hσ)
  · have hne : diagSwap (0 : Fin 4) ≠ blockSwap (0 : Fin 4) := by native_decide
    exact hne (by simpa [hσdiag] using hσ)
theorem cumulative_anchor_step_counterexample :
    Sym f4 = diagGroup ∧ FixedPointFree f4 ∧
      diagSwap ∈ diagGroup ∧ seed4.rightAct diagSwap ≠ seed4 ∧
      blockSwap ∈ Sym (insertFixedOrbit diagGroup seed4 f4) ∧
      blockSwap ∉ pointOrbitYoung diagGroup := by
  exact ⟨sym_f4_eq, f4_fixedPointFree, Or.inr rfl, seed4_moved,
    blockSwap_mem_inserted_sym, blockSwap_not_young⟩

end BooleanQ2.DanusIntransitive
