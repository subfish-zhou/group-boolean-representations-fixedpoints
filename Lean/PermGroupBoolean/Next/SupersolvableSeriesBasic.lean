import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

universe u v

namespace FiniteSupersolvable

/-- A finite ascending series with every term normal in the entire ambient group.
Only the terms from `0` to `length` are used. -/
structure NormalCyclicSeries (A : Type u) [Group A] where
  length : ℕ
  term : ℕ → Subgroup A
  first : term 0 = ⊥
  last : term length = ⊤
  ascending : ∀ i, i < length → term i ≤ term (i + 1)
  normal : ∀ i, (term i).Normal
  cyclic : ∀ i, i < length →
    letI := normal i
    IsCyclic (term (i + 1) ⧸ (term i).subgroupOf (term (i + 1)))

/-- Supersolvability means the existence of a finite global normal cyclic series. -/
class IsSupersolvable (A : Type u) [Group A] : Prop where
  exists_series : Nonempty (NormalCyclicSeries A)

variable {A : Type u} {B : Type v} [Group A] [Group B]

/-- The map on consecutive factors of a preimage series is injective. -/
def comapFactorHom (f : A →* B) (L U : Subgroup B) [L.Normal] :
    (U.comap f ⧸ (L.comap f).subgroupOf (U.comap f)) →*
      (U ⧸ L.subgroupOf U) :=
  QuotientGroup.map _ _
    { toFun := fun x => ⟨f x, x.property⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y => Subtype.ext (map_mul f (x : A) (y : A)) }
    (fun _ hx => hx)

theorem comapFactorHom_injective (f : A →* B) (L U : Subgroup B) [L.Normal] :
    Function.Injective (comapFactorHom f L U) := by
  rw [← MonoidHom.ker_eq_bot_iff, comapFactorHom, QuotientGroup.ker_map]
  exact QuotientGroup.map_mk'_self _

theorem cyclic_comap_factor (f : A →* B) (L U : Subgroup B) [L.Normal]
    [IsCyclic (U ⧸ L.subgroupOf U)] :
    IsCyclic (U.comap f ⧸ (L.comap f).subgroupOf (U.comap f)) :=
  isCyclic_of_injective (comapFactorHom f L U) (comapFactorHom_injective f L U)

/-- Restrict a homomorphism to a subgroup and its actual image. -/
def subgroupImageHom (f : A →* B) (U : Subgroup A) : U →* U.map f where
  toFun x := ⟨f x, Subgroup.mem_map.mpr ⟨x, x.property, rfl⟩⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' x y := Subtype.ext (map_mul f (x : A) (y : A))

theorem subgroupImageHom_surjective (f : A →* B) (U : Subgroup A) :
    Function.Surjective (subgroupImageHom f U) := by
  intro x
  obtain ⟨a, ha, hax⟩ := Subgroup.mem_map.mp x.property
  exact ⟨⟨a, ha⟩, Subtype.ext hax⟩

def mapFactorHom (f : A →* B) (hf : Function.Surjective f)
    (L U : Subgroup A) [L.Normal] :
    letI := Subgroup.Normal.map (inferInstance : L.Normal) f hf
    (U ⧸ L.subgroupOf U) →* (U.map f ⧸ (L.map f).subgroupOf (U.map f)) := by
  letI := Subgroup.Normal.map (inferInstance : L.Normal) f hf
  exact QuotientGroup.map _ _ (subgroupImageHom f U)
    (fun x hx => Subgroup.mem_map.mpr ⟨x, hx, rfl⟩)

theorem mapFactorHom_surjective (f : A →* B) (hf : Function.Surjective f)
    (L U : Subgroup A) [L.Normal] :
    letI := Subgroup.Normal.map (inferInstance : L.Normal) f hf
    Function.Surjective (mapFactorHom f hf L U) := by
  letI := Subgroup.Normal.map (inferInstance : L.Normal) f hf
  exact QuotientGroup.map_surjective_of_surjective _ _ _
    (QuotientGroup.mk_surjective.comp (subgroupImageHom_surjective f U)) _

theorem cyclic_map_factor (f : A →* B) (hf : Function.Surjective f)
    (L U : Subgroup A) [L.Normal] [IsCyclic (U ⧸ L.subgroupOf U)] :
    letI := Subgroup.Normal.map (inferInstance : L.Normal) f hf
    IsCyclic (U.map f ⧸ (L.map f).subgroupOf (U.map f)) := by
  letI := Subgroup.Normal.map (inferInstance : L.Normal) f hf
  exact isCyclic_of_surjective (mapFactorHom f hf L U)
    (mapFactorHom_surjective f hf L U)

end FiniteSupersolvable
