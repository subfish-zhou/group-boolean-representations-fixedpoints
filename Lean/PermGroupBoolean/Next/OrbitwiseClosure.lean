import PermGroupBoolean.Next.RelativeColouringAbelian

namespace Orbitwise

universe u

variable {X : Type u} [Fintype X]

def orbitClosure (H G : Subgroup (Equiv.Perm X)) : Subgroup (Equiv.Perm X) where
  carrier := {h | h ∈ H ∧ ∀ x, ∃ g ∈ G, g x = h x}
  one_mem' := ⟨H.one_mem, fun x => ⟨1, G.one_mem, rfl⟩⟩
  mul_mem' := by
    rintro h k ⟨hh, ho⟩ ⟨hk, ko⟩
    refine ⟨H.mul_mem hh hk, fun x => ?_⟩
    obtain ⟨a, ha, hea⟩ := ho (k x)
    obtain ⟨b, hb, heb⟩ := ko x
    exact ⟨a * b, G.mul_mem ha hb, by
      change a (b x) = h (k x)
      rw [heb, hea]⟩
  inv_mem' := by
    rintro h ⟨hh, ho⟩
    refine ⟨H.inv_mem hh, fun x => ?_⟩
    obtain ⟨a, ha, hea⟩ := ho (h⁻¹ x)
    refine ⟨a⁻¹, G.inv_mem ha, ?_⟩
    have he : a (h⁻¹ x) = x := by simpa using hea
    exact (Equiv.symm_apply_eq a).mpr he.symm

@[simp] theorem mem_orbitClosure (H G : Subgroup (Equiv.Perm X))
    (h : Equiv.Perm X) :
    h ∈ orbitClosure H G ↔ h ∈ H ∧ ∀ x, ∃ g ∈ G, g x = h x := Iff.rfl

theorem orbitClosure_le (H G : Subgroup (Equiv.Perm X)) :
    orbitClosure H G ≤ H := fun _ h => h.1

theorem le_orbitClosure (H G : Subgroup (Equiv.Perm X)) (hGH : G ≤ H) :
    G ≤ orbitClosure H G := fun g hg => ⟨hGH hg, fun _ => ⟨g, hg, rfl⟩⟩

theorem orbitClosure_orbits (H G : Subgroup (Equiv.Perm X)) (hGH : G ≤ H)
    (x y : X) :
    (∃ h ∈ orbitClosure H G, h x = y) ↔ ∃ g ∈ G, g x = y := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact hh.2 x
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, le_orbitClosure H G hGH hg, rfl⟩

theorem orbitClosure_closed (H G : Subgroup (Equiv.Perm X)) :
    RelativeColouring.OrbitClosed H (orbitClosure H G) := by
  intro h hh ho
  refine ⟨hh, fun x => ?_⟩
  obtain ⟨k, hk, he⟩ := ho x
  obtain ⟨g, hg, he'⟩ := hk.2 x
  exact ⟨g, hg, he'.trans he⟩

@[simp] theorem orbitClosure_idempotent (H G : Subgroup (Equiv.Perm X)) :
    orbitClosure H (orbitClosure H G) = orbitClosure H G := by
  apply le_antisymm
  · intro h hh
    exact orbitClosure_closed H G h hh.1 hh.2
  · exact le_orbitClosure H (orbitClosure H G) (orbitClosure_le H G)

theorem orbitClosure_eq (H G : Subgroup (Equiv.Perm X)) (hGH : G ≤ H)
    (hc : RelativeColouring.OrbitClosed H G) : orbitClosure H G = G :=
  le_antisymm (fun h hh => hc h hh.1 hh.2) (le_orbitClosure H G hGH)

end Orbitwise
