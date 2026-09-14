import PermGroupBoolean.Next.OrbitwiseClosure
import PermGroupBoolean.Next.RegularNormalColouring

namespace Orbitwise

open RelativeColouring

universe u

variable {X : Type u} [Fintype X]

abbrev Orbit (H : Subgroup (Equiv.Perm X)) := OrbitQuotient H.subtype ⊤

abbrev Fiber (H : Subgroup (Equiv.Perm X)) (q : Orbit H) :=
  {x : X // orbitClass H.subtype ⊤ x = q}

noncomputable instance fiberFintype (H : Subgroup (Equiv.Perm X)) (q : Orbit H) :
    Fintype (Fiber H q) := by
  classical
  exact Fintype.ofFinite _

omit [Fintype X] in
theorem fiber_nonempty (H : Subgroup (Equiv.Perm X)) (q : Orbit H) :
    Nonempty (Fiber H q) :=
  ⟨⟨q.out, q.out_eq⟩⟩

def restrictAction (H : Subgroup (Equiv.Perm X)) (q : Orbit H) :
    H →* Equiv.Perm (Fiber H q) where
  toFun h :=
    { toFun := fun x => ⟨h.val x.val, (ambient_class_act H.subtype h x.val).trans x.property⟩
      invFun := fun x =>
        ⟨h.val⁻¹ x.val, (ambient_class_act H.subtype h⁻¹ x.val).trans x.property⟩
      left_inv := fun x => Subtype.ext (h.val.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (h.val.apply_symm_apply x.val) }
  map_one' := Equiv.Perm.ext (fun _ => Subtype.ext rfl)
  map_mul' _ _ := Equiv.Perm.ext (fun _ => Subtype.ext rfl)

omit [Fintype X] in
@[simp] theorem restrictAction_val (H : Subgroup (Equiv.Perm X)) (q : Orbit H)
    (h : H) (x : Fiber H q) : (restrictAction H q h x).val = h.val x.val := rfl

def localH (H : Subgroup (Equiv.Perm X)) (q : Orbit H) :
    Subgroup (Equiv.Perm (Fiber H q)) := (restrictAction H q).range

def localG (H G : Subgroup (Equiv.Perm X)) (q : Orbit H) :
    Subgroup (Equiv.Perm (Fiber H q)) := (G.subgroupOf H).map (restrictAction H q)

def localJ (H G : Subgroup (Equiv.Perm X)) (q : Orbit H) :
    Subgroup (Equiv.Perm (Fiber H q)) := orbitClosure (localH H q) (localG H G q)

omit [Fintype X] in
theorem localG_le_localH (H G : Subgroup (Equiv.Perm X)) (q : Orbit H) :
    localG H G q ≤ localH H q := Subgroup.map_le_range _ _

theorem localG_le_localJ (H G : Subgroup (Equiv.Perm X)) (q : Orbit H) :
    localG H G q ≤ localJ H G q :=
  le_orbitClosure _ _ (localG_le_localH H G q)

theorem localJ_le_localH (H G : Subgroup (Equiv.Perm X)) (q : Orbit H) :
    localJ H G q ≤ localH H q := orbitClosure_le _ _

theorem localJ_closed (H G : Subgroup (Equiv.Perm X)) (q : Orbit H) :
    OrbitClosed (localH H q) (localJ H G q) := orbitClosure_closed _ _

theorem localJ_orbits (H G : Subgroup (Equiv.Perm X)) (q : Orbit H)
    (x y : Fiber H q) :
    (∃ h ∈ localJ H G q, h x = y) ↔ ∃ g ∈ localG H G q, g x = y :=
  orbitClosure_orbits _ _ (localG_le_localH H G q) x y

omit [Fintype X] in
theorem localG_source (H G : Subgroup (Equiv.Perm X)) (q : Orbit H)
    (x y : Fiber H q) (h : ∃ g ∈ localG H G q, g x = y) :
    ∃ g ∈ G, g x.val = y.val := by
  obtain ⟨_, ⟨g, hg, rfl⟩, he⟩ := h
  exact ⟨g.val, hg, congrArg Subtype.val he⟩

omit [Fintype X] in
theorem localG_source_iff (H G : Subgroup (Equiv.Perm X)) (hGH : G ≤ H)
    (q : Orbit H) (x y : Fiber H q) :
    (∃ g ∈ localG H G q, g x = y) ↔ ∃ g ∈ G, g x.val = y.val := by
  constructor
  · exact localG_source H G q x y
  · rintro ⟨g, hg, he⟩
    exact ⟨restrictAction H q ⟨g, hGH hg⟩,
      ⟨⟨g, hGH hg⟩, hg, rfl⟩, Subtype.ext he⟩

/-- Ordinary local group structure only; there is no colouring or chart field. -/
def HasRegularNormal (H : Subgroup (Equiv.Perm X)) : Prop :=
  ∃ R : Subgroup H, ∃ _ : R.Normal,
    RegularNormal.Regular H R ∧
    (∀ r s : R, r * s = s * r) ∧
    (∀ a b : H ⧸ R, a * b = b * a) ∧
    Nat.Coprime (Nat.card R) (Nat.card (H ⧸ R))

def OrbitwiseStructure (H : Subgroup (Equiv.Perm X)) : Prop :=
  ∀ q : Orbit H, HasRegularNormal (localH H q)

theorem local_exists_three (H G : Subgroup (Equiv.Perm X))
    (hs : OrbitwiseStructure H) (q : Orbit H) :
    ExactColouring 3 (localH H q) (localJ H G q) := by
  obtain ⟨R, hN, hr, ha, hq, hcop⟩ := hs q
  letI := hN
  exact RegularNormal.exists_three (localH H q) R hr ha hq hcop
    (localJ H G q) (localJ_le_localH H G q) (localJ_closed H G q)

def glue {k : ℕ} (H : Subgroup (Equiv.Perm X))
    (c : ∀ q : Orbit H, Fiber H q → Fin k) (x : X) : Fin k :=
  c (orbitClass H.subtype ⊤ x) ⟨x, rfl⟩

omit [Fintype X] in
@[simp] theorem glue_fiber {k : ℕ} (H : Subgroup (Equiv.Perm X))
    (c : ∀ q : Orbit H, Fiber H q → Fin k) (q : Orbit H) (x : Fiber H q) :
    glue H c x.val = c q x := by
  obtain ⟨x, hx⟩ := x
  subst q
  rfl

theorem exists_three (H G : Subgroup (Equiv.Perm X)) (hGH : G ≤ H)
    (hclosed : OrbitClosed H G) (hs : OrbitwiseStructure H) :
    ExactColouring 3 H G := by
  classical
  choose c hc using local_exists_three H G hs
  refine ⟨glue H c, fun h hh => ⟨?_, ?_⟩⟩
  · intro hcolour
    apply hclosed h hh
    intro x
    let q := orbitClass H.subtype ⊤ x
    let a : Fiber H q := ⟨x, rfl⟩
    have hm : restrictAction H q ⟨h, hh⟩ ∈ localJ H G q := by
      apply (hc q _ ⟨⟨h, hh⟩, rfl⟩).mp
      intro y
      calc
        c q (restrictAction H q ⟨h, hh⟩ y) =
            glue H c (restrictAction H q ⟨h, hh⟩ y).val :=
          (glue_fiber H c q _).symm
        _ = glue H c y.val := hcolour y.val
        _ = c q y := glue_fiber H c q y
    have ho := (localJ_orbits H G q a (restrictAction H q ⟨h, hh⟩ a)).mp
      ⟨_, hm, rfl⟩
    exact localG_source H G q a _ ho
  · intro hg x
    let q := orbitClass H.subtype ⊤ x
    let a : Fiber H q := ⟨x, rfl⟩
    have hm : restrictAction H q ⟨h, hh⟩ ∈ localJ H G q :=
      localG_le_localJ H G q ⟨⟨h, hGH hg⟩, hg, rfl⟩
    have he := (hc q _ ⟨⟨h, hh⟩, rfl⟩).mpr hm a
    calc
      glue H c (h x) = c q (restrictAction H q ⟨h, hh⟩ a) :=
        glue_fiber H c q (restrictAction H q ⟨h, hh⟩ a)
      _ = c q a := he
      _ = glue H c x := (glue_fiber H c q a).symm

end Orbitwise
