/-
Q2 · Adapted from the 6.2astra NONO solution (19 October 2026).
Original problem by Ziyu Zhou. Apache 2.0, see lakefile.lean.
Reorganized imports and proofs for the prescribed-orbit theorem.
-/
import NONO.Stabilizers

open MulAction

namespace BooleanFixedPointSymmetry
namespace OrbitCycle

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

def Reach (f : X → X) (x y : X) : Prop := ∃ count : ℕ, f^[count] x = y

theorem Reach.refl (f : X → X) (x : X) : Reach f x x := ⟨0, rfl⟩

theorem Reach.step (f : X → X) (x : X) : Reach f x (f x) := ⟨1, rfl⟩

theorem Reach.trans {f : X → X} {x y z : X}
    (hxy : Reach f x y) (hyz : Reach f y z) : Reach f x z := by
  obtain ⟨first, hfirst⟩ := hxy
  obtain ⟨second, hsecond⟩ := hyz
  exact ⟨second + first, by rw [Function.iterate_add_apply, hfirst, hsecond]⟩

theorem Reach.mapsTo {f : X → X} {D : Set X} (hD : Set.MapsTo f D D)
    {x y : X} (hx : x ∈ D) (hxy : Reach f x y) : y ∈ D := by
  obtain ⟨count, rfl⟩ := hxy
  exact hD.iterate count hx

theorem Reach.simulate {f next : X → X} {D : Set X}
    (hD : Set.MapsTo f D D) (hstep : ∀ x ∈ D, Reach next x (f x))
    {x y : X} (hx : x ∈ D) (hxy : Reach f x y) : Reach next x y := by
  obtain ⟨count, rfl⟩ := hxy
  induction count with
  | zero => exact Reach.refl _ _
  | succ count ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hstep _ (hD.iterate count hx))

theorem equivariant_iterate {f : X → X}
    (hf : ∀ (g : Γ) (x : X), f (g • x) = g • f x)
    (g : Γ) (count : ℕ) (x : X) : f^[count] (g • x) = g • f^[count] x := by
  induction count with
  | zero => rfl
  | succ count ih => rw [Function.iterate_succ_apply', ih, hf, Function.iterate_succ_apply']

theorem Reach.smul {f : X → X}
    (hf : ∀ (g : Γ) (x : X), f (g • x) = g • f x)
    {x y : X} (hxy : Reach f x y) (g : Γ) : Reach f (g • x) (g • y) := by
  obtain ⟨count, hcount⟩ := hxy
  exact ⟨count, by rw [equivariant_iterate hf, hcount]⟩

noncomputable def transport (root target : X) (x : X) : X := by
  classical
  exact if hx : x ∈ orbit Γ root then (Classical.choose hx) • target else x

theorem transport_smul (root target : X)
    (hstab : stabilizer Γ root ≤ stabilizer Γ target) (g : Γ) :
    transport (Γ := Γ) root target (g • root) = g • target := by
  classical
  have hx : g • root ∈ orbit Γ root := mem_orbit root g
  rw [transport, dite_eq_left hx]
  apply Stabilizers.smul_eq_of_stabilizer_le hstab
  exact Classical.choose_spec hx

theorem orbit_mem_smul_iff (root x : X) (g : Γ) :
    g • x ∈ orbit Γ root ↔ x ∈ orbit Γ root := by
  constructor
  · rintro ⟨h, hh⟩
    change h • root = g • x at hh
    refine ⟨g⁻¹ * h, ?_⟩
    change (g⁻¹ * h) • root = x
    rw [mul_smul, hh, inv_smul_smul]
  · rintro ⟨h, hh⟩
    change h • root = x at hh
    refine ⟨g * h, ?_⟩
    change (g * h) • root = g • x
    rw [mul_smul, hh]

theorem transport_equivariant (root target : X)
    (hstab : stabilizer Γ root ≤ stabilizer Γ target) (g : Γ) (x : X) :
    transport (Γ := Γ) root target (g • x) = g • transport (Γ := Γ) root target x := by
  classical
  by_cases hx : x ∈ orbit Γ root
  · obtain ⟨h, rfl⟩ := hx
    rw [← mul_smul, transport_smul _ _ hstab, transport_smul _ _ hstab, mul_smul]
  · have hgx := (orbit_mem_smul_iff root x g).not.mpr hx
    simp only [transport, dite_eq_right hx, dite_eq_right hgx]

theorem transport_mem (root target : X)
    (hstab : stabilizer Γ root ≤ stabilizer Γ target) {x : X}
    (hx : x ∈ orbit Γ root) : transport (Γ := Γ) root target x ∈ orbit Γ target := by
  obtain ⟨g, rfl⟩ := hx
  rw [transport_smul _ _ hstab]
  exact mem_orbit _ _

theorem transport_inverse (root target : X)
    (hstab : stabilizer Γ root = stabilizer Γ target) {x : X}
    (hx : x ∈ orbit Γ root) :
    transport (Γ := Γ) target root (transport (Γ := Γ) root target x) = x := by
  obtain ⟨g, rfl⟩ := hx
  rw [transport_smul _ _ hstab.le, transport_smul _ _ hstab.ge]

def Region (root : X) : Set X :=
  {x | ∃ y : X, stabilizer Γ y = stabilizer Γ root ∧ x ∈ orbit Γ y}

theorem region_smul_iff (root x : X) (g : Γ) :
    g • x ∈ Region (Γ := Γ) root ↔ x ∈ Region (Γ := Γ) root := by
  simp only [Region, Set.mem_ofPred_eq, orbit_mem_smul_iff]

theorem orbit_subset_region (root : X) : orbit Γ root ⊆ Region (Γ := Γ) root :=
  fun _ hx => ⟨root, rfl, hx⟩

structure CycleSystem (Γ : Type*) {X : Type*} [Group Γ] [MulAction Γ X] (root : X) where
  domain : Set X
  map : X → X
  root_mem : root ∈ domain
  invariant : ∀ (g : Γ) (x : X), g • x ∈ domain ↔ x ∈ domain
  mapsTo : Set.MapsTo map domain domain
  equivariant : ∀ (g : Γ) (x : X), map (g • x) = g • map x
  outside : ∀ x ∉ domain, map x = x
  support : domain ⊆ Region (Γ := Γ) root
  nofix : ∀ x ∈ domain, map x = x → x ∈ orbit Γ root
  reach : ∀ x ∈ domain, stabilizer Γ x = stabilizer Γ root → Reach map root x

namespace CycleSystem

variable {root : X} (system : CycleSystem Γ root)

theorem orbit_root_subset : orbit Γ root ⊆ system.domain := by
  rintro _ ⟨g, rfl⟩
  exact (system.invariant g root).mpr system.root_mem

theorem orbit_disjoint {target : X} (htarget : target ∉ system.domain) :
    Disjoint (orbit Γ target) system.domain := by
  rw [Set.disjoint_left]
  rintro _ ⟨g, rfl⟩ hx
  exact htarget ((system.invariant g target).mp hx)

noncomputable def insertMap (target : X) (x : X) : X := by
  classical
  exact if x ∈ orbit Γ root then transport (Γ := Γ) root target x
    else if x ∈ orbit Γ target then system.map (transport (Γ := Γ) target root x)
    else system.map x

theorem insertMap_root {target : X}
    (hstab : stabilizer Γ target = stabilizer Γ root) (g : Γ) :
    system.insertMap target (g • root) = g • target := by
  classical
  rw [insertMap, ite_eq_left (mem_orbit root g), transport_smul _ _ hstab.ge]

theorem insertMap_target {target : X}
    (hstab : stabilizer Γ target = stabilizer Γ root) (htarget : target ∉ system.domain)
    (g : Γ) : system.insertMap target (g • target) = system.map (g • root) := by
  classical
  have hnot : g • target ∉ orbit Γ root := by
    intro hx
    exact htarget ((system.invariant g target).mp (system.orbit_root_subset hx))
  rw [insertMap, ite_eq_right hnot, ite_eq_left (mem_orbit target g), transport_smul _ _ hstab.le]

theorem insertMap_old {target x : X} (htarget : target ∉ system.domain)
    (hx : x ∈ system.domain) (hroot : x ∉ orbit Γ root) :
    system.insertMap target x = system.map x := by
  classical
  have hnot : x ∉ orbit Γ target := by
    intro hxt
    exact Set.disjoint_left.mp (system.orbit_disjoint htarget) hxt hx
  simp only [insertMap, ite_eq_right hroot, ite_eq_right hnot]

theorem insertMap_simulation {target : X}
    (hstab : stabilizer Γ target = stabilizer Γ root) (htarget : target ∉ system.domain)
    (x : X) (hx : x ∈ system.domain) : Reach (system.insertMap target) x (system.map x) := by
  classical
  by_cases hroot : x ∈ orbit Γ root
  · obtain ⟨g, rfl⟩ := hroot
    refine ⟨2, ?_⟩
    change system.insertMap target (system.insertMap target (g • root)) = system.map (g • root)
    rw [system.insertMap_root hstab, system.insertMap_target hstab htarget]
  · rw [← system.insertMap_old htarget hx hroot]
    exact Reach.step _ _

noncomputable def insert (target : X)
    (hstab : stabilizer Γ target = stabilizer Γ root) (htarget : target ∉ system.domain) :
    CycleSystem Γ root where
  domain := system.domain ∪ orbit Γ target
  map := system.insertMap target
  root_mem := Or.inl system.root_mem
  invariant g x := by
    simp only [Set.mem_union, system.invariant, orbit_mem_smul_iff]
  mapsTo := by
    classical
    intro x hx
    by_cases hroot : x ∈ orbit Γ root
    · obtain ⟨g, rfl⟩ := hroot
      rw [system.insertMap_root hstab]
      exact Or.inr (mem_orbit _ _)
    · rcases hx with hx | hx
      · rw [system.insertMap_old htarget hx hroot]
        exact Or.inl (system.mapsTo hx)
      · obtain ⟨g, rfl⟩ := hx
        rw [system.insertMap_target hstab htarget]
        exact Or.inl (system.mapsTo (system.orbit_root_subset (mem_orbit _ _)))
  equivariant := by
    classical
    intro g x
    simp only [insertMap, orbit_mem_smul_iff, transport_equivariant _ _ hstab.ge,
      transport_equivariant _ _ hstab.le, system.equivariant]
    split_ifs <;> rfl
  outside := by
    classical
    intro x hx
    have hold : x ∉ system.domain := fun h => hx (Or.inl h)
    have hnew : x ∉ orbit Γ target := fun h => hx (Or.inr h)
    have hroot : x ∉ orbit Γ root := fun h => hold (system.orbit_root_subset h)
    simp only [insertMap, ite_eq_right hroot, ite_eq_right hnew, system.outside x hold]
  support := by
    intro x hx
    rcases hx with hx | hx
    · exact system.support hx
    · exact ⟨target, hstab, hx⟩
  nofix := by
    classical
    intro x hx hfix
    by_cases hroot : x ∈ orbit Γ root
    · exact hroot
    · rcases hx with hx | hx
      · rw [system.insertMap_old htarget hx hroot] at hfix
        exact system.nofix x hx hfix
      · obtain ⟨g, rfl⟩ := hx
        rw [system.insertMap_target hstab htarget] at hfix
        have hmem := system.mapsTo (system.orbit_root_subset (mem_orbit root g))
        rw [hfix] at hmem
        exact (htarget ((system.invariant g target).mp hmem)).elim
  reach := by
    intro x hx hxs
    rcases hx with hx | hx
    · exact Reach.simulate system.mapsTo (system.insertMap_simulation hstab htarget)
        system.root_mem (system.reach x hx hxs)
    · obtain ⟨g, rfl⟩ := hx
      have hgs : stabilizer Γ (g • root) = stabilizer Γ root := by
        rw [stabilizer_smul_eq_stabilizer_map_conj] at hxs ⊢
        rwa [hstab] at hxs
      have hreach := Reach.simulate system.mapsTo (system.insertMap_simulation hstab htarget)
        system.root_mem (system.reach (g • root) (system.orbit_root_subset (mem_orbit root g)) hgs)
      apply hreach.trans
      change Reach (system.insertMap target) (g • root) (g • target)
      rw [← system.insertMap_root hstab g]
      exact Reach.step _ _

theorem extend_finite [DecidableEq X] (states : Finset X) (head : X)
    (hstates : ∀ x ∈ states, stabilizer Γ x = stabilizer Γ root)
    (hhead : head ∉ system.domain)
    (hsep : ∀ x ∈ states, head ∉ orbit Γ x) :
    ∃ next : CycleSystem Γ root, system.domain ⊆ next.domain ∧
      (↑states : Set X) ⊆ next.domain ∧ head ∉ next.domain := by
  induction states using Finset.induction with
  | empty => exact ⟨system, Set.Subset.rfl, by simp, hhead⟩
  | @insert x states hx ih =>
    obtain ⟨prior, hprior, hcover, havoid⟩ := ih
      (fun y hy => hstates y (Finset.mem_insert_of_mem hy))
      (fun y hy => hsep y (Finset.mem_insert_of_mem hy))
    by_cases hxin : x ∈ prior.domain
    · refine ⟨prior, hprior, ?_, havoid⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hxin
      · exact hcover hy
    · let next := prior.insert x (hstates x (Finset.mem_insert_self _ _)) hxin
      refine ⟨next, fun y hy => Or.inl (hprior hy), ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Or.inr (mem_orbit_self _)
        · exact Or.inl (hcover hy)
      · rintro (hold | hnew)
        · exact havoid hold
        · exact hsep x (Finset.mem_insert_self _ _) hnew

end CycleSystem

theorem transport_iterate (root : X) (q : Γ)
    (hq : stabilizer Γ (q • root) = stabilizer Γ root) (count : ℕ) :
    (transport (Γ := Γ) root (q • root))^[count] root = (q ^ count) • root := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Function.iterate_succ_apply', ih, transport_smul _ _ hq.ge, ← mul_smul, pow_succ]

noncomputable def start (root : X) (q : Γ)
    (hq : stabilizer Γ (q • root) = stabilizer Γ root)
    (hgen : ∀ g : Γ, stabilizer Γ (g • root) = stabilizer Γ root →
      ∃ count : ℕ, g • root = (q ^ count) • root) : CycleSystem Γ root where
  domain := orbit Γ root
  map := transport (Γ := Γ) root (q • root)
  root_mem := mem_orbit_self root
  invariant g x := orbit_mem_smul_iff root x g
  mapsTo := by
    rintro _ ⟨g, rfl⟩
    rw [transport_smul _ _ hq.ge, ← mul_smul]
    exact mem_orbit _ _
  equivariant := transport_equivariant _ _ hq.ge
  outside := by
    classical
    intro x hx
    simp only [transport, dite_eq_right hx]
  support := fun _ hx => ⟨root, rfl, hx⟩
  nofix := fun _ hx _ => hx
  reach := by
    rintro _ ⟨g, rfl⟩ hstab
    obtain ⟨count, hcount⟩ := hgen g hstab
    exact ⟨count, (transport_iterate root q hq count).trans hcount.symm⟩

theorem exists_cycle_map [Fintype X] (root head : X)
    (hhead : stabilizer Γ head = stabilizer Γ root) (hsep : head ∉ orbit Γ root)
    (q : Γ) (hq : stabilizer Γ (q • root) = stabilizer Γ root)
    (hgen : ∀ g : Γ, stabilizer Γ (g • root) = stabilizer Γ root →
      ∃ count : ℕ, g • root = (q ^ count) • root) :
    ∃ next : X → X,
      (∀ (g : Γ) (x : X), next (g • x) = g • next x) ∧
      (∀ x ∉ Region (Γ := Γ) root, next x = x) ∧
      Set.MapsTo next (Region (Γ := Γ) root) (Region (Γ := Γ) root) ∧
      (∀ x ∈ Region (Γ := Γ) root, next x ≠ x) ∧
      (∀ x, stabilizer Γ x = stabilizer Γ root → Reach next root x) ∧
      next root = head := by
  classical
  let states := (Finset.univ : Finset X).filter
    (fun x => stabilizer Γ x = stabilizer Γ root ∧ x ∉ orbit Γ head)
  obtain ⟨prior, -, hcover, havoid⟩ := (start root q hq hgen).extend_finite states head
    (by intro x hx; exact (Finset.mem_filter.mp hx).2.1)
    hsep (by
      intro x hx hmem
      exact (Finset.mem_filter.mp hx).2.2 (mem_orbit_symm.mp hmem))
  let final := prior.insert head hhead havoid
  have hdomain : final.domain = Region (Γ := Γ) root := by
    apply Set.Subset.antisymm final.support
    rintro x ⟨y, hy, g, rfl⟩
    apply (final.invariant g y).mpr
    by_cases hmem : y ∈ orbit Γ head
    · exact Or.inr hmem
    · exact Or.inl (hcover (by simp [states, hy, hmem]))
  refine ⟨final.map, final.equivariant, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [← hdomain] using final.outside
  · simpa only [← hdomain] using final.mapsTo
  · intro x hx hfix
    have hxD : x ∈ final.domain := hdomain.symm ▸ hx
    obtain ⟨g, rfl⟩ := final.nofix x hxD hfix
    change prior.insertMap head (g • root) = g • root at hfix
    rw [prior.insertMap_root hhead] at hfix
    have heq : head = root := MulAction.injective g hfix
    exact hsep (heq.symm ▸ mem_orbit_self root)
  · intro x hx
    exact final.reach x (hdomain.symm ▸ ⟨x, hx, mem_orbit_self x⟩) hx
  · have := prior.insertMap_root hhead (1 : Γ)
    change prior.insertMap head root = head
    simpa only [one_smul] using this

end OrbitCycle
end BooleanFixedPointSymmetry
