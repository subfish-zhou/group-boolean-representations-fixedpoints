import PermGroupBoolean.Q2fpf.Definitions

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

variable {n : ℕ}

noncomputable section

/-- Finite outsider index inside the ambient interval top `outsideStab G`. -/
abbrev OutsiderIndex (G : Subgroup (Equiv.Perm (Fin n))) :=
  {σ : Equiv.Perm (Fin n) // σ ∈ outsideStab G ∧ σ ∉ G}

/-- The outsider subtype is finite via the finite permutation carrier. -/
noncomputable instance outsiderIndexFintype
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Fintype (OutsiderIndex (G := G)) := by
  classical
  infer_instance

/-- Finite indexed active-label family over outsiders in `outsideStab G \ G`.

`hits` records one witness-label per outsider. `recovers` is the outside-ambient
recovery statement: a permutation in `outsideStab G` that preserves all selected
labels must lie in `G`. -/
structure FiniteActiveHittingFamily
    (G : Subgroup (Equiv.Perm (Fin n))) where
  selectedLabel : OutsiderIndex (G := G) → ActiveFPFLabel G
  hits : ∀ ι : OutsiderIndex (G := G),
    ¬ preservesLabel (selectedLabel ι) ι.1
  recovers :
    ∀ {σ : Equiv.Perm (Fin n)}, σ ∈ outsideStab G →
      (∀ ι : OutsiderIndex (G := G), preservesLabel (selectedLabel ι) σ) →
      σ ∈ G

/-- `KActExact` gives, for every outsider, at least one active label that the
outsider fails to preserve. -/
theorem exists_hittingLabel_of_outsider
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hK : KActExact G)
    (ι : OutsiderIndex (G := G)) :
    ∃ α : ActiveFPFLabel G, ¬ preservesLabel α ι.1 := by
  by_contra hNo
  apply ι.2.2
  apply hK ι.1 ι.2.1
  intro α
  by_contra hNotPres
  exact hNo ⟨α, hNotPres⟩

/-- Choice-selected active label attached to one outsider index. -/
noncomputable def selectedLabelOfKActExact
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hK : KActExact G)
    (ι : OutsiderIndex (G := G)) :
    ActiveFPFLabel G :=
  Classical.choose (exists_hittingLabel_of_outsider (G := G) hK ι)

/-- The selected label for an outsider index is hit by that outsider. -/
theorem not_preserves_selectedLabelOfKActExact
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hK : KActExact G)
    (ι : OutsiderIndex (G := G)) :
    ¬ preservesLabel (selectedLabelOfKActExact (G := G) hK ι) ι.1 :=
  Classical.choose_spec (exists_hittingLabel_of_outsider (G := G) hK ι)

/-- Outside-ambient recovery from the selected-family preservation condition. -/
theorem mem_of_preserves_selectedFamily
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hK : KActExact G)
    {σ : Equiv.Perm (Fin n)}
    (hσU : σ ∈ outsideStab G)
    (hPres :
      ∀ ι : OutsiderIndex (G := G),
        preservesLabel (selectedLabelOfKActExact (G := G) hK ι) σ) :
    σ ∈ G := by
  by_contra hσNotG
  let ι : OutsiderIndex (G := G) := ⟨σ, hσU, hσNotG⟩
  exact (not_preserves_selectedLabelOfKActExact (G := G) hK ι) (by simpa [ι] using hPres ι)

/-- Canonical finite outsider-indexed active-label hitting family extracted
from `KActExact`. -/
noncomputable def finiteActiveHittingFamilyOfKActExact
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hK : KActExact G) :
    FiniteActiveHittingFamily (G := G) where
  selectedLabel := selectedLabelOfKActExact (G := G) hK
  hits := not_preserves_selectedLabelOfKActExact (G := G) hK
  recovers := by
    intro σ hσU hPres
    exact mem_of_preserves_selectedFamily (G := G) hK hσU hPres

end

end PermGroupBoolean.Q2fpf
