import PermGroupBoolean.Q2fpf.EndClRepresentability
import PermGroupBoolean.Q2fpf.Consumer

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

variable {n : ℕ}

/-- If every `G`-equivariant Boolean self-map is automatically `K`-equivariant,
then every element of `K` lies in `EndCl G`. -/
theorem le_EndCl_of_all_gmaps_are_kmaps
    {G K : Subgroup (Equiv.Perm (Fin n))}
    (hMaps : ∀ f : BoolSeq n → BoolSeq n, IsGMap G f → IsGMap K f) :
    K ≤ EndCl G := by
  intro σ hσK f hf A
  exact hMaps f hf σ hσK A

/-- Any `G`-map becomes a `K`-map once `K ≤ EndCl G`. -/
theorem isGMapK_of_le_EndCl
    {G K : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hKEnd : K ≤ EndCl G) (hf : IsGMap G f) :
    IsGMap K f := by
  intro σ hσK A
  exact hKEnd hσK f hf A

/-- A strict overgroup already contained in `EndCl G` gives an outsider in
`EndCl G`, hence rules out representability of `G`. -/
theorem not_representable_of_lt_of_le_EndCl
    {G K : Subgroup (Equiv.Perm (Fin n))}
    (hLt : G < K) (hKEnd : K ≤ EndCl G) :
    ¬ Representable G := by
  obtain ⟨σ, hσK, hσOut⟩ := SetLike.exists_of_lt hLt
  exact outsider_EndCl_implies_not_representable (hKEnd hσK) hσOut

/-- General no-go: if `G < K` and every `G`-map is automatically a `K`-map,
then `G` cannot be representable. -/
theorem not_representable_of_lt_of_all_gmaps_are_kmaps
    {G K : Subgroup (Equiv.Perm (Fin n))}
    (hLt : G < K)
    (hMaps : ∀ f : BoolSeq n → BoolSeq n, IsGMap G f → IsGMap K f) :
    ¬ Representable G := by
  exact not_representable_of_lt_of_le_EndCl hLt
    (le_EndCl_of_all_gmaps_are_kmaps hMaps)

/-- `K` is locally orbit-invisible over `G` if, for every `σ ∈ K` and every
source `A`, one can transport `A^σ` back into the `G`-source by some `γ ∈ G`
so that the correction `σ * γ` fixes every `G`-allowed target
`B` with `BoolSeq.le G A B`.  This is exactly the pointwise source-local
hypothesis used by `mem_EndCl_of_stabilizerFixed_transport`, packaged for an
entire overgroup. -/
def LocallyOrbitInvisible
    (G K : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ σ ∈ K, ∀ A : BoolSeq n,
    ∃ γ : Equiv.Perm (Fin n), γ ∈ G ∧
      (A.rightAct σ).rightAct γ = A ∧
      ∀ B : BoolSeq n, BoolSeq.le G A B → B.rightAct (σ * γ) = B

/-- Overgroup version of
`mem_EndCl_of_stabilizerFixed_transport`: local orbit-invisibility of `K`
forces each individual `σ ∈ K` into `EndCl G`. -/
theorem mem_EndCl_of_locallyOrbitInvisible
    {G K : Subgroup (Equiv.Perm (Fin n))}
    (hInvisible : LocallyOrbitInvisible G K)
    {σ : Equiv.Perm (Fin n)} (hσK : σ ∈ K) :
    σ ∈ EndCl G := by
  exact mem_EndCl_of_stabilizerFixed_transport (hInvisible σ hσK)

/-- Local orbit-invisibility of an overgroup forces the whole overgroup into
`EndCl G`. -/
theorem le_EndCl_of_locallyOrbitInvisible
    {G K : Subgroup (Equiv.Perm (Fin n))}
    (hInvisible : LocallyOrbitInvisible G K) :
    K ≤ EndCl G := by
  intro σ hσK
  exact mem_EndCl_of_locallyOrbitInvisible hInvisible hσK

/-- Under local orbit-invisibility, every `G`-map is automatically
`K`-equivariant. -/
theorem all_gmaps_are_kmaps_of_locallyOrbitInvisible
    {G K : Subgroup (Equiv.Perm (Fin n))}
    (hInvisible : LocallyOrbitInvisible G K) :
    ∀ f : BoolSeq n → BoolSeq n, IsGMap G f → IsGMap K f := by
  intro f hf
  exact isGMapK_of_le_EndCl (le_EndCl_of_locallyOrbitInvisible hInvisible) hf

/-- A strict locally orbit-invisible overgroup yields the representability
obstruction through `EndCl G`. -/
theorem not_representable_of_lt_of_locallyOrbitInvisible
    {G K : Subgroup (Equiv.Perm (Fin n))}
    (hLt : G < K) (hInvisible : LocallyOrbitInvisible G K) :
    ¬ Representable G := by
  exact not_representable_of_lt_of_le_EndCl hLt
    (le_EndCl_of_locallyOrbitInvisible hInvisible)

/-- `K` is active-label-invisible over `G` if it lies in `outsideStab G` and
every `σ ∈ K` preserves every active `G`-label.  This is the exact overgroup
hypothesis forbidden by `KActExact G`. -/
def ActiveLabelInvisibleOvergroup
    (G K : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  K ≤ outsideStab G ∧
    ∀ σ ∈ K, ∀ α : ActiveFPFLabel G, preservesLabel α σ

/-- `KActExact G` collapses every active-label-invisible overgroup back into
`G`. -/
theorem le_of_kActExact_of_activeLabelInvisibleOvergroup
    {G K : Subgroup (Equiv.Perm (Fin n))}
    (hExact : KActExact G)
    (hInvisible : ActiveLabelInvisibleOvergroup G K) :
    K ≤ G := by
  intro σ hσK
  exact hExact σ (hInvisible.1 hσK) (fun α => hInvisible.2 σ hσK α)

/-- Unpacked form of the previous theorem, convenient when the outside-stabilizer
and label-preservation hypotheses are already available separately. -/
theorem le_of_kActExact_of_le_outsideStab_of_preservesLabel
    {G K : Subgroup (Equiv.Perm (Fin n))}
    (hExact : KActExact G)
    (hKU : K ≤ outsideStab G)
    (hPres : ∀ σ ∈ K, ∀ α : ActiveFPFLabel G, preservesLabel α σ) :
    K ≤ G := by
  exact le_of_kActExact_of_activeLabelInvisibleOvergroup hExact ⟨hKU, hPres⟩

/-- A strict active-label-invisible overgroup is incompatible with
`KActExact G`. -/
theorem not_lt_of_kActExact_of_activeLabelInvisibleOvergroup
    {G K : Subgroup (Equiv.Perm (Fin n))}
    (hExact : KActExact G)
    (hInvisible : ActiveLabelInvisibleOvergroup G K) :
    ¬ G < K := by
  intro hLt
  exact (not_le_of_gt hLt)
    (le_of_kActExact_of_activeLabelInvisibleOvergroup hExact hInvisible)

/-- Explicit contradiction form of the active-label-invisible overgroup
exclusion. -/
theorem false_of_lt_of_kActExact_of_activeLabelInvisibleOvergroup
    {G K : Subgroup (Equiv.Perm (Fin n))}
    (hLt : G < K)
    (hExact : KActExact G)
    (hInvisible : ActiveLabelInvisibleOvergroup G K) :
    False := by
  exact not_lt_of_kActExact_of_activeLabelInvisibleOvergroup hExact hInvisible hLt

/-- Unpacked contradiction form: `G < K`, `K ≤ outsideStab G`, and universal
active-label preservation contradict `KActExact G`. -/
theorem false_of_lt_of_kActExact_of_le_outsideStab_of_preservesLabel
    {G K : Subgroup (Equiv.Perm (Fin n))}
    (hLt : G < K)
    (hExact : KActExact G)
    (hKU : K ≤ outsideStab G)
    (hPres : ∀ σ ∈ K, ∀ α : ActiveFPFLabel G, preservesLabel α σ) :
    False := by
  exact false_of_lt_of_kActExact_of_activeLabelInvisibleOvergroup
    hLt hExact ⟨hKU, hPres⟩

/-- Representability implies `KActExact G`, so a strict active-label-invisible
overgroup rules out representability. -/
theorem not_representable_of_lt_of_activeLabelInvisibleOvergroup
    [NeZero n]
    {G K : Subgroup (Equiv.Perm (Fin n))}
    (hLt : G < K)
    (hInvisible : ActiveLabelInvisibleOvergroup G K) :
    ¬ Representable G := by
  intro hRep
  exact false_of_lt_of_kActExact_of_activeLabelInvisibleOvergroup
    hLt (kActExact_of_representable hRep) hInvisible

/-- Unpacked representability obstruction for a strict overgroup contained in
`outsideStab G` whose every element preserves every active `G`-label. -/
theorem not_representable_of_lt_of_le_outsideStab_of_preservesLabel
    [NeZero n]
    {G K : Subgroup (Equiv.Perm (Fin n))}
    (hLt : G < K)
    (hKU : K ≤ outsideStab G)
    (hPres : ∀ σ ∈ K, ∀ α : ActiveFPFLabel G, preservesLabel α σ) :
    ¬ Representable G := by
  exact not_representable_of_lt_of_activeLabelInvisibleOvergroup hLt ⟨hKU, hPres⟩

end PermGroupBoolean.Q2fpf
