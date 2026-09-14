import PermGroupBoolean.Q2fpf.GroundOrbitBlocks
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.ClosureSwap

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- The multiplicative presentation of the additive rank-two bit group,
with the requested explicit `Fin 2` coordinate interface. -/
abbrev RankTwoBits := Multiplicative (Fin 2 → ZMod 2)

/-- The joint stabilizer of two Boolean rows, inside the actual
`outsideStab G`. -/
def pairStab (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n) :
    Subgroup (outsideStab G) where
  carrier := {u | x.rightAct (u : Equiv.Perm (Fin n)) = x ∧
    y.rightAct (u : Equiv.Perm (Fin n)) = y}
  one_mem' := by simp
  mul_mem' := by
    rintro σ τ ⟨hσx, hσy⟩ ⟨hτx, hτy⟩
    constructor <;> simp [BoolSeq.rightAct_mul, *]
  inv_mem' := by
    rintro σ ⟨hσx, hσy⟩
    constructor
    · have h := congrArg (fun z => z.rightAct (σ : Equiv.Perm (Fin n))⁻¹) hσx
      change (x.rightAct (σ : Equiv.Perm (Fin n))).rightAct
        (σ : Equiv.Perm (Fin n))⁻¹ = x.rightAct (σ : Equiv.Perm (Fin n))⁻¹ at h
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm] at h
      exact h.symm
    · have h := congrArg (fun z => z.rightAct (σ : Equiv.Perm (Fin n))⁻¹) hσy
      change (y.rightAct (σ : Equiv.Perm (Fin n))).rightAct
        (σ : Equiv.Perm (Fin n))⁻¹ = y.rightAct (σ : Equiv.Perm (Fin n))⁻¹ at h
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm] at h
      exact h.symm

/-- The `(a,b)` Venn cell of the ground block through `i`. -/
def fourCell (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n)
    (i : Fin n) (a b : Bool) : Set (Fin n) :=
  {j | groundOrbitRel G i j ∧ x j = a ∧ y j = b}

/-- A ground block is slack for `(x,y)` when one of its four Venn cells
contains two distinct coordinates. -/
def slackBlock (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n)
    (i : Fin n) : Prop :=
  ∃ a b : Bool, ∃ p q : Fin n, p ≠ q ∧
    p ∈ fourCell G x y i a b ∧ q ∈ fourCell G x y i a b

/-- A block-supported within-cell transposition, recorded as an element of
the concrete pair stabilizer. -/
def slackTranspositions (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n) :
    Set (outsideStab G) :=
  {u | u ∈ pairStab G x y ∧ ∃ i a b p q, p ≠ q ∧
    p ∈ fourCell G x y i a b ∧ q ∈ fourCell G x y i a b ∧
    (u : Equiv.Perm (Fin n)) = Equiv.swap p q}

/-- The slack transpositions supported in the specified ground block. -/
def blockSlackTranspositions (G : Subgroup (Equiv.Perm (Fin n)))
    (x y : BoolSeq n) (i : Fin n) : Set (outsideStab G) :=
  {u | u ∈ pairStab G x y ∧ ∃ a b p q, p ≠ q ∧
    p ∈ fourCell G x y i a b ∧ q ∈ fourCell G x y i a b ∧
    (u : Equiv.Perm (Fin n)) = Equiv.swap p q}

/-- Membership in the pair stabilizer is precisely joint preservation of the
two Boolean rows, with the ambient membership fixed to `outsideStab G`. -/
theorem mem_pairStab_iff (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n)
    (u : outsideStab G) :
    u ∈ pairStab G x y ↔
      x.rightAct (u : Equiv.Perm (Fin n)) = x ∧
      y.rightAct (u : Equiv.Perm (Fin n)) = y :=
  Iff.rfl

/-- Every element of the pair stabilizer preserves each four-cell label:
the ground block and both Boolean values are unchanged. -/
theorem pairStab_preserves_fourCell
    {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n}
    {u : outsideStab G} (hu : u ∈ pairStab G x y)
    {i j : Fin n} {a b : Bool} (hj : j ∈ fourCell G x y i a b) :
    (u : Equiv.Perm (Fin n)) j ∈ fourCell G x y i a b := by
  rcases hj with ⟨hij, hxj, hyj⟩
  rcases hu with ⟨hux, huy⟩
  refine ⟨groundOrbitRel_trans hij ((mem_outsideStab_iff_preservesGroundOrbitBlocks G u).mp u.property j), ?_, ?_⟩
  · have h := congrFun hux j
    change x ((u : Equiv.Perm (Fin n)) j) = x j at h
    exact h.trans hxj
  · have h := congrFun huy j
    change y ((u : Equiv.Perm (Fin n)) j) = y j at h
    exact h.trans hyj

private theorem groundOrbitRel_swap
    {G : Subgroup (Equiv.Perm (Fin n))} {i p q j : Fin n}
    (hp : p ∈ groundOrbitBlock G i) (hq : q ∈ groundOrbitBlock G i) :
    groundOrbitRel G j (Equiv.swap p q j) := by
  by_cases hjp : j = p
  · subst j
    rw [Equiv.swap_apply_left]
    exact groundOrbitRel_trans (groundOrbitRel_symm hp) hq
  by_cases hjq : j = q
  · subst j
    rw [Equiv.swap_apply_right]
    exact groundOrbitRel_trans (groundOrbitRel_symm hq) hp
  rw [Equiv.swap_apply_of_ne_of_ne hjp hjq]
  exact groundOrbitRel_refl G j

private theorem row_rightAct_swap_of_eq
    {z : BoolSeq n} {p q : Fin n} (hpq : z p = z q) :
    z.rightAct (Equiv.swap p q) = z := by
  funext j
  by_cases hjp : j = p
  · subst j
    simpa using hpq.symm
  by_cases hjq : j = q
  · subst j
    simpa using hpq
  simp [Equiv.swap_apply_of_ne_of_ne hjp hjq]

/-- Two distinct points in one four-cell construct a genuine transposition in
the actual outside pair stabilizer. -/
theorem cellSwap_mem_blockSlackTranspositions
    {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n}
    {i : Fin n} {a b : Bool} {p q : Fin n} (hpq : p ≠ q)
    (hp : p ∈ fourCell G x y i a b)
    (hq : q ∈ fourCell G x y i a b) :
    ∃ u : outsideStab G, u ∈ blockSlackTranspositions G x y i ∧
      (u : Equiv.Perm (Fin n)) = Equiv.swap p q := by
  have hout : Equiv.swap p q ∈ outsideStab G := by
    rw [mem_outsideStab_iff_preservesGroundOrbitBlocks]
    intro j
    exact groundOrbitRel_swap hp.1 hq.1
  let u : outsideStab G := ⟨Equiv.swap p q, hout⟩
  have hpair : u ∈ pairStab G x y := by
    exact ⟨row_rightAct_swap_of_eq (hp.2.1.trans hq.2.1.symm),
      row_rightAct_swap_of_eq (hp.2.2.trans hq.2.2.symm)⟩
  exact ⟨u, ⟨hpair, a, b, p, q, hpq, hp, hq, rfl⟩, rfl⟩

/-- Slack of a specified block is equivalent to the existence of an actual
within-cell swap in its outside pair stabilizer.  The reverse implication
recovers the four-cell witnesses from the transposition record. -/
theorem slackBlock_iff_exists_blockSlackTransposition
    (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n) (i : Fin n) :
    slackBlock G x y i ↔
      ∃ u : outsideStab G, u ∈ blockSlackTranspositions G x y i := by
  constructor
  · rintro ⟨a, b, p, q, hpq, hp, hq⟩
    obtain ⟨u, hu, -⟩ :=
      cellSwap_mem_blockSlackTranspositions hpq hp hq
    exact ⟨u, hu⟩
  · rintro ⟨u, -, a, b, p, q, hpq, hp, hq, -⟩
    exact ⟨a, b, p, q, hpq, hp, hq⟩

theorem blockSlackTranspositions_subset_slackTranspositions
    (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n) (i : Fin n) :
    blockSlackTranspositions G x y i ⊆ slackTranspositions G x y := by
  rintro u ⟨hu, a, b, p, q, hpq, hp, hq, huswap⟩
  exact ⟨hu, i, a, b, p, q, hpq, hp, hq, huswap⟩

/-- A sign map used in the rank-two quotient analysis.  Its domain is the
actual outside stabilizer, not an abstract block-preserver. -/
abbrev SignMap (G : Subgroup (Equiv.Perm (Fin n))) :=
  outsideStab G →* RankTwoBits

theorem mem_signKernel_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (χ : SignMap G)
    (hχker : χ.ker = G.subgroupOf (outsideStab G)) (u : outsideStab G) :
    χ u = 1 ↔ (u : Equiv.Perm (Fin n)) ∈ G := by
  rw [← MonoidHom.mem_ker, hχker]
  rfl

/-- Every pair-stabilizing permutation is a product of within-four-cell
transpositions. -/
theorem pairStab_le_closure_slackTranspositions
    (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n) :
    pairStab G x y ≤ Subgroup.closure (slackTranspositions G x y) := by
  intro u hu
  let ι : outsideStab G →* Equiv.Perm (Fin n) := (outsideStab G).subtype
  let S : Set (Equiv.Perm (Fin n)) := ι '' slackTranspositions G x y
  have hSswap : ∀ σ ∈ S, Equiv.Perm.IsSwap σ := by
    rintro σ ⟨v, ⟨-, i, a, b, p, q, hpq, hp, hq, hv⟩, rfl⟩
    change (v : Equiv.Perm (Fin n)).IsSwap
    rw [hv]
    exact ⟨p, q, hpq, rfl⟩
  have horbit : ∀ j, (u : Equiv.Perm (Fin n)) j ∈
      MulAction.orbit (Subgroup.closure S) j := by
    intro j
    by_cases hfix : (u : Equiv.Perm (Fin n)) j = j
    · rw [hfix]
      exact MulAction.mem_orbit_self j
    have hjblock :
        (u : Equiv.Perm (Fin n)) j ∈ groundOrbitBlock G j :=
      (mem_outsideStab_iff_preservesGroundOrbitBlocks G u).mp u.property j
    rcases hu with ⟨hux, huy⟩
    have hxval : x ((u : Equiv.Perm (Fin n)) j) = x j := by
      exact congrFun hux j
    have hyval : y ((u : Equiv.Perm (Fin n)) j) = y j := by
      exact congrFun huy j
    have hjcell : j ∈ fourCell G x y j (x j) (y j) :=
      ⟨groundOrbitRel_refl G j, rfl, rfl⟩
    have hucell : (u : Equiv.Perm (Fin n)) j ∈
        fourCell G x y j (x j) (y j) :=
      ⟨hjblock, hxval, hyval⟩
    obtain ⟨v, hv, hvcoe⟩ :=
      cellSwap_mem_blockSlackTranspositions (p := j)
        (q := (u : Equiv.Perm (Fin n)) j) (fun h => hfix h.symm) hjcell hucell
    have hvslack : v ∈ slackTranspositions G x y :=
      blockSlackTranspositions_subset_slackTranspositions G x y j hv
    have hswapmem : Equiv.swap j ((u : Equiv.Perm (Fin n)) j) ∈
        Subgroup.closure S := by
      apply Subgroup.subset_closure
      exact ⟨v, hvslack, hvcoe⟩
    exact ⟨⟨Equiv.swap j ((u : Equiv.Perm (Fin n)) j), hswapmem⟩,
      Equiv.swap_apply_left j ((u : Equiv.Perm (Fin n)) j)⟩
  have hraw : (u : Equiv.Perm (Fin n)) ∈ Subgroup.closure S := by
    rw [mem_closure_isSwap hSswap]
    exact ⟨Set.toFinite _, horbit⟩
  have hmap :
      (Subgroup.closure (slackTranspositions G x y)).map ι =
        Subgroup.closure S :=
    MonoidHom.map_closure ι _
  rw [← hmap] at hraw
  rcases hraw with ⟨v, hv, hvu⟩
  have : v = u := Subtype.ext hvu
  simpa [this] using hv

/-- Exact block-product decomposition of the pair stabilizer into its
within-four-cell transpositions. -/
theorem closure_slackTranspositions_eq_pairStab
    (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n) :
    Subgroup.closure (slackTranspositions G x y) = pairStab G x y := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    exact fun _ h => h.1
  · exact pairStab_le_closure_slackTranspositions G x y

/-- The sign images of genuine slack transpositions are contained in the
pair-stabilizer sign image.  Consequently their generated subgroup is
contained in the generated pair-stabilizer image. -/
theorem slackTransposition_image_generators_le
    (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n) (χ : SignMap G) :
    Subgroup.closure (χ '' slackTranspositions G x y) ≤
      Subgroup.closure (χ '' (pairStab G x y : Set (outsideStab G))) := by
  apply Subgroup.closure_mono
  rintro z ⟨u, ⟨hu, -⟩, rfl⟩
  exact ⟨u, hu, rfl⟩

/-- The substantive sign/slack image statement: for every explicit sign map,
the pair-stabilizer image is generated exactly by images of its genuine
within-four-cell slack transpositions. -/
theorem pairStab_image_generators_eq_slackTransposition_image_generators
    (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n) (χ : SignMap G) :
    Subgroup.closure (χ '' (pairStab G x y : Set (outsideStab G))) =
      Subgroup.closure (χ '' slackTranspositions G x y) := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro z ⟨u, hu, rfl⟩
    have huclosure : u ∈ Subgroup.closure (slackTranspositions G x y) := by
      rw [closure_slackTranspositions_eq_pairStab]
      exact hu
    have hmap : χ u ∈
        (Subgroup.closure (slackTranspositions G x y)).map χ :=
      ⟨u, huclosure, rfl⟩
    rwa [MonoidHom.map_closure] at hmap
  · exact slackTransposition_image_generators_le G x y χ

/-- With surjectivity and the kernel equality supplied separately, the ambient
sign range is all rank-two bits, while the pair-stabilizer has trivial sign
image exactly when it is contained in `G`. -/
theorem signMap_range_eq_top_and_pairStab_image_eq_bot_iff_le_G
    (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n) (χ : SignMap G)
    (hχsurj : Function.Surjective χ)
    (hχker : χ.ker = G.subgroupOf (outsideStab G)) :
    χ.range = ⊤ ∧
      ((pairStab G x y).map χ = ⊥ ↔
        ∀ u ∈ pairStab G x y, (u : Equiv.Perm (Fin n)) ∈ G) := by
  refine ⟨MonoidHom.range_eq_top.mpr hχsurj, ?_⟩
  constructor
  · intro himage u hu
    have hχu : χ u = 1 := by
      have : χ u ∈ (pairStab G x y).map χ := ⟨u, hu, rfl⟩
      rw [himage] at this
      simpa using this
    exact (mem_signKernel_iff G χ hχker u).mp hχu
  · intro hle
    apply le_antisymm
    · rintro z ⟨u, hu, rfl⟩
      have hχu := (mem_signKernel_iff G χ hχker u).mpr (hle u hu)
      simp [hχu]
    · exact bot_le

end PermGroupBoolean.Q2fpf
