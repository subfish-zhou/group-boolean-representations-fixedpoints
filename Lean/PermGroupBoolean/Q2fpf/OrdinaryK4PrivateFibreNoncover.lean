import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.WeightedThreeMixedKraft

open Set

namespace PermGroupBoolean.Q2fpf

/-- The six undirected edges of `K₄` on `Fin 4`. -/
inductive K4Edge : Type
  | e01 | e02 | e03 | e12 | e13 | e23
  deriving DecidableEq, Fintype, Repr

namespace K4Edge

/-- Endpoints of an undirected edge, encoded in increasing order. -/
def endpoints : K4Edge → Fin 4 × Fin 4
  | .e01 => (0, 1)
  | .e02 => (0, 2)
  | .e03 => (0, 3)
  | .e12 => (1, 2)
  | .e13 => (1, 3)
  | .e23 => (2, 3)

end K4Edge

/-- Index of the six ZZ owners inside `Fin 7`. -/
def edgeOwnerIndex : K4Edge → Fin 7
  | .e01 => 0
  | .e02 => 1
  | .e03 => 2
  | .e12 => 3
  | .e13 => 4
  | .e23 => 5

/-- Index of the mixed owner inside `Fin 7`. -/
def mixedOwnerIndex : Fin 7 := 6

section SetCard

variable {α ι : Type}
variable [Fintype α] [DecidableEq α]

/-- Finite cardinality of a set, via filtering `Finset.univ`. -/
noncomputable def cardSet (s : Set α) : ℕ := by
  classical
  exact (Finset.univ.filter fun x => x ∈ s).card

theorem cardSet_eq_filter_card (p : α → Prop) [DecidablePred p] :
    cardSet ({x : α | p x}) = (Finset.univ.filter p).card := by
  let q : α → Prop := p
  have hFilter :
      @Finset.filter α q (Classical.decPred q) (Finset.univ : Finset α) =
        Finset.univ.filter q := by
    simpa using
      (Finset.filter_congr_decidable
        (s := (Finset.univ : Finset α))
        (p := q)
        (h := Classical.decPred q))
  have hCard :
      (@Finset.filter α q (Classical.decPred q) (Finset.univ : Finset α)).card =
        (Finset.univ.filter q).card := congrArg Finset.card hFilter
  simpa [cardSet, q] using hCard

theorem cardSet_mono {s t : Set α} (h : s ⊆ t) :
    cardSet s ≤ cardSet t := by
  classical
  unfold cardSet
  exact Finset.card_le_card (by
    intro x hx
    simp at hx ⊢
    exact h hx)

theorem cardSet_union_le (s t : Set α) :
    cardSet (s ∪ t) ≤ cardSet s + cardSet t := by
  classical
  have hEq :
      (Finset.univ.filter (fun x => x ∈ s ∪ t)).card =
        ((Finset.univ.filter (fun x => x ∈ s)) ∪
          (Finset.univ.filter (fun x => x ∈ t))).card := by
    congr
    ext x
    simp [and_or_left]
  calc
    cardSet (s ∪ t)
        = ((Finset.univ.filter (fun x => x ∈ s)) ∪
            (Finset.univ.filter (fun x => x ∈ t))).card := by
              simpa [cardSet] using hEq
    _ ≤ (Finset.univ.filter (fun x => x ∈ s)).card +
          (Finset.univ.filter (fun x => x ∈ t)).card :=
        Finset.card_union_le _ _
    _ = cardSet s + cardSet t := by simp [cardSet]

theorem cardSet_pos_of_nonempty {s : Set α} (h : ∃ x, x ∈ s) :
    0 < cardSet s := by
  classical
  rcases h with ⟨x, hx⟩
  unfold cardSet
  have hmem : x ∈ Finset.univ.filter (fun y => y ∈ s) := by
    simp [hx]
  exact Finset.card_pos.mpr ⟨x, hmem⟩

theorem exists_mem_of_cardSet_pos {s : Set α} (h : 0 < cardSet s) :
    ∃ x, x ∈ s := by
  classical
  unfold cardSet at h
  rcases Finset.card_pos.mp h with ⟨x, hx⟩
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

theorem cardSet_split (a u : Set α) :
    cardSet a = cardSet (a ∩ u) + cardSet (a \ u) := by
  classical
  let A : Finset α := Finset.univ.filter (fun x => x ∈ a)
  have hA1 :
      A.filter (fun x => x ∈ u) = Finset.univ.filter (fun x => x ∈ a ∩ u) := by
    ext x
    simp [A, and_left_comm, and_assoc, and_comm]
  have hA2 :
      A.filter (fun x => x ∉ u) = Finset.univ.filter (fun x => x ∈ a \ u) := by
    ext x
    simp [A, and_left_comm, and_assoc, and_comm]
  calc
    cardSet a = A.card := by simp [A, cardSet]
    _ = (A.filter fun x => x ∈ u).card + (A.filter fun x => x ∉ u).card := by
          symm
          exact Finset.card_filter_add_card_filter_not (s := A) (p := fun x => x ∈ u)
    _ = cardSet (a ∩ u) + cardSet (a \ u) := by
          simp [cardSet, hA1, hA2]

theorem cardSet_eq_card_subtype (s : Set α) [Fintype {x : α // x ∈ s}] :
    cardSet s = Fintype.card {x : α // x ∈ s} := by
  classical
  unfold cardSet
  exact (Fintype.card_of_subtype
      (p := fun x : α => x ∈ s)
      (s := Finset.univ.filter fun x : α => x ∈ s)
      (H := by intro x; simp)).symm

theorem cardSet_univ :
    cardSet (Set.univ : Set α) = Fintype.card α := by
  classical
  simp [cardSet]

theorem cardSet_exists_le_sum
    [Fintype ι] [DecidableEq ι]
    (F : ι → Set α) :
    cardSet ({x : α | ∃ i : ι, x ∈ F i}) ≤
      ∑ i : ι, cardSet (F i) := by
  classical
  let U : Finset α := Finset.univ.filter fun x => ∃ i : ι, x ∈ F i
  let V : Finset α :=
    (Finset.univ : Finset ι).biUnion fun i => Finset.univ.filter fun x => x ∈ F i
  have hUV : U ⊆ V := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨i, by simp, by simpa using hi⟩
  have hCardUV : U.card ≤ V.card := Finset.card_le_card hUV
  have hCardV :
      V.card ≤ ∑ i : ι, (Finset.univ.filter fun x => x ∈ F i).card := by
    exact Finset.card_biUnion_le
  have hStart : cardSet ({x : α | ∃ i : ι, x ∈ F i}) = U.card := by
    simpa [U] using
      (cardSet_eq_filter_card (α := α) (p := fun x => ∃ i : ι, x ∈ F i))
  calc
    cardSet ({x : α | ∃ i : ι, x ∈ F i}) = U.card := hStart
    _ ≤ V.card := hCardUV
    _ ≤ ∑ i : ι, (Finset.univ.filter fun x => x ∈ F i).card := hCardV
    _ = ∑ i : ι, cardSet (F i) := by simp [cardSet]

end SetCard

section OrdinaryK4

variable {κ : Type} (O : κ → Type)
variable [Fintype κ] [DecidableEq κ]
variable [∀ k, Fintype (O k)] [∀ k, DecidableEq (O k)]

/-- Selection-space factors:
`inl` coordinates are explicitly ternary (`Fin 3`), `inr` coordinates are
arbitrary external factors. -/
def OrdinaryK4Factor : Sum (Fin 4) κ → Type
  | .inl _ => Fin 3
  | .inr k => O k

/-- The finite dependent product selection space. -/
abbrev OrdinaryK4Selection := ∀ i : Sum (Fin 4) κ, OrdinaryK4Factor O i

/-- The ternary `K₄` code coordinates. -/
abbrev OrdinaryK4Code := Fin 4 → Fin 3

/-- The external coordinates (outside of the four `K₄` slots). -/
abbrev OrdinaryK4Outside := ∀ k : κ, O k

/-- Finite cardinality of the outside factor. -/
noncomputable abbrev outsideCard : ℕ := Fintype.card (OrdinaryK4Outside O)

instance ordinaryK4FactorFintype (i : Sum (Fin 4) κ) :
    Fintype (OrdinaryK4Factor O i) := by
  cases i with
  | inl _ => exact (inferInstance : Fintype (Fin 3))
  | inr k => exact (inferInstance : Fintype (O k))

instance ordinaryK4FactorDecidableEq (i : Sum (Fin 4) κ) :
    DecidableEq (OrdinaryK4Factor O i) := by
  cases i with
  | inl _ => exact (inferInstance : DecidableEq (Fin 3))
  | inr k => exact (inferInstance : DecidableEq (O k))

instance ordinaryK4SelectionFintype : Fintype (OrdinaryK4Selection O) := by
  infer_instance

instance ordinaryK4SelectionDecidableEq : DecidableEq (OrdinaryK4Selection O) := by
  infer_instance

instance ordinaryK4CodeFintype : Fintype (OrdinaryK4Code) := by
  infer_instance

instance ordinaryK4CodeDecidableEq : DecidableEq (OrdinaryK4Code) := by
  infer_instance

instance ordinaryK4OutsideFintype : Fintype (OrdinaryK4Outside O) := by
  infer_instance

instance ordinaryK4OutsideDecidableEq : DecidableEq (OrdinaryK4Outside O) := by
  infer_instance

/-- Explicit ternary encoding on each `K₄` coordinate. -/
def k4Code (v : Fin 4) : OrdinaryK4Factor O (.inl v) ≃ Fin 3 := Equiv.refl _

/-- Product decomposition of the selection space into code and outside parts. -/
def selectionEquivCodeOutside :
    OrdinaryK4Selection O ≃ OrdinaryK4Code × OrdinaryK4Outside O where
  toFun x :=
    (fun v => (k4Code O v) (x (.inl v)),
      fun k => x (.inr k))
  invFun y :=
    fun i =>
      match i with
      | .inl v => (k4Code O v).symm (y.1 v)
      | .inr k => y.2 k
  left_inv x := by
    funext i
    cases i with
    | inl _ => rfl
    | inr _ => rfl
  right_inv y := by
    rcases y with ⟨c, o⟩
    apply Prod.ext <;> funext u
    · rfl
    · rfl

/-- One singleton pin-cylinder with explicit lower-cardinality assumption. -/
structure SingletonPin where
  coord : Sum (Fin 4) κ
  value : OrdinaryK4Factor O coord
  card_ge_three : 3 ≤ Fintype.card (OrdinaryK4Factor O coord)

/-- Equality shadow attached to one `K₄` edge. -/
def equalityShadow (e : K4Edge) : Set (OrdinaryK4Selection O) := fun x =>
  let p := K4Edge.endpoints e
  (k4Code O p.1) (x (.inl p.1)) = (k4Code O p.2) (x (.inl p.2))

/-- Equality shadow on the pure code space. -/
def codeEqualityShadow (e : K4Edge) : Set (OrdinaryK4Code) := fun c =>
  let p := K4Edge.endpoints e
  c p.1 = c p.2

@[simp] theorem mem_codeEqualityShadow_iff (c : OrdinaryK4Code) (e : K4Edge) :
    c ∈ codeEqualityShadow e ↔ c (K4Edge.endpoints e).1 = c (K4Edge.endpoints e).2 := by
  rfl

/-- Named six-point private-fibre schema for one edge:
this edge-shadow holds, all other five shadows fail. -/
def edgePrivateFibre : K4Edge → Set (OrdinaryK4Selection O)
  | .e01 => fun x =>
      (k4Code O 0) (x (.inl 0)) = (k4Code O 1) (x (.inl 1)) ∧
      (k4Code O 0) (x (.inl 0)) ≠ (k4Code O 2) (x (.inl 2)) ∧
      (k4Code O 0) (x (.inl 0)) ≠ (k4Code O 3) (x (.inl 3)) ∧
      (k4Code O 2) (x (.inl 2)) ≠ (k4Code O 3) (x (.inl 3))
  | .e02 => fun x =>
      (k4Code O 0) (x (.inl 0)) = (k4Code O 2) (x (.inl 2)) ∧
      (k4Code O 0) (x (.inl 0)) ≠ (k4Code O 1) (x (.inl 1)) ∧
      (k4Code O 0) (x (.inl 0)) ≠ (k4Code O 3) (x (.inl 3)) ∧
      (k4Code O 1) (x (.inl 1)) ≠ (k4Code O 3) (x (.inl 3))
  | .e03 => fun x =>
      (k4Code O 0) (x (.inl 0)) = (k4Code O 3) (x (.inl 3)) ∧
      (k4Code O 0) (x (.inl 0)) ≠ (k4Code O 1) (x (.inl 1)) ∧
      (k4Code O 0) (x (.inl 0)) ≠ (k4Code O 2) (x (.inl 2)) ∧
      (k4Code O 1) (x (.inl 1)) ≠ (k4Code O 2) (x (.inl 2))
  | .e12 => fun x =>
      (k4Code O 1) (x (.inl 1)) = (k4Code O 2) (x (.inl 2)) ∧
      (k4Code O 1) (x (.inl 1)) ≠ (k4Code O 0) (x (.inl 0)) ∧
      (k4Code O 1) (x (.inl 1)) ≠ (k4Code O 3) (x (.inl 3)) ∧
      (k4Code O 0) (x (.inl 0)) ≠ (k4Code O 3) (x (.inl 3))
  | .e13 => fun x =>
      (k4Code O 1) (x (.inl 1)) = (k4Code O 3) (x (.inl 3)) ∧
      (k4Code O 1) (x (.inl 1)) ≠ (k4Code O 0) (x (.inl 0)) ∧
      (k4Code O 1) (x (.inl 1)) ≠ (k4Code O 2) (x (.inl 2)) ∧
      (k4Code O 0) (x (.inl 0)) ≠ (k4Code O 2) (x (.inl 2))
  | .e23 => fun x =>
      (k4Code O 2) (x (.inl 2)) = (k4Code O 3) (x (.inl 3)) ∧
      (k4Code O 2) (x (.inl 2)) ≠ (k4Code O 0) (x (.inl 0)) ∧
      (k4Code O 2) (x (.inl 2)) ≠ (k4Code O 1) (x (.inl 1)) ∧
      (k4Code O 0) (x (.inl 0)) ≠ (k4Code O 1) (x (.inl 1))

/-- Code-level private fibre schema. -/
def codeEdgePrivateFibre : K4Edge → Set (OrdinaryK4Code)
  | .e01 => fun c =>
      c 0 = c 1 ∧ c 0 ≠ c 2 ∧ c 0 ≠ c 3 ∧ c 2 ≠ c 3
  | .e02 => fun c =>
      c 0 = c 2 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 3 ∧ c 1 ≠ c 3
  | .e03 => fun c =>
      c 0 = c 3 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 2 ∧ c 1 ≠ c 2
  | .e12 => fun c =>
      c 1 = c 2 ∧ c 1 ≠ c 0 ∧ c 1 ≠ c 3 ∧ c 0 ≠ c 3
  | .e13 => fun c =>
      c 1 = c 3 ∧ c 1 ≠ c 0 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2
  | .e23 => fun c =>
      c 2 = c 3 ∧ c 2 ≠ c 0 ∧ c 2 ≠ c 1 ∧ c 0 ≠ c 1

private noncomputable instance decidablePredEdgePrivateFibre (e : K4Edge) :
    DecidablePred (fun x : OrdinaryK4Selection O => x ∈ edgePrivateFibre O e) := by
  classical
  intro x
  infer_instance

private instance decidablePredCodeEdgePrivateFibre (e : K4Edge) :
    DecidablePred (fun c : OrdinaryK4Code => c ∈ codeEdgePrivateFibre e) := by
  cases e
  · intro c
    change Decidable (c 0 = c 1 ∧ c 0 ≠ c 2 ∧ c 0 ≠ c 3 ∧ c 2 ≠ c 3)
    infer_instance
  · intro c
    change Decidable (c 0 = c 2 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 3 ∧ c 1 ≠ c 3)
    infer_instance
  · intro c
    change Decidable (c 0 = c 3 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 2 ∧ c 1 ≠ c 2)
    infer_instance
  · intro c
    change Decidable (c 1 = c 2 ∧ c 1 ≠ c 0 ∧ c 1 ≠ c 3 ∧ c 0 ≠ c 3)
    infer_instance
  · intro c
    change Decidable (c 1 = c 3 ∧ c 1 ≠ c 0 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2)
    infer_instance
  · intro c
    change Decidable (c 2 = c 3 ∧ c 2 ≠ c 0 ∧ c 2 ≠ c 1 ∧ c 0 ≠ c 1)
    infer_instance

/-- Union of all edge-private fibres. -/
def privateRegion : Set (OrdinaryK4Selection O) := fun x =>
  ∃ e : K4Edge, x ∈ edgePrivateFibre O e

/-- Singleton cylinder event from a pin certificate. -/
def pinCylinder (p : SingletonPin O) : Set (OrdinaryK4Selection O) := fun x =>
  x p.coord = p.value

@[simp] theorem mem_edgePrivateFibre_iff_mem_codeEdgePrivateFibre
    (x : OrdinaryK4Selection O) (e : K4Edge) :
    x ∈ edgePrivateFibre O e ↔
      (selectionEquivCodeOutside (O := O) x).1 ∈ codeEdgePrivateFibre e := by
  cases e <;> constructor <;> intro hx <;>
    simpa [edgePrivateFibre, codeEdgePrivateFibre, selectionEquivCodeOutside, k4Code] using hx

private theorem edgePrivateFibre_subset_shadow
    (e : K4Edge) (x : OrdinaryK4Selection O) :
    x ∈ edgePrivateFibre O e → x ∈ equalityShadow O e := by
  cases e <;> intro hx <;>
    simpa [edgePrivateFibre, equalityShadow, K4Edge.endpoints, k4Code] using hx.1

private theorem edgePrivateFibre_not_shadow_of_ne
    {e e' : K4Edge} (hne : e' ≠ e)
    {x : OrdinaryK4Selection O}
    (hx : x ∈ edgePrivateFibre O e) :
    x ∉ equalityShadow O e' := by
  have hxCode :
      (selectionEquivCodeOutside (O := O) x).1 ∈ codeEdgePrivateFibre e :=
    (mem_edgePrivateFibre_iff_mem_codeEdgePrivateFibre (O := O) x e).1 hx
  intro hShadow
  have hCodeShadow :
      (selectionEquivCodeOutside (O := O) x).1 ∈ codeEqualityShadow e' := by
    simpa [equalityShadow, codeEqualityShadow, selectionEquivCodeOutside, k4Code, K4Edge.endpoints]
      using hShadow
  have hCodeNo :
      (selectionEquivCodeOutside (O := O) x).1 ∉ codeEqualityShadow e' := by
    have hNo :
        ∀ c : OrdinaryK4Code,
          c ∈ codeEdgePrivateFibre e → c ∉ codeEqualityShadow e' := by
      cases e with
      | e01 =>
          cases e' with
          | e01 => cases hne rfl
          | e02 =>
              intro c hc hEq
              have hc0 : c 0 = c 1 ∧ c 0 ≠ c 2 ∧ c 0 ≠ c 3 ∧ c 2 ≠ c 3 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 0 = c 2 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              exact hc0.2.1 hEq0
          | e03 =>
              intro c hc hEq
              have hc0 : c 0 = c 1 ∧ c 0 ≠ c 2 ∧ c 0 ≠ c 3 ∧ c 2 ≠ c 3 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 0 = c 3 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              exact hc0.2.2.1 hEq0
          | e12 =>
              intro c hc hEq
              have hc0 : c 0 = c 1 ∧ c 0 ≠ c 2 ∧ c 0 ≠ c 3 ∧ c 2 ≠ c 3 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 1 = c 2 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              have h02 : c 0 = c 2 := by
                calc
                  c 0 = c 1 := hc0.1
                  _ = c 2 := hEq0
              exact hc0.2.1 h02
          | e13 =>
              intro c hc hEq
              have hc0 : c 0 = c 1 ∧ c 0 ≠ c 2 ∧ c 0 ≠ c 3 ∧ c 2 ≠ c 3 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 1 = c 3 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              have h03 : c 0 = c 3 := by
                calc
                  c 0 = c 1 := hc0.1
                  _ = c 3 := hEq0
              exact hc0.2.2.1 h03
          | e23 =>
              intro c hc hEq
              have hc0 : c 0 = c 1 ∧ c 0 ≠ c 2 ∧ c 0 ≠ c 3 ∧ c 2 ≠ c 3 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 2 = c 3 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              exact hc0.2.2.2 hEq0
      | e02 =>
          cases e' with
          | e01 =>
              intro c hc hEq
              have hc0 : c 0 = c 2 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 3 ∧ c 1 ≠ c 3 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 0 = c 1 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              exact hc0.2.1 hEq0
          | e02 => cases hne rfl
          | e03 =>
              intro c hc hEq
              have hc0 : c 0 = c 2 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 3 ∧ c 1 ≠ c 3 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 0 = c 3 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              exact hc0.2.2.1 hEq0
          | e12 =>
              intro c hc hEq
              have hc0 : c 0 = c 2 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 3 ∧ c 1 ≠ c 3 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 1 = c 2 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              have h01 : c 0 = c 1 := by
                calc
                  c 0 = c 2 := hc0.1
                  _ = c 1 := hEq0.symm
              exact hc0.2.1 h01
          | e13 =>
              intro c hc hEq
              have hc0 : c 0 = c 2 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 3 ∧ c 1 ≠ c 3 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 1 = c 3 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              exact hc0.2.2.2 hEq0
          | e23 =>
              intro c hc hEq
              have hc0 : c 0 = c 2 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 3 ∧ c 1 ≠ c 3 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 2 = c 3 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              have h03 : c 0 = c 3 := by
                calc
                  c 0 = c 2 := hc0.1
                  _ = c 3 := hEq0
              exact hc0.2.2.1 h03
      | e03 =>
          cases e' with
          | e01 =>
              intro c hc hEq
              have hc0 : c 0 = c 3 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 2 ∧ c 1 ≠ c 2 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 0 = c 1 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              exact hc0.2.1 hEq0
          | e02 =>
              intro c hc hEq
              have hc0 : c 0 = c 3 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 2 ∧ c 1 ≠ c 2 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 0 = c 2 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              exact hc0.2.2.1 hEq0
          | e03 => cases hne rfl
          | e12 =>
              intro c hc hEq
              have hc0 : c 0 = c 3 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 2 ∧ c 1 ≠ c 2 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 1 = c 2 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              exact hc0.2.2.2 hEq0
          | e13 =>
              intro c hc hEq
              have hc0 : c 0 = c 3 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 2 ∧ c 1 ≠ c 2 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 1 = c 3 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              have h01 : c 0 = c 1 := by
                calc
                  c 0 = c 3 := hc0.1
                  _ = c 1 := hEq0.symm
              exact hc0.2.1 h01
          | e23 =>
              intro c hc hEq
              have hc0 : c 0 = c 3 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 2 ∧ c 1 ≠ c 2 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 2 = c 3 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              have h02 : c 0 = c 2 := by
                calc
                  c 0 = c 3 := hc0.1
                  _ = c 2 := hEq0.symm
              exact hc0.2.2.1 h02
      | e12 =>
          cases e' with
          | e01 =>
              intro c hc hEq
              have hc0 : c 1 = c 2 ∧ c 1 ≠ c 0 ∧ c 1 ≠ c 3 ∧ c 0 ≠ c 3 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 0 = c 1 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              exact hc0.2.1 hEq0.symm
          | e02 =>
              intro c hc hEq
              have hc0 : c 1 = c 2 ∧ c 1 ≠ c 0 ∧ c 1 ≠ c 3 ∧ c 0 ≠ c 3 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 0 = c 2 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              have h10 : c 1 = c 0 := by
                calc
                  c 1 = c 2 := hc0.1
                  _ = c 0 := hEq0.symm
              exact hc0.2.1 h10
          | e03 =>
              intro c hc hEq
              have hc0 : c 1 = c 2 ∧ c 1 ≠ c 0 ∧ c 1 ≠ c 3 ∧ c 0 ≠ c 3 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 0 = c 3 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              exact hc0.2.2.2 hEq0
          | e12 => cases hne rfl
          | e13 =>
              intro c hc hEq
              have hc0 : c 1 = c 2 ∧ c 1 ≠ c 0 ∧ c 1 ≠ c 3 ∧ c 0 ≠ c 3 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 1 = c 3 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              exact hc0.2.2.1 hEq0
          | e23 =>
              intro c hc hEq
              have hc0 : c 1 = c 2 ∧ c 1 ≠ c 0 ∧ c 1 ≠ c 3 ∧ c 0 ≠ c 3 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 2 = c 3 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              have h13 : c 1 = c 3 := by
                calc
                  c 1 = c 2 := hc0.1
                  _ = c 3 := hEq0
              exact hc0.2.2.1 h13
      | e13 =>
          cases e' with
          | e01 =>
              intro c hc hEq
              have hc0 : c 1 = c 3 ∧ c 1 ≠ c 0 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 0 = c 1 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              exact hc0.2.1 hEq0.symm
          | e02 =>
              intro c hc hEq
              have hc0 : c 1 = c 3 ∧ c 1 ≠ c 0 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 0 = c 2 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              exact hc0.2.2.2 hEq0
          | e03 =>
              intro c hc hEq
              have hc0 : c 1 = c 3 ∧ c 1 ≠ c 0 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 0 = c 3 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              have h10 : c 1 = c 0 := by
                calc
                  c 1 = c 3 := hc0.1
                  _ = c 0 := hEq0.symm
              exact hc0.2.1 h10
          | e12 =>
              intro c hc hEq
              have hc0 : c 1 = c 3 ∧ c 1 ≠ c 0 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 1 = c 2 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              exact hc0.2.2.1 hEq0
          | e13 => cases hne rfl
          | e23 =>
              intro c hc hEq
              have hc0 : c 1 = c 3 ∧ c 1 ≠ c 0 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 2 = c 3 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              have h12 : c 1 = c 2 := by
                calc
                  c 1 = c 3 := hc0.1
                  _ = c 2 := hEq0.symm
              exact hc0.2.2.1 h12
      | e23 =>
          cases e' with
          | e01 =>
              intro c hc hEq
              have hc0 : c 2 = c 3 ∧ c 2 ≠ c 0 ∧ c 2 ≠ c 1 ∧ c 0 ≠ c 1 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 0 = c 1 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              exact hc0.2.2.2 hEq0
          | e02 =>
              intro c hc hEq
              have hc0 : c 2 = c 3 ∧ c 2 ≠ c 0 ∧ c 2 ≠ c 1 ∧ c 0 ≠ c 1 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 0 = c 2 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              exact hc0.2.1 hEq0.symm
          | e03 =>
              intro c hc hEq
              have hc0 : c 2 = c 3 ∧ c 2 ≠ c 0 ∧ c 2 ≠ c 1 ∧ c 0 ≠ c 1 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 0 = c 3 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              have h20 : c 2 = c 0 := by
                calc
                  c 2 = c 3 := hc0.1
                  _ = c 0 := hEq0.symm
              exact hc0.2.1 h20
          | e12 =>
              intro c hc hEq
              have hc0 : c 2 = c 3 ∧ c 2 ≠ c 0 ∧ c 2 ≠ c 1 ∧ c 0 ≠ c 1 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 1 = c 2 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              exact hc0.2.2.1 hEq0.symm
          | e13 =>
              intro c hc hEq
              have hc0 : c 2 = c 3 ∧ c 2 ≠ c 0 ∧ c 2 ≠ c 1 ∧ c 0 ≠ c 1 := by
                simpa [codeEdgePrivateFibre] using hc
              have hEq0 : c 1 = c 3 := by
                simpa [codeEqualityShadow, K4Edge.endpoints] using hEq
              have h21 : c 2 = c 1 := by
                calc
                  c 2 = c 3 := hc0.1
                  _ = c 1 := hEq0.symm
              exact hc0.2.2.1 h21
          | e23 => cases hne rfl
    exact hNo _ hxCode
  exact hCodeNo hCodeShadow

private theorem card_k4Edge : Fintype.card K4Edge = 6 := by
  decide

private theorem sum_six_outside :
    (∑ _e : K4Edge, (6 * outsideCard (O := O))) =
      36 * outsideCard (O := O) := by
  have h :
      (∑ _e : K4Edge, (6 * outsideCard (O := O))) =
        Fintype.card K4Edge * (6 * outsideCard (O := O)) := by
    simp
  rw [h, card_k4Edge]
  omega

/-- Each code-level private fibre has exactly six points. -/
theorem codeEdgePrivateFibre_card (e : K4Edge) :
    cardSet (codeEdgePrivateFibre e) = 6 := by
  cases e
  · have hBridge :
        cardSet (codeEdgePrivateFibre K4Edge.e01) =
          (Finset.univ.filter fun c : OrdinaryK4Code =>
            c 0 = c 1 ∧ c 0 ≠ c 2 ∧ c 0 ≠ c 3 ∧ c 2 ≠ c 3).card := by
      simpa [codeEdgePrivateFibre] using
        (cardSet_eq_filter_card (α := OrdinaryK4Code)
          (p := fun c : OrdinaryK4Code =>
            c 0 = c 1 ∧ c 0 ≠ c 2 ∧ c 0 ≠ c 3 ∧ c 2 ≠ c 3))
    rw [hBridge]
    decide
  · have hBridge :
        cardSet (codeEdgePrivateFibre K4Edge.e02) =
          (Finset.univ.filter fun c : OrdinaryK4Code =>
            c 0 = c 2 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 3 ∧ c 1 ≠ c 3).card := by
      simpa [codeEdgePrivateFibre] using
        (cardSet_eq_filter_card (α := OrdinaryK4Code)
          (p := fun c : OrdinaryK4Code =>
            c 0 = c 2 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 3 ∧ c 1 ≠ c 3))
    rw [hBridge]
    decide
  · have hBridge :
        cardSet (codeEdgePrivateFibre K4Edge.e03) =
          (Finset.univ.filter fun c : OrdinaryK4Code =>
            c 0 = c 3 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 2 ∧ c 1 ≠ c 2).card := by
      simpa [codeEdgePrivateFibre] using
        (cardSet_eq_filter_card (α := OrdinaryK4Code)
          (p := fun c : OrdinaryK4Code =>
            c 0 = c 3 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 2 ∧ c 1 ≠ c 2))
    rw [hBridge]
    decide
  · have hBridge :
        cardSet (codeEdgePrivateFibre K4Edge.e12) =
          (Finset.univ.filter fun c : OrdinaryK4Code =>
            c 1 = c 2 ∧ c 1 ≠ c 0 ∧ c 1 ≠ c 3 ∧ c 0 ≠ c 3).card := by
      simpa [codeEdgePrivateFibre] using
        (cardSet_eq_filter_card (α := OrdinaryK4Code)
          (p := fun c : OrdinaryK4Code =>
            c 1 = c 2 ∧ c 1 ≠ c 0 ∧ c 1 ≠ c 3 ∧ c 0 ≠ c 3))
    rw [hBridge]
    decide
  · have hBridge :
        cardSet (codeEdgePrivateFibre K4Edge.e13) =
          (Finset.univ.filter fun c : OrdinaryK4Code =>
            c 1 = c 3 ∧ c 1 ≠ c 0 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2).card := by
      simpa [codeEdgePrivateFibre] using
        (cardSet_eq_filter_card (α := OrdinaryK4Code)
          (p := fun c : OrdinaryK4Code =>
            c 1 = c 3 ∧ c 1 ≠ c 0 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2))
    rw [hBridge]
    decide
  · have hBridge :
        cardSet (codeEdgePrivateFibre K4Edge.e23) =
          (Finset.univ.filter fun c : OrdinaryK4Code =>
            c 2 = c 3 ∧ c 2 ≠ c 0 ∧ c 2 ≠ c 1 ∧ c 0 ≠ c 1).card := by
      simpa [codeEdgePrivateFibre] using
        (cardSet_eq_filter_card (α := OrdinaryK4Code)
          (p := fun c : OrdinaryK4Code =>
            c 2 = c 3 ∧ c 2 ≠ c 0 ∧ c 2 ≠ c 1 ∧ c 0 ≠ c 1))
    rw [hBridge]
    decide

private theorem codePin_third_on_codeEdgePrivateFibre
    (e : K4Edge) (v : Fin 4) (a : Fin 3) :
    3 * cardSet (codeEdgePrivateFibre e ∩ {c | c v = a}) ≤
      cardSet (codeEdgePrivateFibre e) := by
  change 3 * cardSet ({c : OrdinaryK4Code | c ∈ codeEdgePrivateFibre e ∩ {c | c v = a}}) ≤
      cardSet ({c : OrdinaryK4Code | c ∈ codeEdgePrivateFibre e})
  rw [cardSet_eq_filter_card (α := OrdinaryK4Code)
    (p := fun c : OrdinaryK4Code => c ∈ codeEdgePrivateFibre e ∩ {c | c v = a})]
  rw [cardSet_eq_filter_card (α := OrdinaryK4Code)
    (p := fun c : OrdinaryK4Code => c ∈ codeEdgePrivateFibre e)]
  have hDec :
      ∀ e : K4Edge, ∀ v : Fin 4, ∀ a : Fin 3,
        3 * (Finset.univ.filter fun c : OrdinaryK4Code =>
          c ∈ codeEdgePrivateFibre e ∩ {c | c v = a}).card ≤
            (Finset.univ.filter fun c : OrdinaryK4Code =>
              c ∈ codeEdgePrivateFibre e).card := by
    intro e
    cases e <;> decide
  exact hDec e v a

private def subtypeProdLeftEquiv {A B : Type}
    (s : Set A) [DecidablePred s] :
    {p : A × B // p.1 ∈ s} ≃ ({a : A // a ∈ s} × B) where
  toFun p := (⟨p.1.1, p.2⟩, p.1.2)
  invFun q := ⟨(q.1.1, q.2), q.1.2⟩
  left_inv p := by cases p; rfl
  right_inv q := by cases q; rfl

private theorem card_subtype_prod_left {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (s : Set A) [DecidablePred s]
    [Fintype {a : A // a ∈ s}] [Fintype {p : A × B // p.1 ∈ s}] :
    Fintype.card {p : A × B // p.1 ∈ s} =
      Fintype.card {a : A // a ∈ s} * Fintype.card B := by
  classical
  calc
    Fintype.card {p : A × B // p.1 ∈ s}
        = Fintype.card ({a : A // a ∈ s} × B) :=
          Fintype.card_congr (subtypeProdLeftEquiv s)
    _ = Fintype.card {a : A // a ∈ s} * Fintype.card B := by
          simp

private def subtypeProdBothEquiv {A B : Type}
    (s : Set A) (t : Set B) [DecidablePred s] [DecidablePred t] :
    {p : A × B // p.1 ∈ s ∧ p.2 ∈ t} ≃
      ({a : A // a ∈ s} × {b : B // b ∈ t}) where
  toFun p := (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
  invFun q := ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩⟩
  left_inv p := by cases p; rfl
  right_inv q := by cases q; rfl

private theorem card_subtype_prod_both {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (s : Set A) (t : Set B) [DecidablePred s] [DecidablePred t]
    [Fintype {a : A // a ∈ s}] [Fintype {b : B // b ∈ t}]
    [Fintype {p : A × B // p.1 ∈ s ∧ p.2 ∈ t}] :
    Fintype.card {p : A × B // p.1 ∈ s ∧ p.2 ∈ t} =
      Fintype.card {a : A // a ∈ s} * Fintype.card {b : B // b ∈ t} := by
  classical
  calc
    Fintype.card {p : A × B // p.1 ∈ s ∧ p.2 ∈ t}
        = Fintype.card ({a : A // a ∈ s} × {b : B // b ∈ t}) :=
          Fintype.card_congr (subtypeProdBothEquiv s t)
    _ = Fintype.card {a : A // a ∈ s} * Fintype.card {b : B // b ∈ t} := by
          simp

private theorem edgePrivateFibre_card_eq_code_mul_outside (e : K4Edge) :
    cardSet (edgePrivateFibre O e) =
      cardSet (codeEdgePrivateFibre e) * outsideCard (O := O) := by
  classical
  letI : Fintype {x : OrdinaryK4Selection O // x ∈ edgePrivateFibre O e} := Fintype.ofFinite _
  letI : Fintype {c : OrdinaryK4Code // c ∈ codeEdgePrivateFibre e} := Fintype.ofFinite _
  letI :
      Fintype
        {p : OrdinaryK4Code × OrdinaryK4Outside O //
          p.1 ∈ codeEdgePrivateFibre e} := Fintype.ofFinite _
  let eSub :
      {x : OrdinaryK4Selection O // x ∈ edgePrivateFibre O e} ≃
        {p : OrdinaryK4Code × OrdinaryK4Outside O //
          p.1 ∈ codeEdgePrivateFibre e} :=
    { toFun := fun x =>
        ⟨selectionEquivCodeOutside (O := O) x.1,
          (mem_edgePrivateFibre_iff_mem_codeEdgePrivateFibre
            (O := O) x.1 e).1 x.2⟩
      invFun := fun y =>
        ⟨(selectionEquivCodeOutside (O := O)).symm y.1,
          (mem_edgePrivateFibre_iff_mem_codeEdgePrivateFibre
            (O := O) ((selectionEquivCodeOutside (O := O)).symm y.1) e).2 y.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        ext i
        cases i <;> rfl
      right_inv := by
        intro y
        apply Subtype.ext
        rfl }
  calc
    cardSet (edgePrivateFibre O e)
        = Fintype.card {x : OrdinaryK4Selection O // x ∈ edgePrivateFibre O e} :=
          cardSet_eq_card_subtype (edgePrivateFibre O e)
    _ = Fintype.card
          {p : OrdinaryK4Code × OrdinaryK4Outside O //
            p.1 ∈ codeEdgePrivateFibre e} := Fintype.card_congr eSub
    _ = Fintype.card {c : OrdinaryK4Code // c ∈ codeEdgePrivateFibre e} *
          Fintype.card (OrdinaryK4Outside O) :=
          card_subtype_prod_left (s := codeEdgePrivateFibre e)
    _ = cardSet (codeEdgePrivateFibre e) * outsideCard (O := O) := by
          have hCode :
              cardSet (codeEdgePrivateFibre e) =
                Fintype.card {c : OrdinaryK4Code // c ∈ codeEdgePrivateFibre e} :=
            cardSet_eq_card_subtype (codeEdgePrivateFibre e)
          rw [hCode]

/-- Each edge private fibre in the full selection space has cardinal
`6 * outsideCard`. -/
theorem edgePrivateFibre_card (e : K4Edge) :
    cardSet (edgePrivateFibre O e) = 6 * outsideCard (O := O) := by
  calc
    cardSet (edgePrivateFibre O e)
        = cardSet (codeEdgePrivateFibre e) * outsideCard (O := O) :=
          edgePrivateFibre_card_eq_code_mul_outside (O := O) e
    _ = 6 * outsideCard (O := O) := by simp [codeEdgePrivateFibre_card]

/-- Nonemptiness of every edge private fibre whenever the outside factor is
nonempty. -/
theorem edgePrivateFibre_nonempty_of_outside_nonempty
    (hOutside : Nonempty (OrdinaryK4Outside O))
    (e : K4Edge) :
    ∃ x : OrdinaryK4Selection O, x ∈ edgePrivateFibre O e := by
  have hOutPos : 0 < outsideCard (O := O) :=
    Fintype.card_pos_iff.mpr hOutside
  have hCardPos : 0 < cardSet (edgePrivateFibre O e) := by
    rw [edgePrivateFibre_card (O := O) e]
    omega
  exact exists_mem_of_cardSet_pos hCardPos

private abbrev OutsideDrop (k : κ) :=
  (j : {j : κ // j ≠ k}) → O j.1

private def outsidePinnedEquivDrop (k : κ) (a : O k) :
    {o : OrdinaryK4Outside O // o ∈ ({o : OrdinaryK4Outside O | o k = a} :
      Set (OrdinaryK4Outside O))} ≃
      OutsideDrop (O := O) k where
  toFun o j := o.1 j.1
  invFun f :=
    ⟨(fun j => by
      by_cases hj : j = k
      · subst hj
        exact a
      · exact f ⟨j, hj⟩),
      by simp⟩
  left_inv o := by
    apply Subtype.ext
    funext j
    by_cases hj : j = k
    · subst hj
      simpa using o.2.symm
    · simp [hj]
  right_inv f := by
    funext j
    have hj : (j : κ) ≠ k := j.2
    simp [hj]

private theorem outsideCard_eq_factor_mul_pinnedCard (k : κ) (a : O k) :
    outsideCard (O := O) =
      Fintype.card (O k) * cardSet ({o : OrdinaryK4Outside O | o k = a}) := by
  classical
  have hPin :
      cardSet ({o : OrdinaryK4Outside O | o k = a}) =
        Fintype.card (OutsideDrop (O := O) k) := by
    calc
      cardSet ({o : OrdinaryK4Outside O | o k = a})
          = Fintype.card {o : OrdinaryK4Outside O //
              o ∈ ({o : OrdinaryK4Outside O | o k = a} : Set (OrdinaryK4Outside O))} :=
            cardSet_eq_card_subtype ({o : OrdinaryK4Outside O | o k = a})
      _ = Fintype.card (OutsideDrop (O := O) k) :=
            Fintype.card_congr (outsidePinnedEquivDrop (O := O) k a)
  have hSplit :
      outsideCard (O := O) =
        Fintype.card (O k) * Fintype.card (OutsideDrop (O := O) k) := by
    simpa [outsideCard] using
      (Fintype.card_congr (Equiv.piSplitAt k (fun j : κ => O j)))
  calc
    outsideCard (O := O)
        = Fintype.card (O k) * Fintype.card (OutsideDrop (O := O) k) := hSplit
    _ = Fintype.card (O k) * cardSet ({o : OrdinaryK4Outside O | o k = a}) := by
          rw [hPin]

private theorem three_mul_outsidePinnedCard_le_outsideCard
    (k : κ) (a : O k)
    (hThree : 3 ≤ Fintype.card (O k)) :
    3 * cardSet ({o : OrdinaryK4Outside O | o k = a}) ≤ outsideCard (O := O) := by
  have hEq := outsideCard_eq_factor_mul_pinnedCard (O := O) k a
  calc
    3 * cardSet ({o : OrdinaryK4Outside O | o k = a})
        ≤ Fintype.card (O k) * cardSet ({o : OrdinaryK4Outside O | o k = a}) :=
          Nat.mul_le_mul_right _ hThree
    _ = outsideCard (O := O) := by simpa [Nat.mul_comm] using hEq.symm

private theorem edgePrivateFibre_inter_inlPin_card
    (e : K4Edge) (v : Fin 4) (a : Fin 3) :
    cardSet (edgePrivateFibre O e ∩ {x : OrdinaryK4Selection O |
      (k4Code O v) (x (.inl v)) = a}) =
      cardSet (codeEdgePrivateFibre e ∩ {c : OrdinaryK4Code | c v = a}) *
        outsideCard (O := O) := by
  classical
  letI :
      Fintype
        {x : OrdinaryK4Selection O //
          x ∈ edgePrivateFibre O e ∩
            {x : OrdinaryK4Selection O | (k4Code O v) (x (.inl v)) = a}} := Fintype.ofFinite _
  letI :
      Fintype
        {c : OrdinaryK4Code // c ∈ codeEdgePrivateFibre e ∩ {c : OrdinaryK4Code | c v = a}} :=
    Fintype.ofFinite _
  letI :
      Fintype
        {p : OrdinaryK4Code × OrdinaryK4Outside O //
          p.1 ∈ codeEdgePrivateFibre e ∩
            {c : OrdinaryK4Code | c v = a}} := Fintype.ofFinite _
  let eSub :
      {x : OrdinaryK4Selection O //
        x ∈ edgePrivateFibre O e ∩
          {x : OrdinaryK4Selection O | (k4Code O v) (x (.inl v)) = a}} ≃
        {p : OrdinaryK4Code × OrdinaryK4Outside O //
          p.1 ∈ codeEdgePrivateFibre e ∩
            {c : OrdinaryK4Code | c v = a}} :=
    { toFun := fun x =>
        ⟨selectionEquivCodeOutside (O := O) x.1, by
          rcases x.2 with ⟨hxPriv, hxPin⟩
          refine ⟨?_, ?_⟩
          · exact (mem_edgePrivateFibre_iff_mem_codeEdgePrivateFibre
              (O := O) x.1 e).1 hxPriv
          · simpa [selectionEquivCodeOutside, k4Code] using hxPin⟩
      invFun := fun y =>
        ⟨(selectionEquivCodeOutside (O := O)).symm y.1, by
          refine ⟨?_, ?_⟩
          · exact (mem_edgePrivateFibre_iff_mem_codeEdgePrivateFibre
              (O := O) ((selectionEquivCodeOutside (O := O)).symm y.1) e).2 y.2.1
          · simpa [selectionEquivCodeOutside, k4Code] using y.2.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        ext i
        cases i <;> rfl
      right_inv := by
        intro y
        apply Subtype.ext
        rfl }
  calc
    cardSet (edgePrivateFibre O e ∩
        {x : OrdinaryK4Selection O | (k4Code O v) (x (.inl v)) = a})
        = Fintype.card {x : OrdinaryK4Selection O //
            x ∈ edgePrivateFibre O e ∩
              {x : OrdinaryK4Selection O | (k4Code O v) (x (.inl v)) = a}} :=
          cardSet_eq_card_subtype _
    _ = Fintype.card
          {p : OrdinaryK4Code × OrdinaryK4Outside O //
            p.1 ∈ codeEdgePrivateFibre e ∩
              {c : OrdinaryK4Code | c v = a}} :=
          Fintype.card_congr eSub
    _ = Fintype.card {c : OrdinaryK4Code //
            c ∈ codeEdgePrivateFibre e ∩ {c : OrdinaryK4Code | c v = a}} *
          Fintype.card (OrdinaryK4Outside O) :=
          card_subtype_prod_left
            (s := codeEdgePrivateFibre e ∩ {c : OrdinaryK4Code | c v = a})
    _ = cardSet (codeEdgePrivateFibre e ∩ {c : OrdinaryK4Code | c v = a}) *
          outsideCard (O := O) := by
          have hCode :
              cardSet (codeEdgePrivateFibre e ∩ {c : OrdinaryK4Code | c v = a}) =
                Fintype.card {c : OrdinaryK4Code //
                  c ∈ codeEdgePrivateFibre e ∩ {c : OrdinaryK4Code | c v = a}} :=
            cardSet_eq_card_subtype (codeEdgePrivateFibre e ∩ {c : OrdinaryK4Code | c v = a})
          rw [hCode]

private theorem edgePrivateFibre_inter_inrPin_card
    (e : K4Edge) (k : κ) (a : O k) :
    cardSet (edgePrivateFibre O e ∩ {x : OrdinaryK4Selection O | x (.inr k) = a}) =
      cardSet (codeEdgePrivateFibre e) *
        cardSet ({o : OrdinaryK4Outside O | o k = a}) := by
  classical
  letI :
      Fintype
        {x : OrdinaryK4Selection O //
          x ∈ edgePrivateFibre O e ∩ {x : OrdinaryK4Selection O | x (.inr k) = a}} :=
    Fintype.ofFinite _
  letI : Fintype {c : OrdinaryK4Code // c ∈ codeEdgePrivateFibre e} := Fintype.ofFinite _
  letI :
      Fintype
        {p : OrdinaryK4Code × OrdinaryK4Outside O //
          p.1 ∈ codeEdgePrivateFibre e ∧
            p.2 ∈ ({o : OrdinaryK4Outside O | o k = a} : Set (OrdinaryK4Outside O))} :=
    Fintype.ofFinite _
  let eSub :
      {x : OrdinaryK4Selection O //
        x ∈ edgePrivateFibre O e ∩ {x : OrdinaryK4Selection O | x (.inr k) = a}} ≃
        {p : OrdinaryK4Code × OrdinaryK4Outside O //
          p.1 ∈ codeEdgePrivateFibre e ∧
            p.2 ∈ ({o : OrdinaryK4Outside O | o k = a} : Set (OrdinaryK4Outside O))} :=
    { toFun := fun x =>
        ⟨selectionEquivCodeOutside (O := O) x.1, by
          rcases x.2 with ⟨hxPriv, hxPin⟩
          refine ⟨?_, ?_⟩
          · exact (mem_edgePrivateFibre_iff_mem_codeEdgePrivateFibre
              (O := O) x.1 e).1 hxPriv
          · simpa [selectionEquivCodeOutside] using hxPin⟩
      invFun := fun y =>
        ⟨(selectionEquivCodeOutside (O := O)).symm y.1, by
          refine ⟨?_, ?_⟩
          · exact (mem_edgePrivateFibre_iff_mem_codeEdgePrivateFibre
              (O := O) ((selectionEquivCodeOutside (O := O)).symm y.1) e).2 y.2.1
          · simpa [selectionEquivCodeOutside] using y.2.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        ext i
        cases i <;> rfl
      right_inv := by
        intro y
        apply Subtype.ext
        rfl }
  calc
    cardSet (edgePrivateFibre O e ∩ {x : OrdinaryK4Selection O | x (.inr k) = a})
        = Fintype.card {x : OrdinaryK4Selection O //
            x ∈ edgePrivateFibre O e ∩ {x : OrdinaryK4Selection O | x (.inr k) = a}} :=
          cardSet_eq_card_subtype _
    _ = Fintype.card
          {p : OrdinaryK4Code × OrdinaryK4Outside O //
            p.1 ∈ codeEdgePrivateFibre e ∧
              p.2 ∈ ({o : OrdinaryK4Outside O | o k = a} : Set (OrdinaryK4Outside O))} :=
          Fintype.card_congr eSub
    _ = Fintype.card {c : OrdinaryK4Code // c ∈ codeEdgePrivateFibre e} *
          Fintype.card {o : OrdinaryK4Outside O //
            o ∈ ({o : OrdinaryK4Outside O | o k = a} : Set (OrdinaryK4Outside O))} :=
          card_subtype_prod_both
            (s := codeEdgePrivateFibre e)
            (t := {o : OrdinaryK4Outside O | o k = a})
    _ = cardSet (codeEdgePrivateFibre e) *
          cardSet ({o : OrdinaryK4Outside O | o k = a}) := by
          have hCode :
              cardSet (codeEdgePrivateFibre e) =
                Fintype.card {c : OrdinaryK4Code // c ∈ codeEdgePrivateFibre e} :=
            cardSet_eq_card_subtype (codeEdgePrivateFibre e)
          have hOut :
              cardSet ({o : OrdinaryK4Outside O | o k = a}) =
                Fintype.card {o : OrdinaryK4Outside O //
                  o ∈ ({o : OrdinaryK4Outside O | o k = a} : Set (OrdinaryK4Outside O))} :=
            cardSet_eq_card_subtype ({o : OrdinaryK4Outside O | o k = a})
          rw [hCode, hOut]

/-- Any singleton pin occupies at most one third of each edge-private fibre. -/
theorem pin_third_on_edgePrivateFibre
    (e : K4Edge) (p : SingletonPin O) :
    3 * cardSet (edgePrivateFibre O e ∩ pinCylinder O p) ≤
      cardSet (edgePrivateFibre O e) := by
  rcases p with ⟨coord, value, hThree⟩
  cases coord with
  | inl v =>
      have hPin :
          pinCylinder O
            ({ coord := Sum.inl v, value := value, card_ge_three := hThree } : SingletonPin O) =
            {x : OrdinaryK4Selection O | (k4Code O v) (x (.inl v)) = (k4Code O v) value} := by
        ext x
        rfl
      have hInterCard :=
        edgePrivateFibre_inter_inlPin_card
          (O := O) e v ((k4Code O v) value)
      have hCodeThird :
          3 * cardSet (codeEdgePrivateFibre e ∩
              {c : OrdinaryK4Code | c v = (k4Code O v) value}) ≤
            cardSet (codeEdgePrivateFibre e) :=
        codePin_third_on_codeEdgePrivateFibre
          e v ((k4Code O v) value)
      have hScaled :
          3 * (cardSet (codeEdgePrivateFibre e ∩
              {c : OrdinaryK4Code | c v = (k4Code O v) value}) * outsideCard (O := O)) ≤
            cardSet (codeEdgePrivateFibre e) * outsideCard (O := O) := by
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
          Nat.mul_le_mul_right (outsideCard (O := O)) hCodeThird
      calc
        3 * cardSet
            (edgePrivateFibre O e ∩
              pinCylinder O
                ({ coord := Sum.inl v, value := value, card_ge_three := hThree } : SingletonPin O))
            = 3 * (cardSet (codeEdgePrivateFibre e ∩
                {c : OrdinaryK4Code | c v = (k4Code O v) value}) * outsideCard (O := O)) := by
                  rw [hPin, hInterCard]
        _ ≤ cardSet (codeEdgePrivateFibre e) * outsideCard (O := O) := hScaled
        _ = cardSet (edgePrivateFibre O e) :=
          (edgePrivateFibre_card_eq_code_mul_outside (O := O) e).symm
  | inr k =>
      have hPin :
          pinCylinder O
            ({ coord := Sum.inr k, value := value, card_ge_three := hThree } : SingletonPin O) =
            {x : OrdinaryK4Selection O | x (.inr k) = value} := by
        ext x
        rfl
      have hInterCard := edgePrivateFibre_inter_inrPin_card (O := O) e k value
      have hOutThird :
          3 * cardSet ({o : OrdinaryK4Outside O | o k = value}) ≤ outsideCard (O := O) :=
        three_mul_outsidePinnedCard_le_outsideCard
          (O := O) k value (by simpa using hThree)
      have hScaled :
          3 * (cardSet (codeEdgePrivateFibre e) *
              cardSet ({o : OrdinaryK4Outside O | o k = value})) ≤
            cardSet (codeEdgePrivateFibre e) * outsideCard (O := O) := by
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
          Nat.mul_le_mul_left (cardSet (codeEdgePrivateFibre e)) hOutThird
      calc
        3 * cardSet
            (edgePrivateFibre O e ∩
              pinCylinder O
                ({ coord := Sum.inr k, value := value, card_ge_three := hThree } : SingletonPin O))
            = 3 *
                (cardSet (codeEdgePrivateFibre e) *
                  cardSet ({o : OrdinaryK4Outside O | o k = value})) := by
                    rw [hPin, hInterCard]
        _ ≤ cardSet (codeEdgePrivateFibre e) * outsideCard (O := O) := hScaled
        _ = cardSet (edgePrivateFibre O e) :=
          (edgePrivateFibre_card_eq_code_mul_outside (O := O) e).symm

/-- The six edge-private fibres are pairwise disjoint. -/
theorem pairwise_disjoint_edgePrivateFibre :
    Pairwise (fun e₁ e₂ : K4Edge => Disjoint (edgePrivateFibre O e₁) (edgePrivateFibre O e₂)) := by
  intro e₁ e₂ hne
  refine Set.disjoint_left.2 ?_
  intro x hx₁ hx₂
  have hxShadow₂ : x ∈ equalityShadow O e₂ :=
    edgePrivateFibre_subset_shadow (O := O) e₂ x hx₂
  exact (edgePrivateFibre_not_shadow_of_ne (O := O) hne.symm hx₁ hxShadow₂).elim

/-- The private region has cardinal `36 * outsideCard`. -/
theorem privateRegion_card :
    cardSet (privateRegion O) = 36 * outsideCard (O := O) := by
  classical
  let Fib : K4Edge → Finset (OrdinaryK4Selection O) :=
    fun e => Finset.univ.filter fun x => x ∈ edgePrivateFibre O e
  have hUnion :
      (Finset.univ.filter fun x : OrdinaryK4Selection O => x ∈ privateRegion O) =
        (Finset.univ : Finset K4Edge).biUnion Fib := by
    ext x
    constructor
    · intro hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨e, he⟩
      exact Finset.mem_biUnion.mpr ⟨e, by simp, by simpa [Fib] using he⟩
    · intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨e, -, hxFib⟩
      exact Finset.mem_filter.mpr ⟨by simp, ⟨e, (Finset.mem_filter.mp hxFib).2⟩⟩
  have hCardBiUnion :
      ((Finset.univ : Finset K4Edge).biUnion Fib).card =
        ∑ e : K4Edge, (Fib e).card := by
    refine Finset.card_biUnion ?_
    intro e he e' he' hne
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    have hxE : x ∈ edgePrivateFibre O e := (Finset.mem_filter.mp hx).2
    have hxE' : x ∈ edgePrivateFibre O e' := (Finset.mem_filter.mp hx').2
    exact (pairwise_disjoint_edgePrivateFibre (O := O) hne).le_bot ⟨hxE, hxE'⟩
  calc
    cardSet (privateRegion O)
        = (Finset.univ.filter fun x : OrdinaryK4Selection O => x ∈ privateRegion O).card := by
          simp [cardSet]
    _ = ((Finset.univ : Finset K4Edge).biUnion Fib).card := by rw [hUnion]
    _ = ∑ e : K4Edge, (Fib e).card := hCardBiUnion
    _ = ∑ e : K4Edge, cardSet (edgePrivateFibre O e) := by
          simp [Fib, cardSet]
    _ = ∑ e : K4Edge, (6 * outsideCard (O := O)) := by
          simp [edgePrivateFibre_card]
    _ = 36 * outsideCard (O := O) := sum_six_outside (O := O)

/-- The full selection space has cardinal `81 * outsideCard`. -/
theorem selection_univ_card :
    cardSet (Set.univ : Set (OrdinaryK4Selection O)) =
      81 * outsideCard (O := O) := by
  classical
  have hSplit :
      Fintype.card (OrdinaryK4Selection O) =
        Fintype.card (OrdinaryK4Code) * Fintype.card (OrdinaryK4Outside O) := by
    simpa using (Fintype.card_congr (selectionEquivCodeOutside (O := O)))
  have hCode : Fintype.card (OrdinaryK4Code) = 81 := by
    decide
  calc
    cardSet (Set.univ : Set (OrdinaryK4Selection O))
        = Fintype.card (OrdinaryK4Selection O) := cardSet_univ
    _ = Fintype.card (OrdinaryK4Code) * Fintype.card (OrdinaryK4Outside O) := hSplit
    _ = 81 * outsideCard (O := O) := by simp [hCode, outsideCard]

/-- The private-region proportion identity `9*private = 4*total`. -/
theorem privateRegion_four_ninth :
    9 * cardSet (privateRegion O) =
      4 * cardSet (Set.univ : Set (OrdinaryK4Selection O)) := by
  rw [privateRegion_card (O := O), selection_univ_card (O := O)]
  omega

/-- Seven-event ordinary balanced K4 input data:
six ZZ events plus one mixed event, with only pin and containment data. -/
structure OrdinaryBalancedK4SevenEventData where
  zzEvent : K4Edge → Set (OrdinaryK4Selection O)
  zzPin : K4Edge → SingletonPin O
  mixedEvent : Set (OrdinaryK4Selection O)
  mixedPin : SingletonPin O
  zz_subset :
    ∀ e : K4Edge, zzEvent e ⊆ equalityShadow O e ∩ pinCylinder O (zzPin e)
  mixed_subset :
    mixedEvent ⊆ pinCylinder O mixedPin

private theorem privateRegion_inter_zz_subset_edge
    (d : OrdinaryBalancedK4SevenEventData O)
    (e : K4Edge) :
    privateRegion O ∩ d.zzEvent e ⊆ edgePrivateFibre O e ∩ d.zzEvent e := by
  intro x hx
  rcases hx with ⟨hxPR, hxZZ⟩
  rcases hxPR with ⟨e', hxPriv⟩
  have hShadow : x ∈ equalityShadow O e := (d.zz_subset e hxZZ).1
  have heq : e' = e := by
    by_contra hne
    exact (edgePrivateFibre_not_shadow_of_ne (O := O)
      (e := e') (e' := e) (by simpa [eq_comm] using hne) hxPriv hShadow).elim
  subst heq
  exact ⟨hxPriv, hxZZ⟩

/-- On the private region, the union of all six ZZ events occupies at most one
third. -/
theorem zz_union_third_on_privateRegion
    (d : OrdinaryBalancedK4SevenEventData O) :
    3 * cardSet (privateRegion O ∩ {x | ∃ e : K4Edge, x ∈ d.zzEvent e}) ≤
      cardSet (privateRegion O) := by
  classical
  let Uzz : Set (OrdinaryK4Selection O) := {x | ∃ e : K4Edge, x ∈ d.zzEvent e}
  have hUnionLe :
      cardSet (privateRegion O ∩ Uzz) ≤
        ∑ e : K4Edge, cardSet (privateRegion O ∩ d.zzEvent e) := by
    have hEq :
        privateRegion O ∩ Uzz =
          {x : OrdinaryK4Selection O | ∃ e : K4Edge, x ∈ privateRegion O ∩ d.zzEvent e} := by
      ext x
      constructor
      · intro hx
        rcases hx with ⟨hP, e, hZ⟩
        exact ⟨e, ⟨hP, hZ⟩⟩
      · intro hx
        rcases hx with ⟨e, hx⟩
        exact ⟨hx.1, ⟨e, hx.2⟩⟩
    rw [hEq]
    simpa using cardSet_exists_le_sum
      (F := fun e : K4Edge => privateRegion O ∩ d.zzEvent e)
  have hEdge :
      ∀ e : K4Edge,
        3 * cardSet (privateRegion O ∩ d.zzEvent e) ≤ cardSet (edgePrivateFibre O e) := by
    intro e
    have hPRtoEdge :
        cardSet (privateRegion O ∩ d.zzEvent e) ≤
          cardSet (edgePrivateFibre O e ∩ d.zzEvent e) :=
      cardSet_mono (privateRegion_inter_zz_subset_edge (O := O) d e)
    have hEdgePin :
        cardSet (edgePrivateFibre O e ∩ d.zzEvent e) ≤
          cardSet (edgePrivateFibre O e ∩ pinCylinder O (d.zzPin e)) := by
      refine cardSet_mono ?_
      intro x hx
      exact ⟨hx.1, (d.zz_subset e hx.2).2⟩
    have hPinThird :
        3 * cardSet (edgePrivateFibre O e ∩ pinCylinder O (d.zzPin e)) ≤
          cardSet (edgePrivateFibre O e) :=
      pin_third_on_edgePrivateFibre (O := O) e (d.zzPin e)
    have h1 :
        3 * cardSet (privateRegion O ∩ d.zzEvent e) ≤
          3 * cardSet (edgePrivateFibre O e ∩ d.zzEvent e) :=
      Nat.mul_le_mul_left 3 hPRtoEdge
    have h2 :
        3 * cardSet (edgePrivateFibre O e ∩ d.zzEvent e) ≤
          3 * cardSet (edgePrivateFibre O e ∩ pinCylinder O (d.zzPin e)) :=
      Nat.mul_le_mul_left 3 hEdgePin
    exact le_trans h1 (le_trans h2 hPinThird)
  have hScaledSum :
      3 * (∑ e : K4Edge, cardSet (privateRegion O ∩ d.zzEvent e)) ≤
        ∑ e : K4Edge, cardSet (edgePrivateFibre O e) := by
    have hTermwise :
        ∑ e : K4Edge, 3 * cardSet (privateRegion O ∩ d.zzEvent e) ≤
          ∑ e : K4Edge, cardSet (edgePrivateFibre O e) :=
      Finset.sum_le_sum (fun e _ => hEdge e)
    simpa [Finset.mul_sum] using hTermwise
  have hUnionThird :
      3 * cardSet (privateRegion O ∩ Uzz) ≤
        ∑ e : K4Edge, cardSet (edgePrivateFibre O e) := by
    exact le_trans (Nat.mul_le_mul_left 3 hUnionLe) hScaledSum
  have hSumEq :
      (∑ e : K4Edge, cardSet (edgePrivateFibre O e)) = cardSet (privateRegion O) := by
    calc
      (∑ e : K4Edge, cardSet (edgePrivateFibre O e))
          = ∑ e : K4Edge, (6 * outsideCard (O := O)) := by simp [edgePrivateFibre_card]
      _ = 36 * outsideCard (O := O) := sum_six_outside (O := O)
      _ = cardSet (privateRegion O) := by
            symm
            exact privateRegion_card (O := O)
  simpa [Uzz] using hSumEq ▸ hUnionThird

/-- On the private region, the mixed event occupies at most one third. -/
theorem mixed_third_on_privateRegion
    (d : OrdinaryBalancedK4SevenEventData O) :
    3 * cardSet (privateRegion O ∩ d.mixedEvent) ≤
      cardSet (privateRegion O) := by
  classical
  have hUnionLe :
      cardSet (privateRegion O ∩ d.mixedEvent) ≤
        ∑ e : K4Edge, cardSet (edgePrivateFibre O e ∩ d.mixedEvent) := by
    have hEq :
        privateRegion O ∩ d.mixedEvent =
          {x : OrdinaryK4Selection O | ∃ e : K4Edge, x ∈ edgePrivateFibre O e ∩ d.mixedEvent} := by
      ext x
      constructor
      · intro hx
        rcases hx with ⟨hPR, hM⟩
        rcases hPR with ⟨e, he⟩
        exact ⟨e, ⟨he, hM⟩⟩
      · intro hx
        rcases hx with ⟨e, hx⟩
        exact ⟨⟨e, hx.1⟩, hx.2⟩
    rw [hEq]
    simpa using cardSet_exists_le_sum
      (F := fun e : K4Edge => edgePrivateFibre O e ∩ d.mixedEvent)
  have hEdge :
      ∀ e : K4Edge,
        3 * cardSet (edgePrivateFibre O e ∩ d.mixedEvent) ≤
          cardSet (edgePrivateFibre O e) := by
    intro e
    have hEdgePin :
        cardSet (edgePrivateFibre O e ∩ d.mixedEvent) ≤
          cardSet (edgePrivateFibre O e ∩ pinCylinder O d.mixedPin) := by
      refine cardSet_mono ?_
      intro x hx
      exact ⟨hx.1, d.mixed_subset hx.2⟩
    have hPinThird :
        3 * cardSet (edgePrivateFibre O e ∩ pinCylinder O d.mixedPin) ≤
          cardSet (edgePrivateFibre O e) :=
      pin_third_on_edgePrivateFibre (O := O) e d.mixedPin
    have h1 :
        3 * cardSet (edgePrivateFibre O e ∩ d.mixedEvent) ≤
          3 * cardSet (edgePrivateFibre O e ∩ pinCylinder O d.mixedPin) :=
      Nat.mul_le_mul_left 3 hEdgePin
    exact le_trans h1 hPinThird
  have hScaledSum :
      3 * (∑ e : K4Edge, cardSet (edgePrivateFibre O e ∩ d.mixedEvent)) ≤
        ∑ e : K4Edge, cardSet (edgePrivateFibre O e) := by
    have hTermwise :
        ∑ e : K4Edge, 3 * cardSet (edgePrivateFibre O e ∩ d.mixedEvent) ≤
          ∑ e : K4Edge, cardSet (edgePrivateFibre O e) :=
      Finset.sum_le_sum (fun e _ => hEdge e)
    simpa [Finset.mul_sum] using hTermwise
  have hUnionThird :
      3 * cardSet (privateRegion O ∩ d.mixedEvent) ≤
        ∑ e : K4Edge, cardSet (edgePrivateFibre O e) := by
    exact le_trans (Nat.mul_le_mul_left 3 hUnionLe) hScaledSum
  have hSumEq :
      (∑ e : K4Edge, cardSet (edgePrivateFibre O e)) = cardSet (privateRegion O) := by
    calc
      (∑ e : K4Edge, cardSet (edgePrivateFibre O e))
          = ∑ e : K4Edge, (6 * outsideCard (O := O)) := by simp [edgePrivateFibre_card]
      _ = 36 * outsideCard (O := O) := sum_six_outside (O := O)
      _ = cardSet (privateRegion O) := by
            symm
            exact privateRegion_card (O := O)
  exact hSumEq ▸ hUnionThird

/-- Missing-mass lower bound on the abstract private region:
`27 * missing ≥ 4 * total`. -/
theorem missing_card_lower_bound_of_ordinaryBalancedK4SevenEventData
    (d : OrdinaryBalancedK4SevenEventData O) :
    27 * cardSet ({x : OrdinaryK4Selection O |
      x ∉ d.mixedEvent ∧ ∀ e : K4Edge, x ∉ d.zzEvent e}) ≥
      4 * cardSet (Set.univ : Set (OrdinaryK4Selection O)) := by
  classical
  let Ω : Set (OrdinaryK4Selection O) := Set.univ
  let Uzz : Set (OrdinaryK4Selection O) := {x | ∃ e : K4Edge, x ∈ d.zzEvent e}
  let U : Set (OrdinaryK4Selection O) := d.mixedEvent ∪ Uzz
  let PR : Set (OrdinaryK4Selection O) := privateRegion O
  let Missing : Set (OrdinaryK4Selection O) :=
    {x | x ∉ d.mixedEvent ∧ ∀ e : K4Edge, x ∉ d.zzEvent e}
  have hMissingEq : Missing = Ω \ U := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hM, hZ⟩
      refine ⟨trivial, ?_⟩
      intro hU
      rcases hU with hM' | hZ'
      · exact hM hM'
      · rcases hZ' with ⟨e, he⟩
        exact hZ e he
    · intro hx
      refine ⟨?_, ?_⟩
      · intro hM
        exact hx.2 (Or.inl hM)
      · intro e hZe
        exact hx.2 (Or.inr ⟨e, hZe⟩)
  have hPRcover_le :
      cardSet (PR ∩ U) ≤ cardSet (PR ∩ d.mixedEvent) + cardSet (PR ∩ Uzz) := by
    have hEq : PR ∩ U = (PR ∩ d.mixedEvent) ∪ (PR ∩ Uzz) := by
      ext x
      constructor
      · intro hx
        rcases hx with ⟨hP, hU⟩
        rcases hU with hM | hZ
        · exact Or.inl ⟨hP, hM⟩
        · exact Or.inr ⟨hP, hZ⟩
      · intro hx
        rcases hx with hxM | hxZ
        · exact ⟨hxM.1, Or.inl hxM.2⟩
        · exact ⟨hxZ.1, Or.inr hxZ.2⟩
    rw [hEq]
    exact cardSet_union_le _ _
  have hPRcoverThird :
      3 * cardSet (PR ∩ U) ≤ 2 * cardSet PR := by
    have h1 : 3 * cardSet (PR ∩ U) ≤
        3 * (cardSet (PR ∩ d.mixedEvent) + cardSet (PR ∩ Uzz)) :=
      Nat.mul_le_mul_left 3 hPRcover_le
    have hm : 3 * cardSet (PR ∩ d.mixedEvent) ≤ cardSet PR := by
      simpa [PR] using mixed_third_on_privateRegion (O := O) d
    have hz : 3 * cardSet (PR ∩ Uzz) ≤ cardSet PR := by
      simpa [PR, Uzz] using zz_union_third_on_privateRegion (O := O) d
    omega
  have hSplit : cardSet PR = cardSet (PR ∩ U) + cardSet (PR \ U) := cardSet_split PR U
  have hPRminusThird :
      3 * cardSet (PR \ U) ≥ cardSet PR := by
    have hUpper : cardSet (PR ∩ U) ≤ cardSet PR :=
      cardSet_mono (by intro x hx; exact hx.1)
    omega
  have hMissingMono :
      cardSet (PR \ U) ≤ cardSet Missing := by
    rw [hMissingEq]
    exact cardSet_mono (by intro x hx; exact ⟨trivial, hx.2⟩)
  have hMissingScaled :
      27 * cardSet Missing ≥ 9 * cardSet PR := by
    have h1 : 3 * cardSet Missing ≥ cardSet PR := by
      exact le_trans hPRminusThird (Nat.mul_le_mul_left 3 hMissingMono)
    omega
  calc
    27 * cardSet Missing ≥ 9 * cardSet PR := hMissingScaled
    _ = 4 * cardSet Ω := by
          simpa [Ω, PR] using privateRegion_four_ninth (O := O)

/-- Abstract finite noncover: the six ZZ events plus one mixed event cannot
cover the full dependent product, provided the selection space is nonempty. -/
theorem noncover_exists_of_ordinaryBalancedK4SevenEventData
    (d : OrdinaryBalancedK4SevenEventData O)
    (hSel : Nonempty (OrdinaryK4Selection O)) :
    ∃ x : OrdinaryK4Selection O,
      x ∉ d.mixedEvent ∧ ∀ e : K4Edge, x ∉ d.zzEvent e := by
  let Missing : Set (OrdinaryK4Selection O) :=
    {x | x ∉ d.mixedEvent ∧ ∀ e : K4Edge, x ∉ d.zzEvent e}
  have hLower :=
    missing_card_lower_bound_of_ordinaryBalancedK4SevenEventData (O := O) d
  have hTotalPos : 0 < cardSet (Set.univ : Set (OrdinaryK4Selection O)) :=
    cardSet_pos_of_nonempty (by
      rcases hSel with ⟨x⟩
      exact ⟨x, trivial⟩)
  have hMissingPos : 0 < cardSet Missing := by
    have hPosRhs : 0 < 4 * cardSet (Set.univ : Set (OrdinaryK4Selection O)) := by
      omega
    have hPosMul : 0 < 27 * cardSet Missing := lt_of_lt_of_le hPosRhs hLower
    omega
  rcases exists_mem_of_cardSet_pos hMissingPos with ⟨x, hx⟩
  exact ⟨x, hx.1, hx.2⟩

end OrdinaryK4

section InventoryAdapter

variable {n : ℕ}
variable {κ : Type} (O : κ → Type)
variable [Fintype κ] [DecidableEq κ]
variable [∀ k, Fintype (O k)] [∀ k, DecidableEq (O k)]

/-- Ordinary balanced K4 owner inventory for the endpoint adapter. -/
structure OrdinaryBalancedK4Inventory
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n) where
  data : OrdinaryBalancedK4SevenEventData O
  owners : Fin 7 → Subgroup (Equiv.Perm (Fin n))
  cover_minimal :
    minimalProperOvergroupsFinset (n := n) G ⊆ Finset.univ.image owners
  isGMap : IsGMap G t
  selectionEquivVariableZeroPatchData :
    OrdinaryK4Selection O ≃ VariableZeroPatchData (n := n) G t
  zz_owner_trace :
    ∀ (e : K4Edge) (x : OrdinaryK4Selection O),
      x ∈ data.zzEvent e ↔
        selectionEquivVariableZeroPatchData x ∈
          variableZeroPatchEventTrace
            (n := n) (G := G) t (owners (edgeOwnerIndex e))
  mixed_owner_trace :
    ∀ x : OrdinaryK4Selection O,
      x ∈ data.mixedEvent ↔
        selectionEquivVariableZeroPatchData x ∈
          variableZeroPatchEventTrace
            (n := n) (G := G) t (owners mixedOwnerIndex)

/-- Endpoint adapter:
from the ordinary K4 noncover witness, transport to variable-zero patch data,
avoid all seven owner traces, and conclude `BooleanQ2.FPFRepresentable G`. -/
theorem fpfRepresentable_of_ordinaryBalancedK4Inventory_of_avoids_namedOwners
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (inv : OrdinaryBalancedK4Inventory (O := O) (n := n) G t) :
    BooleanQ2.FPFRepresentable G := by
  let D₀ : VariableZeroPatchData (n := n) G t :=
    constantOneVariableZeroPatchData (n := n) (G := G) (t := t) inv.isGMap
  have hSelectionNonempty : Nonempty (OrdinaryK4Selection O) :=
    ⟨inv.selectionEquivVariableZeroPatchData.symm D₀⟩
  obtain ⟨x, hxMixed, hxZZ⟩ :=
    noncover_exists_of_ordinaryBalancedK4SevenEventData
      (O := O) inv.data hSelectionNonempty
  let D : VariableZeroPatchData (n := n) G t :=
    inv.selectionEquivVariableZeroPatchData x
  have hAvoidIndex :
      ∀ i : Fin 7,
        D ∉ variableZeroPatchEventTrace (n := n) (G := G) t (inv.owners i) := by
    intro i hTrace
    fin_cases i
    · exact hxZZ .e01 <|
        (inv.zz_owner_trace .e01 x).2 (by simpa [D, edgeOwnerIndex] using hTrace)
    · exact hxZZ .e02 <|
        (inv.zz_owner_trace .e02 x).2 (by simpa [D, edgeOwnerIndex] using hTrace)
    · exact hxZZ .e03 <|
        (inv.zz_owner_trace .e03 x).2 (by simpa [D, edgeOwnerIndex] using hTrace)
    · exact hxZZ .e12 <|
        (inv.zz_owner_trace .e12 x).2 (by simpa [D, edgeOwnerIndex] using hTrace)
    · exact hxZZ .e13 <|
        (inv.zz_owner_trace .e13 x).2 (by simpa [D, edgeOwnerIndex] using hTrace)
    · exact hxZZ .e23 <|
        (inv.zz_owner_trace .e23 x).2 (by simpa [D, edgeOwnerIndex] using hTrace)
    · exact hxMixed <|
        (inv.mixed_owner_trace x).2 (by simpa [D, mixedOwnerIndex] using hTrace)
  have hAvoidOwners :
      ∀ H ∈ Finset.univ.image inv.owners,
        D ∉ variableZeroPatchEventTrace (n := n) (G := G) t H := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨i, -, hi⟩
    subst hi
    exact hAvoidIndex i
  have hSym :
      Sym (variableZeroPatchNowhereZeroGMap D).toFun = G :=
    symm_eq_variableZeroPatchNowhereZeroGMap_of_avoids_ownerTraces_of_minimalProperOvergroups_subset
      (n := n) (G := G) (t := t)
      (Finset.univ.image inv.owners)
      inv.cover_minimal
      hAvoidOwners
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact ⟨⟨variableZeroPatchNowhereZeroGMap D, hSym⟩⟩

end InventoryAdapter

end PermGroupBoolean.Q2fpf
