import PermGroupBoolean.Q2fpf.MarkerCompatibleOvergroupIntersection
import PermGroupBoolean.Q2fpf.NormalOvergroupMarkerDescent
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

private theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun x : BoolSeq n => x.rightAct σ) := by
  intro x y hxy
  funext i
  have h := congrFun hxy (σ.symm i)
  simpa [BoolSeq.rightAct] using h

private theorem lambda_card_rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (x.rightAct σ).lambda.card = x.lambda.card := by
  rw [BoolSeq.lambda_rightAct, Finset.card_map]

@[simp] theorem endpointComplement_eq_complement (x : BoolSeq n) :
    endpointComplement x = x.complement := by
  by_cases hx0 : x = BoolSeq.zero
  · subst hx0
    simp [endpointComplement, BoolSeq.complement]
  · simp [endpointComplement, hx0]

/-- Transparent dual-endpoint marker-relocation compiler data.

The payload is literal only on `payload.source`. Two disjoint non-endpoint source
families `S0`, `S1` are rewritten to constant rows `F0`, `F1`. Exactness is
stated honestly at the visible-loci level:

1. `payload.literalGraphStabilizer = K`;
2. `K ⊓ markerPointStabilizer F0 ⊓ markerPointStabilizer F1 = G`;
3. source families and all possible background/payload collisions are separated
   by literal rank hypotheses, so the final map itself recovers `S0`, `S1`, and
   the payload graph without assuming `Sym compiledMap = G`.
-/
structure EndpointMarkerRelocationData where
  S0 : Set (BoolSeq n)
  S1 : Set (BoolSeq n)
  payload : MarkerCompatiblePayload (n := n)
  F0 : BoolSeq n
  F1 : BoolSeq n
  G : Subgroup (Equiv.Perm (Fin n))
  K : Subgroup (Equiv.Perm (Fin n))
  payload_stabilizer_eq_K : payload.literalGraphStabilizer = K
  exact_intersection :
    K ⊓ markerPointStabilizer F0 ⊓ markerPointStabilizer F1 = G
  S0_invariant : G ≤ relationStabilizer S0
  S1_invariant : G ≤ relationStabilizer S1
  S0S1_disjoint : Disjoint S0 S1
  S0_payload_disjoint : Disjoint S0 payload.source
  S1_payload_disjoint : Disjoint S1 payload.source
  S0_nonendpoint : ∀ x ∈ S0, x ≠ BoolSeq.zero ∧ x ≠ BoolSeq.one
  S1_nonendpoint : ∀ x ∈ S1, x ≠ BoolSeq.zero ∧ x ≠ BoolSeq.one
  payload_source_nonendpoint :
    ∀ x ∈ payload.source, x ≠ BoolSeq.zero ∧ x ≠ BoolSeq.one
  F0_in_fullyFixed : F0 ∈ fullyFixed G
  F1_in_fullyFixed : F1 ∈ fullyFixed G
  rank_F0_ne_F1 : F0.lambda.card ≠ F1.lambda.card
  payload_rank_ne_F0 :
    ∀ x ∈ payload.source, (payload.value x).lambda.card ≠ F0.lambda.card
  payload_rank_ne_F1 :
    ∀ x ∈ payload.source, (payload.value x).lambda.card ≠ F1.lambda.card
  S0_noncomplement : ∀ x ∈ S0, F0 ≠ x.complement
  S1_noncomplement : ∀ x ∈ S1, F1 ≠ x.complement
  payload_noncomplement :
    ∀ x ∈ payload.source, payload.value x ≠ x.complement
  S0_nonloop : ∀ x ∈ S0, F0 ≠ x
  S1_nonloop : ∀ x ∈ S1, F1 ≠ x
  payload_nonloop : ∀ x ∈ payload.source, payload.value x ≠ x
  S0_nonempty : ∃ x, x ∈ S0
  S1_nonempty : ∃ x, x ∈ S1

namespace EndpointMarkerRelocationData

variable (d : EndpointMarkerRelocationData (n := n))

noncomputable def compiledMap : BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hx0 : x ∈ d.S0 then d.F0
    else if hx1 : x ∈ d.S1 then d.F1
    else if hxS : x ∈ d.payload.source then d.payload.value x
    else endpointComplement x

def S0Visible : Set (BoolSeq n) :=
  {x | d.compiledMap x ≠ x.complement ∧
      (d.compiledMap x).lambda.card = d.F0.lambda.card}

def S1Visible : Set (BoolSeq n) :=
  {x | d.compiledMap x ≠ x.complement ∧
      (d.compiledMap x).lambda.card = d.F1.lambda.card}

def payloadVisibleSource : Set (BoolSeq n) :=
  {x | d.compiledMap x ≠ x.complement ∧
      (d.compiledMap x).lambda.card ≠ d.F0.lambda.card ∧
      (d.compiledMap x).lambda.card ≠ d.F1.lambda.card}

def payloadVisibleGraph : Set (BoolSeq n × BoolSeq n) :=
  {q | q.1 ∈ d.payloadVisibleSource ∧ d.compiledMap q.1 = q.2}

@[simp] theorem compiledMap_of_mem_S0 {x : BoolSeq n} (hx0 : x ∈ d.S0) :
    d.compiledMap x = d.F0 := by
  simp [compiledMap, hx0]

@[simp] theorem compiledMap_of_not_mem_S0_of_mem_S1 {x : BoolSeq n}
    (hx0 : x ∉ d.S0) (hx1 : x ∈ d.S1) :
    d.compiledMap x = d.F1 := by
  simp [compiledMap, hx0, hx1]

@[simp] theorem compiledMap_of_not_mem_S0_of_not_mem_S1_of_mem_source
    {x : BoolSeq n} (hx0 : x ∉ d.S0) (hx1 : x ∉ d.S1)
    (hxS : x ∈ d.payload.source) :
    d.compiledMap x = d.payload.value x := by
  simp [compiledMap, hx0, hx1, hxS]

@[simp] theorem compiledMap_of_not_mem_S0_of_not_mem_S1_of_not_mem_source
    {x : BoolSeq n} (hx0 : x ∉ d.S0) (hx1 : x ∉ d.S1)
    (hxS : x ∉ d.payload.source) :
    d.compiledMap x = endpointComplement x := by
  simp [compiledMap, hx0, hx1, hxS]

theorem S0_not_mem_S1 {x : BoolSeq n} (hx0 : x ∈ d.S0) : x ∉ d.S1 := by
  exact (Set.disjoint_left.mp d.S0S1_disjoint hx0)

theorem S0_not_mem_source {x : BoolSeq n} (hx0 : x ∈ d.S0) : x ∉ d.payload.source := by
  exact (Set.disjoint_left.mp d.S0_payload_disjoint hx0)

theorem S1_not_mem_S0 {x : BoolSeq n} (hx1 : x ∈ d.S1) : x ∉ d.S0 := by
  intro hx0
  exact (Set.disjoint_left.mp d.S0S1_disjoint hx0 hx1).elim

theorem S1_not_mem_source {x : BoolSeq n} (hx1 : x ∈ d.S1) : x ∉ d.payload.source := by
  exact (Set.disjoint_left.mp d.S1_payload_disjoint hx1)

theorem source_not_mem_S0 {x : BoolSeq n} (hxS : x ∈ d.payload.source) : x ∉ d.S0 := by
  intro hx0
  exact (Set.disjoint_left.mp d.S0_payload_disjoint hx0 hxS).elim

theorem source_not_mem_S1 {x : BoolSeq n} (hxS : x ∈ d.payload.source) : x ∉ d.S1 := by
  intro hx1
  exact (Set.disjoint_left.mp d.S1_payload_disjoint hx1 hxS).elim

theorem zero_not_mem_S0 : (BoolSeq.zero : BoolSeq n) ∉ d.S0 := by
  intro h0
  exact (d.S0_nonendpoint _ h0).1 rfl

theorem zero_not_mem_S1 : (BoolSeq.zero : BoolSeq n) ∉ d.S1 := by
  intro h1
  exact (d.S1_nonendpoint _ h1).1 rfl

theorem zero_not_mem_source : (BoolSeq.zero : BoolSeq n) ∉ d.payload.source := by
  intro hS
  exact (d.payload_source_nonendpoint _ hS).1 rfl

theorem one_not_mem_S0 : (BoolSeq.one : BoolSeq n) ∉ d.S0 := by
  intro h0
  exact (d.S0_nonendpoint _ h0).2 rfl

theorem one_not_mem_S1 : (BoolSeq.one : BoolSeq n) ∉ d.S1 := by
  intro h1
  exact (d.S1_nonendpoint _ h1).2 rfl

theorem one_not_mem_source : (BoolSeq.one : BoolSeq n) ∉ d.payload.source := by
  intro hS
  exact (d.payload_source_nonendpoint _ hS).2 rfl

@[simp] theorem compiledMap_zero :
    d.compiledMap (BoolSeq.zero : BoolSeq n) = BoolSeq.one := by
  simp [compiledMap, d.zero_not_mem_S0, d.zero_not_mem_S1, d.zero_not_mem_source,
    endpointComplement]

@[simp] theorem compiledMap_one :
    d.compiledMap (BoolSeq.one : BoolSeq n) = BoolSeq.zero := by
  simp [compiledMap, d.one_not_mem_S0, d.one_not_mem_S1, d.one_not_mem_source,
    endpointComplement, BoolSeq.complement]

theorem F0_ne_F1 : d.F0 ≠ d.F1 := by
  intro h
  exact d.rank_F0_ne_F1 (by simpa [h])

@[simp] theorem S0Visible_compiledMap_eq :
    d.S0Visible = d.S0 := by
  ext x
  constructor
  · rintro ⟨hxComp, hxRank⟩
    by_cases hx0 : x ∈ d.S0
    · exact hx0
    · by_cases hx1 : x ∈ d.S1
      · have hRank' : d.F1.lambda.card = d.F0.lambda.card := by
          simpa [d.compiledMap_of_not_mem_S0_of_mem_S1 hx0 hx1] using hxRank
        exact False.elim (d.rank_F0_ne_F1 hRank'.symm)
      · by_cases hxS : x ∈ d.payload.source
        · exact False.elim
            (d.payload_rank_ne_F0 x hxS
              (by
                simpa [d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_mem_source hx0 hx1 hxS]
                  using hxRank))
        · have hBg : d.compiledMap x = x.complement := by
            simpa [d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_not_mem_source hx0 hx1 hxS,
              endpointComplement_eq_complement] using
              (endpointComplement_eq_complement (x := x))
          exact False.elim (hxComp hBg)
  · intro hx0
    refine ⟨?_, ?_⟩
    · simpa [d.compiledMap_of_mem_S0 hx0] using d.S0_noncomplement x hx0
    · simpa [d.compiledMap_of_mem_S0 hx0]

@[simp] theorem S1Visible_compiledMap_eq :
    d.S1Visible = d.S1 := by
  ext x
  constructor
  · rintro ⟨hxComp, hxRank⟩
    by_cases hx0 : x ∈ d.S0
    · have hRank' : d.F0.lambda.card = d.F1.lambda.card := by
        simpa [d.compiledMap_of_mem_S0 hx0] using hxRank
      exact False.elim (d.rank_F0_ne_F1 hRank')
    · by_cases hx1 : x ∈ d.S1
      · exact hx1
      · by_cases hxS : x ∈ d.payload.source
        · exact False.elim
            (d.payload_rank_ne_F1 x hxS
              (by
                simpa [d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_mem_source hx0 hx1 hxS]
                  using hxRank))
        · have hBg : d.compiledMap x = x.complement := by
            simpa [d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_not_mem_source hx0 hx1 hxS,
              endpointComplement_eq_complement] using
              (endpointComplement_eq_complement (x := x))
          exact False.elim (hxComp hBg)
  · intro hx1
    refine ⟨?_, ?_⟩
    · simpa [d.compiledMap_of_not_mem_S0_of_mem_S1 (d.S1_not_mem_S0 hx1) hx1] using
        d.S1_noncomplement x hx1
    · simpa [d.compiledMap_of_not_mem_S0_of_mem_S1 (d.S1_not_mem_S0 hx1) hx1]

@[simp] theorem payloadVisibleSource_compiledMap_eq :
    d.payloadVisibleSource = d.payload.source := by
  ext x
  constructor
  · rintro ⟨hxComp, hxRank0, hxRank1⟩
    by_cases hx0 : x ∈ d.S0
    · exact False.elim
        (hxRank0 (by simpa [d.compiledMap_of_mem_S0 hx0]))
    · by_cases hx1 : x ∈ d.S1
      · exact False.elim
          (hxRank1
            (by simpa [d.compiledMap_of_not_mem_S0_of_mem_S1 hx0 hx1]))
      · by_cases hxS : x ∈ d.payload.source
        · exact hxS
        · have hBg : d.compiledMap x = x.complement := by
            simpa [d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_not_mem_source hx0 hx1 hxS,
              endpointComplement_eq_complement] using
              (endpointComplement_eq_complement (x := x))
          exact False.elim (hxComp hBg)
  · intro hxS
    refine ⟨?_, ?_, ?_⟩
    · have hx0 : x ∉ d.S0 := d.source_not_mem_S0 hxS
      have hx1 : x ∉ d.S1 := d.source_not_mem_S1 hxS
      simpa [d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_mem_source hx0 hx1 hxS] using
        d.payload_noncomplement x hxS
    · have hx0 : x ∉ d.S0 := d.source_not_mem_S0 hxS
      have hx1 : x ∉ d.S1 := d.source_not_mem_S1 hxS
      simpa [d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_mem_source hx0 hx1 hxS] using
        d.payload_rank_ne_F0 x hxS
    · have hx0 : x ∉ d.S0 := d.source_not_mem_S0 hxS
      have hx1 : x ∉ d.S1 := d.source_not_mem_S1 hxS
      simpa [d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_mem_source hx0 hx1 hxS] using
        d.payload_rank_ne_F1 x hxS

@[simp] theorem payloadVisibleGraph_compiledMap_eq :
    d.payloadVisibleGraph = d.payload.literalGraph := by
  ext q
  constructor
  · rintro ⟨hqVis, hqEval⟩
    have hqSource : q.1 ∈ d.payload.source := by
      rw [← d.payloadVisibleSource_compiledMap_eq]
      exact hqVis
    have hq0 : q.1 ∉ d.S0 := d.source_not_mem_S0 hqSource
    have hq1 : q.1 ∉ d.S1 := d.source_not_mem_S1 hqSource
    have hMap :
        d.compiledMap q.1 = d.payload.value q.1 :=
      d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_mem_source hq0 hq1 hqSource
    exact ⟨hqSource, hqEval.symm.trans hMap⟩
  · rintro ⟨hqSource, hqValue⟩
    refine ⟨?_, ?_⟩
    · rw [d.payloadVisibleSource_compiledMap_eq]
      exact hqSource
    · have hq0 : q.1 ∉ d.S0 := d.source_not_mem_S0 hqSource
      have hq1 : q.1 ∉ d.S1 := d.source_not_mem_S1 hqSource
      exact
        (d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_mem_source hq0 hq1 hqSource).trans
          hqValue.symm

theorem S0_mem_iff_compiledMap_visible {x : BoolSeq n} :
    x ∈ d.S0 ↔ x ∈ d.S0Visible := by
  rw [← d.S0Visible_compiledMap_eq]

theorem S1_mem_iff_compiledMap_visible {x : BoolSeq n} :
    x ∈ d.S1 ↔ x ∈ d.S1Visible := by
  rw [← d.S1Visible_compiledMap_eq]

theorem payload_mem_iff_compiledMap_visible {x : BoolSeq n} :
    x ∈ d.payload.source ↔ x ∈ d.payloadVisibleSource := by
  rw [← d.payloadVisibleSource_compiledMap_eq]

theorem S0Visible_rightAct_mem_of_mem_Sym
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap)
    {x : BoolSeq n} (hx : x ∈ d.S0Visible) :
    x.rightAct σ ∈ d.S0Visible := by
  rcases hx with ⟨hxComp, hxRank⟩
  refine ⟨?_, ?_⟩
  · intro hComp
    apply hxComp
    apply rightAct_injective σ
    calc
      (d.compiledMap x).rightAct σ = d.compiledMap (x.rightAct σ) := (hσ x).symm
      _ = (x.rightAct σ).complement := hComp
      _ = x.complement.rightAct σ := complement_rightAct x σ
  · calc
      (d.compiledMap (x.rightAct σ)).lambda.card
          = ((d.compiledMap x).rightAct σ).lambda.card := by rw [hσ x]
      _ = (d.compiledMap x).lambda.card := lambda_card_rightAct (d.compiledMap x) σ
      _ = d.F0.lambda.card := hxRank

theorem S1Visible_rightAct_mem_of_mem_Sym
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap)
    {x : BoolSeq n} (hx : x ∈ d.S1Visible) :
    x.rightAct σ ∈ d.S1Visible := by
  rcases hx with ⟨hxComp, hxRank⟩
  refine ⟨?_, ?_⟩
  · intro hComp
    apply hxComp
    apply rightAct_injective σ
    calc
      (d.compiledMap x).rightAct σ = d.compiledMap (x.rightAct σ) := (hσ x).symm
      _ = (x.rightAct σ).complement := hComp
      _ = x.complement.rightAct σ := complement_rightAct x σ
  · calc
      (d.compiledMap (x.rightAct σ)).lambda.card
          = ((d.compiledMap x).rightAct σ).lambda.card := by rw [hσ x]
      _ = (d.compiledMap x).lambda.card := lambda_card_rightAct (d.compiledMap x) σ
      _ = d.F1.lambda.card := hxRank

theorem payloadVisibleSource_rightAct_mem_of_mem_Sym
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap)
    {x : BoolSeq n} (hx : x ∈ d.payloadVisibleSource) :
    x.rightAct σ ∈ d.payloadVisibleSource := by
  rcases hx with ⟨hxComp, hxRank0, hxRank1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hComp
    apply hxComp
    apply rightAct_injective σ
    calc
      (d.compiledMap x).rightAct σ = d.compiledMap (x.rightAct σ) := (hσ x).symm
      _ = (x.rightAct σ).complement := hComp
      _ = x.complement.rightAct σ := complement_rightAct x σ
  · intro hRank0
    apply hxRank0
    calc
      (d.compiledMap x).lambda.card
          = ((d.compiledMap x).rightAct σ).lambda.card := (lambda_card_rightAct _ _).symm
      _ = d.F0.lambda.card := by simpa [hσ x] using hRank0
  · intro hRank1
    apply hxRank1
    calc
      (d.compiledMap x).lambda.card
          = ((d.compiledMap x).rightAct σ).lambda.card := (lambda_card_rightAct _ _).symm
      _ = d.F1.lambda.card := by simpa [hσ x] using hRank1

theorem S0Visible_mem_iff_rightAct_of_mem_Sym
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap) (x : BoolSeq n) :
    x ∈ d.S0Visible ↔ x.rightAct σ ∈ d.S0Visible := by
  constructor
  · exact d.S0Visible_rightAct_mem_of_mem_Sym hσ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym d.compiledMap := (Sym d.compiledMap).inv_mem hσ
    have hBack : (x.rightAct σ).rightAct σ⁻¹ ∈ d.S0Visible :=
      d.S0Visible_rightAct_mem_of_mem_Sym hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem S1Visible_mem_iff_rightAct_of_mem_Sym
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap) (x : BoolSeq n) :
    x ∈ d.S1Visible ↔ x.rightAct σ ∈ d.S1Visible := by
  constructor
  · exact d.S1Visible_rightAct_mem_of_mem_Sym hσ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym d.compiledMap := (Sym d.compiledMap).inv_mem hσ
    have hBack : (x.rightAct σ).rightAct σ⁻¹ ∈ d.S1Visible :=
      d.S1Visible_rightAct_mem_of_mem_Sym hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem payloadVisibleSource_mem_iff_rightAct_of_mem_Sym
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap) (x : BoolSeq n) :
    x ∈ d.payloadVisibleSource ↔ x.rightAct σ ∈ d.payloadVisibleSource := by
  constructor
  · exact d.payloadVisibleSource_rightAct_mem_of_mem_Sym hσ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym d.compiledMap := (Sym d.compiledMap).inv_mem hσ
    have hBack : (x.rightAct σ).rightAct σ⁻¹ ∈ d.payloadVisibleSource :=
      d.payloadVisibleSource_rightAct_mem_of_mem_Sym hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem symm_le_S0_relationStabilizer
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ relationStabilizer d.S0 := by
  intro x
  constructor
  · intro hx0
    rw [d.S0_mem_iff_compiledMap_visible]
    exact (d.S0Visible_mem_iff_rightAct_of_mem_Sym hσ x).1
      ((d.S0_mem_iff_compiledMap_visible (x := x)).1 hx0)
  · intro hxσ0
    rw [d.S0_mem_iff_compiledMap_visible] at hxσ0 ⊢
    exact (d.S0Visible_mem_iff_rightAct_of_mem_Sym hσ x).2 hxσ0

theorem symm_le_S1_relationStabilizer
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ relationStabilizer d.S1 := by
  intro x
  constructor
  · intro hx1
    rw [d.S1_mem_iff_compiledMap_visible]
    exact (d.S1Visible_mem_iff_rightAct_of_mem_Sym hσ x).1
      ((d.S1_mem_iff_compiledMap_visible (x := x)).1 hx1)
  · intro hxσ1
    rw [d.S1_mem_iff_compiledMap_visible] at hxσ1 ⊢
    exact (d.S1Visible_mem_iff_rightAct_of_mem_Sym hσ x).2 hxσ1

theorem symm_le_payload_literalGraphStabilizer
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ d.payload.literalGraphStabilizer := by
  have hForward : preservesPairwise d.payload.literalGraph σ := by
    intro q hq
    rcases hq with ⟨hqSource, hqValue⟩
    have hqVis : q.1 ∈ d.payloadVisibleSource := by
      rw [d.payloadVisibleSource_compiledMap_eq]
      exact hqSource
    have hqσSource : q.1.rightAct σ ∈ d.payload.source := by
      rw [← d.payloadVisibleSource_compiledMap_eq]
      exact (d.payloadVisibleSource_mem_iff_rightAct_of_mem_Sym hσ q.1).1 hqVis
    refine ⟨hqσSource, ?_⟩
    calc
      q.2.rightAct σ
          = (d.payload.value q.1).rightAct σ := by simp [hqValue]
      _ = (d.compiledMap q.1).rightAct σ := by
            have hq0 : q.1 ∉ d.S0 := d.source_not_mem_S0 hqSource
            have hq1 : q.1 ∉ d.S1 := d.source_not_mem_S1 hqSource
            simp [d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_mem_source hq0 hq1 hqSource]
      _ = d.compiledMap (q.1.rightAct σ) := (hσ q.1).symm
      _ = d.payload.value (q.1.rightAct σ) := by
            have hqσVis : q.1.rightAct σ ∈ d.payloadVisibleSource := by
              exact (d.payloadVisibleSource_mem_iff_rightAct_of_mem_Sym hσ q.1).1 hqVis
            rw [d.payloadVisibleSource_compiledMap_eq] at hqσVis
            have hqσ0 : q.1.rightAct σ ∉ d.S0 := d.source_not_mem_S0 hqσVis
            have hqσ1 : q.1.rightAct σ ∉ d.S1 := d.source_not_mem_S1 hqσVis
            simp [d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_mem_source hqσ0 hqσ1 hqσVis]
  have hBackward : preservesPairwise d.payload.literalGraph σ⁻¹ := by
    have hσinv : σ⁻¹ ∈ Sym d.compiledMap := (Sym d.compiledMap).inv_mem hσ
    intro q hq
    rcases hq with ⟨hqSource, hqValue⟩
    have hqVis : q.1 ∈ d.payloadVisibleSource := by
      rw [d.payloadVisibleSource_compiledMap_eq]
      exact hqSource
    have hqσSource : q.1.rightAct σ⁻¹ ∈ d.payload.source := by
      rw [← d.payloadVisibleSource_compiledMap_eq]
      exact (d.payloadVisibleSource_mem_iff_rightAct_of_mem_Sym hσinv q.1).1 hqVis
    refine ⟨hqσSource, ?_⟩
    calc
      q.2.rightAct σ⁻¹
          = (d.payload.value q.1).rightAct σ⁻¹ := by simp [hqValue]
      _ = (d.compiledMap q.1).rightAct σ⁻¹ := by
            have hq0 : q.1 ∉ d.S0 := d.source_not_mem_S0 hqSource
            have hq1 : q.1 ∉ d.S1 := d.source_not_mem_S1 hqSource
            simp [d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_mem_source hq0 hq1 hqSource]
      _ = d.compiledMap (q.1.rightAct σ⁻¹) := (hσinv q.1).symm
      _ = d.payload.value (q.1.rightAct σ⁻¹) := by
            have hqσVis : q.1.rightAct σ⁻¹ ∈ d.payloadVisibleSource := by
              exact (d.payloadVisibleSource_mem_iff_rightAct_of_mem_Sym hσinv q.1).1 hqVis
            rw [d.payloadVisibleSource_compiledMap_eq] at hqσVis
            have hqσ0 : q.1.rightAct σ⁻¹ ∉ d.S0 := d.source_not_mem_S0 hqσVis
            have hqσ1 : q.1.rightAct σ⁻¹ ∉ d.S1 := d.source_not_mem_S1 hqσVis
            simp [d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_mem_source hqσ0 hqσ1 hqσVis]
  exact (MarkerCompatiblePayload.mem_literalGraphStabilizer (p := d.payload) (σ := σ)).2
    ⟨hForward, hBackward⟩

theorem symm_le_markerPointStabilizer_F0
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ markerPointStabilizer d.F0 := by
  rcases d.S0_nonempty with ⟨x0, hx0⟩
  have hσS0 : σ ∈ relationStabilizer d.S0 := d.symm_le_S0_relationStabilizer hσ
  have hxσ0 : x0.rightAct σ ∈ d.S0 := (hσS0 x0).1 hx0
  rw [mem_markerPointStabilizer]
  calc
    d.F0.rightAct σ = (d.compiledMap x0).rightAct σ := by
      simp [d.compiledMap_of_mem_S0 hx0]
    _ = d.compiledMap (x0.rightAct σ) := (hσ x0).symm
    _ = d.F0 := d.compiledMap_of_mem_S0 hxσ0

theorem symm_le_markerPointStabilizer_F1
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ markerPointStabilizer d.F1 := by
  rcases d.S1_nonempty with ⟨x1, hx1⟩
  have hσS1 : σ ∈ relationStabilizer d.S1 := d.symm_le_S1_relationStabilizer hσ
  have hxσ1 : x1.rightAct σ ∈ d.S1 := (hσS1 x1).1 hx1
  have hx10 : x1 ∉ d.S0 := d.S1_not_mem_S0 hx1
  have hxσ10 : x1.rightAct σ ∉ d.S0 := d.S1_not_mem_S0 hxσ1
  rw [mem_markerPointStabilizer]
  calc
    d.F1.rightAct σ = (d.compiledMap x1).rightAct σ := by
      simp [d.compiledMap_of_not_mem_S0_of_mem_S1 hx10 hx1]
    _ = d.compiledMap (x1.rightAct σ) := (hσ x1).symm
    _ = d.F1 := d.compiledMap_of_not_mem_S0_of_mem_S1 hxσ10 hxσ1

theorem isGMap_compiledMap :
    IsGMap d.G d.compiledMap := by
  intro σ hσG x
  have hσS0 : σ ∈ relationStabilizer d.S0 := d.S0_invariant hσG
  have hσS1 : σ ∈ relationStabilizer d.S1 := d.S1_invariant hσG
  have hσPack :
      σ ∈ d.K ⊓ markerPointStabilizer d.F0 ⊓ markerPointStabilizer d.F1 := by
    rw [d.exact_intersection]
    exact hσG
  have hσK : σ ∈ d.K := hσPack.1.1
  have hσPayload : σ ∈ d.payload.literalGraphStabilizer := by
    rw [d.payload_stabilizer_eq_K]
    exact hσK
  have hF0 : d.F0.rightAct σ = d.F0 := d.F0_in_fullyFixed σ hσG
  have hF1 : d.F1.rightAct σ = d.F1 := d.F1_in_fullyFixed σ hσG
  have hS0iff : x ∈ d.S0 ↔ x.rightAct σ ∈ d.S0 := hσS0 x
  have hS1iff : x ∈ d.S1 ↔ x.rightAct σ ∈ d.S1 := hσS1 x
  have hSourceIff :
      x ∈ d.payload.source ↔ x.rightAct σ ∈ d.payload.source :=
    MarkerCompatiblePayload.source_mem_iff_rightAct_mem_of_mem_literalGraphStabilizer
      (p := d.payload) hσPayload x
  by_cases hx0 : x ∈ d.S0
  · have hxσ0 : x.rightAct σ ∈ d.S0 := hS0iff.1 hx0
    calc
      d.compiledMap (x.rightAct σ) = d.F0 := d.compiledMap_of_mem_S0 hxσ0
      _ = d.F0.rightAct σ := by simpa [hF0]
      _ = (d.compiledMap x).rightAct σ := by simp [d.compiledMap_of_mem_S0 hx0]
  · by_cases hx1 : x ∈ d.S1
    · have hxσ1 : x.rightAct σ ∈ d.S1 := hS1iff.1 hx1
      calc
        d.compiledMap (x.rightAct σ) = d.F1 :=
          d.compiledMap_of_not_mem_S0_of_mem_S1
            (by intro hxσ0; exact hx0 (hS0iff.2 hxσ0)) hxσ1
        _ = d.F1.rightAct σ := by simpa [hF1]
        _ = (d.compiledMap x).rightAct σ := by
              simp [d.compiledMap_of_not_mem_S0_of_mem_S1 hx0 hx1]
    · by_cases hxS : x ∈ d.payload.source
      · have hxσ0 : x.rightAct σ ∉ d.S0 := by
          intro hxσ0
          exact hx0 (hS0iff.2 hxσ0)
        have hxσ1 : x.rightAct σ ∉ d.S1 := by
          intro hxσ1
          exact hx1 (hS1iff.2 hxσ1)
        have hxσS : x.rightAct σ ∈ d.payload.source := hSourceIff.1 hxS
        calc
          d.compiledMap (x.rightAct σ)
              = d.payload.value (x.rightAct σ) := by
                  simp [d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_mem_source
                    hxσ0 hxσ1 hxσS]
          _ = (d.payload.value x).rightAct σ :=
                MarkerCompatiblePayload.value_rightAct_of_mem_literalGraphStabilizer
                  (p := d.payload) hσPayload hxS
          _ = (d.compiledMap x).rightAct σ := by
                simp [d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_mem_source hx0 hx1 hxS]
      · have hxσ0 : x.rightAct σ ∉ d.S0 := by
          intro hxσ0
          exact hx0 (hS0iff.2 hxσ0)
        have hxσ1 : x.rightAct σ ∉ d.S1 := by
          intro hxσ1
          exact hx1 (hS1iff.2 hxσ1)
        have hxσS : x.rightAct σ ∉ d.payload.source := by
          intro hxσS
          exact hxS (hSourceIff.2 hxσS)
        calc
          d.compiledMap (x.rightAct σ)
              = endpointComplement (x.rightAct σ) := by
                  simp [d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_not_mem_source
                    hxσ0 hxσ1 hxσS]
          _ = (endpointComplement x).rightAct σ := endpointComplement_rightAct x σ
          _ = (d.compiledMap x).rightAct σ := by
                simp [d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_not_mem_source hx0 hx1 hxS]

theorem subgroup_le_Sym_compiledMap :
    d.G ≤ Sym d.compiledMap :=
  IsGMap.le_Sym d.isGMap_compiledMap

theorem Sym_compiledMap_eq :
    Sym d.compiledMap = d.G := by
  apply le_antisymm
  · intro σ hσ
    have hσK : σ ∈ d.K := by
      rw [← d.payload_stabilizer_eq_K]
      exact d.symm_le_payload_literalGraphStabilizer hσ
    have hσF0 : σ ∈ markerPointStabilizer d.F0 :=
      d.symm_le_markerPointStabilizer_F0 hσ
    have hσF1 : σ ∈ markerPointStabilizer d.F1 :=
      d.symm_le_markerPointStabilizer_F1 hσ
    have hσAll :
        σ ∈ d.K ⊓ markerPointStabilizer d.F0 ⊓ markerPointStabilizer d.F1 :=
      ⟨⟨hσK, hσF0⟩, hσF1⟩
    rw [d.exact_intersection] at hσAll
    exact hσAll
  · exact d.subgroup_le_Sym_compiledMap

theorem compiledMap_fixedPointFree [NeZero n] :
    FixedPointFree d.compiledMap := by
  intro x
  by_cases hx0 : x ∈ d.S0
  · simpa [d.compiledMap_of_mem_S0 hx0, eq_comm] using d.S0_nonloop x hx0
  · by_cases hx1 : x ∈ d.S1
    · simpa [d.compiledMap_of_not_mem_S0_of_mem_S1 hx0 hx1, eq_comm] using
        d.S1_nonloop x hx1
    · by_cases hxS : x ∈ d.payload.source
      · rw [d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_mem_source hx0 hx1 hxS]
        exact d.payload_nonloop x hxS
      · rw [d.compiledMap_of_not_mem_S0_of_not_mem_S1_of_not_mem_source hx0 hx1 hxS,
          endpointComplement_eq_complement]
        exact complement_ne_self (n := n) x

theorem toFPFRepresentable [NeZero n] :
    FPFRepresentable d.G := by
  exact ⟨d.compiledMap, d.Sym_compiledMap_eq, d.compiledMap_fixedPointFree⟩

end EndpointMarkerRelocationData

end PermGroupBoolean.Q2fpf
