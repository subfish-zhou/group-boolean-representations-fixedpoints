import PermGroupBoolean.Q2fpf.BlockProfileReplacement
import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- The singleton Boolean header at coordinate `i`. -/
def singletonHeader (i : Fin n) : BoolSeq n := fun j => decide (j = i)

@[simp] theorem singletonHeader_apply (i j : Fin n) :
    singletonHeader i j = decide (j = i) := rfl

@[simp] theorem singletonHeader_rightAct
    (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    (singletonHeader i).rightAct σ = singletonHeader (σ⁻¹ i) := by
  funext j
  simp only [BoolSeq.rightAct_apply, singletonHeader_apply]
  congr 1
  exact propext
    ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
      fun h => by rw [h]; exact σ.apply_symm_apply i⟩

/-- The singleton header family used to recover the block stabilizer. -/
def HeaderAvoiding (M : Set (BoolSeq n)) : Prop :=
  ∀ i : Fin n, singletonHeader i ∉ M

/-- A Boolean sequence is genuinely partial on the block relation `r` when
some `r`-block contains both a true and a false coordinate. -/
def GenuinePartialBlockPattern
    (r : Setoid (Fin n)) (x : BoolSeq n) : Prop :=
  ∃ i j : Fin n, r.r i j ∧ x i = true ∧ x j = false

/-- Every member of `M` is genuinely partial on some `r`-block. -/
def GenuinePartialBlockFamily
    (r : Setoid (Fin n)) (M : Set (BoolSeq n)) : Prop :=
  ∀ x : BoolSeq n, x ∈ M → GenuinePartialBlockPattern r x

/-- The direct partial block-relation compiler: use
`blockInteriorThenComplement` on the genuinely partial family `M`, and
`blockClosureThenComplement` elsewhere. -/
noncomputable def partialBlockRelationMap
    (r : Setoid (Fin n)) (M : Set (BoolSeq n)) :
    BoolSeq n → BoolSeq n :=
  replaceFixedOrbitWithTarget
    (blockClosureThenComplement r) M (blockInteriorThenComplement r)

theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun x : BoolSeq n => x.rightAct σ) := by
  intro x y hxy
  have h := congrArg (fun z => z.rightAct σ⁻¹) hxy
  simpa [← BoolSeq.rightAct_mul] using h

@[simp] theorem blockClosure_singletonHeader_apply_true_iff
    (r : Setoid (Fin n)) (i j : Fin n) :
    blockClosure r (singletonHeader i) j = true ↔ r.r j i := by
  constructor
  · intro hj
    rcases (blockClosure_apply_true_iff r (singletonHeader i) j).1 hj with
      ⟨k, hjk, hk⟩
    have hk' : k = i := by
      simpa [singletonHeader] using hk
    simpa [hk'] using hjk
  · intro hji
    exact (blockClosure_apply_true_iff r (singletonHeader i) j).2
      ⟨i, hji, by simp [singletonHeader]⟩

theorem blockClosureThenComplement_fixedPointFree [NeZero n]
    (r : Setoid (Fin n)) :
    FixedPointFree (blockClosureThenComplement r) := by
  intro x hFix
  have hClosureEq : blockClosure r x = x.complement := by
    have h := congrArg BoolSeq.complement hFix
    simpa [blockClosureThenComplement] using h
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  by_cases hxi : x i = true
  · have hClosureTrue : blockClosure r x i = true :=
      blockClosure_true_of_true r hxi
    have hi := congrFun hClosureEq i
    simp [BoolSeq.complement, hxi, hClosureTrue] at hi
  · have hxiFalse : x i = false := by
      cases h : x i <;> simp [h] at hxi ⊢
    have hi := congrFun hClosureEq i
    have hClosureTrue : blockClosure r x i = true := by
      simpa [BoolSeq.complement, hxiFalse] using hi
    rcases (blockClosure_apply_true_iff r x i).1 hClosureTrue with
      ⟨j, hij, hxjTrue⟩
    have hj := congrFun hClosureEq j
    have hClosureTrue' : blockClosure r x j = true :=
      blockClosure_true_of_true r hxjTrue
    simp [BoolSeq.complement, hxjTrue, hClosureTrue'] at hj

theorem blockInteriorThenComplement_fixedPointFree [NeZero n]
    (r : Setoid (Fin n)) :
    FixedPointFree (blockInteriorThenComplement r) := by
  intro x hFix
  have hInteriorEq : blockInterior r x = x.complement := by
    have h := congrArg BoolSeq.complement hFix
    simpa [blockInteriorThenComplement] using h
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  by_cases hxi : x i = false
  · have hi := congrFun hInteriorEq i
    have hInteriorTrue : blockInterior r x i = true := by
      simpa [BoolSeq.complement, hxi] using hi
    have : x i = true := blockInterior_true_implies_true r hInteriorTrue
    simp [hxi] at this
  · have hxiTrue : x i = true := by
      cases h : x i <;> simp [h] at hxi ⊢
    have hi := congrFun hInteriorEq i
    have hInteriorFalse : blockInterior r x i = false := by
      simpa [BoolSeq.complement, hxiTrue] using hi
    rcases (blockInterior_apply_false_iff r x i).1 hInteriorFalse with
      ⟨j, hij, hxjFalse⟩
    have hj := congrFun hInteriorEq j
    have hInteriorTrue : blockInterior r x j = true := by
      simpa [BoolSeq.complement, hxjFalse] using hj
    have : x j = true := blockInterior_true_implies_true r hInteriorTrue
    simp [hxjFalse] at this

theorem genuinePartialBlockPattern_iff_branchesDiffer
    (r : Setoid (Fin n)) (x : BoolSeq n) :
    GenuinePartialBlockPattern r x ↔
      blockInteriorThenComplement r x ≠ blockClosureThenComplement r x := by
  constructor
  · rintro ⟨i, j, hij, hxi, hxj⟩ hEq
    have hInteriorFalse : blockInterior r x i = false :=
      (blockInterior_apply_false_iff r x i).2 ⟨j, hij, hxj⟩
    have hClosureTrue : blockClosure r x i = true :=
      (blockClosure_apply_true_iff r x i).2 ⟨i, r.refl i, hxi⟩
    have : true = false := by
      simpa [blockInteriorThenComplement, blockClosureThenComplement,
        BoolSeq.complement, hInteriorFalse, hClosureTrue] using congrFun hEq i
    cases this
  · intro hDiff
    rcases (boolSeq_ne_iff_exists
      (blockInteriorThenComplement r x)
      (blockClosureThenComplement r x)).1 hDiff with ⟨i, hi⟩
    have hInteriorFalse : blockInterior r x i = false := by
      by_cases hFalse : blockInterior r x i = false
      · exact hFalse
      · have hTrue : blockInterior r x i = true := by
          cases h : blockInterior r x i <;> simp [h] at hFalse ⊢
        have hxi : x i = true := blockInterior_true_implies_true r hTrue
        have hClosureTrue : blockClosure r x i = true :=
          blockClosure_true_of_true r hxi
        have : False := by
          exact hi (by
            simp [blockInteriorThenComplement, blockClosureThenComplement,
              BoolSeq.complement, hTrue, hClosureTrue])
        exact False.elim this
    have hClosureTrue : blockClosure r x i = true := by
      by_cases hTrue : blockClosure r x i = true
      · exact hTrue
      · have hFalse : blockClosure r x i = false := by
          cases h : blockClosure r x i <;> simp [h] at hTrue ⊢
        have : False := by
          exact hi (by
            simp [blockInteriorThenComplement, blockClosureThenComplement,
              BoolSeq.complement, hInteriorFalse, hFalse])
        exact False.elim this
    rcases (blockClosure_apply_true_iff r x i).1 hClosureTrue with
      ⟨j, hij, hxjTrue⟩
    rcases (blockInterior_apply_false_iff r x i).1 hInteriorFalse with
      ⟨k, hik, hxkFalse⟩
    exact ⟨j, k, r.trans (r.symm hij) hik, hxjTrue, hxkFalse⟩

theorem partialBlockRelationMap_fixedPointFree [NeZero n]
    (r : Setoid (Fin n)) (M : Set (BoolSeq n)) :
    FixedPointFree (partialBlockRelationMap r M) := by
  refine replaceFixedOrbitWithTarget_fixedPointFree
    (f := blockClosureThenComplement r)
    (O := M)
    (t := blockInteriorThenComplement r) ?_ ?_
  · intro x hx
    exact blockInteriorThenComplement_fixedPointFree (r := r) x
  · intro x hx
    exact blockClosureThenComplement_fixedPointFree (r := r) x

theorem blockStabilizer_inf_relationStabilizer_le_Sym_partialBlockRelationMap
    (r : Setoid (Fin n)) (M : Set (BoolSeq n)) :
    blockStabilizer r ⊓ relationStabilizer M ≤ Sym (partialBlockRelationMap r M) := by
  intro σ hσ x
  by_cases hx : x ∈ M
  · have hxσ : x.rightAct σ ∈ M := (hσ.2 x).1 hx
    simpa [partialBlockRelationMap, hx, hxσ] using
      blockInteriorThenComplement_rightAct_of_mem_blockStabilizer r hσ.1 x
  · have hxσ : x.rightAct σ ∉ M := by
      intro hxσ
      exact hx ((hσ.2 x).2 hxσ)
    simpa [partialBlockRelationMap, hx, hxσ] using
      blockClosureThenComplement_rightAct_of_mem_blockStabilizer r hσ.1 x

theorem mem_blockStabilizer_of_mem_Sym_partialBlockRelationMap
    {r : Setoid (Fin n)} {M : Set (BoolSeq n)}
    (hHeader : HeaderAvoiding M)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (partialBlockRelationMap r M)) :
    σ ∈ blockStabilizer r := by
  intro a b
  have hComm := hσ (singletonHeader (σ b))
  simp [partialBlockRelationMap, hHeader b, hHeader (σ b)] at hComm
  have hClosureEq :
      blockClosure r (singletonHeader b) =
        (blockClosure r (singletonHeader (σ b))).rightAct σ := by
    have h := congrArg BoolSeq.complement hComm
    simpa [blockClosureThenComplement, complement_rightAct] using h
  have ha := congrFun hClosureEq a
  have ha' :
      blockClosure r (singletonHeader b) a = true ↔
        ((blockClosure r (singletonHeader (σ b))).rightAct σ) a = true :=
    (Bool.eq_iff_iff).1 ha
  simpa [BoolSeq.rightAct, blockClosure_singletonHeader_apply_true_iff] using ha'

theorem partialBlockRelationMap_ne_blockClosureThenComplement_iff
    {r : Setoid (Fin n)} {M : Set (BoolSeq n)}
    (hPartial : GenuinePartialBlockFamily r M)
    (x : BoolSeq n) :
    partialBlockRelationMap r M x ≠ blockClosureThenComplement r x ↔ x ∈ M := by
  by_cases hx : x ∈ M
  · constructor
    · intro _
      exact hx
    · intro _
      have hDiff :
          blockInteriorThenComplement r x ≠ blockClosureThenComplement r x :=
        (genuinePartialBlockPattern_iff_branchesDiffer r x).1 (hPartial x hx)
      simpa [partialBlockRelationMap, hx] using hDiff
  · constructor
    · intro hDiff
      exact False.elim (hDiff (by simp [partialBlockRelationMap, hx]))
    · intro hx'
      exact False.elim (hx hx')

theorem mem_family_of_mem_Sym_partialBlockRelationMap
    {r : Setoid (Fin n)} {M : Set (BoolSeq n)}
    (hHeader : HeaderAvoiding M)
    (hPartial : GenuinePartialBlockFamily r M)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (partialBlockRelationMap r M))
    {x : BoolSeq n} (hx : x ∈ M) :
    x.rightAct σ ∈ M := by
  have hBlock : σ ∈ blockStabilizer r :=
    mem_blockStabilizer_of_mem_Sym_partialBlockRelationMap
      (r := r) (M := M) hHeader hσ
  have hDiff :
      partialBlockRelationMap r M x ≠ blockClosureThenComplement r x :=
    (partialBlockRelationMap_ne_blockClosureThenComplement_iff
      (r := r) (M := M) hPartial x).2 hx
  have hDiffσ :
      partialBlockRelationMap r M (x.rightAct σ) ≠
        blockClosureThenComplement r (x.rightAct σ) := by
    rw [hσ x, blockClosureThenComplement_rightAct_of_mem_blockStabilizer r hBlock x]
    intro hEq
    apply hDiff
    exact rightAct_injective σ hEq
  exact
    (partialBlockRelationMap_ne_blockClosureThenComplement_iff
      (r := r) (M := M) hPartial (x.rightAct σ)).1 hDiffσ

theorem mem_family_iff_rightAct_mem_of_mem_Sym_partialBlockRelationMap
    {r : Setoid (Fin n)} {M : Set (BoolSeq n)}
    (hHeader : HeaderAvoiding M)
    (hPartial : GenuinePartialBlockFamily r M)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (partialBlockRelationMap r M))
    (x : BoolSeq n) :
    x ∈ M ↔ x.rightAct σ ∈ M := by
  constructor
  · exact mem_family_of_mem_Sym_partialBlockRelationMap hHeader hPartial hσ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym (partialBlockRelationMap r M) :=
      (Sym (partialBlockRelationMap r M)).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ M :=
      mem_family_of_mem_Sym_partialBlockRelationMap
        (r := r) (M := M) hHeader hPartial hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem mem_relationStabilizer_of_mem_Sym_partialBlockRelationMap
    {r : Setoid (Fin n)} {M : Set (BoolSeq n)}
    (hHeader : HeaderAvoiding M)
    (hPartial : GenuinePartialBlockFamily r M)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (partialBlockRelationMap r M)) :
    σ ∈ relationStabilizer M := by
  intro x
  exact
    mem_family_iff_rightAct_mem_of_mem_Sym_partialBlockRelationMap
      (r := r) (M := M) hHeader hPartial hσ x

theorem Sym_partialBlockRelationMap_le
    {r : Setoid (Fin n)} {M : Set (BoolSeq n)}
    (hHeader : HeaderAvoiding M)
    (hPartial : GenuinePartialBlockFamily r M) :
    Sym (partialBlockRelationMap r M) ≤
      blockStabilizer r ⊓ relationStabilizer M := by
  intro σ hσ
  exact ⟨
    mem_blockStabilizer_of_mem_Sym_partialBlockRelationMap
      (r := r) (M := M) hHeader hσ,
    mem_relationStabilizer_of_mem_Sym_partialBlockRelationMap
      (r := r) (M := M) hHeader hPartial hσ⟩

/-- Exact symmetry of the partial block-relation direct compiler. -/
theorem Sym_partialBlockRelationMap_eq
    {r : Setoid (Fin n)} {M : Set (BoolSeq n)}
    (hHeader : HeaderAvoiding M)
    (hPartial : GenuinePartialBlockFamily r M) :
    Sym (partialBlockRelationMap r M) =
      blockStabilizer r ⊓ relationStabilizer M := by
  exact le_antisymm
    (Sym_partialBlockRelationMap_le (r := r) (M := M) hHeader hPartial)
    (blockStabilizer_inf_relationStabilizer_le_Sym_partialBlockRelationMap r M)

/-- Endpoint: an exact meet description of the symmetry group yields an FPF
representation of that subgroup. -/
theorem FPFRepresentable_of_blockStabilizer_inf_relationStabilizer_eq
    [NeZero n]
    {r : Setoid (Fin n)} {M : Set (BoolSeq n)}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hHeader : HeaderAvoiding M)
    (hPartial : GenuinePartialBlockFamily r M)
    (hExact : blockStabilizer r ⊓ relationStabilizer M = G) :
    FPFRepresentable G := by
  refine ⟨partialBlockRelationMap r M, ?_, partialBlockRelationMap_fixedPointFree r M⟩
  rw [Sym_partialBlockRelationMap_eq (r := r) (M := M) hHeader hPartial, hExact]

/-- Equal-block-size public wrapper for the partial block-relation compiler.
The core proofs do not use the uniformity witness, but the datum keeps the
task-facing interface honest without adding unused theorem binders. -/
structure PartialBlockRelationFPFData (n : ℕ) where
  r : Setoid (Fin n)
  M : Set (BoolSeq n)
  blockSize : ℕ
  uniformBlockSize : UniformBlockSize r blockSize
  headerAvoiding : HeaderAvoiding M
  genuinePartial : GenuinePartialBlockFamily r M

namespace PartialBlockRelationFPFData

noncomputable def compiledMap (d : PartialBlockRelationFPFData n) :
    BoolSeq n → BoolSeq n :=
  partialBlockRelationMap d.r d.M

theorem compiledMap_fixedPointFree [NeZero n]
    (d : PartialBlockRelationFPFData n) :
    FixedPointFree d.compiledMap := by
  simpa [compiledMap] using
    (partialBlockRelationMap_fixedPointFree d.r d.M)

theorem Sym_compiledMap_eq
    (d : PartialBlockRelationFPFData n) :
    Sym d.compiledMap = blockStabilizer d.r ⊓ relationStabilizer d.M := by
  simpa [compiledMap] using
    (Sym_partialBlockRelationMap_eq
      (r := d.r) (M := d.M) d.headerAvoiding d.genuinePartial)

theorem toFPFRepresentable [NeZero n]
    (d : PartialBlockRelationFPFData n)
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hExact : blockStabilizer d.r ⊓ relationStabilizer d.M = G) :
    FPFRepresentable G := by
  exact
    FPFRepresentable_of_blockStabilizer_inf_relationStabilizer_eq
      (r := d.r) (M := d.M)
      d.headerAvoiding d.genuinePartial hExact

end PartialBlockRelationFPFData

end PermGroupBoolean.Q2fpf
