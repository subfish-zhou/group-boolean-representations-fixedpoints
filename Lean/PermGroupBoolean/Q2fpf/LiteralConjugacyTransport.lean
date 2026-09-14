import PermGroupBoolean.Q2nono.StructuralTransport_Conjugate
import PermGroupBoolean.Q2fpf.Definitions
import PermGroupBoolean.Q2fpf.EndClRepresentability

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

/-! ## Same-carrier literal conjugacy transport -/

/-- Relabel a subgroup by the coordinate permutation `e`. The orientation is
`g ↦ e⁻¹ g e`, as dictated by `BoolSeq.rightAct`. -/
def relabelSubgroup {n : Nat} (e : Equiv.Perm (Fin n))
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Subgroup (Equiv.Perm (Fin n)) :=
  G.map (Equiv.permCongrHom e :
    Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))

/-- Literal right-action conjugate of a transition function on one carrier:
`x ↦ (f (x.rightAct σ⁻¹)).rightAct σ`. -/
def literalConjugateFunction {n : Nat} (σ : Equiv.Perm (Fin n))
    (f : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  fun x => (f (x.rightAct σ⁻¹)).rightAct σ

@[simp] theorem literalConjugateFunction_apply {n : Nat} (σ : Equiv.Perm (Fin n))
    (f : BoolSeq n → BoolSeq n) (x : BoolSeq n) :
    literalConjugateFunction σ f x = (f (x.rightAct σ⁻¹)).rightAct σ := rfl

@[simp] theorem literalConjugateFunction_eq_relabelFunction_symm {n : Nat}
    (σ : Equiv.Perm (Fin n)) (f : BoolSeq n → BoolSeq n) :
    literalConjugateFunction σ f = relabelFunction σ.symm f := by
  funext x
  rfl

theorem relabelSubgroup_eq_map_conj {n : Nat} (σ : Equiv.Perm (Fin n))
    (G : Subgroup (Equiv.Perm (Fin n))) :
    relabelSubgroup σ G =
      G.map ((MulAut.conj σ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n)) := by
  simp [relabelSubgroup, permCongrHom_eq_conj]

theorem relabelSubgroup_symm_eq_map_conj_inv {n : Nat} (σ : Equiv.Perm (Fin n))
    (G : Subgroup (Equiv.Perm (Fin n))) :
    relabelSubgroup σ.symm G =
      G.map ((MulAut.conj σ⁻¹ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n)) := by
  simpa using (relabelSubgroup_eq_map_conj σ.symm G)

@[simp] theorem pushBoolSeq_symm {n : Nat} (e : Equiv.Perm (Fin n))
    (x : BoolSeq n) :
    pushBoolSeq e.symm x = pullBoolSeq e x := by
  rfl

@[simp] theorem pullBoolSeq_symm {n : Nat} (e : Equiv.Perm (Fin n))
    (x : BoolSeq n) :
    pullBoolSeq e.symm x = pushBoolSeq e x := by
  rfl

@[simp] theorem pullBoolSeq_rightAct_conj {n : Nat}
    (e : Equiv.Perm (Fin n)) (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    pullBoolSeq e (x.rightAct (e * σ * e⁻¹)) = (pullBoolSeq e x).rightAct σ := by
  funext i
  simp [pullBoolSeq, BoolSeq.rightAct, mul_assoc]

@[simp] theorem pushBoolSeq_rightAct_conj {n : Nat}
    (e : Equiv.Perm (Fin n)) (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    pushBoolSeq e (x.rightAct σ) = (pushBoolSeq e x).rightAct (e * σ * e⁻¹) := by
  funext i
  simp [pushBoolSeq, BoolSeq.rightAct, mul_assoc]

/-- Relabeling a `G`-map gives a map for the relabeled subgroup. -/
theorem IsGMap.relabel {n : Nat} (e : Equiv.Perm (Fin n))
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} (hf : IsGMap G f) :
    IsGMap (relabelSubgroup e G) (relabelFunction e f) := by
  intro τ hτ x
  rcases Subgroup.mem_map.mp hτ with ⟨σ, hσ, rfl⟩
  change
    pushBoolSeq e
        (f (pullBoolSeq e (x.rightAct (e.permCongr σ)))) =
      (pushBoolSeq e (f (pullBoolSeq e x))).rightAct (e.permCongr σ)
  rw [pullBoolSeq_rightAct_permCongr, hf σ hσ,
    pushBoolSeq_rightAct_permCongr]

/-- Exact representability transports forward under a coordinate relabeling. -/
theorem Representable.relabel {n : Nat} (e : Equiv.Perm (Fin n))
    {G : Subgroup (Equiv.Perm (Fin n))} (hG : Representable G) :
    Representable (relabelSubgroup e G) := by
  rcases hG with ⟨f, hf⟩
  exact ⟨relabelFunction e f,
    Sym_relabelFunction_eq_map_permCongrHom e f ▸
      congrArg (fun H => H.map
        (Equiv.permCongrHom e :
          Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) hf⟩

/-- Fixed-point-freeness is preserved by a coordinate relabeling. -/
theorem FixedPointFree.relabel {n : Nat} (e : Equiv.Perm (Fin n))
    {f : BoolSeq n → BoolSeq n} (hf : FixedPointFree f) :
    FixedPointFree (relabelFunction e f) := by
  intro x hx
  apply hf (pullBoolSeq e x)
  have := congrArg (pullBoolSeq e) hx
  simpa [relabelFunction] using this

/-- FPF representability transports forward under a coordinate relabeling. -/
theorem FPFRepresentable.relabel {n : Nat} (e : Equiv.Perm (Fin n))
    {G : Subgroup (Equiv.Perm (Fin n))} (hG : FPFRepresentable G) :
    FPFRepresentable (relabelSubgroup e G) := by
  rcases hG with ⟨f, hf, hFPF⟩
  exact ⟨relabelFunction e f,
    Sym_relabelFunction_eq_map_permCongrHom e f ▸
      congrArg (fun H => H.map
        (Equiv.permCongrHom e :
          Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) hf,
    FixedPointFree.relabel e hFPF⟩

/-- Relabeling by `e` and then by `e⁻¹` recovers the original subgroup. -/
theorem relabelSubgroup_symm_relabelSubgroup {n : Nat}
    (e : Equiv.Perm (Fin n)) (G : Subgroup (Equiv.Perm (Fin n))) :
    relabelSubgroup e.symm (relabelSubgroup e G) = G := by
  ext σ
  constructor
  · rintro ⟨τ, ⟨ρ, hρ, rfl⟩, rfl⟩
    convert hρ using 1
    ext i
    simp
  · intro hσ
    refine ⟨e.permCongr σ, ⟨σ, hσ, rfl⟩, ?_⟩
    ext i
    simp

/-- Representability transports in both directions across a relabeling. -/
theorem representable_relabel_iff {n : Nat} (e : Equiv.Perm (Fin n))
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Representable (relabelSubgroup e G) ↔ Representable G := by
  constructor
  · intro h
    have := Representable.relabel e.symm h
    rw [relabelSubgroup_symm_relabelSubgroup] at this
    exact this
  · exact fun h => Representable.relabel e h

/-- FPF representability transports in both directions across a relabeling. -/
theorem fpfRepresentable_relabel_iff {n : Nat} (e : Equiv.Perm (Fin n))
    (G : Subgroup (Equiv.Perm (Fin n))) :
    FPFRepresentable (relabelSubgroup e G) ↔ FPFRepresentable G := by
  constructor
  · intro h
    have := FPFRepresentable.relabel e.symm h
    rw [relabelSubgroup_symm_relabelSubgroup] at this
    exact this
  · exact fun h => FPFRepresentable.relabel e h

/-- Exact `Sym` transport in the literal conjugacy orientation
`g ↦ σ⁻¹ * g * σ`. -/
theorem Sym_literalConjugateFunction_eq_map_conj_inv {n : Nat}
    (σ : Equiv.Perm (Fin n)) (f : BoolSeq n → BoolSeq n) :
    Sym (literalConjugateFunction σ f) =
      (Sym f).map ((MulAut.conj σ⁻¹ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n)) := by
  simpa [literalConjugateFunction_eq_relabelFunction_symm, permCongrHom_eq_conj] using
    (Sym_relabelFunction_eq_map_permCongrHom (e := σ.symm) f)

/-- Literal fixed-point-freeness transport along `σ⁻¹ • _ • σ` on coordinates. -/
theorem FixedPointFree.literalConjugate {n : Nat} (σ : Equiv.Perm (Fin n))
    {f : BoolSeq n → BoolSeq n} (hf : FixedPointFree f) :
    FixedPointFree (literalConjugateFunction σ f) := by
  simpa [literalConjugateFunction_eq_relabelFunction_symm] using
    (FixedPointFree.relabel (e := σ.symm) hf)

/-- FPF representability transport in literal right-action conjugacy direction. -/
theorem FPFRepresentable.conjugate {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n))
    (hG : FPFRepresentable G) :
    FPFRepresentable
      (G.map ((MulAut.conj σ⁻¹ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) := by
  simpa [relabelSubgroup, permCongrHom_eq_conj] using
    (FPFRepresentable.relabel (e := σ.symm) (G := G) hG)

/-- FPF representability transport endpoint with explicit subgroup equality. -/
theorem FPFRepresentable.of_eq_conjugate {n : Nat}
    {G G' : Subgroup (Equiv.Perm (Fin n))} (σ : Equiv.Perm (Fin n))
    (hG : FPFRepresentable G)
    (hG' : G' =
      G.map ((MulAut.conj σ⁻¹ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) :
    FPFRepresentable G' := by
  rw [hG']
  exact FPFRepresentable.conjugate G σ hG

/-- Endomorphism-closure membership is equivariant under coordinate
relabeling. This is the reusable transport surface behind negative endpoints. -/
theorem mem_EndCl_relabel_iff {n : Nat} (e : Equiv.Perm (Fin n))
    (G : Subgroup (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n)) :
    e.permCongr τ ∈ EndCl (relabelSubgroup e G) ↔ τ ∈ EndCl G := by
  constructor
  · intro hτ f hf A
    let f' := relabelFunction e f
    have hf' : IsGMap (relabelSubgroup e G) f' := IsGMap.relabel e hf
    have h := hτ f' hf' (pushBoolSeq e A)
    have h' := congrArg (pullBoolSeq e) h
    simpa only [f', relabelFunction, pullBoolSeq_rightAct_permCongr,
      pull_pushBoolSeq] using h'
  · intro hτ f hf A
    let f' := relabelFunction e.symm f
    have hf' : IsGMap G f' := by
      intro σ hσ x
      have hmap : e.permCongr σ ∈ relabelSubgroup e G :=
        ⟨σ, hσ, rfl⟩
      have h := hf (e.permCongr σ) hmap (pushBoolSeq e x)
      have h' := congrArg (pullBoolSeq e) h
      simpa only [f', relabelFunction, Equiv.symm_symm,
        pushBoolSeq_symm, pullBoolSeq_symm, pull_pushBoolSeq,
        pullBoolSeq_rightAct_permCongr,
        pushBoolSeq_rightAct_permCongr] using h'
    have h := hτ f' hf' (pullBoolSeq e A)
    have h' := congrArg (pushBoolSeq e) h
    simpa only [f', relabelFunction, Equiv.symm_symm,
      pushBoolSeq_symm, pullBoolSeq_symm, push_pullBoolSeq,
      pushBoolSeq_rightAct_permCongr] using h'

/-- The whole `EndCl` subgroup commutes with coordinate relabeling. -/
theorem EndCl_relabelSubgroup {n : Nat} (e : Equiv.Perm (Fin n))
    (G : Subgroup (Equiv.Perm (Fin n))) :
    EndCl (relabelSubgroup e G) = relabelSubgroup e (EndCl G) := by
  ext τ
  constructor
  · intro hτ
    let σ := e.permCongr.symm τ
    have hστ : e.permCongr σ = τ :=
      Equiv.apply_symm_apply e.permCongr τ
    refine ⟨σ, ?_, hστ⟩
    exact (mem_EndCl_relabel_iff e G σ).mp (hστ ▸ hτ)
  · rintro ⟨σ, hσ, rfl⟩
    exact (mem_EndCl_relabel_iff e G σ).mpr hσ

/-- Non-representability transports forward under coordinate relabeling. -/
theorem notRepresentable_relabel {n : Nat} (e : Equiv.Perm (Fin n))
    {G : Subgroup (Equiv.Perm (Fin n))} (hG : ¬ Representable G) :
    ¬ Representable (relabelSubgroup e G) :=
  fun h => hG ((representable_relabel_iff e G).mp h)

/-- Literal fixed-set transport on one carrier under relabeling. -/
theorem mem_fullyFixed_relabelSubgroup_iff {n : Nat} (e : Equiv.Perm (Fin n))
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    x ∈ fullyFixed (relabelSubgroup e G) ↔ pullBoolSeq e x ∈ fullyFixed G := by
  constructor
  · intro hx σ hσ
    have hτ : e.permCongr σ ∈ relabelSubgroup e G := ⟨σ, hσ, rfl⟩
    have hfix : x.rightAct (e.permCongr σ) = x := hx (e.permCongr σ) hτ
    have hpull : pullBoolSeq e (x.rightAct (e.permCongr σ)) = pullBoolSeq e x :=
      congrArg (pullBoolSeq e) hfix
    rw [pullBoolSeq_rightAct_permCongr] at hpull
    exact hpull
  · intro hx τ hτ
    rcases Subgroup.mem_map.mp hτ with ⟨σ, hσ, rfl⟩
    have hfix : (pullBoolSeq e x).rightAct σ = pullBoolSeq e x := hx σ hσ
    have hpush : pushBoolSeq e ((pullBoolSeq e x).rightAct σ) = pushBoolSeq e (pullBoolSeq e x) :=
      congrArg (pushBoolSeq e) hfix
    rw [pushBoolSeq_rightAct_permCongr, push_pullBoolSeq] at hpush
    exact hpush

/-- Transport of active labels under same-carrier relabeling. -/
noncomputable def ActiveFPFLabel.relabel {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (e : Equiv.Perm (Fin n)) (α : ActiveFPFLabel G) :
    ActiveFPFLabel (relabelSubgroup e G) where
  source := {x | pullBoolSeq e x ∈ α.source}
  label := relabelFunction e α.label
  source_outside := by
    intro x hx
    have hxOutside : pullBoolSeq e x ∉ fullyFixed G := α.source_outside hx
    intro hxFixed
    apply hxOutside
    exact (mem_fullyFixed_relabelSubgroup_iff e G x).1 hxFixed
  source_invariant := by
    intro x hx τ hτ
    rcases Subgroup.mem_map.mp hτ with ⟨σ, hσ, rfl⟩
    have h : (pullBoolSeq e x).rightAct σ ∈ α.source :=
      α.source_invariant (pullBoolSeq e x) hx σ hσ
    rw [← pullBoolSeq_rightAct_permCongr] at h
    exact h
  source_transitive := by
    intro x hx y hy
    rcases α.source_transitive (pullBoolSeq e x) hx (pullBoolSeq e y) hy with ⟨σ, hσeq⟩
    refine ⟨⟨e.permCongr (σ : Equiv.Perm (Fin n)), ⟨(σ : Equiv.Perm (Fin n)), σ.property, rfl⟩⟩, ?_⟩
    have hpush : pushBoolSeq e (pullBoolSeq e y) =
        pushBoolSeq e ((pullBoolSeq e x).rightAct (σ : Equiv.Perm (Fin n))) :=
      congrArg (pushBoolSeq e) hσeq
    rw [push_pullBoolSeq, pushBoolSeq_rightAct_permCongr, push_pullBoolSeq] at hpush
    exact hpush
  equivariant := by
    intro τ hτ x hx
    rcases Subgroup.mem_map.mp hτ with ⟨σ, hσ, rfl⟩
    change
      pushBoolSeq e (α.label (pullBoolSeq e (x.rightAct (e.permCongr σ)))) =
        (pushBoolSeq e (α.label (pullBoolSeq e x))).rightAct (e.permCongr σ)
    rw [pullBoolSeq_rightAct_permCongr,
      α.equivariant σ hσ (pullBoolSeq e x) hx,
      pushBoolSeq_rightAct_permCongr]
  fpf := by
    intro x hx hfix
    have hpull : α.label (pullBoolSeq e x) = pullBoolSeq e x := by
      have h := congrArg (pullBoolSeq e) hfix
      simpa [relabelFunction] using h
    exact α.fpf (pullBoolSeq e x) hx hpull
  active := by
    rcases α.active with ⟨x, hx, hOutside⟩
    refine ⟨pushBoolSeq e x, by simpa, ?_⟩
    intro hFix
    have hPull :
        pullBoolSeq e (relabelFunction e α.label (pushBoolSeq e x)) ∈ fullyFixed G :=
      (mem_fullyFixed_relabelSubgroup_iff e G
        (relabelFunction e α.label (pushBoolSeq e x))).1 hFix
    exact hOutside (by simpa [relabelFunction] using hPull)

/-- Active labels transport in literal conjugacy orientation
`g ↦ σ⁻¹ * g * σ`. -/
noncomputable def ActiveFPFLabel.conjugate {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))} (σ : Equiv.Perm (Fin n))
    (α : ActiveFPFLabel G) :
    ActiveFPFLabel
      (G.map ((MulAut.conj σ⁻¹ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) := by
  simpa [relabelSubgroup, permCongrHom_eq_conj] using
    (α.relabel σ.symm)

@[simp] theorem pushBoolSeq_zero {n : Nat} (e : Equiv.Perm (Fin n)) :
    pushBoolSeq e (BoolSeq.zero : BoolSeq n) = BoolSeq.zero := by
  funext i
  rfl

@[simp] theorem pullBoolSeq_zero {n : Nat} (e : Equiv.Perm (Fin n)) :
    pullBoolSeq e (BoolSeq.zero : BoolSeq n) = BoolSeq.zero := by
  funext i
  rfl

/-- Pairwise transport of `(BoolSeq n × BoolSeq n)` by coordinate relabeling. -/
def pullPair {n : Nat} (e : Equiv.Perm (Fin n))
    (p : BoolSeq n × BoolSeq n) : BoolSeq n × BoolSeq n :=
  (pullBoolSeq e p.1, pullBoolSeq e p.2)

/-- Inverse pairwise transport of `(BoolSeq n × BoolSeq n)`. -/
def pushPair {n : Nat} (e : Equiv.Perm (Fin n))
    (p : BoolSeq n × BoolSeq n) : BoolSeq n × BoolSeq n :=
  (pushBoolSeq e p.1, pushBoolSeq e p.2)

@[simp] theorem pullPair_pushPair {n : Nat} (e : Equiv.Perm (Fin n))
    (p : BoolSeq n × BoolSeq n) :
    pullPair e (pushPair e p) = p := by
  cases p
  simp [pullPair, pushPair]

@[simp] theorem pushPair_pullPair {n : Nat} (e : Equiv.Perm (Fin n))
    (p : BoolSeq n × BoolSeq n) :
    pushPair e (pullPair e p) = p := by
  cases p
  simp [pullPair, pushPair]

/-- Relabeling of pair-graphs by pulling both coordinates back along `e`. -/
def relabelPairSet {n : Nat} (e : Equiv.Perm (Fin n))
    (Γ : Set (BoolSeq n × BoolSeq n)) : Set (BoolSeq n × BoolSeq n) :=
  { p | pullPair e p ∈ Γ }

/-- Membership in `relabelSubgroup` on the literal image element `e.permCongr σ`. -/
theorem mem_relabelSubgroup_iff {n : Nat} (e : Equiv.Perm (Fin n))
    (U : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    e.permCongr σ ∈ relabelSubgroup e U ↔ σ ∈ U := by
  constructor
  · intro hσ
    rcases Subgroup.mem_map.mp hσ with ⟨τ, hτ, hEq⟩
    exact e.permCongr.injective hEq ▸ hτ
  · intro hσ
    exact ⟨σ, hσ, rfl⟩

/-- Membership in `outsideStab` is equivariant under same-carrier relabeling. -/
theorem mem_outsideStab_relabel_iff {n : Nat} (e : Equiv.Perm (Fin n))
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    e.permCongr σ ∈ outsideStab (relabelSubgroup e G) ↔ σ ∈ outsideStab G := by
  constructor
  · intro hσ y hy
    have hy' : pushBoolSeq e y ∈ fullyFixed (relabelSubgroup e G) := by
      exact (mem_fullyFixed_relabelSubgroup_iff e G (pushBoolSeq e y)).2
        (by simpa using hy)
    have hfix : (pushBoolSeq e y).rightAct (e.permCongr σ) = pushBoolSeq e y := hσ _ hy'
    have hpull : pullBoolSeq e ((pushBoolSeq e y).rightAct (e.permCongr σ)) =
        pullBoolSeq e (pushBoolSeq e y) := congrArg (pullBoolSeq e) hfix
    rw [pullBoolSeq_rightAct_permCongr, pull_pushBoolSeq] at hpull
    exact hpull
  · intro hσ x hx
    have hx' : pullBoolSeq e x ∈ fullyFixed G :=
      (mem_fullyFixed_relabelSubgroup_iff e G x).1 hx
    have hfix : (pullBoolSeq e x).rightAct σ = pullBoolSeq e x := hσ _ hx'
    have hpush : pushBoolSeq e ((pullBoolSeq e x).rightAct σ) =
        pushBoolSeq e (pullBoolSeq e x) := congrArg (pushBoolSeq e) hfix
    rw [pushBoolSeq_rightAct_permCongr, push_pullBoolSeq] at hpush
    exact hpush

/-- Outside stabilizers commute with same-carrier relabeling. -/
theorem outsideStab_relabelSubgroup {n : Nat} (e : Equiv.Perm (Fin n))
    (G : Subgroup (Equiv.Perm (Fin n))) :
    outsideStab (relabelSubgroup e G) = relabelSubgroup e (outsideStab G) := by
  ext τ
  constructor
  · intro hτ
    let σ := e.permCongr.symm τ
    have hστ : e.permCongr σ = τ := Equiv.apply_symm_apply e.permCongr τ
    refine ⟨σ, ?_, hστ⟩
    exact (mem_outsideStab_relabel_iff e G σ).mp (hστ ▸ hτ)
  · rintro ⟨σ, hσ, rfl⟩
    exact (mem_outsideStab_relabel_iff e G σ).mpr hσ

/-- Relabeling preserves pairwise source disjointness for active label families. -/
theorem sourcePairwiseDisjoint_relabel {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (e : Equiv.Perm (Fin n))
    {labels : List (ActiveFPFLabel G)}
    (hdisj : sourcePairwiseDisjoint labels) :
    sourcePairwiseDisjoint
      (G := relabelSubgroup e G)
      (labels.map (fun α => α.relabel e)) := by
  intro α' hα' β' hβ' hne
  rcases List.mem_map.mp hα' with ⟨α, hα, rfl⟩
  rcases List.mem_map.mp hβ' with ⟨β, hβ, rfl⟩
  have hαβ : α ≠ β := by
    intro hEq
    apply hne
    simp [hEq]
  refine Set.disjoint_left.mpr ?_
  intro x hxα hxβ
  have hxα' : pullBoolSeq e x ∈ α.source := by simpa using hxα
  have hxβ' : pullBoolSeq e x ∈ β.source := by simpa using hxβ
  exact Set.disjoint_left.mp (hdisj α hα β hβ hαβ) hxα' hxβ'

theorem selectedSource_relabelMap_iff {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (e : Equiv.Perm (Fin n)) (labels : List (ActiveFPFLabel G))
    (x : BoolSeq n) :
    x ∈ selectedSource (G := relabelSubgroup e G)
      (labels.map (fun α => α.relabel e)) ↔
      pullBoolSeq e x ∈ selectedSource (G := G) labels := by
  constructor
  · rintro ⟨α', hα', hx⟩
    rcases List.mem_map.mp hα' with ⟨α, hα, rfl⟩
    exact ⟨α, hα, hx⟩
  · rintro ⟨α, hα, hx⟩
    exact ⟨α.relabel e, List.mem_map.mpr ⟨α, hα, rfl⟩, hx⟩

theorem selectedSource_relabelMap {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (e : Equiv.Perm (Fin n)) (labels : List (ActiveFPFLabel G)) :
    selectedSource (G := relabelSubgroup e G)
      (labels.map (fun α => α.relabel e)) =
      {x | pullBoolSeq e x ∈ selectedSource (G := G) labels} := by
  ext x
  exact selectedSource_relabelMap_iff e labels x

theorem labelGraph_relabel_iff {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (e : Equiv.Perm (Fin n)) (α : ActiveFPFLabel G) (p : BoolSeq n × BoolSeq n) :
    p ∈ labelGraph (G := relabelSubgroup e G) (α.relabel e) ↔
      pullPair e p ∈ labelGraph (G := G) α := by
  constructor
  · intro hp
    refine ⟨hp.1, ?_⟩
    have hpull : pullBoolSeq e p.2 = pullBoolSeq e (relabelFunction e α.label p.1) :=
      congrArg (pullBoolSeq e) hp.2
    simpa [pullPair, relabelFunction] using hpull
  · intro hp
    refine ⟨hp.1, ?_⟩
    have hpush : pushBoolSeq e (pullBoolSeq e p.2) =
        pushBoolSeq e (α.label (pullBoolSeq e p.1)) :=
      congrArg (pushBoolSeq e) hp.2
    simpa [relabelFunction] using hpush

theorem selectedGraph_relabelMap_iff {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (e : Equiv.Perm (Fin n)) (labels : List (ActiveFPFLabel G))
    (p : BoolSeq n × BoolSeq n) :
    p ∈ selectedGraph (G := relabelSubgroup e G)
      (labels.map (fun α => α.relabel e)) ↔
      pullPair e p ∈ selectedGraph (G := G) labels := by
  constructor
  · rintro ⟨α', hα', hp⟩
    rcases List.mem_map.mp hα' with ⟨α, hα, rfl⟩
    exact ⟨α, hα, (labelGraph_relabel_iff e α p).mp hp⟩
  · rintro ⟨α, hα, hp⟩
    exact ⟨α.relabel e, List.mem_map.mpr ⟨α, hα, rfl⟩, (labelGraph_relabel_iff e α p).mpr hp⟩

theorem selectedGraph_relabelMap {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (e : Equiv.Perm (Fin n)) (labels : List (ActiveFPFLabel G)) :
    selectedGraph (G := relabelSubgroup e G)
      (labels.map (fun α => α.relabel e)) =
      relabelPairSet e (selectedGraph (G := G) labels) := by
  ext p
  exact selectedGraph_relabelMap_iff e labels p

theorem zeroBackground_relabelMap_iff {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (e : Equiv.Perm (Fin n)) (labels : List (ActiveFPFLabel G))
    (p : BoolSeq n × BoolSeq n) :
    p ∈ zeroBackground (G := relabelSubgroup e G)
      (labels.map (fun α => α.relabel e)) ↔
      pullPair e p ∈ zeroBackground (G := G) labels := by
  constructor
  · intro hp
    refine ⟨?_, ?_, ?_⟩
    · intro hFixed
      exact hp.1 ((mem_fullyFixed_relabelSubgroup_iff e G p.1).2 hFixed)
    · intro hSel
      exact hp.2.1 ((selectedSource_relabelMap_iff e labels p.1).2 hSel)
    · simpa [pullPair, hp.2.2]
  · intro hp
    refine ⟨?_, ?_, ?_⟩
    · intro hFixed
      exact hp.1 ((mem_fullyFixed_relabelSubgroup_iff e G p.1).1 hFixed)
    · intro hSel
      exact hp.2.1 ((selectedSource_relabelMap_iff e labels p.1).1 hSel)
    · have hpush : pushBoolSeq e (pullBoolSeq e p.2) = pushBoolSeq e BoolSeq.zero :=
        congrArg (pushBoolSeq e) hp.2.2
      simpa using hpush

theorem zeroBackground_relabelMap {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (e : Equiv.Perm (Fin n)) (labels : List (ActiveFPFLabel G)) :
    zeroBackground (G := relabelSubgroup e G)
      (labels.map (fun α => α.relabel e)) =
      relabelPairSet e (zeroBackground (G := G) labels) := by
  ext p
  exact zeroBackground_relabelMap_iff e labels p

theorem residualGraphOf_relabelMap_iff {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (e : Equiv.Perm (Fin n)) (labels : List (ActiveFPFLabel G))
    (p : BoolSeq n × BoolSeq n) :
    p ∈ residualGraphOf (G := relabelSubgroup e G)
      (labels.map (fun α => α.relabel e)) ↔
      pullPair e p ∈ residualGraphOf (G := G) labels := by
  constructor
  · intro hp
    rcases hp with hpSel | hpZero
    · exact Or.inl ((selectedGraph_relabelMap_iff e labels p).mp hpSel)
    · exact Or.inr ((zeroBackground_relabelMap_iff e labels p).mp hpZero)
  · intro hp
    rcases hp with hpSel | hpZero
    · exact Or.inl ((selectedGraph_relabelMap_iff e labels p).mpr hpSel)
    · exact Or.inr ((zeroBackground_relabelMap_iff e labels p).mpr hpZero)

theorem residualGraphOf_relabelMap {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (e : Equiv.Perm (Fin n)) (labels : List (ActiveFPFLabel G)) :
    residualGraphOf (G := relabelSubgroup e G)
      (labels.map (fun α => α.relabel e)) =
      relabelPairSet e (residualGraphOf (G := G) labels) := by
  ext p
  exact residualGraphOf_relabelMap_iff e labels p

theorem preservesPairwise_relabelPairSet_iff {n : Nat}
    (e : Equiv.Perm (Fin n))
    (Γ : Set (BoolSeq n × BoolSeq n)) (σ : Equiv.Perm (Fin n)) :
    preservesPairwise (relabelPairSet e Γ) (e.permCongr σ) ↔
      preservesPairwise Γ σ := by
  constructor
  · intro h p hp
    have h' :
        ((pushPair e p).1.rightAct (e.permCongr σ),
          (pushPair e p).2.rightAct (e.permCongr σ)) ∈ relabelPairSet e Γ :=
      h (pushPair e p) (by simpa [relabelPairSet, pullPair, pushPair] using hp)
    have h'' :
        (pullBoolSeq e ((pushPair e p).1.rightAct (e.permCongr σ)),
          pullBoolSeq e ((pushPair e p).2.rightAct (e.permCongr σ))) ∈ Γ := by
      simpa [relabelPairSet, pullPair] using h'
    simpa [pushPair] using h''
  · intro h p hp
    have h' :
        ((pullPair e p).1.rightAct σ, (pullPair e p).2.rightAct σ) ∈ Γ :=
      h (pullPair e p) hp
    have h'' :
        (pullBoolSeq e (p.1.rightAct (e.permCongr σ)),
          pullBoolSeq e (p.2.rightAct (e.permCongr σ))) ∈ Γ := by
      simpa [pullPair] using h'
    simpa [relabelPairSet, pullPair] using h''

theorem mem_graphStabIn_relabel_iff {n : Nat} (e : Equiv.Perm (Fin n))
    (U : Subgroup (Equiv.Perm (Fin n)))
    (Γ : Set (BoolSeq n × BoolSeq n)) (σ : Equiv.Perm (Fin n)) :
    e.permCongr σ ∈ graphStabIn (relabelSubgroup e U) (relabelPairSet e Γ) ↔
      σ ∈ graphStabIn U Γ := by
  constructor
  · intro hσ
    rcases (graphStabIn_mem_iff (relabelSubgroup e U) (relabelPairSet e Γ) (e.permCongr σ)).1 hσ with
      ⟨hU, hF, hB⟩
    refine (graphStabIn_mem_iff U Γ σ).2 ?_
    refine ⟨(mem_relabelSubgroup_iff e U σ).1 hU, ?_, ?_⟩
    · exact (preservesPairwise_relabelPairSet_iff e Γ σ).1 hF
    · have hB' : preservesPairwise (relabelPairSet e Γ) (e.permCongr σ⁻¹) := by
        simpa using hB
      exact (preservesPairwise_relabelPairSet_iff e Γ σ⁻¹).1 hB'
  · intro hσ
    rcases (graphStabIn_mem_iff U Γ σ).1 hσ with ⟨hU, hF, hB⟩
    refine (graphStabIn_mem_iff (relabelSubgroup e U) (relabelPairSet e Γ) (e.permCongr σ)).2 ?_
    refine ⟨(mem_relabelSubgroup_iff e U σ).2 hU, ?_, ?_⟩
    · exact (preservesPairwise_relabelPairSet_iff e Γ σ).2 hF
    · have hB' : preservesPairwise (relabelPairSet e Γ) (e.permCongr σ⁻¹) :=
        (preservesPairwise_relabelPairSet_iff e Γ σ⁻¹).2 hB
      simpa using hB'

theorem graphStabIn_relabelSubgroup {n : Nat} (e : Equiv.Perm (Fin n))
    (U : Subgroup (Equiv.Perm (Fin n)))
    (Γ : Set (BoolSeq n × BoolSeq n)) :
    graphStabIn (relabelSubgroup e U) (relabelPairSet e Γ) =
      relabelSubgroup e (graphStabIn U Γ) := by
  ext τ
  constructor
  · intro hτ
    let σ := e.permCongr.symm τ
    have hστ : e.permCongr σ = τ := Equiv.apply_symm_apply e.permCongr τ
    refine ⟨σ, ?_, hστ⟩
    exact (mem_graphStabIn_relabel_iff e U Γ σ).mp (hστ ▸ hτ)
  · rintro ⟨σ, hσ, rfl⟩
    exact (mem_graphStabIn_relabel_iff e U Γ σ).mpr hσ

/-- Recoverability transports forward under same-carrier relabeling with the
actual W4 residual graph semantics. -/
theorem RecoverableActiveBaseSelection.relabel {n : Nat}
    (e : Equiv.Perm (Fin n))
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hG : RecoverableActiveBaseSelection G) :
    RecoverableActiveBaseSelection (relabelSubgroup e G) := by
  rcases hG with ⟨labels, hne, hdisj, hExact⟩
  refine ⟨labels.map (fun α => α.relabel e), by simpa using hne, ?_, ?_⟩
  · exact sourcePairwiseDisjoint_relabel e hdisj
  · calc
      graphStabIn (outsideStab (relabelSubgroup e G))
          (residualGraphOf (G := relabelSubgroup e G)
            (labels.map (fun α => α.relabel e)))
          =
        graphStabIn (relabelSubgroup e (outsideStab G))
          (relabelPairSet e (residualGraphOf (G := G) labels)) := by
            simp [outsideStab_relabelSubgroup, residualGraphOf_relabelMap]
      _ = relabelSubgroup e (graphStabIn (outsideStab G) (residualGraphOf (G := G) labels)) := by
            simpa using graphStabIn_relabelSubgroup e (outsideStab G) (residualGraphOf (G := G) labels)
      _ = relabelSubgroup e G := by simpa [hExact]

/-- Recoverability transports in literal conjugacy orientation
`g ↦ σ⁻¹ * g * σ`. -/
theorem RecoverableActiveBaseSelection.conjugate {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n))
    (hG : RecoverableActiveBaseSelection G) :
    RecoverableActiveBaseSelection
      (G.map ((MulAut.conj σ⁻¹ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) := by
  simpa [relabelSubgroup, permCongrHom_eq_conj] using
    (RecoverableActiveBaseSelection.relabel (e := σ.symm) hG)

/-- A same-carrier coordinate-conjugacy certificate from `actual` to
`canonical`. -/
structure SameCarrierConjugacy {n : Nat}
    (actual canonical : Subgroup (Equiv.Perm (Fin n))) where
  relabel : Equiv.Perm (Fin n)
  canonical_eq : canonical = relabelSubgroup relabel actual

namespace SameCarrierConjugacy

theorem representable_canonical {n : Nat}
    {actual canonical : Subgroup (Equiv.Perm (Fin n))}
    (c : SameCarrierConjugacy actual canonical)
    (h : Representable actual) : Representable canonical := by
  rw [c.canonical_eq]
  exact Representable.relabel c.relabel h

theorem representable_actual {n : Nat}
    {actual canonical : Subgroup (Equiv.Perm (Fin n))}
    (c : SameCarrierConjugacy actual canonical)
    (h : Representable canonical) : Representable actual := by
  rw [c.canonical_eq] at h
  exact (representable_relabel_iff c.relabel actual).mp h

theorem fpf_canonical {n : Nat}
    {actual canonical : Subgroup (Equiv.Perm (Fin n))}
    (c : SameCarrierConjugacy actual canonical)
    (h : FPFRepresentable actual) : FPFRepresentable canonical := by
  rw [c.canonical_eq]
  exact FPFRepresentable.relabel c.relabel h

theorem fpf_actual {n : Nat}
    {actual canonical : Subgroup (Equiv.Perm (Fin n))}
    (c : SameCarrierConjugacy actual canonical)
    (h : FPFRepresentable canonical) : FPFRepresentable actual := by
  rw [c.canonical_eq] at h
  exact (fpfRepresentable_relabel_iff c.relabel actual).mp h

theorem notRepresentable_canonical {n : Nat}
    {actual canonical : Subgroup (Equiv.Perm (Fin n))}
    (c : SameCarrierConjugacy actual canonical)
    (h : ¬ Representable actual) : ¬ Representable canonical := by
  rw [c.canonical_eq]
  exact notRepresentable_relabel c.relabel h

theorem notRepresentable_actual {n : Nat}
    {actual canonical : Subgroup (Equiv.Perm (Fin n))}
    (c : SameCarrierConjugacy actual canonical)
    (h : ¬ Representable canonical) : ¬ Representable actual :=
  fun hactual => h (c.representable_canonical hactual)

end SameCarrierConjugacy

end PermGroupBoolean.Q2fpf
