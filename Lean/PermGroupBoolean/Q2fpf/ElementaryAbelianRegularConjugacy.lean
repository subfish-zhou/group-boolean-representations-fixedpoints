import PermGroupBoolean.Q2fpf.CanonicalCyclicActionDirectFPF
import PermGroupBoolean.Q2fpf.CanonicalElementaryAbelianMultiLaneFPF
import PermGroupBoolean.Q2fpf.CanonicalElementaryAbelianRegularFPF
import PermGroupBoolean.Q2fpf.LiteralConjugacyTransport

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

noncomputable section

/-! ## Canonical coordinate transports and rank dispatch -/

/-- The fixed relabeling from the public little-endian EAB carrier to the
carrier numbering used by the R1288 construction. -/
noncomputable def canonicalEABToR1288Relabel (k : ℕ) :
    Equiv.Perm (Fin (2 ^ k)) :=
  (littleEndianBitsEquiv k).trans (bitVectorFinEquiv k)

theorem canonicalEABToR1288Relabel_permCongr
    (k : ℕ) (t : Fin (2 ^ k)) :
    (canonicalEABToR1288Relabel k).permCongr (eabTranslation k t) =
      canonicalTranslation k (littleEndianBitsEquiv k t) := by
  apply Equiv.ext
  intro x
  apply (bitVectorFinEquiv k).symm.injective
  simp only [canonicalEABToR1288Relabel, canonicalTranslation,
    Equiv.permCongr_apply, Equiv.trans_apply, bitTranslation_apply,
    eabTranslation_apply]
  rw [littleEndianBits_xor]
  simp only [Equiv.symm_trans_apply, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply]
  rfl

/-- The public little-endian canonical group is relabeled to the canonical
translation group used by R1288. -/
theorem relabelSubgroup_canonicalRegularEAB_eq_r1288 (k : ℕ) :
    relabelSubgroup (canonicalEABToR1288Relabel k) (canonicalRegularEAB k) =
      canonicalRegularTranslations k := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    rcases (mem_canonicalRegularEAB_iff k τ).mp hτ with ⟨t, rfl⟩
    apply (mem_canonicalRegularTranslations_iff (k := k)).2
    exact ⟨littleEndianBitsEquiv k t,
      canonicalEABToR1288Relabel_permCongr k t⟩
  · intro hσ
    rcases (mem_canonicalRegularTranslations_iff (k := k)).1 hσ with ⟨u, rfl⟩
    let t : Fin (2 ^ k) := (littleEndianBitsEquiv k).symm u
    refine ⟨eabTranslation k t, (mem_canonicalRegularEAB_iff k _).2
      ⟨t, rfl⟩, ?_⟩
    simpa [t] using canonicalEABToR1288Relabel_permCongr k t

/-- Fixed same-carrier conjugacy from the public canonical EAB group to the
R1288 canonical translation group. -/
noncomputable def canonicalEABToR1288SameCarrierConjugacy (k : ℕ) :
    SameCarrierConjugacy (canonicalRegularEAB k)
      (canonicalRegularTranslations k) where
  relabel := canonicalEABToR1288Relabel k
  canonical_eq := (relabelSubgroup_canonicalRegularEAB_eq_r1288 k).symm

private theorem eabTranslation_one_ne_one :
    eabTranslation 1 (1 : Fin 2) ≠ 1 := by
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
  have h0v := congrArg Fin.val h0
  change Nat.xor 0 1 = 0 at h0v
  exact (by decide : Nat.xor 0 1 ≠ 0) h0v

private theorem canonicalRegularEAB_one_eq_zpowers :
    canonicalRegularEAB 1 =
      Subgroup.zpowers (eabTranslation 1 (1 : Fin 2)) := by
  apply le_antisymm
  · intro σ hσ
    rcases (mem_canonicalRegularEAB_iff 1 σ).1 hσ with ⟨t, rfl⟩
    fin_cases t
    · simpa using (Subgroup.one_mem
        (Subgroup.zpowers (eabTranslation 1 (1 : Fin 2))))
    · exact Subgroup.mem_zpowers _
  · apply Subgroup.zpowers_le.2
    exact (mem_canonicalRegularEAB_iff 1 _).2 ⟨1, rfl⟩

/-- All nontrivial canonical regular elementary Abelian actions are FPF
representable, with the producer selected by rank. -/
theorem canonicalRegularEAB_fpfRepresentable
    (k : ℕ) (hk : 1 ≤ k) :
    FPFRepresentable (canonicalRegularEAB k) := by
  by_cases hk1 : k = 1
  · subst k
    rw [canonicalRegularEAB_one_eq_zpowers]
    exact canonicalCyclicAction_fpfRepresentable _
      eabTranslation_one_ne_one
  by_cases hk2 : k = 2
  · subst k
    exact canonicalC2Sq_FPFRepresentable
  by_cases hk3 : k = 3
  · subst k
    exact canonicalC2Cube_FPFRepresentable
  by_cases hk4 : k = 4
  · subst k
    exact canonicalC2Fourth_FPFRepresentable
  have hk5 : 5 ≤ k := by omega
  exact (canonicalEABToR1288SameCarrierConjugacy k).fpf_actual
    (canonicalRegularTranslations_FPFRepresentable hk5)

/-! ## Arbitrary actual regular elementary Abelian actions -/

/-- Honest data for an actual regular elementary Abelian action.

The coordinate group is the existing bit-translation group
`regularEABOnBits k`. The conjugacy to `canonicalRegularEAB k` is not a field:
it is derived below from `iso` and the simply transitive action at `root`. -/
structure ElementaryAbelianRegularActionData
    (k : ℕ)
    (G : Subgroup (Equiv.Perm (Fin (2 ^ k)))) where
  root : Fin (2 ^ k)
  iso : regularEABOnBits k ≃* G
  root_regular :
    ∀ i : Fin (2 ^ k),
      ∃! g : G, (g : Equiv.Perm (Fin (2 ^ k))) root = i

namespace ElementaryAbelianRegularActionData

variable {k : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin (2 ^ k)))}

/-- The actual orbit map from bit-translation coordinates. -/
def orbitPoint
    (d : ElementaryAbelianRegularActionData k G)
    (a : regularEABOnBits k) : Fin (2 ^ k) :=
  (((d.iso a : G) : Equiv.Perm (Fin (2 ^ k))) d.root)

@[simp] theorem orbitPoint_apply
    (d : ElementaryAbelianRegularActionData k G)
    (a : regularEABOnBits k) :
    d.orbitPoint a =
      (((d.iso a : G) : Equiv.Perm (Fin (2 ^ k))) d.root) := rfl

theorem orbitPoint_injective
    (d : ElementaryAbelianRegularActionData k G) :
    Function.Injective d.orbitPoint := by
  intro a b hab
  rcases d.root_regular (d.orbitPoint a) with ⟨g, hg, huniq⟩
  have ha : d.iso a = g := huniq (d.iso a) (by simp [orbitPoint])
  have hb : d.iso b = g :=
    huniq (d.iso b) (by simpa [orbitPoint] using hab.symm)
  exact d.iso.injective (ha.trans hb.symm)

theorem orbitPoint_surjective
    (d : ElementaryAbelianRegularActionData k G) :
    Function.Surjective d.orbitPoint := by
  intro i
  rcases d.root_regular i with ⟨g, hg, _⟩
  refine ⟨d.iso.symm g, ?_⟩
  simpa [orbitPoint] using hg

theorem orbitPoint_bijective
    (d : ElementaryAbelianRegularActionData k G) :
    Function.Bijective d.orbitPoint :=
  ⟨d.orbitPoint_injective, d.orbitPoint_surjective⟩

/-- Orbit coordinates on the actual carrier. -/
noncomputable def orbitEquiv
    (d : ElementaryAbelianRegularActionData k G) :
    regularEABOnBits k ≃ Fin (2 ^ k) :=
  Equiv.ofBijective d.orbitPoint d.orbitPoint_bijective

@[simp] theorem orbitEquiv_apply
    (d : ElementaryAbelianRegularActionData k G)
    (a : regularEABOnBits k) :
    d.orbitEquiv a = d.orbitPoint a := rfl

@[simp] theorem orbitEquiv_symm_orbitPoint
    (d : ElementaryAbelianRegularActionData k G)
    (a : regularEABOnBits k) :
    d.orbitEquiv.symm (d.orbitPoint a) = a :=
  d.orbitEquiv.symm_apply_apply a

@[simp] theorem iso_apply_orbitPoint
    (d : ElementaryAbelianRegularActionData k G)
    (a b : regularEABOnBits k) :
    (((d.iso a : G) : Equiv.Perm (Fin (2 ^ k))) (d.orbitPoint b)) =
      d.orbitPoint (a * b) := by
  have h :=
    congrArg
      (fun g : G => ((g : Equiv.Perm (Fin (2 ^ k))) d.root))
      (d.iso.map_mul a b)
  simpa [orbitPoint, Equiv.Perm.mul_apply] using h.symm

/-- The corresponding orbit point on the public little-endian canonical
carrier. -/
def canonicalOrbitPoint (a : regularEABOnBits k) : Fin (2 ^ k) :=
  (littleEndianBitsEquiv k).symm
    ((a : Equiv.Perm (EABBits k)) (fun _ => false))

private theorem eabBitXor_zero_left (t : EABBits k) :
    eabBitXor (fun _ => false) t = t := by
  funext i
  cases h : t i <;> simp [eabBitXor, h]

theorem canonicalOrbitPoint_injective :
    Function.Injective
      (canonicalOrbitPoint (k := k)) := by
  rintro ⟨a, ⟨ta, rfl⟩⟩ ⟨b, ⟨tb, rfl⟩⟩ h
  have ht : ta = tb := by
    have h' := (littleEndianBitsEquiv k).symm.injective h
    simpa [canonicalOrbitPoint, eabBitTranslation_apply,
      eabBitXor_zero_left] using h'
  subst tb
  rfl

theorem canonicalOrbitPoint_surjective :
    Function.Surjective
      (canonicalOrbitPoint (k := k)) := by
  intro i
  let t : EABBits k := littleEndianBitsEquiv k i
  refine ⟨⟨eabBitTranslation t, ⟨t, rfl⟩⟩, ?_⟩
  change (littleEndianBitsEquiv k).symm
      (eabBitXor (fun _ => false) t) = i
  rw [eabBitXor_zero_left]
  exact (littleEndianBitsEquiv k).symm_apply_apply i

theorem canonicalOrbitPoint_bijective :
    Function.Bijective
      (canonicalOrbitPoint (k := k)) :=
  ⟨canonicalOrbitPoint_injective, canonicalOrbitPoint_surjective⟩

/-- Orbit coordinates on the public canonical carrier. -/
noncomputable def canonicalOrbitEquiv (k : ℕ) :
    regularEABOnBits k ≃ Fin (2 ^ k) :=
  Equiv.ofBijective canonicalOrbitPoint canonicalOrbitPoint_bijective

@[simp] theorem canonicalOrbitEquiv_apply
    (a : regularEABOnBits k) :
    canonicalOrbitEquiv k a = canonicalOrbitPoint a := rfl

@[simp] theorem canonicalOrbitEquiv_symm_canonicalOrbitPoint
    (a : regularEABOnBits k) :
    (canonicalOrbitEquiv k).symm (canonicalOrbitPoint a) = a :=
  (canonicalOrbitEquiv k).symm_apply_apply a

/-- The canonical ground permutation represented by a bit-translation
coordinate. -/
def canonicalPerm (a : regularEABOnBits k) :
    Equiv.Perm (Fin (2 ^ k)) :=
  (littleEndianBitsEquiv k).symm.permCongr
    (a : Equiv.Perm (EABBits k))

@[simp] theorem canonicalPerm_apply_canonicalOrbitPoint
    (a b : regularEABOnBits k) :
    canonicalPerm a (canonicalOrbitPoint b) =
      canonicalOrbitPoint (a * b) := by
  simp [canonicalPerm, canonicalOrbitPoint, Equiv.permCongr_apply,
    Equiv.Perm.mul_apply]

/-- Coordinate relabeling from the actual carrier to the public
little-endian canonical carrier. -/
noncomputable def relabel
    (d : ElementaryAbelianRegularActionData k G) :
    Equiv.Perm (Fin (2 ^ k)) :=
  d.orbitEquiv.symm.trans (canonicalOrbitEquiv k)

@[simp] theorem relabel_orbitPoint
    (d : ElementaryAbelianRegularActionData k G)
    (a : regularEABOnBits k) :
    d.relabel (d.orbitPoint a) = canonicalOrbitPoint a := by
  change canonicalOrbitEquiv k
      (d.orbitEquiv.symm (d.orbitPoint a)) = canonicalOrbitPoint a
  rw [d.orbitEquiv_symm_orbitPoint a]
  rfl

@[simp] theorem relabel_symm_canonicalOrbitPoint
    (d : ElementaryAbelianRegularActionData k G)
    (a : regularEABOnBits k) :
    d.relabel.symm (canonicalOrbitPoint a) = d.orbitPoint a := by
  change d.orbitEquiv
      ((canonicalOrbitEquiv k).symm (canonicalOrbitPoint a)) =
    d.orbitPoint a
  rw [canonicalOrbitEquiv_symm_canonicalOrbitPoint]
  rfl

theorem relabel_permCongr_iso
    (d : ElementaryAbelianRegularActionData k G)
    (a : regularEABOnBits k) :
    d.relabel.permCongr
        (((d.iso a : G) : Equiv.Perm (Fin (2 ^ k)))) =
      canonicalPerm a := by
  apply Equiv.ext
  intro i
  let b : regularEABOnBits k := (canonicalOrbitEquiv k).symm i
  have hi : i = canonicalOrbitPoint b := by
    change i = canonicalOrbitEquiv k ((canonicalOrbitEquiv k).symm i)
    exact ((canonicalOrbitEquiv k).apply_symm_apply i).symm
  rw [hi]
  calc
    (d.relabel.permCongr
          ((d.iso a : G) : Equiv.Perm (Fin (2 ^ k))))
          (canonicalOrbitPoint b)
        = d.relabel
            (((d.iso a : G) : Equiv.Perm (Fin (2 ^ k)))
              (d.orbitPoint b)) := by
                simp [d.relabel_symm_canonicalOrbitPoint b]
    _ = d.relabel (d.orbitPoint (a * b)) := by
          rw [d.iso_apply_orbitPoint a b]
    _ = canonicalOrbitPoint (a * b) := d.relabel_orbitPoint (a * b)
    _ = canonicalPerm a (canonicalOrbitPoint b) := by
          rw [canonicalPerm_apply_canonicalOrbitPoint]

/-- The orbit-derived relabeling sends the whole actual subgroup to the
public canonical EAB subgroup. -/
theorem relabelSubgroup_eq_canonical
    (d : ElementaryAbelianRegularActionData k G) :
    relabelSubgroup d.relabel G = canonicalRegularEAB k := by
  rw [canonicalRegularEAB_eq_littleEndian_transport]
  ext τ
  constructor
  · rintro ⟨g, hg, rfl⟩
    let a : regularEABOnBits k := d.iso.symm ⟨g, hg⟩
    refine ⟨(a : Equiv.Perm (EABBits k)), a.property, ?_⟩
    simpa [a, canonicalPerm] using (d.relabel_permCongr_iso a).symm
  · rintro ⟨σ, hσ, rfl⟩
    let a : regularEABOnBits k := ⟨σ, hσ⟩
    refine ⟨((d.iso a : G) : Equiv.Perm (Fin (2 ^ k))),
      (d.iso a).property, ?_⟩
    simpa [a, canonicalPerm] using d.relabel_permCongr_iso a

/-- Explicit same-carrier conjugacy derived from the orbit map and root
regularity. -/
noncomputable def sameCarrierConjugacy
    (d : ElementaryAbelianRegularActionData k G) :
    SameCarrierConjugacy G (canonicalRegularEAB k) where
  relabel := d.relabel
  canonical_eq := d.relabelSubgroup_eq_canonical.symm

/-- Literal FPF transport from the rank-selected canonical producer to the
actual subgroup. -/
theorem toFPFRepresentable
    (d : ElementaryAbelianRegularActionData k G)
    (hk : 1 ≤ k) :
    FPFRepresentable G :=
  d.sameCarrierConjugacy.fpf_actual
    (canonicalRegularEAB_fpfRepresentable k hk)

end ElementaryAbelianRegularActionData

/-- Group-level predicate for an actual regular elementary Abelian action. -/
def ElementaryAbelianRegularPredicate
    (k : ℕ)
    (G : Subgroup (Equiv.Perm (Fin (2 ^ k)))) : Prop :=
  Nonempty (ElementaryAbelianRegularActionData k G)

theorem ElementaryAbelianRegularActionData.toPredicate
    {k : ℕ}
    {G : Subgroup (Equiv.Perm (Fin (2 ^ k)))}
    (d : ElementaryAbelianRegularActionData k G) :
    ElementaryAbelianRegularPredicate k G :=
  ⟨d⟩

/-- Group-level visible actual-to-canonical conjugacy. -/
noncomputable def elementaryAbelianRegular_sameCarrierConjugacy
    {k : ℕ}
    {G : Subgroup (Equiv.Perm (Fin (2 ^ k)))}
    (hG : ElementaryAbelianRegularPredicate k G) :
    SameCarrierConjugacy G (canonicalRegularEAB k) :=
  (Classical.choice hG).sameCarrierConjugacy

theorem elementaryAbelianRegularPredicate_fpfRepresentable
    {k : ℕ}
    {G : Subgroup (Equiv.Perm (Fin (2 ^ k)))}
    (hk : 1 ≤ k)
    (hG : ElementaryAbelianRegularPredicate k G) :
    FPFRepresentable G :=
  (Classical.choice hG).toFPFRepresentable hk

/-- Q2-facing wrapper for arbitrary actual regular elementary Abelian
actions. -/
theorem elementaryAbelianRegularPredicate_q2fpf
    {k : ℕ}
    {G : Subgroup (Equiv.Perm (Fin (2 ^ k)))}
    (hk : 1 ≤ k)
    (hG : ElementaryAbelianRegularPredicate k G) :
    G ≠ ⊥ ∧ Representable G → FPFRepresentable G := by
  intro _
  exact elementaryAbelianRegularPredicate_fpfRepresentable hk hG

end

end PermGroupBoolean.Q2fpf
