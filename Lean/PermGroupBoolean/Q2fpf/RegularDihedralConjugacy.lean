import PermGroupBoolean.Q2fpf.CanonicalRegularDihedralDirectFPF
import PermGroupBoolean.Q2fpf.LiteralConjugacyTransport

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open CanonicalRegularDihedral

noncomputable section

/-- Actual regular-dihedral action data on `Fin (2*m)`.

`iso` identifies the acting subgroup with the canonical coordinate group
`ZMod m × Bool`, while `rotation_compat` and `reflection_compat` say that the
caller-supplied ground permutations `r` and `s` act on orbit coordinates by
right multiplication with the canonical rotation/reflection generators. The
same-carrier conjugacy to `canonicalRegularDihedralGroup m` is derived from
this honest action data rather than assumed as an input field. -/
structure RegularDihedralActionData
    (m : ℕ) [NeZero m]
    (G : Subgroup (Equiv.Perm (Fin (2 * m)))) where
  root : Fin (2 * m)
  iso : CanonicalRegularDihedralCoord m ≃* G
  r : Equiv.Perm (Fin (2 * m))
  s : Equiv.Perm (Fin (2 * m))
  root_regular :
    ∀ i : Fin (2 * m), ∃! g : G, (g : Equiv.Perm (Fin (2 * m))) root = i
  rotation_compat :
    ∀ a : CanonicalRegularDihedralCoord m,
      r (((iso a : G) : Equiv.Perm (Fin (2 * m))) root) =
        (((iso (a * coordRotElem m) : G) : Equiv.Perm (Fin (2 * m))) root)
  reflection_compat :
    ∀ a : CanonicalRegularDihedralCoord m,
      s (((iso a : G) : Equiv.Perm (Fin (2 * m))) root) =
        (((iso (a * coordReflElem m) : G) : Equiv.Perm (Fin (2 * m))) root)

namespace RegularDihedralActionData

variable {m : ℕ} [NeZero m]
variable {G : Subgroup (Equiv.Perm (Fin (2 * m)))}

private theorem coordReflElem_mul_self (m : ℕ) :
    coordReflElem m * coordReflElem m =
      (1 : CanonicalRegularDihedralCoord m) := by
  ext <;> simp [coordReflElem, CanonicalRegularDihedralCoord.mul_def,
    CanonicalRegularDihedralCoord.one_def, CanonicalRegularDihedralCoord.twist]

private theorem neZero_of_three_le {m : ℕ} (hm : 3 ≤ m) : NeZero m :=
  ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) hm)⟩

/-- The actual orbit map sending a canonical dihedral coordinate to the point
reached from `root` by the corresponding subgroup element. -/
def orbitPoint (d : RegularDihedralActionData m G)
    (a : CanonicalRegularDihedralCoord m) : Fin (2 * m) :=
  (((d.iso a : G) : Equiv.Perm (Fin (2 * m))) d.root)

@[simp] theorem orbitPoint_apply
    (d : RegularDihedralActionData m G)
    (a : CanonicalRegularDihedralCoord m) :
    d.orbitPoint a =
      (((d.iso a : G) : Equiv.Perm (Fin (2 * m))) d.root) := rfl

theorem orbitPoint_injective
    (d : RegularDihedralActionData m G) :
    Function.Injective d.orbitPoint := by
  intro a b hab
  rcases d.root_regular (d.orbitPoint a) with ⟨g, hg, huniq⟩
  have ha : d.iso a = g := huniq (d.iso a) (by simp [orbitPoint])
  have hb : d.iso b = g := huniq (d.iso b) (by simpa [orbitPoint] using hab.symm)
  exact d.iso.injective (ha.trans hb.symm)

theorem orbitPoint_surjective
    (d : RegularDihedralActionData m G) :
    Function.Surjective d.orbitPoint := by
  intro i
  rcases d.root_regular i with ⟨g, hg, _⟩
  refine ⟨d.iso.symm g, ?_⟩
  simpa [orbitPoint] using hg

theorem orbitPoint_bijective
    (d : RegularDihedralActionData m G) :
    Function.Bijective d.orbitPoint :=
  ⟨d.orbitPoint_injective, d.orbitPoint_surjective⟩

/-- Root-regular orbit coordinates on the actual carrier. -/
noncomputable def orbitEquiv
    (d : RegularDihedralActionData m G) :
    CanonicalRegularDihedralCoord m ≃ Fin (2 * m) :=
  Equiv.ofBijective d.orbitPoint d.orbitPoint_bijective

@[simp] theorem orbitEquiv_apply
    (d : RegularDihedralActionData m G)
    (a : CanonicalRegularDihedralCoord m) :
    d.orbitEquiv a = d.orbitPoint a := rfl

@[simp] theorem orbitPoint_orbitEquiv_symm
    (d : RegularDihedralActionData m G)
    (i : Fin (2 * m)) :
    d.orbitPoint (d.orbitEquiv.symm i) = i :=
  d.orbitEquiv.apply_symm_apply i

@[simp] theorem orbitEquiv_symm_orbitPoint
    (d : RegularDihedralActionData m G)
    (a : CanonicalRegularDihedralCoord m) :
    d.orbitEquiv.symm (d.orbitPoint a) = a :=
  d.orbitEquiv.symm_apply_apply a

@[simp] theorem iso_apply_orbitPoint
    (d : RegularDihedralActionData m G)
    (a b : CanonicalRegularDihedralCoord m) :
    (((d.iso a : G) : Equiv.Perm (Fin (2 * m))) (d.orbitPoint b)) =
      d.orbitPoint (a * b) := by
  have h :=
    congrArg
      (fun g : G => ((g : Equiv.Perm (Fin (2 * m))) d.root))
      (d.iso.map_mul a b)
  simpa [orbitPoint, Equiv.Perm.mul_apply] using h.symm

theorem orbitPoint_coordR
    (d : RegularDihedralActionData m G)
    (a : CanonicalRegularDihedralCoord m) :
    d.orbitPoint (coordR m a) = d.r (d.orbitPoint a) := by
  simpa [coordR, coordRightPerm, orbitPoint] using (d.rotation_compat a).symm

theorem orbitPoint_coordS
    (d : RegularDihedralActionData m G)
    (a : CanonicalRegularDihedralCoord m) :
    d.orbitPoint (coordS m a) = d.s (d.orbitPoint a) := by
  simpa [coordS, coordRightPerm, orbitPoint] using (d.reflection_compat a).symm

@[simp] theorem orbitPoint_root
    (d : RegularDihedralActionData m G) :
    d.orbitPoint (coordRoot m) = d.root := by
  have h :=
    congrArg
      (fun g : G => ((g : Equiv.Perm (Fin (2 * m))) d.root))
      d.iso.map_one
  simpa [orbitPoint, coordRoot] using h

theorem orbitPoint_wordTarget
    (d : RegularDihedralActionData m G)
    (a : CanonicalRegularDihedralCoord m) :
    ∀ w : List DihedralWordStep,
      d.orbitPoint
          (carrierDihedralWordTarget (coordR m) (coordS m) a w) =
        dihedralWordTarget d.r d.s (d.orbitPoint a) w
  | [] => rfl
  | step :: steps => by
      cases step with
      | r =>
          calc
            d.orbitPoint
                (carrierDihedralWordTarget (coordR m) (coordS m) a
                  (.r :: steps))
                = d.orbitPoint
                    (carrierDihedralWordTarget (coordR m) (coordS m)
                      (coordR m a) steps) := rfl
            _ = dihedralWordTarget d.r d.s (d.orbitPoint (coordR m a)) steps :=
                  d.orbitPoint_wordTarget (coordR m a) steps
            _ = dihedralWordTarget d.r d.s (d.r (d.orbitPoint a)) steps := by
                  rw [d.orbitPoint_coordR a]
            _ = dihedralWordTarget d.r d.s
                  (dihedralStepTarget d.r d.s .r (d.orbitPoint a)) steps := rfl
            _ = dihedralWordTarget d.r d.s (d.orbitPoint a) (.r :: steps) := rfl
      | s =>
          calc
            d.orbitPoint
                (carrierDihedralWordTarget (coordR m) (coordS m) a
                  (.s :: steps))
                = d.orbitPoint
                    (carrierDihedralWordTarget (coordR m) (coordS m)
                      (coordS m a) steps) := rfl
            _ = dihedralWordTarget d.r d.s (d.orbitPoint (coordS m a)) steps :=
                  d.orbitPoint_wordTarget (coordS m a) steps
            _ = dihedralWordTarget d.r d.s (d.s (d.orbitPoint a)) steps := by
                  rw [d.orbitPoint_coordS a]
            _ = dihedralWordTarget d.r d.s
                  (dihedralStepTarget d.r d.s .s (d.orbitPoint a)) steps := rfl
            _ = dihedralWordTarget d.r d.s (d.orbitPoint a) (.s :: steps) := rfl

theorem commute_r_of_mem
    (d : RegularDihedralActionData m G)
    {σ : Equiv.Perm (Fin (2 * m))} (hσ : σ ∈ G) :
    Commute σ d.r := by
  let aσ : CanonicalRegularDihedralCoord m := d.iso.symm ⟨σ, hσ⟩
  show σ * d.r = d.r * σ
  ext i
  exact congrArg Fin.val <| by
    let b : CanonicalRegularDihedralCoord m := d.orbitEquiv.symm i
    have hi : d.orbitPoint b = i := by
      simpa [b] using d.orbitPoint_orbitEquiv_symm i
    calc
      (σ * d.r) i = σ (d.r i) := rfl
      _ = σ (d.r (d.orbitPoint b)) := by rw [hi]
      _ = σ (d.orbitPoint (coordR m b)) := by rw [d.orbitPoint_coordR b]
      _ = (((d.iso aσ : G) : Equiv.Perm (Fin (2 * m))) (d.orbitPoint (coordR m b))) := by
            simp [aσ]
      _ = d.orbitPoint (aσ * coordR m b) := d.iso_apply_orbitPoint aσ (coordR m b)
      _ = d.orbitPoint (coordR m (aσ * b)) := by
            change d.orbitPoint (aσ * (b * coordRotElem m)) =
              d.orbitPoint ((aσ * b) * coordRotElem m)
            rw [mul_assoc]
      _ = d.r (d.orbitPoint (aσ * b)) := by rw [d.orbitPoint_coordR (aσ * b)]
      _ = d.r ((((d.iso aσ : G) : Equiv.Perm (Fin (2 * m))) (d.orbitPoint b))) := by
            rw [d.iso_apply_orbitPoint aσ b]
      _ = d.r (σ (d.orbitPoint b)) := by simp [aσ]
      _ = (d.r * σ) i := by rw [hi]; rfl

theorem commute_s_of_mem
    (d : RegularDihedralActionData m G)
    {σ : Equiv.Perm (Fin (2 * m))} (hσ : σ ∈ G) :
    Commute σ d.s := by
  let aσ : CanonicalRegularDihedralCoord m := d.iso.symm ⟨σ, hσ⟩
  show σ * d.s = d.s * σ
  ext i
  exact congrArg Fin.val <| by
    let b : CanonicalRegularDihedralCoord m := d.orbitEquiv.symm i
    have hi : d.orbitPoint b = i := by
      simpa [b] using d.orbitPoint_orbitEquiv_symm i
    calc
      (σ * d.s) i = σ (d.s i) := rfl
      _ = σ (d.s (d.orbitPoint b)) := by rw [hi]
      _ = σ (d.orbitPoint (coordS m b)) := by rw [d.orbitPoint_coordS b]
      _ = (((d.iso aσ : G) : Equiv.Perm (Fin (2 * m))) (d.orbitPoint (coordS m b))) := by
            simp [aσ]
      _ = d.orbitPoint (aσ * coordS m b) := d.iso_apply_orbitPoint aσ (coordS m b)
      _ = d.orbitPoint (coordS m (aσ * b)) := by
            change d.orbitPoint (aσ * (b * coordReflElem m)) =
              d.orbitPoint ((aσ * b) * coordReflElem m)
            rw [mul_assoc]
      _ = d.s (d.orbitPoint (aσ * b)) := by rw [d.orbitPoint_coordS (aσ * b)]
      _ = d.s ((((d.iso aσ : G) : Equiv.Perm (Fin (2 * m))) (d.orbitPoint b))) := by
            rw [d.iso_apply_orbitPoint aσ b]
      _ = d.s (σ (d.orbitPoint b)) := by simp [aσ]
      _ = (d.s * σ) i := by rw [hi]; rfl

theorem reach
    (d : RegularDihedralActionData m G)
    (hm : 3 ≤ m) (i : Fin (2 * m)) :
    ∃ w : List DihedralWordStep, dihedralWordTarget d.r d.s d.root w = i := by
  let a : CanonicalRegularDihedralCoord m := d.orbitEquiv.symm i
  have hReach :=
    (CanonicalRegularDihedral.coordData m hm).reach a
  rcases hReach with ⟨w, hw⟩
  have hw' :
      carrierDihedralWordTarget (coordR m) (coordS m) (coordRoot m) w = a := by
    simpa using hw
  refine ⟨w, ?_⟩
  calc
    dihedralWordTarget d.r d.s d.root w =
      dihedralWordTarget d.r d.s (d.orbitPoint (coordRoot m)) w := by
        rw [d.orbitPoint_root]
    _ =
      d.orbitPoint
        (carrierDihedralWordTarget (coordR m) (coordS m) (coordRoot m) w) := by
          exact (d.orbitPoint_wordTarget (coordRoot m) w).symm
    _ = d.orbitPoint a := by rw [hw']
    _ = i := by simpa [a] using d.orbitPoint_orbitEquiv_symm i

theorem s_involutive
    (d : RegularDihedralActionData m G) :
    d.s * d.s = 1 := by
  ext i
  exact congrArg Fin.val <| by
    let a : CanonicalRegularDihedralCoord m := d.orbitEquiv.symm i
    have hi : d.orbitPoint a = i := by
      simpa [a] using d.orbitPoint_orbitEquiv_symm i
    calc
      (d.s * d.s) i = d.s (d.s i) := rfl
      _ = d.s (d.s (d.orbitPoint a)) := by rw [← hi]
      _ = d.s (d.orbitPoint (coordS m a)) := by rw [d.orbitPoint_coordS a]
      _ = d.orbitPoint (coordS m (coordS m a)) := by rw [d.orbitPoint_coordS (coordS m a)]
      _ = d.orbitPoint a := by
            simp [coordS, coordRightPerm]
      _ = i := hi

theorem s_no_fixed
    (d : RegularDihedralActionData m G)
    (i : Fin (2 * m)) :
    d.s i ≠ i := by
  let a : CanonicalRegularDihedralCoord m := d.orbitEquiv.symm i
  intro hs
  have hCoord :
      coordS m a = a := by
    apply d.orbitPoint_injective
    calc
      d.orbitPoint (coordS m a) = d.s (d.orbitPoint a) := d.orbitPoint_coordS a
      _ = d.s i := by rw [show d.orbitPoint a = i by simpa [a] using d.orbitPoint_orbitEquiv_symm i]
      _ = i := hs
      _ = d.orbitPoint a := by
            symm
            simpa [a] using d.orbitPoint_orbitEquiv_symm i
  exact coordS_no_fixed m a (by simpa [coordS, coordRightPerm] using hCoord)

theorem r_step_not_return
    (d : RegularDihedralActionData m G)
    (hm : 3 ≤ m) (i : Fin (2 * m)) :
    d.r (d.r i) ≠ i := by
  let a : CanonicalRegularDihedralCoord m := d.orbitEquiv.symm i
  intro hr
  have hCoord :
      coordR m (coordR m a) = a := by
    apply d.orbitPoint_injective
    calc
      d.orbitPoint (coordR m (coordR m a))
          = d.r (d.orbitPoint (coordR m a)) := d.orbitPoint_coordR (coordR m a)
      _ = d.r (d.r (d.orbitPoint a)) := by rw [d.orbitPoint_coordR a]
      _ = d.r (d.r i) := by rw [show d.orbitPoint a = i by simpa [a] using d.orbitPoint_orbitEquiv_symm i]
      _ = i := hr
      _ = d.orbitPoint a := by
            symm
            simpa [a] using d.orbitPoint_orbitEquiv_symm i
  exact coordR_step_not_return m hm a (by simpa using hCoord)

theorem sr_step_not_return
    (d : RegularDihedralActionData m G)
    (i : Fin (2 * m)) :
    d.s (d.r i) ≠ i := by
  let a : CanonicalRegularDihedralCoord m := d.orbitEquiv.symm i
  intro hsr
  have hCoord :
      coordS m (coordR m a) = a := by
    apply d.orbitPoint_injective
    calc
      d.orbitPoint (coordS m (coordR m a))
          = d.s (d.orbitPoint (coordR m a)) := d.orbitPoint_coordS (coordR m a)
      _ = d.s (d.r (d.orbitPoint a)) := by rw [d.orbitPoint_coordR a]
      _ = d.s (d.r i) := by rw [show d.orbitPoint a = i by simpa [a] using d.orbitPoint_orbitEquiv_symm i]
      _ = i := hsr
      _ = d.orbitPoint a := by
            symm
            simpa [a] using d.orbitPoint_orbitEquiv_symm i
  exact coordSR_step_not_return m a (by simpa using hCoord)

/-- Reconstruct the existing literal-compiler input from the actual
regular-dihedral action data. -/
noncomputable def toCayleyData
    (d : RegularDihedralActionData m G)
    (hm : 3 ≤ m) :
    RegularDihedralCayleyData (n := 2 * m) G where
  root := d.root
  r := d.r
  s := d.s
  commute_r := by
    intro σ hσ
    exact d.commute_r_of_mem hσ
  commute_s := by
    intro σ hσ
    exact d.commute_s_of_mem hσ
  reach := d.reach hm
  root_regular := d.root_regular
  s_involutive := d.s_involutive
  s_no_fixed := d.s_no_fixed
  r_step_not_return := d.r_step_not_return hm
  sr_step_not_return := d.sr_step_not_return

/-- Coordinate relabeling from the actual carrier to the public canonical
carrier `Fin (2*m)`. The orientation is `actual → canonical`. -/
noncomputable def relabel
    (d : RegularDihedralActionData m G) :
    Equiv.Perm (Fin (2 * m)) :=
  d.orbitEquiv.symm.trans (canonicalRegularDihedralCoordEquiv m).symm

@[simp] theorem relabel_orbitPoint
    (d : RegularDihedralActionData m G)
    (a : CanonicalRegularDihedralCoord m) :
    d.relabel (d.orbitPoint a) =
      (canonicalRegularDihedralCoordEquiv m).symm a := by
  change (canonicalRegularDihedralCoordEquiv m).symm
      (d.orbitEquiv.symm (d.orbitPoint a)) =
    (canonicalRegularDihedralCoordEquiv m).symm a
  rw [d.orbitEquiv_symm_orbitPoint a]

@[simp] theorem relabel_symm_canonicalCoord
    (d : RegularDihedralActionData m G)
    (a : CanonicalRegularDihedralCoord m) :
    d.relabel.symm ((canonicalRegularDihedralCoordEquiv m).symm a) =
      d.orbitPoint a := by
  change d.orbitEquiv
      ((canonicalRegularDihedralCoordEquiv m)
        ((canonicalRegularDihedralCoordEquiv m).symm a)) =
    d.orbitPoint a
  simp [RegularDihedralActionData.orbitEquiv_apply]

/-- The relabeling sends the actual rotation step to the public canonical
rotation step. -/
theorem relabel_permCongr_r
    (d : RegularDihedralActionData m G) :
    d.relabel.permCongr d.r = canonicalRegularDihedralR m := by
  rw [canonicalRegularDihedralR_eq_of_neZero]
  ext i
  exact congrArg Fin.val <| by
    let a : CanonicalRegularDihedralCoord m := canonicalRegularDihedralCoordEquiv m i
    have hi : i = (canonicalRegularDihedralCoordEquiv m).symm a := by
      simp [a]
    rw [hi]
    calc
      d.relabel.permCongr d.r ((canonicalRegularDihedralCoordEquiv m).symm a)
          = d.relabel (d.r (d.orbitPoint a)) := by
              simp [d.relabel_symm_canonicalCoord a]
      _ = d.relabel (d.orbitPoint (coordR m a)) := by
            rw [← d.orbitPoint_coordR a]
      _ = (canonicalRegularDihedralCoordEquiv m).symm (coordR m a) :=
            d.relabel_orbitPoint (coordR m a)
      _ = canonicalRegularDihedralROfNeZero m
            ((canonicalRegularDihedralCoordEquiv m).symm a) := by
            simp [canonicalRegularDihedralROfNeZero, Equiv.permCongr_apply]

/-- The relabeling sends the actual reflection step to the public canonical
reflection step. -/
theorem relabel_permCongr_s
    (d : RegularDihedralActionData m G) :
    d.relabel.permCongr d.s = canonicalRegularDihedralS m := by
  rw [canonicalRegularDihedralS_eq_of_neZero]
  ext i
  exact congrArg Fin.val <| by
    let a : CanonicalRegularDihedralCoord m := canonicalRegularDihedralCoordEquiv m i
    have hi : i = (canonicalRegularDihedralCoordEquiv m).symm a := by
      simp [a]
    rw [hi]
    calc
      d.relabel.permCongr d.s ((canonicalRegularDihedralCoordEquiv m).symm a)
          = d.relabel (d.s (d.orbitPoint a)) := by
              simp [d.relabel_symm_canonicalCoord a]
      _ = d.relabel (d.orbitPoint (coordS m a)) := by
            rw [← d.orbitPoint_coordS a]
      _ = (canonicalRegularDihedralCoordEquiv m).symm (coordS m a) :=
            d.relabel_orbitPoint (coordS m a)
      _ = canonicalRegularDihedralSOfNeZero m
            ((canonicalRegularDihedralCoordEquiv m).symm a) := by
            simp [canonicalRegularDihedralSOfNeZero, Equiv.permCongr_apply]

theorem relabel_permCongr_iso
    (d : RegularDihedralActionData m G)
    (a : CanonicalRegularDihedralCoord m) :
    d.relabel.permCongr (((d.iso a : G) : Equiv.Perm (Fin (2 * m)))) =
      ((canonicalRegularDihedralCoordEquiv m).symm.permCongr
        (coordLeftRegularPerm a)) := by
  ext i
  exact congrArg Fin.val <| by
    let b : CanonicalRegularDihedralCoord m := canonicalRegularDihedralCoordEquiv m i
    have hi : i = (canonicalRegularDihedralCoordEquiv m).symm b := by
      simp [b]
    rw [hi]
    calc
      d.relabel.permCongr (((d.iso a : G) : Equiv.Perm (Fin (2 * m))))
          ((canonicalRegularDihedralCoordEquiv m).symm b)
          = d.relabel
              ((((d.iso a : G) : Equiv.Perm (Fin (2 * m))) (d.orbitPoint b))) := by
                simp [d.relabel_symm_canonicalCoord b]
      _ = d.relabel (d.orbitPoint (a * b)) := by
            rw [d.iso_apply_orbitPoint a b]
      _ = (canonicalRegularDihedralCoordEquiv m).symm (a * b) :=
            d.relabel_orbitPoint (a * b)
      _ = ((canonicalRegularDihedralCoordEquiv m).symm.permCongr
            (coordLeftRegularPerm a)) ((canonicalRegularDihedralCoordEquiv m).symm b) := by
            simp [coordLeftRegularPerm, Equiv.permCongr_apply]

/-- After relabeling actual coordinates into the canonical numbering, the
whole subgroup becomes the public canonical regular-dihedral subgroup. -/
theorem relabelSubgroup_eq_canonical
    (d : RegularDihedralActionData m G) :
    relabelSubgroup d.relabel G = canonicalRegularDihedralGroup m := by
  rw [canonicalRegularDihedralGroup_eq_of_neZero]
  ext τ
  constructor
  · rintro ⟨g, hg, rfl⟩
    let a : CanonicalRegularDihedralCoord m := d.iso.symm ⟨g, hg⟩
    refine ⟨coordLeftRegularPerm a, ⟨a, rfl⟩, ?_⟩
    simpa [a] using (d.relabel_permCongr_iso a).symm
  · rintro ⟨σ, ⟨a, rfl⟩, rfl⟩
    refine ⟨((d.iso a : G) : Equiv.Perm (Fin (2 * m))), (d.iso a).property, ?_⟩
    exact d.relabel_permCongr_iso a

/-- Same-carrier conjugacy from the actual subgroup to the public canonical
regular-dihedral subgroup. -/
noncomputable def sameCarrierConjugacy
    (d : RegularDihedralActionData m G) :
    SameCarrierConjugacy G (canonicalRegularDihedralGroup m) where
  relabel := d.relabel
  canonical_eq := d.relabelSubgroup_eq_canonical.symm

theorem toFPFRepresentable
    (d : RegularDihedralActionData m G)
    (hm : 3 ≤ m) :
    FPFRepresentable G := by
  exact d.sameCarrierConjugacy.fpf_actual
    (canonicalRegularDihedral_FPFRepresentable m hm)

end RegularDihedralActionData

/-- Group-level regular-dihedral predicate: the subgroup admits actual action
data whose induced coordinate relabeling identifies it with the public
canonical regular-dihedral family. -/
def RegularDihedralPredicate
    (m : ℕ) [NeZero m]
    (G : Subgroup (Equiv.Perm (Fin (2 * m)))) : Prop :=
  Nonempty (RegularDihedralActionData m G)

theorem RegularDihedralActionData.toPredicate
    {m : ℕ} [NeZero m]
    {G : Subgroup (Equiv.Perm (Fin (2 * m)))}
    (d : RegularDihedralActionData m G) :
    RegularDihedralPredicate m G :=
  ⟨d⟩

noncomputable def regularDihedral_sameCarrierConjugacy
    {m : ℕ} [NeZero m]
    {G : Subgroup (Equiv.Perm (Fin (2 * m)))}
    (hG : RegularDihedralPredicate m G) :
    SameCarrierConjugacy G (canonicalRegularDihedralGroup m) :=
  let d : RegularDihedralActionData m G := Classical.choice hG
  d.sameCarrierConjugacy

theorem regularDihedralPredicate_fpfRepresentable
    {m : ℕ} [NeZero m]
    {G : Subgroup (Equiv.Perm (Fin (2 * m)))}
    (hm : 3 ≤ m)
    (hG : RegularDihedralPredicate m G) :
    FPFRepresentable G := by
  let d : RegularDihedralActionData m G := Classical.choice hG
  exact d.toFPFRepresentable hm

/-- Q2-facing wrapper for the regular-dihedral branch. As in the cyclic
publication wrapper, the public premise still mentions representability even
though the direct conclusion already follows from the regular-dihedral
predicate alone. -/
theorem regularDihedralPredicate_q2fpf
    {m : ℕ} [NeZero m]
    {G : Subgroup (Equiv.Perm (Fin (2 * m)))}
    (hm : 3 ≤ m)
    (hG : RegularDihedralPredicate m G) :
    G ≠ ⊥ ∧ Representable G → FPFRepresentable G := by
  intro _
  exact regularDihedralPredicate_fpfRepresentable hm hG

end

end PermGroupBoolean.Q2fpf
