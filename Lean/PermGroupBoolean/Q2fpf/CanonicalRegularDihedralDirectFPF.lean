import PermGroupBoolean.Q2fpf.RegularDihedralDirectFPF
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

noncomputable section

/-- Coordinate model for the canonical regular dihedral family. -/
abbrev CanonicalRegularDihedralCoord (m : ℕ) := ZMod m × Bool

namespace CanonicalRegularDihedralCoord

variable {m : ℕ}

/-- The `Bool`-controlled sign twist appearing in the dihedral product law. -/
def twist (e : Bool) (x : ZMod m) : ZMod m :=
  if e then -x else x

@[simp] theorem twist_false (x : ZMod m) :
    twist false x = x := rfl

@[simp] theorem twist_true (x : ZMod m) :
    twist true x = -x := rfl

@[simp] theorem twist_zero (e : Bool) :
    twist e (0 : ZMod m) = 0 := by
  cases e <;> simp [twist]

@[simp] theorem twist_add (e : Bool) (x y : ZMod m) :
    twist e (x + y) = twist e x + twist e y := by
  cases e <;> simp [twist, add_comm, add_left_comm, add_assoc]

@[simp] theorem twist_twist (e f : Bool) (x : ZMod m) :
    twist e (twist f x) = twist (Bool.xor e f) x := by
  cases e <;> cases f <;> simp [twist]

def mulElem (g h : CanonicalRegularDihedralCoord m) :
    CanonicalRegularDihedralCoord m :=
  (g.1 + twist g.2 h.1, Bool.xor g.2 h.2)

def invElem (g : CanonicalRegularDihedralCoord m) :
    CanonicalRegularDihedralCoord m :=
  (twist g.2 (-g.1), g.2)

instance : One (CanonicalRegularDihedralCoord m) := ⟨(0, false)⟩
instance : Mul (CanonicalRegularDihedralCoord m) := ⟨mulElem⟩
instance : Inv (CanonicalRegularDihedralCoord m) := ⟨invElem⟩

@[simp] theorem one_def :
    (1 : CanonicalRegularDihedralCoord m) = (0, false) := rfl

@[simp] theorem mul_def (g h : CanonicalRegularDihedralCoord m) :
    g * h = (g.1 + twist g.2 h.1, Bool.xor g.2 h.2) := rfl

@[simp] theorem inv_def (g : CanonicalRegularDihedralCoord m) :
    g⁻¹ = (twist g.2 (-g.1), g.2) := rfl

instance : Group (CanonicalRegularDihedralCoord m) where
  mul_assoc := by
    rintro ⟨a, e⟩ ⟨b, f⟩ ⟨c, t⟩
    ext <;> cases e <;> cases f <;>
      simp [mul_def, twist, add_assoc, add_left_comm, add_comm]
  one_mul := by
    rintro ⟨a, e⟩
    ext <;> cases e <;> simp [mul_def, one_def, twist]
  mul_one := by
    rintro ⟨a, e⟩
    ext <;> cases e <;> simp [mul_def, one_def, twist]
  inv_mul_cancel := by
    rintro ⟨a, e⟩
    ext <;> cases e <;> simp [mul_def, inv_def, one_def, twist]

end CanonicalRegularDihedralCoord

/-- Generic dihedral word evaluation on an arbitrary carrier. -/
def carrierDihedralStepTarget {α : Type*}
    (r s : Equiv.Perm α) :
    DihedralWordStep → α → α
  | .r, i => r i
  | .s, i => s i

/-- Generic positive-word evaluation for the dihedral step alphabet. -/
def carrierDihedralWordTarget {α : Type*}
    (r s : Equiv.Perm α) (i : α) :
    List DihedralWordStep → α
  | [] => i
  | step :: steps =>
      carrierDihedralWordTarget r s (carrierDihedralStepTarget r s step i) steps

@[simp] theorem carrierDihedralWordTarget_nil {α : Type*}
    (r s : Equiv.Perm α) (i : α) :
    carrierDihedralWordTarget r s i [] = i := rfl

@[simp] theorem carrierDihedralWordTarget_cons {α : Type*}
    (r s : Equiv.Perm α) (i : α)
    (step : DihedralWordStep) (steps : List DihedralWordStep) :
    carrierDihedralWordTarget r s i (step :: steps) =
      carrierDihedralWordTarget r s (carrierDihedralStepTarget r s step i) steps := rfl

theorem carrierDihedralWordTarget_append {α : Type*}
    (r s : Equiv.Perm α) (i : α) :
    ∀ u v : List DihedralWordStep,
      carrierDihedralWordTarget r s i (u ++ v) =
        carrierDihedralWordTarget r s (carrierDihedralWordTarget r s i u) v
  | [], v => by simp
  | step :: steps, v => by
      simp [carrierDihedralWordTarget_append r s]

theorem carrierDihedralWordTarget_permCongr {α β : Type*}
    (e : α ≃ β) (r s : Equiv.Perm α) (i : α)
    (w : List DihedralWordStep) :
    carrierDihedralWordTarget (e.permCongr r) (e.permCongr s) (e i) w =
      e (carrierDihedralWordTarget r s i w) := by
  induction w generalizing i with
  | nil =>
      rfl
  | cons step steps ih =>
      cases step <;>
        simp [carrierDihedralWordTarget, carrierDihedralStepTarget,
          Equiv.permCongr_apply, ih]

/-- Carrier-generic transparent dihedral data, later transported to `Fin n`. -/
structure RegularDihedralCarrierData
    (α : Type*) [Fintype α] [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) where
  root : α
  r : Equiv.Perm α
  s : Equiv.Perm α
  commute_r : ∀ σ ∈ G, Commute σ r
  commute_s : ∀ σ ∈ G, Commute σ s
  reach :
    ∀ i : α, ∃ w : List DihedralWordStep,
      carrierDihedralWordTarget r s root w = i
  root_regular :
    ∀ i : α, ∃! σ : G, (σ : Equiv.Perm α) root = i
  s_involutive : s * s = 1
  s_no_fixed : ∀ i : α, s i ≠ i
  r_step_not_return : ∀ i : α, r (r i) ≠ i
  sr_step_not_return : ∀ i : α, s (r i) ≠ i

namespace RegularDihedralCarrierData

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {n : ℕ}
variable {G : Subgroup (Equiv.Perm α)}

/-- `carrierDihedralWordTarget` agrees with the `Fin`-based word target after transport. -/
theorem dihedralWordTarget_permCongr
    (e : α ≃ Fin n) (r s : Equiv.Perm α) (i : α)
    (w : List DihedralWordStep) :
    dihedralWordTarget (e.permCongr r) (e.permCongr s) (e i) w =
      e (carrierDihedralWordTarget r s i w) := by
  induction w generalizing i with
  | nil =>
      rfl
  | cons step steps ih =>
      cases step <;>
        simp [dihedralWordTarget, carrierDihedralWordTarget,
          carrierDihedralStepTarget, Equiv.permCongr_apply, ih]

/-- Transport carrier-generic dihedral data to the actual `Fin n` carrier. -/
def toFin (e : α ≃ Fin n) (d : RegularDihedralCarrierData α G) :
    RegularDihedralCayleyData
      (G.map (e.permCongrHom : Equiv.Perm α →* Equiv.Perm (Fin n))) where
  root := e d.root
  r := e.permCongr d.r
  s := e.permCongr d.s
  commute_r := by
    intro σ hσ
    rcases Subgroup.mem_map.mp hσ with ⟨τ, hτ, rfl⟩
    simpa using (d.commute_r τ hτ).map (e.permCongrHom)
  commute_s := by
    intro σ hσ
    rcases Subgroup.mem_map.mp hσ with ⟨τ, hτ, rfl⟩
    simpa using (d.commute_s τ hτ).map (e.permCongrHom)
  reach := by
    intro i
    let j : α := e.symm i
    rcases d.reach j with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    calc
      dihedralWordTarget (e.permCongr d.r) (e.permCongr d.s) (e d.root) w
          = e (carrierDihedralWordTarget d.r d.s d.root w) :=
            dihedralWordTarget_permCongr e d.r d.s d.root w
      _ = e j := by rw [hw]
      _ = i := by simp [j]
  root_regular := by
    intro i
    let j : α := e.symm i
    rcases d.root_regular j with ⟨τ, hτ, huniq⟩
    refine ⟨⟨e.permCongr (τ : Equiv.Perm α), ⟨τ, τ.property, rfl⟩⟩, ?_, ?_⟩
    · simpa [j, Equiv.permCongr_apply] using congrArg e hτ
    · intro σ hσ
      rcases σ with ⟨σ, hσmem⟩
      rcases Subgroup.mem_map.mp hσmem with ⟨τ', hτ', hσeq⟩
      have hτ'root : ((⟨τ', hτ'⟩ : G) : Equiv.Perm α) d.root = j := by
        apply e.injective
        calc
          e (((⟨τ', hτ'⟩ : G) : Equiv.Perm α) d.root)
              = (e.permCongr τ') (e d.root) := by simp [Equiv.permCongr_apply]
          _ = σ (e d.root) := by
                simpa using congrArg (fun p : Equiv.Perm (Fin n) => p (e d.root)) hσeq
          _ = i := hσ
          _ = e j := by simp [j]
      have hτ'eq : τ' = (τ : Equiv.Perm α) :=
        congrArg Subtype.val (huniq ⟨τ', hτ'⟩ hτ'root)
      apply Subtype.ext
      exact calc
        σ = e.permCongr τ' := hσeq.symm
        _ = e.permCongr (τ : Equiv.Perm α) := congrArg (e.permCongr) hτ'eq
  s_involutive := by
    ext i
    have h :
        e (d.s (d.s (e.symm i))) = i := by
      simpa [Equiv.Perm.mul_apply] using
        congrArg (fun p : Equiv.Perm α => e (p (e.symm i))) d.s_involutive
    simpa [Equiv.Perm.mul_apply, Equiv.permCongr_apply] using congrArg Fin.val h
  s_no_fixed := by
    intro i hfix
    apply d.s_no_fixed (e.symm i)
    apply e.injective
    simpa [Equiv.permCongr_apply] using hfix
  r_step_not_return := by
    intro i h
    apply d.r_step_not_return (e.symm i)
    apply e.injective
    simpa [Equiv.permCongr_apply] using h
  sr_step_not_return := by
    intro i h
    apply d.sr_step_not_return (e.symm i)
    apply e.injective
    simpa [Equiv.permCongr_apply] using h

end RegularDihedralCarrierData

namespace CanonicalRegularDihedral

open CanonicalRegularDihedralCoord

variable {m : ℕ}

/-- The identity/root vertex in dihedral coordinates. -/
def coordRoot (m : ℕ) : CanonicalRegularDihedralCoord m := 1

/-- The canonical rotation element in dihedral coordinates. -/
def coordRotElem (m : ℕ) : CanonicalRegularDihedralCoord m := (1, false)

/-- The canonical reflection element in dihedral coordinates. -/
def coordReflElem (m : ℕ) : CanonicalRegularDihedralCoord m := (0, true)

@[simp] theorem coordRoot_def :
    coordRoot m = (0, false) := rfl

@[simp] theorem coordRotElem_fst :
    (coordRotElem m).1 = (1 : ZMod m) := rfl

@[simp] theorem coordRotElem_snd :
    (coordRotElem m).2 = false := rfl

@[simp] theorem coordReflElem_fst :
    (coordReflElem m).1 = (0 : ZMod m) := rfl

@[simp] theorem coordReflElem_snd :
    (coordReflElem m).2 = true := rfl

/-- Left regular action of the dihedral coordinate group on itself. -/
def coordLeftRegularPerm (g : CanonicalRegularDihedralCoord m) :
    Equiv.Perm (CanonicalRegularDihedralCoord m) :=
  Equiv.mulLeft g

/-- Right multiplication by a fixed dihedral coordinate. -/
def coordRightPerm (g : CanonicalRegularDihedralCoord m) :
    Equiv.Perm (CanonicalRegularDihedralCoord m) :=
  Equiv.mulRight g

@[simp] theorem coordLeftRegularPerm_apply
    (g x : CanonicalRegularDihedralCoord m) :
    coordLeftRegularPerm g x = g * x := by
  simp [coordLeftRegularPerm]

@[simp] theorem coordRightPerm_apply
    (g x : CanonicalRegularDihedralCoord m) :
    coordRightPerm g x = x * g := by
  simp [coordRightPerm]

/-- The left regular dihedral subgroup on coordinates. -/
def coordRegularGroup (m : ℕ) :
    Subgroup (Equiv.Perm (CanonicalRegularDihedralCoord m)) where
  carrier := Set.range (coordLeftRegularPerm (m := m))
  one_mem' := by
    refine ⟨1, ?_⟩
    exact Equiv.Perm.ext (fun x => by
      simpa [coordLeftRegularPerm] using (one_mul x))
  mul_mem' := by
    rintro σ τ ⟨g, rfl⟩ ⟨h, rfl⟩
    refine ⟨g * h, ?_⟩
    exact Equiv.Perm.ext (fun x => by
      simpa [coordLeftRegularPerm] using (mul_assoc g h x))
  inv_mem' := by
    rintro σ ⟨g, rfl⟩
    exact ⟨g⁻¹, by simpa [coordLeftRegularPerm] using (Equiv.mulLeft_symm g).symm⟩

@[simp] theorem mem_coordRegularGroup_iff
    (σ : Equiv.Perm (CanonicalRegularDihedralCoord m)) :
    σ ∈ coordRegularGroup m ↔ ∃ g, coordLeftRegularPerm g = σ := Iff.rfl

/-- Evaluation at the root identifies the coordinate carrier with its left regular subgroup. -/
def coordRegularGroupEquiv (m : ℕ) :
    CanonicalRegularDihedralCoord m ≃ coordRegularGroup m where
  toFun g := ⟨coordLeftRegularPerm g, ⟨g, rfl⟩⟩
  invFun σ := (σ : Equiv.Perm (CanonicalRegularDihedralCoord m)) (coordRoot m)
  left_inv g := by
    simp [coordRoot, coordLeftRegularPerm, CanonicalRegularDihedralCoord.mul_def,
      CanonicalRegularDihedralCoord.one_def, CanonicalRegularDihedralCoord.twist]
  right_inv σ := by
    rcases σ with ⟨σ, hσ⟩
    rcases hσ with ⟨g, rfl⟩
    apply Subtype.ext
    have hroot : coordLeftRegularPerm g (coordRoot m) = g := by
      simpa [coordRoot, coordLeftRegularPerm] using
        (one_mul g : (1 : CanonicalRegularDihedralCoord m) * g = g)
    simpa using congrArg coordLeftRegularPerm hroot

/-- Right multiplication by the canonical rotation. -/
def coordR (m : ℕ) : Equiv.Perm (CanonicalRegularDihedralCoord m) :=
  coordRightPerm (coordRotElem m)

/-- Right multiplication by the canonical reflection. -/
def coordS (m : ℕ) : Equiv.Perm (CanonicalRegularDihedralCoord m) :=
  coordRightPerm (coordReflElem m)

@[simp] theorem coordR_apply
    (x : ZMod m) (t : Bool) :
    coordR m (x, t) = (x + (if t then (-1 : ZMod m) else 1), t) := by
  cases t <;> simp [coordR, coordRightPerm, coordRotElem, sub_eq_add_neg]

@[simp] theorem coordS_apply
    (x : ZMod m) (t : Bool) :
    coordS m (x, t) = (x, !t) := by
  cases t <;> simp [coordS, coordRightPerm, coordReflElem]

theorem coordLeft_right_commute
    (g h : CanonicalRegularDihedralCoord m) :
    Commute (coordLeftRegularPerm g) (coordRightPerm h) := by
  exact Equiv.Perm.ext (fun x => by
    simpa [coordLeftRegularPerm, coordRightPerm] using (mul_assoc g x h).symm)

theorem coordRegular_root_regular
    (m : ℕ) (i : CanonicalRegularDihedralCoord m) :
    ∃! σ : coordRegularGroup m,
      (σ : Equiv.Perm (CanonicalRegularDihedralCoord m)) (coordRoot m) = i := by
  refine ⟨coordRegularGroupEquiv m i, ?_, ?_⟩
  · simp [coordRegularGroupEquiv, coordRoot, coordLeftRegularPerm]
  · intro σ hσ
    apply (coordRegularGroupEquiv m).symm.injective
    simpa [coordRegularGroupEquiv, coordRoot] using hσ

theorem coordWordTarget_replicate_r
    (m : ℕ) (i : CanonicalRegularDihedralCoord m) (k : ℕ) :
    carrierDihedralWordTarget (coordR m) (coordS m) i (List.replicate k .r) =
      i * coordRotElem m ^ k := by
  induction k generalizing i with
  | zero =>
      simp [carrierDihedralWordTarget]
  | succ k ih =>
      calc
        carrierDihedralWordTarget (coordR m) (coordS m) i
            (List.replicate (k + 1) .r)
            = carrierDihedralWordTarget (coordR m) (coordS m) (coordR m i)
                (List.replicate k .r) := by
                  rw [List.replicate_succ, carrierDihedralWordTarget,
                    carrierDihedralStepTarget]
        _ = coordR m i * coordRotElem m ^ k := ih (coordR m i)
        _ = i * coordRotElem m ^ (k + 1) := by
              rw [pow_succ']
              simp [coordR, coordRightPerm, CanonicalRegularDihedralCoord.mul_def,
                add_assoc]

@[simp] theorem coordRotElem_pow
    (m : ℕ) (k : ℕ) :
    coordRotElem m ^ k = ((k : ZMod m), false) := by
  induction k with
  | zero =>
      simp [coordRotElem]
  | succ k ih =>
      calc
        coordRotElem m ^ (k + 1)
            = coordRotElem m ^ k * coordRotElem m := by simp [pow_succ]
        _ = ((k : ZMod m), false) * coordRotElem m := by rw [ih]
        _ = (((k : ZMod m) + 1), false) := by
              simp [coordRotElem, CanonicalRegularDihedralCoord.mul_def]
        _ = (((k + 1 : ℕ) : ZMod m), false) := by
              simp [Nat.cast_add, add_comm, add_left_comm, add_assoc]

private theorem two_zmod_ne_zero {m : ℕ} [NeZero m]
    (hm : 3 ≤ m) :
    (2 : ZMod m) ≠ 0 := by
  intro h
  have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).1 h
  have hmle : m ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  omega

theorem coordS_involutive
    (m : ℕ) :
    coordS m * coordS m = 1 := by
  ext x <;> rcases x with ⟨y, t⟩ <;> cases t <;>
    simp [coordS, coordRightPerm, coordReflElem,
      CanonicalRegularDihedralCoord.mul_def, CanonicalRegularDihedralCoord.twist]

theorem coordS_no_fixed
    (m : ℕ) (i : CanonicalRegularDihedralCoord m) :
    coordS m i ≠ i := by
  intro h
  have hRefl : coordReflElem m = 1 := by
    apply mul_left_cancel (a := i)
    simpa [coordS, coordRightPerm, mul_assoc] using h
  have hsnd := congrArg Prod.snd hRefl
  simp [coordReflElem] at hsnd

theorem coordR_step_not_return
    (m : ℕ) [NeZero m] (hm : 3 ≤ m)
    (i : CanonicalRegularDihedralCoord m) :
    coordR m (coordR m i) ≠ i := by
  rcases i with ⟨x, t⟩
  cases t with
  | false =>
      intro h
      have hone : (1 : ZMod m) + 1 = 0 := by
        simpa [coordR, coordRightPerm, coordRotElem,
          CanonicalRegularDihedralCoord.mul_def, CanonicalRegularDihedralCoord.twist,
          add_assoc] using h
      have htwo : (2 : ZMod m) = 0 := by
        have hcast : (2 : ZMod m) = (1 : ZMod m) + 1 := by norm_num
        exact hcast.trans hone
      exact two_zmod_ne_zero hm htwo
  | true =>
      intro h
      have hneg : (-1 : ZMod m) + -1 = 0 := by
        simpa [coordR, coordRightPerm, coordRotElem,
          CanonicalRegularDihedralCoord.mul_def, CanonicalRegularDihedralCoord.twist,
          add_assoc] using h
      have hone : (1 : ZMod m) + 1 = 0 := by
        simpa using congrArg Neg.neg hneg
      have htwo : (2 : ZMod m) = 0 := by
        have hcast : (2 : ZMod m) = (1 : ZMod m) + 1 := by norm_num
        exact hcast.trans hone
      exact two_zmod_ne_zero hm htwo

theorem coordSR_step_not_return
    (m : ℕ) (i : CanonicalRegularDihedralCoord m) :
    coordS m (coordR m i) ≠ i := by
  intro h
  have hProd' : i * (coordRotElem m * coordReflElem m) = i * 1 := by
    simpa [coordS, coordR, coordRightPerm, mul_assoc] using h
  have hProd : coordRotElem m * coordReflElem m = 1 := mul_left_cancel hProd'
  have hsnd := congrArg Prod.snd hProd
  simp [coordRotElem, coordReflElem, CanonicalRegularDihedralCoord.mul_def] at hsnd

/-- Carrier-generic canonical regular dihedral data on `ZMod m × Bool`. -/
def coordData (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    RegularDihedralCarrierData
      (CanonicalRegularDihedralCoord m) (coordRegularGroup m) := by
  refine
    { root := coordRoot m
      r := coordR m
      s := coordS m
      commute_r := ?_
      commute_s := ?_
      reach := ?_
      root_regular := coordRegular_root_regular m
      s_involutive := coordS_involutive m
      s_no_fixed := coordS_no_fixed m
      r_step_not_return := coordR_step_not_return m hm
      sr_step_not_return := coordSR_step_not_return m } <;>
  clear hm
  · intro σ hσ
    rcases hσ with ⟨g, rfl⟩
    exact coordLeft_right_commute g (coordRotElem m)
  · intro σ hσ
    rcases hσ with ⟨g, rfl⟩
    exact coordLeft_right_commute g (coordReflElem m)
  · rintro ⟨a, t⟩
    cases t with
    | false =>
        refine ⟨List.replicate a.val .r, ?_⟩
        calc
          carrierDihedralWordTarget (coordR m) (coordS m) (coordRoot m)
              (List.replicate a.val .r)
              = coordRoot m * coordRotElem m ^ a.val :=
                  coordWordTarget_replicate_r m (coordRoot m) a.val
          _ = coordRotElem m ^ a.val := by simp [coordRoot]
          _ = ((a.val : ZMod m), false) := by simpa using coordRotElem_pow m a.val
          _ = (a, false) := by simp [ZMod.natCast_zmod_val]
    | true =>
        refine ⟨List.replicate a.val .r ++ [.s], ?_⟩
        have hprefix :
            carrierDihedralWordTarget (coordR m) (coordS m) (coordRoot m)
              (List.replicate a.val .r) = (a, false) := by
          calc
            carrierDihedralWordTarget (coordR m) (coordS m) (coordRoot m)
                (List.replicate a.val .r)
                = coordRoot m * coordRotElem m ^ a.val :=
                    coordWordTarget_replicate_r m (coordRoot m) a.val
            _ = coordRotElem m ^ a.val := by simp [coordRoot]
            _ = ((a.val : ZMod m), false) := by simpa using coordRotElem_pow m a.val
            _ = (a, false) := by simp [ZMod.natCast_zmod_val]
        rw [carrierDihedralWordTarget_append, hprefix]
        simp [carrierDihedralWordTarget, carrierDihedralStepTarget, coordS]

end CanonicalRegularDihedral

open CanonicalRegularDihedral

private theorem neZero_of_three_le {m : ℕ} (hm : 3 ≤ m) : NeZero m :=
  ⟨by omega⟩

private theorem neZero_two_mul_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    NeZero (2 * m) :=
  ⟨by omega⟩

/-- Explicit actual-carrier coordinate equivalence
`Fin (2*m) ≃ ZMod m × Bool` for `m ≠ 0`. -/
noncomputable def canonicalRegularDihedralCoordEquiv
    (m : ℕ) [NeZero m] :
    Fin (2 * m) ≃ CanonicalRegularDihedralCoord m :=
  (finCongr (by omega : 2 * m = m + m)).trans
    ((finSumFinEquiv (m := m) (n := m)).symm.trans
      ((Equiv.boolProdEquivSum (Fin m)).symm.trans
        ((Equiv.prodComm Bool (Fin m)).trans
          (Equiv.prodCongr (ZMod.finEquiv m).toEquiv (Equiv.refl Bool)))))

/-- The public actual-carrier regular dihedral subgroup, defined for every `m`
and nontrivial from `m ≥ 3` onward. -/
noncomputable def canonicalRegularDihedralGroupOfNeZero
    (m : ℕ) [NeZero m] :
    Subgroup (Equiv.Perm (Fin (2 * m))) :=
  (coordRegularGroup m).map
    (((canonicalRegularDihedralCoordEquiv m).symm.permCongrHom) :
      Equiv.Perm (CanonicalRegularDihedralCoord m) →*
        Equiv.Perm (Fin (2 * m)))

/-- The public actual-carrier right rotation step. -/
noncomputable def canonicalRegularDihedralROfNeZero
    (m : ℕ) [NeZero m] :
    Equiv.Perm (Fin (2 * m)) :=
  (canonicalRegularDihedralCoordEquiv m).symm.permCongr (coordR m)

/-- The public actual-carrier right reflection step. -/
noncomputable def canonicalRegularDihedralSOfNeZero
    (m : ℕ) [NeZero m] :
    Equiv.Perm (Fin (2 * m)) :=
  (canonicalRegularDihedralCoordEquiv m).symm.permCongr (coordS m)

/-- Public subgroup endpoint on `Fin (2*m)`. -/
noncomputable def canonicalRegularDihedralGroup
    (m : ℕ) :
    Subgroup (Equiv.Perm (Fin (2 * m))) := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    exact ⊥
  · letI : NeZero m := ⟨hm0⟩
    exact canonicalRegularDihedralGroupOfNeZero m

/-- Public right rotation step on `Fin (2*m)`. -/
noncomputable def canonicalRegularDihedralR
    (m : ℕ) :
    Equiv.Perm (Fin (2 * m)) := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    exact 1
  · letI : NeZero m := ⟨hm0⟩
    exact canonicalRegularDihedralROfNeZero m

/-- Public right reflection step on `Fin (2*m)`. -/
noncomputable def canonicalRegularDihedralS
    (m : ℕ) :
    Equiv.Perm (Fin (2 * m)) := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    exact 1
  · letI : NeZero m := ⟨hm0⟩
    exact canonicalRegularDihedralSOfNeZero m

@[simp] theorem canonicalRegularDihedralGroup_eq_of_neZero
    (m : ℕ) [NeZero m] :
    canonicalRegularDihedralGroup m = canonicalRegularDihedralGroupOfNeZero m := by
  classical
  unfold canonicalRegularDihedralGroup
  simp [NeZero.ne m]

@[simp] theorem canonicalRegularDihedralR_eq_of_neZero
    (m : ℕ) [NeZero m] :
    canonicalRegularDihedralR m = canonicalRegularDihedralROfNeZero m := by
  classical
  unfold canonicalRegularDihedralR
  simp [NeZero.ne m]

@[simp] theorem canonicalRegularDihedralS_eq_of_neZero
    (m : ℕ) [NeZero m] :
    canonicalRegularDihedralS m = canonicalRegularDihedralSOfNeZero m := by
  classical
  unfold canonicalRegularDihedralS
  simp [NeZero.ne m]

/-- Actual regular-dihedral compiler input on the carrier `Fin (2*m)`. -/
noncomputable def canonicalRegularDihedralData
    (m : ℕ) (hm : 3 ≤ m) :
    RegularDihedralCayleyData (canonicalRegularDihedralGroup m) := by
  letI : NeZero m := neZero_of_three_le hm
  simpa [canonicalRegularDihedralGroupOfNeZero,
      canonicalRegularDihedralROfNeZero,
      canonicalRegularDihedralSOfNeZero]
    using
      (RegularDihedralCarrierData.toFin
        ((canonicalRegularDihedralCoordEquiv m).symm)
        (CanonicalRegularDihedral.coordData m hm))

/-- The actual Boolean map compiled from the canonical regular dihedral data. -/
noncomputable def canonicalRegularDihedralMap
    (m : ℕ) (hm : 3 ≤ m) :
    BoolSeq (2 * m) → BoolSeq (2 * m) :=
  (canonicalRegularDihedralData m hm).directedLiteralMap

theorem canonicalRegularDihedralMap_symmetry_exact
    (m : ℕ) (hm : 3 ≤ m) :
    Sym (canonicalRegularDihedralMap m hm) =
      canonicalRegularDihedralGroup m := by
  simpa [canonicalRegularDihedralMap] using
    (canonicalRegularDihedralData m hm).directedLiteralMap_symmetry_exact

theorem canonicalRegularDihedralMap_fixedPointFree
    (m : ℕ) (hm : 3 ≤ m) :
    FixedPointFree (canonicalRegularDihedralMap m hm) := by
  letI : NeZero (2 * m) := neZero_two_mul_of_three_le hm
  simpa [canonicalRegularDihedralMap] using
    (canonicalRegularDihedralData m hm).directedLiteralMap_fixedPointFree

/-- Every canonical regular dihedral family on `Fin (2*m)` with `m ≥ 3`
admits an actual fixed-point-free Boolean representation. -/
theorem canonicalRegularDihedral_FPFRepresentable
    (m : ℕ) (hm : 3 ≤ m) :
    FPFRepresentable (canonicalRegularDihedralGroup m) := by
  letI : NeZero (2 * m) := neZero_two_mul_of_three_le hm
  exact (canonicalRegularDihedralData m hm).toFPFRepresentable

end

end PermGroupBoolean.Q2fpf
