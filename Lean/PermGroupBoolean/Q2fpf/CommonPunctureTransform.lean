import PermGroupBoolean.Q2fpf.XorOffsetLabelRelocation

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

namespace BoolSeq

theorem xor_left_injective (z : BoolSeq n) :
    Function.Injective (fun x : BoolSeq n => xor z x) := by
  intro x y hxy
  have hxy' : xor x z = xor y z := by
    simpa [xor_comm] using hxy
  exact xor_right_injective z hxy'

@[simp] theorem xor_left_eq_iff (z x y : BoolSeq n) :
    xor z x = xor z y ↔ x = y := by
  constructor
  · intro h
    exact xor_left_injective z h
  · intro h
    simp [h]

@[simp] theorem xor_eq_zero_iff (x y : BoolSeq n) :
    xor x y = BoolSeq.zero ↔ x = y := by
  constructor
  · intro hxy
    have h' : xor x y = xor x x := by
      simpa using hxy
    exact ((xor_left_eq_iff x y x).1 h').symm
  · intro h
    simp [h]

end BoolSeq

/-- The common puncture transform attached to a Boolean transition map. -/
def commonPunctureTransform (f : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  fun A => BoolSeq.xor A (f A)

@[simp] theorem commonPunctureTransform_apply
    (f : BoolSeq n → BoolSeq n) (A : BoolSeq n) :
    commonPunctureTransform f A = BoolSeq.xor A (f A) := rfl

@[simp] theorem commonPunctureTransform_rightAct_image
    (f : BoolSeq n → BoolSeq n) (A : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (commonPunctureTransform f A).rightAct σ =
      BoolSeq.xor (A.rightAct σ) ((f A).rightAct σ) := by
  simp [commonPunctureTransform, BoolSeq.xor_rightAct]

theorem commonPunctureTransform_rightAct_iff
    (f : BoolSeq n → BoolSeq n) (A : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    commonPunctureTransform f (A.rightAct σ) =
        (commonPunctureTransform f A).rightAct σ ↔
      f (A.rightAct σ) = (f A).rightAct σ := by
  constructor
  · intro h
    exact (BoolSeq.xor_left_eq_iff (A.rightAct σ) (f (A.rightAct σ)) ((f A).rightAct σ)).1
      (by simpa [commonPunctureTransform, BoolSeq.xor_rightAct] using h)
  · intro h
    simp [commonPunctureTransform, BoolSeq.xor_rightAct, h]

theorem commonPunctureTransform_rightAct
    (f : BoolSeq n → BoolSeq n) {A : BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (h : f (A.rightAct σ) = (f A).rightAct σ) :
    commonPunctureTransform f (A.rightAct σ) =
      (commonPunctureTransform f A).rightAct σ :=
  (commonPunctureTransform_rightAct_iff f A σ).2 h

@[simp] theorem commonPunctureTransform_involutive_apply
    (f : BoolSeq n → BoolSeq n) (A : BoolSeq n) :
    commonPunctureTransform (commonPunctureTransform f) A = f A := by
  simp [commonPunctureTransform]

theorem commonPunctureTransform_involutive
    (f : BoolSeq n → BoolSeq n) :
    commonPunctureTransform (commonPunctureTransform f) = f := by
  funext A
  simp

theorem isGMap_commonPunctureTransform_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (f : BoolSeq n → BoolSeq n) :
    IsGMap G (commonPunctureTransform f) ↔ IsGMap G f := by
  constructor
  · intro h σ hσ A
    exact (commonPunctureTransform_rightAct_iff f A σ).1 (h σ hσ A)
  · intro h σ hσ A
    exact (commonPunctureTransform_rightAct_iff f A σ).2 (h σ hσ A)

theorem mem_Sym_commonPunctureTransform_iff
    (f : BoolSeq n → BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ Sym (commonPunctureTransform f) ↔ σ ∈ Sym f := by
  constructor
  · intro h A
    exact (commonPunctureTransform_rightAct_iff f A σ).1 (h A)
  · intro h A
    exact (commonPunctureTransform_rightAct_iff f A σ).2 (h A)

theorem Sym_commonPunctureTransform
    (f : BoolSeq n → BoolSeq n) :
    Sym (commonPunctureTransform f) = Sym f := by
  ext σ
  exact mem_Sym_commonPunctureTransform_iff f σ

@[simp] theorem commonPunctureTransform_eq_zero_iff
    (f : BoolSeq n → BoolSeq n) (A : BoolSeq n) :
    commonPunctureTransform f A = BoolSeq.zero ↔ f A = A := by
  simpa [commonPunctureTransform, eq_comm] using
    (BoolSeq.xor_eq_zero_iff A (f A))

@[simp] theorem commonPunctureTransform_ne_zero_iff
    (f : BoolSeq n → BoolSeq n) (A : BoolSeq n) :
    commonPunctureTransform f A ≠ BoolSeq.zero ↔ f A ≠ A := by
  simpa using not_congr (commonPunctureTransform_eq_zero_iff f A)

theorem fixedPointFree_iff_forall_commonPunctureTransform_ne_zero
    (f : BoolSeq n → BoolSeq n) :
    BooleanQ2.FixedPointFree f ↔
      ∀ A, commonPunctureTransform f A ≠ BoolSeq.zero := by
  constructor
  · intro hf A
    exact (commonPunctureTransform_ne_zero_iff f A).2 (hf A)
  · intro h A
    exact (commonPunctureTransform_ne_zero_iff f A).1 (h A)

theorem fixedPointFree_commonPunctureTransform_iff
    (f : BoolSeq n → BoolSeq n) :
    BooleanQ2.FixedPointFree (commonPunctureTransform f) ↔
      ∀ A, f A ≠ BoolSeq.zero := by
  rw [fixedPointFree_iff_forall_commonPunctureTransform_ne_zero]
  simp

abbrev FPFGMap (G : Subgroup (Equiv.Perm (Fin n))) :=
  {f : BoolSeq n → BoolSeq n // IsGMap G f ∧ BooleanQ2.FixedPointFree f}

/-- A bundled exact `G`-map with no zero in its image. -/
structure NowhereZeroGMap (G : Subgroup (Equiv.Perm (Fin n))) where
  toFun : BoolSeq n → BoolSeq n
  isGMap : IsGMap G toFun
  nowhereZero : ∀ A, toFun A ≠ BoolSeq.zero

instance (G : Subgroup (Equiv.Perm (Fin n))) : CoeFun (NowhereZeroGMap G) (fun _ => BoolSeq n → BoolSeq n) where
  coe t := t.toFun

@[ext] theorem NowhereZeroGMap.ext
    {G : Subgroup (Equiv.Perm (Fin n))} {t s : NowhereZeroGMap G}
    (h : ∀ A, t A = s A) : t = s := by
  cases t with
  | mk tf tig tzero =>
      cases s with
      | mk sf sig szero =>
          dsimp at h
          have hFun : tf = sf := funext h
          subst hFun
          have hIs : tig = sig := Subsingleton.elim _ _
          subst hIs
          have hZero : tzero = szero := Subsingleton.elim _ _
          subst hZero
          rfl

theorem isGMap_of_Sym_eq
    {G : Subgroup (Equiv.Perm (Fin n))} {f : BoolSeq n → BoolSeq n}
    (hSym : Sym f = G) :
    IsGMap G f := by
  intro σ hσ A
  have hσ' : σ ∈ Sym f := by
    simpa [hSym] using hσ
  exact hσ' A

def toNowhereZeroGMap
    {G : Subgroup (Equiv.Perm (Fin n))} (f : FPFGMap G) :
    NowhereZeroGMap G where
  toFun := commonPunctureTransform f.1
  isGMap := (isGMap_commonPunctureTransform_iff G f.1).2 f.2.1
  nowhereZero := (fixedPointFree_iff_forall_commonPunctureTransform_ne_zero f.1).1 f.2.2

def toFPFGMap
    {G : Subgroup (Equiv.Perm (Fin n))} (t : NowhereZeroGMap G) :
    FPFGMap G :=
  ⟨commonPunctureTransform t.toFun,
    (isGMap_commonPunctureTransform_iff G t.toFun).2 t.isGMap,
    (fixedPointFree_commonPunctureTransform_iff t.toFun).2 t.nowhereZero⟩

def commonPunctureEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) :
    FPFGMap G ≃ NowhereZeroGMap G where
  toFun := toNowhereZeroGMap
  invFun := toFPFGMap
  left_inv := by
    intro f
    apply Subtype.ext
    funext A
    simp [toNowhereZeroGMap, toFPFGMap]
  right_inv := by
    intro t
    apply NowhereZeroGMap.ext
    intro A
    simp [toNowhereZeroGMap, toFPFGMap]

theorem fpfRepresentable_iff_exists_exact_nowhereZeroGMap
    (G : Subgroup (Equiv.Perm (Fin n))) :
    BooleanQ2.FPFRepresentable G ↔
      ∃ t : NowhereZeroGMap G, Sym t.toFun = G := by
  constructor
  · rintro ⟨f, hSym, hFPF⟩
    refine ⟨{
      toFun := commonPunctureTransform f
      isGMap := (isGMap_commonPunctureTransform_iff G f).2 (isGMap_of_Sym_eq hSym)
      nowhereZero := (fixedPointFree_iff_forall_commonPunctureTransform_ne_zero f).1 hFPF
    }, ?_⟩
    rw [Sym_commonPunctureTransform, hSym]
  · rintro ⟨t, hSym⟩
    refine ⟨commonPunctureTransform t.toFun, ?_, ?_⟩
    · rw [Sym_commonPunctureTransform, hSym]
    · exact (fixedPointFree_commonPunctureTransform_iff t.toFun).2 t.nowhereZero

end PermGroupBoolean.Q2fpf
