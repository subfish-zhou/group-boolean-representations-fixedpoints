import PermGroupBoolean.Q2fpf.AbelianSubdirectPhaseSeam
import PermGroupBoolean.Q2fpf.RegularCycleDirectFPF
import PermGroupBoolean.Q2fpf.ProductDirectFPF
import Mathlib.Logic.Equiv.Fin.Rotate

open PermGroupBoolean
open BoolSeq

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.StructuralProduct
open BooleanQ2.ProductDirectFPF

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

abbrev Phase (d : ℕ) := Multiplicative (Fin d)

abbrev cyclePerm (k : ℕ) := Equiv.Perm (Fin k)

abbrev phaseElem {d : ℕ} [NeZero d] (k : ℕ) : Phase d :=
  Multiplicative.ofAdd ⟨k % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d))⟩

theorem phaseElem_eq_iff_modEq {d : ℕ} [NeZero d] {a b : ℕ} :
    phaseElem (d := d) a = phaseElem (d := d) b ↔ a ≡ b [MOD d] := by
  constructor
  · intro h
    simpa [phaseElem, Nat.ModEq] using congrArg Fin.val (congrArg Multiplicative.toAdd h)
  · intro h
    apply congrArg Multiplicative.ofAdd
    apply Fin.ext
    simpa [phaseElem, Nat.ModEq] using h

theorem orderOf_finRotate_eq (k : ℕ) (hk2 : 2 ≤ k) :
    orderOf (finRotate k) = k := by
  have hcycle : (finRotate k).IsCycle := isCycle_finRotate_of_le hk2
  calc
    orderOf (finRotate k) = (finRotate k).support.card := hcycle.orderOf
    _ = (Finset.univ : Finset (Fin k)).card := by
          rw [support_finRotate_of_le hk2]
    _ = k := by simp

theorem finRotate_pow_eq_finCycle_mod
    (k : ℕ) (hk2 : 2 ≤ k) (t : ℕ) :
    (finRotate k) ^ t =
      finCycle ⟨t % k, Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 2) hk2)⟩ := by
  let u : Fin k := ⟨t % k, Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 2) hk2)⟩
  have hpowmod : (finRotate k) ^ t = (finRotate k) ^ (u : ℕ) := by
    apply (pow_eq_pow_iff_modEq (x := finRotate k)).2
    simpa [orderOf_finRotate_eq k hk2, u] using (Nat.mod_modEq t k).symm
  calc
    (finRotate k) ^ t = (finRotate k) ^ (u : ℕ) := hpowmod
    _ = finCycle u := by
          ext i
          simpa [finCycle_apply] using congrArg Fin.val
            (congrArg (fun f => f i) (finCycle_eq_finRotate_iterate (k := u)).symm)

noncomputable def zpowersPowNat {k : ℕ}
    (r : cyclePerm k) (g : Subgroup.zpowers r) : ℕ :=
  Classical.choose <|
    (Submonoid.mem_powers_iff (g.1) r).1
      ((mem_powers_iff_mem_zpowers).2 g.2)

theorem zpowersPowNat_spec {k : ℕ}
    (r : cyclePerm k) (g : Subgroup.zpowers r) :
    r ^ zpowersPowNat r g = g.1 :=
  Classical.choose_spec <|
    (Submonoid.mem_powers_iff (g.1) r).1
      ((mem_powers_iff_mem_zpowers).2 g.2)

noncomputable def cyclePhaseHom
    (k d : ℕ) (hk2 : 2 ≤ k) (hdk : d ∣ k) [NeZero d] :
    Subgroup.zpowers (finRotate k) →* Phase d where
  toFun g := phaseElem (d := d) (zpowersPowNat (finRotate k) g)
  map_one' := by
    apply congrArg Multiplicative.ofAdd
    apply Fin.ext
    have hpow : (finRotate k) ^ zpowersPowNat (finRotate k) (1 : Subgroup.zpowers (finRotate k)) = 1 := by
      simpa using zpowersPowNat_spec (finRotate k) (1 : Subgroup.zpowers (finRotate k))
    have hmod : zpowersPowNat (finRotate k) (1 : Subgroup.zpowers (finRotate k))
        ≡ 0 [MOD orderOf (finRotate k)] := by
      exact (pow_eq_pow_iff_modEq (x := finRotate k)).1 (by simpa using hpow)
    have hmodd : zpowersPowNat (finRotate k) (1 : Subgroup.zpowers (finRotate k))
        ≡ 0 [MOD d] :=
      hmod.of_dvd (by simpa [orderOf_finRotate_eq k hk2] using hdk)
    simpa [Nat.ModEq] using hmodd
  map_mul' g h := by
    apply congrArg Multiplicative.ofAdd
    apply Fin.ext
    have hg := zpowersPowNat_spec (finRotate k) g
    have hh := zpowersPowNat_spec (finRotate k) h
    have hgh := zpowersPowNat_spec (finRotate k) (g * h)
    have hpowEq :
        (finRotate k) ^ zpowersPowNat (finRotate k) (g * h) =
          (finRotate k) ^
            (zpowersPowNat (finRotate k) g + zpowersPowNat (finRotate k) h) := by
      calc
        (finRotate k) ^ zpowersPowNat (finRotate k) (g * h) = (g * h : Subgroup.zpowers (finRotate k)) := by
          simpa using hgh
        _ = ((finRotate k) ^ zpowersPowNat (finRotate k) g) *
              ((finRotate k) ^ zpowersPowNat (finRotate k) h) := by
              simp [hg, hh]
        _ = (finRotate k) ^
              (zpowersPowNat (finRotate k) g + zpowersPowNat (finRotate k) h) := by
              simp [pow_add]
    have hmod :
        zpowersPowNat (finRotate k) (g * h) ≡
          zpowersPowNat (finRotate k) g + zpowersPowNat (finRotate k) h
            [MOD orderOf (finRotate k)] :=
      (pow_eq_pow_iff_modEq (x := finRotate k)).1 hpowEq
    have hmodd :
        zpowersPowNat (finRotate k) (g * h) ≡
          zpowersPowNat (finRotate k) g + zpowersPowNat (finRotate k) h [MOD d] :=
      hmod.of_dvd (by simpa [orderOf_finRotate_eq k hk2] using hdk)
    have hmods :
        (zpowersPowNat (finRotate k) (g * h)) % d =
          (zpowersPowNat (finRotate k) g + zpowersPowNat (finRotate k) h) % d := by
      simpa [Nat.ModEq] using hmodd
    calc
      (zpowersPowNat (finRotate k) (g * h)) % d =
          (zpowersPowNat (finRotate k) g + zpowersPowNat (finRotate k) h) % d := hmods
      _ = ((zpowersPowNat (finRotate k) g % d) +
            (zpowersPowNat (finRotate k) h % d)) % d := by
            rw [Nat.add_mod]
      _ = (↑(Multiplicative.toAdd (phaseElem (d := d) (zpowersPowNat (finRotate k) g))) +
            ↑(Multiplicative.toAdd (phaseElem (d := d) (zpowersPowNat (finRotate k) h)))) % d := by
            simp [phaseElem]

theorem cyclePhaseHom_of_pow
    (k d : ℕ) (hk2 : 2 ≤ k) (hdk : d ∣ k) [NeZero d] (t : ℕ) :
    cyclePhaseHom k d hk2 hdk
      ⟨(finRotate k) ^ t, (Subgroup.zpowers (finRotate k)).pow_mem
        (Subgroup.mem_zpowers (finRotate k)) t⟩ = phaseElem (d := d) t := by
  apply congrArg Multiplicative.ofAdd
  apply Fin.ext
  let g : Subgroup.zpowers (finRotate k) :=
    ⟨(finRotate k) ^ t, (Subgroup.zpowers (finRotate k)).pow_mem
      (Subgroup.mem_zpowers (finRotate k)) t⟩
  have hg : (finRotate k) ^ zpowersPowNat (finRotate k) g = (finRotate k) ^ t := by
    simpa [g] using zpowersPowNat_spec (finRotate k) g
  have hmod :
      zpowersPowNat (finRotate k) g ≡ t [MOD orderOf (finRotate k)] :=
    (pow_eq_pow_iff_modEq (x := finRotate k)).1 hg
  have hmodd : zpowersPowNat (finRotate k) g ≡ t [MOD d] :=
    hmod.of_dvd (by simpa [orderOf_finRotate_eq k hk2] using hdk)
  simpa [phaseElem, Nat.ModEq] using hmodd

noncomputable def cyclePhaseHomInv
    (k d : ℕ) (hk2 : 2 ≤ k) (hdk : d ∣ k) [NeZero d] :
    Subgroup.zpowers (finRotate k) →* Phase d where
  toFun g := (cyclePhaseHom k d hk2 hdk g)⁻¹
  map_one' := by
    simpa using congrArg Inv.inv (map_one (cyclePhaseHom k d hk2 hdk))
  map_mul' g h := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      congrArg Inv.inv (map_mul (cyclePhaseHom k d hk2 hdk) g h)

theorem cyclePhaseHomInv_of_pow
    (k d : ℕ) (hk2 : 2 ≤ k) (hdk : d ∣ k) [NeZero d] (t : ℕ) :
    cyclePhaseHomInv k d hk2 hdk
      ⟨(finRotate k) ^ t, (Subgroup.zpowers (finRotate k)).pow_mem
        (Subgroup.mem_zpowers (finRotate k)) t⟩ =
      (phaseElem (d := d) t)⁻¹ := by
  simp [cyclePhaseHomInv, cyclePhaseHom_of_pow, hk2, hdk]

def residueIndicator (k d : ℕ) (a : Fin d) : BoolSeq k :=
  fun i => decide (i.1 % d = a.1)

abbrev residueShift {k d : ℕ} [NeZero d] (a : Fin d) (t : Fin k) : Fin d :=
  a + ⟨t.1 % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d))⟩

theorem residueIndicator_injective {k d : ℕ}
    (hk2 : 2 ≤ k) (hdk : d ∣ k) [NeZero d] :
    Function.Injective (residueIndicator k d) := by
  intro a b hEq
  have hkPos : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hk2
  have hdle : d ≤ k := Nat.le_of_dvd hkPos hdk
  let ia : Fin k := ⟨a.1, lt_of_lt_of_le a.2 hdle⟩
  have haTrue : residueIndicator k d a ia = true := by
    simp [residueIndicator, ia, Nat.mod_eq_of_lt a.2]
  have hbTrue : residueIndicator k d b ia = true := by
    simpa [hEq] using haTrue
  have hbmod : ia.1 % d = b.1 :=
    decide_eq_true_iff.mp (by simpa [residueIndicator] using hbTrue)
  have hiamod : ia.1 % d = a.1 :=
    decide_eq_true_iff.mp (by simpa [residueIndicator] using haTrue)
  exact Fin.ext (hiamod.symm.trans hbmod)

theorem residueIndicator_ne_zero {k d : ℕ}
    (hk2 : 2 ≤ k) (hdk : d ∣ k) [NeZero d] (a : Fin d) :
    residueIndicator k d a ≠ BoolSeq.zero := by
  have hkPos : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hk2
  have hdle : d ≤ k := Nat.le_of_dvd hkPos hdk
  let ia : Fin k := ⟨a.1, lt_of_lt_of_le a.2 hdle⟩
  intro hzero
  have hz := congrFun hzero ia
  have htrue : residueIndicator k d a ia = true := by
    simp [residueIndicator, ia, Nat.mod_eq_of_lt a.2]
  have hfalse : residueIndicator k d a ia = false := by
    simpa [BoolSeq.zero] using hz
  have : (true : Bool) = false := htrue.symm.trans hfalse
  cases this

theorem residueIndicator_ne_one {k d : ℕ}
    (hk2 : 2 ≤ k) (hd2 : 2 ≤ d) (hdk : d ∣ k) (a : Fin d) :
    residueIndicator k d a ≠ BoolSeq.one := by
  letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hd2)⟩
  have hkPos : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hk2
  have hdle : d ≤ k := Nat.le_of_dvd hkPos hdk
  let ib : Fin k := ⟨(a + 1).1, lt_of_lt_of_le (a + 1).2 hdle⟩
  have hneq : (a + 1 : Fin d) ≠ a := by
    intro h
    have hone : (1 : Fin d) = 0 := by
      have h' : a + 1 = a + 0 := by simpa using h
      exact add_left_cancel h'
    have hd1 : d = 1 := by simpa using congrArg Fin.val hone
    omega
  have hfalse : residueIndicator k d a ib = false := by
    have hmod : ib.1 % d ≠ a.1 := by
      intro hEq
      apply hneq
      apply Fin.ext
      simpa [ib, Nat.mod_eq_of_lt (a + 1).2] using hEq
    simp [residueIndicator, hmod]
  intro hone
  have hval := congrFun hone ib
  have htrue : residueIndicator k d a ib = true := by
    simpa [BoolSeq.one] using hval
  have : (false : Bool) = true := hfalse.symm.trans htrue
  cases this

theorem residueIndicator_rightAct_finCycle_symm {k d : ℕ}
    (hdk : d ∣ k) [NeZero k] [NeZero d]
    (a : Fin d) (t : Fin k) :
    (residueIndicator k d a).rightAct ((finCycle t).symm) =
      residueIndicator k d (residueShift a t) := by
  funext i
  have hmodm : (((i - t).1 + t.1) % k) = i.1 := by
    have hle : t.1 ≤ k := Nat.le_of_lt t.2
    have hcancel : k - t.1 + t.1 = k := Nat.sub_add_cancel hle
    calc
      (((i - t).1 + t.1) % k)
          = ((k - t.1 + i.1) + t.1) % k := by simp [Fin.val_sub]
      _ = ((k - t.1 + t.1) + i.1) % k := by ac_rfl
      _ = (k + i.1) % k := by rw [hcancel]
      _ = i.1 := by
            rw [Nat.add_mod]
            simp [Nat.mod_eq_of_lt i.2]
  have hres : ((i - t).1 % d + t.1 % d) % d = i.1 % d := by
    have hmodm' : (((i - t).1 + t.1) % k) % d = i.1 % d := by
      simpa [hmodm]
    calc
      ((i - t).1 % d + t.1 % d) % d
          = ((i - t).1 + t.1) % d := by simp [Nat.add_mod]
      _ = (((i - t).1 + t.1) % k) % d := by
            symm
            exact Nat.mod_mod_of_dvd _ hdk
      _ = i.1 % d := hmodm'
  simp [BoolSeq.rightAct, residueIndicator, finCycle_symm_apply, residueShift]
  constructor
  · intro h
    have hi : i.1 % d = (a.1 + t.1 % d) % d := by
      calc
        i.1 % d = ((i - t).1 % d + t.1 % d) % d := by
          simpa [Nat.add_comm] using hres.symm
        _ = (a.1 + t.1 % d) % d := by simpa [h]
    simpa [Fin.val_add, Nat.add_mod] using hi
  · intro h
    have hmod1 : ((i - t).1 + t.1) ≡ i.1 [MOD d] := by
      simpa [Nat.ModEq] using (show ((i - t).1 % d + t.1 % d) % d = i.1 % d from hres)
    have hmod2 : i.1 ≡ (a.1 + t.1 % d) [MOD d] := by
      simpa [Nat.ModEq, Fin.val_add, Nat.add_mod] using h
    have hmod3 : ((i - t).1 + t.1) ≡ a.1 + (t.1 % d) [MOD d] := hmod1.trans hmod2
    have hmod4 : ((i - t).1 + t.1) ≡ a.1 + t.1 [MOD d] := by
      exact hmod3.trans (by
        simpa [Nat.ModEq, Nat.add_mod, Nat.mod_mod] using
          (Nat.mod_modEq t.1 d).add_left a.1)
    have hmod5 : (i - t).1 ≡ a.1 [MOD d] :=
      Nat.ModEq.add_right_cancel' t.1 hmod4
    simpa [Nat.ModEq, Nat.mod_eq_of_lt a.2] using hmod5

theorem finCycle_neg_symm {k : ℕ} [NeZero k] (t : Fin k) :
    (finCycle (-t)).symm = finCycle t := by
  ext i
  simp [finCycle_apply, finCycle_symm_apply, Fin.val_add]

theorem residueIndicator_rightAct_finCycle {k d : ℕ}
    (hdk : d ∣ k) [NeZero k] [NeZero d]
    (a : Fin d) (t : Fin k) :
    (residueIndicator k d a).rightAct (finCycle t) =
      residueIndicator k d (residueShift a (-t)) := by
  calc
    (residueIndicator k d a).rightAct (finCycle t)
        = (residueIndicator k d a).rightAct ((finCycle (-t)).symm) := by
            simp [finCycle_neg_symm (k := k) t]
    _ = residueIndicator k d (residueShift a (-t)) :=
          residueIndicator_rightAct_finCycle_symm (k := k) (d := d) hdk a (-t)

theorem residueIndicator_rightAct_rotPow
    (k d : ℕ) (hk2 : 2 ≤ k) (hdk : d ∣ k) [NeZero d]
    (a : Fin d) (t : ℕ) :
    (residueIndicator k d a).rightAct ((finRotate k) ^ t) =
      residueIndicator k d (a + (-⟨t % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d))⟩ : Fin d)) := by
  letI : NeZero k := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hk2)⟩
  let u : Fin k := ⟨t % k, Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 2) hk2)⟩
  calc
    (residueIndicator k d a).rightAct ((finRotate k) ^ t)
        = (residueIndicator k d a).rightAct (finCycle u) := by
            simp [finRotate_pow_eq_finCycle_mod k hk2 t, u]
    _ = residueIndicator k d (residueShift a (-u)) := residueIndicator_rightAct_finCycle hdk a u
    _ = residueIndicator k d (a + (-⟨t % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d))⟩ : Fin d)) := by
          congr
          apply Fin.ext
          have hkPos : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hk2
          have hdPos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
          have htk : t % k ≡ t [MOD d] := (Nat.mod_modEq t k).of_dvd hdk
          have htd : t % d ≡ t [MOD d] := Nat.mod_modEq t d
          have hcd : t % k ≡ t % d [MOD d] := htk.trans htd.symm
          have hk0 : k ≡ 0 [MOD d] := (Nat.modEq_zero_iff_dvd).2 hdk
          have hd0 : d ≡ 0 [MOD d] := by simp [Nat.ModEq]
          have hab : k ≡ d [MOD d] := hk0.trans hd0.symm
          have hca : t % k ≤ k := Nat.le_of_lt (Nat.mod_lt _ hkPos)
          have hdb : t % d ≤ d := Nat.le_of_lt (Nat.mod_lt _ hdPos)
          have hsub : k - (t % k) ≡ d - (t % d) [MOD d] :=
            Nat.ModEq.sub hca hdb hab hcd
          have hsubmod : (k - (t % k)) % d = (d - (t % d)) % d := by
            simpa [Nat.ModEq] using hsub
          have hleft : (((k - (t % k)) % k) % d) = (d - (t % d)) % d := by
            calc
              (((k - (t % k)) % k) % d) = ((k - (t % k)) % d) := by
                simpa [Nat.mod_mod_of_dvd] using (Nat.mod_mod_of_dvd (k - (t % k)) hdk)
              _ = (d - (t % d)) % d := hsubmod
          simp [residueShift, u, Fin.val_add, Fin.val_neg', Nat.add_mod, hleft]

theorem blockDiagPerm_mul
    {m n : ℕ}
    (α₁ α₂ : Equiv.Perm (Fin m))
    (τ₁ τ₂ : Equiv.Perm (Fin n)) :
    blockDiagPerm (m := m) (n := n) α₁ τ₁ *
      blockDiagPerm (m := m) (n := n) α₂ τ₂ =
      blockDiagPerm (m := m) (n := n) (α₁ * α₂) (τ₁ * τ₂) := by
  apply blockDiagPerm_ext
  · intro i
    simp [Equiv.Perm.mul_apply]
  · intro j
    simp [Equiv.Perm.mul_apply]

section CanonicalTwoOrbit

variable {m n d : ℕ}
variable (hm2 : 2 ≤ m) (hn2 : 2 ≤ n) (hd2 : 2 ≤ d)
variable (hdm : d ∣ m) (hdn : d ∣ n)
variable [NeZero d]
include hm2 hn2 hd2 hdm hdn

abbrev leftFactor : Subgroup (Equiv.Perm (Fin m)) := Subgroup.zpowers (finRotate m)
abbrev rightFactor : Subgroup (Equiv.Perm (Fin n)) := Subgroup.zpowers (finRotate n)

local instance instNeZeroM : NeZero m := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hm2)⟩
local instance instNeZeroN : NeZero n := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hn2)⟩

noncomputable def leftPhase :
    leftFactor (m := m) →* Phase d :=
  cyclePhaseHomInv m d hm2 hdm

noncomputable def rightPhase :
    rightFactor (n := n) →* Phase d :=
  cyclePhaseHomInv n d hn2 hdn

def sourceRow (a : Phase d) : BoolSeq (m + n) :=
  joinSeq
    (residueIndicator m d (Multiplicative.toAdd a))
    BoolSeq.one

def outputRow (a : Phase d) : BoolSeq (m + n) :=
  joinSeq
    BoolSeq.one
    (residueIndicator n d (Multiplicative.toAdd a))

theorem sourceRow_injective : Function.Injective
    (sourceRow (m := m) (n := n) (d := d)) := by
  intro a b hEq
  apply congrArg Multiplicative.ofAdd
  apply residueIndicator_injective (k := m) (d := d) hm2 hdm
  have hLeft := congrArg leftPart hEq
  simpa [sourceRow] using hLeft

theorem outputRow_injective : Function.Injective
    (outputRow (m := m) (n := n) (d := d)) := by
  intro a b hEq
  apply congrArg Multiplicative.ofAdd
  apply residueIndicator_injective (k := n) (d := d) hn2 hdn
  have hRight := congrArg rightPart hEq
  simpa [outputRow] using hRight

theorem sourceRow_mixed (a : Phase d) :
    leftPart (sourceRow (m := m) (n := n) (d := d) a) ≠ BoolSeq.zero ∧
      rightPart (sourceRow (m := m) (n := n) (d := d) a) ≠ BoolSeq.zero := by
  refine ⟨?_, ?_⟩
  · simpa [sourceRow] using
      residueIndicator_ne_zero (k := m) (d := d) hm2 hdm (Multiplicative.toAdd a)
  · haveI : NeZero n := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hn2)⟩
    simpa [sourceRow] using (one_ne_zero (n := n) : (BoolSeq.one : BoolSeq n) ≠ BoolSeq.zero)

theorem outputRow_ne_source (a : Phase d) :
    outputRow (m := m) (n := n) (d := d) a ≠
      sourceRow (m := m) (n := n) (d := d) a := by
  intro h
  have hRight := congrArg rightPart h
  have hneq : residueIndicator n d (Multiplicative.toAdd a) ≠ BoolSeq.one :=
    residueIndicator_ne_one (k := n) (d := d) hn2 hd2 hdn (Multiplicative.toAdd a)
  exact hneq (by simpa [outputRow, sourceRow] using hRight)

theorem outputRow_ne_sourceComplement (a : Phase d) :
    outputRow (m := m) (n := n) (d := d) a ≠
      (sourceRow (m := m) (n := n) (d := d) a).complement := by
  intro h
  have hRight := congrArg rightPart h
  have hneq : residueIndicator n d (Multiplicative.toAdd a) ≠ BoolSeq.zero :=
    residueIndicator_ne_zero (k := n) (d := d) hn2 hdn (Multiplicative.toAdd a)
  have hzero : residueIndicator n d (Multiplicative.toAdd a) = BoolSeq.zero := by
    calc
      residueIndicator n d (Multiplicative.toAdd a)
          = rightPart (outputRow (m := m) (n := n) (d := d) a) := by simp [outputRow]
      _ = rightPart ((sourceRow (m := m) (n := n) (d := d) a).complement) := by simpa using hRight
      _ = (rightPart (sourceRow (m := m) (n := n) (d := d) a)).complement := by
            ext j; rfl
      _ = BoolSeq.zero := by simp [sourceRow]
  exact hneq hzero

theorem sourceRow_rightAct
    (α : Equiv.Perm (Fin m)) (hα : α ∈ leftFactor (m := m))
    (τ : Equiv.Perm (Fin n)) (_hτ : τ ∈ rightFactor (n := n))
    (a : Phase d) :
    (sourceRow (m := m) (n := n) (d := d) a).rightAct
      (blockDiagPerm (m := m) (n := n) α τ) =
      sourceRow (m := m) (n := n) (d := d)
        (a * leftPhase hm2 hdm ⟨α, hα⟩) := by
  let kα := zpowersPowNat (finRotate m) ⟨α, hα⟩
  have hαpow : (finRotate m) ^ kα = α := by
    simpa using zpowersPowNat_spec (finRotate m) ⟨α, hα⟩
  have hrow :
      (residueIndicator m d (Multiplicative.toAdd a)).rightAct α =
        residueIndicator m d
          (Multiplicative.toAdd a +
            Multiplicative.toAdd (leftPhase hm2 hdm ⟨α, hα⟩)) := by
    calc
      (residueIndicator m d (Multiplicative.toAdd a)).rightAct α
          = (residueIndicator m d (Multiplicative.toAdd a)).rightAct ((finRotate m) ^ kα) := by
              simpa [hαpow]
      _ = residueIndicator m d
            (Multiplicative.toAdd a + (-⟨kα % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d))⟩ : Fin d)) := by
              simpa [add_comm, add_left_comm, add_assoc] using
                residueIndicator_rightAct_rotPow (k := m) (d := d) hm2 hdm
                  (Multiplicative.toAdd a) kα
      _ = residueIndicator m d
            (Multiplicative.toAdd a +
              Multiplicative.toAdd (leftPhase hm2 hdm ⟨α, hα⟩)) := by
              have hphaseVal :
                  (-⟨kα % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d))⟩ : Fin d) =
                    Multiplicative.toAdd (leftPhase hm2 hdm ⟨α, hα⟩) := by
                simpa [leftPhase, hαpow] using congrArg Multiplicative.toAdd
                  (cyclePhaseHomInv_of_pow m d hm2 hdm kα).symm
              simpa [hphaseVal]
  simp [sourceRow, joinSeq_rightAct_blockDiag, hrow]

theorem outputRow_rightAct
    (α : Equiv.Perm (Fin m)) (_hα : α ∈ leftFactor (m := m))
    (τ : Equiv.Perm (Fin n)) (hτ : τ ∈ rightFactor (n := n))
    (a : Phase d) :
    (outputRow (m := m) (n := n) (d := d) a).rightAct
      (blockDiagPerm (m := m) (n := n) α τ) =
      outputRow (m := m) (n := n) (d := d)
        (a * rightPhase hn2 hdn ⟨τ, hτ⟩) := by
  let kτ := zpowersPowNat (finRotate n) ⟨τ, hτ⟩
  have hτpow : (finRotate n) ^ kτ = τ := by
    simpa using zpowersPowNat_spec (finRotate n) ⟨τ, hτ⟩
  have hrow :
      (residueIndicator n d (Multiplicative.toAdd a)).rightAct τ =
        residueIndicator n d
          (Multiplicative.toAdd a +
            Multiplicative.toAdd (rightPhase hn2 hdn ⟨τ, hτ⟩)) := by
    calc
      (residueIndicator n d (Multiplicative.toAdd a)).rightAct τ
          = (residueIndicator n d (Multiplicative.toAdd a)).rightAct ((finRotate n) ^ kτ) := by
              simpa [hτpow]
      _ = residueIndicator n d
            (Multiplicative.toAdd a + (-⟨kτ % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d))⟩ : Fin d)) := by
              simpa [add_comm, add_left_comm, add_assoc] using
                residueIndicator_rightAct_rotPow (k := n) (d := d) hn2 hdn
                  (Multiplicative.toAdd a) kτ
      _ = residueIndicator n d
            (Multiplicative.toAdd a +
              Multiplicative.toAdd (rightPhase hn2 hdn ⟨τ, hτ⟩)) := by
              have hphaseVal :
                  (-⟨kτ % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d))⟩ : Fin d) =
                    Multiplicative.toAdd (rightPhase hn2 hdn ⟨τ, hτ⟩) := by
                simpa [rightPhase, hτpow] using congrArg Multiplicative.toAdd
                  (cyclePhaseHomInv_of_pow n d hn2 hdn kτ).symm
              simpa [hphaseVal]
  simp [outputRow, joinSeq_rightAct_blockDiag, hrow]

noncomputable def target
    (hm2' : 2 ≤ m) (hn2' : 2 ≤ n) (hd2' : 2 ≤ d) (hdm' : d ∣ m) (hdn' : d ∣ n) :
    Subgroup (Equiv.Perm (Fin (m + n))) where
  carrier := {σ |
    ∃ α : leftFactor (m := m), ∃ τ : rightFactor (n := n),
      σ = blockDiagPerm (m := m) (n := n) α.1 τ.1 ∧
        leftPhase hm2' hdm' α = rightPhase hn2' hdn' τ}
  one_mem' := by
    refine ⟨1, 1, ?_, ?_⟩
    · simpa using (blockDiagPerm_one_one (m := m) (n := n))
    · simp [leftPhase, rightPhase, cyclePhaseHomInv]
  mul_mem' := by
    intro σ ρ hσ hρ
    rcases hσ with ⟨α₁, τ₁, rfl, hphase₁⟩
    rcases hρ with ⟨α₂, τ₂, rfl, hphase₂⟩
    refine ⟨α₁ * α₂, τ₁ * τ₂, ?_, ?_⟩
    · simpa [blockDiagPerm_mul] using
        (rfl :
          blockDiagPerm (m := m) (n := n) α₁.1 τ₁.1 *
            blockDiagPerm (m := m) (n := n) α₂.1 τ₂.1 =
              blockDiagPerm (m := m) (n := n) (α₁ * α₂).1 (τ₁ * τ₂).1)
    · calc
        leftPhase hm2' hdm' (α₁ * α₂)
            = leftPhase hm2' hdm' α₁ * leftPhase hm2' hdm' α₂ := by simp [map_mul]
        _ = rightPhase hn2' hdn' τ₁ * rightPhase hn2' hdn' τ₂ := by simpa [hphase₁, hphase₂]
        _ = rightPhase hn2' hdn' (τ₁ * τ₂) := by simp [map_mul]
  inv_mem' := by
    intro σ hσ
    rcases hσ with ⟨α, τ, rfl, hphase⟩
    refine ⟨α⁻¹, τ⁻¹, ?_, ?_⟩
    · simpa [blockDiagPerm_inv] using
        (rfl :
          (blockDiagPerm (m := m) (n := n) α.1 τ.1)⁻¹ =
            blockDiagPerm (m := m) (n := n) (α⁻¹).1 (τ⁻¹).1)
    · simpa [leftPhase, rightPhase] using congrArg Inv.inv hphase

theorem target_le_ambient :
    target hm2 hn2 hd2 hdm hdn ≤
      (leftFactor (m := m)).blockDiag (rightFactor (n := n)) := by
  intro σ hσ
  rcases hσ with ⟨α, τ, rfl, _⟩
  rw [mem_blockDiag_iff]
  exact ⟨α.1, α.2, τ.1, τ.2, rfl⟩

theorem mem_target_iff_phase_eq
    (α : Equiv.Perm (Fin m)) (hα : α ∈ leftFactor (m := m))
    (τ : Equiv.Perm (Fin n)) (hτ : τ ∈ rightFactor (n := n)) :
    blockDiagPerm (m := m) (n := n) α τ ∈
      target hm2 hn2 hd2 hdm hdn ↔
        leftPhase hm2 hdm ⟨α, hα⟩ =
          rightPhase hn2 hdn ⟨τ, hτ⟩ := by
  constructor
  · intro hmem
    rcases hmem with ⟨α', τ', hEq, hPhase⟩
    have hαeq : α'.1 = α := by
      ext i
      have hAt := congrArg (fun p : Equiv.Perm (Fin (m + n)) => p (Fin.castAdd n i)) hEq
      simpa [blockDiagPerm_apply_castAdd] using (congrArg Fin.val hAt).symm
    have hτeq : τ'.1 = τ := by
      ext j
      have hAt := congrArg (fun p : Equiv.Perm (Fin (m + n)) => p (Fin.natAdd m j)) hEq
      simpa [blockDiagPerm_apply_natAdd] using (congrArg Fin.val hAt).symm
    subst hαeq
    subst hτeq
    simpa using hPhase
  · intro hPhase
    exact ⟨⟨α, hα⟩, ⟨τ, hτ⟩, rfl, hPhase⟩

theorem target_mem_blockDiag_pow_iff_modEq
    (a b : ℕ) :
    blockDiagPerm (m := m) (n := n) ((finRotate m) ^ a) ((finRotate n) ^ b) ∈
      target hm2 hn2 hd2 hdm hdn ↔
        a ≡ b [MOD d] := by
  have hα : (finRotate m) ^ a ∈ leftFactor (m := m) :=
    (leftFactor (m := m)).pow_mem (Subgroup.mem_zpowers (finRotate m)) a
  have hτ : (finRotate n) ^ b ∈ rightFactor (n := n) :=
    (rightFactor (n := n)).pow_mem (Subgroup.mem_zpowers (finRotate n)) b
  rw [mem_target_iff_phase_eq hm2 hn2 hd2 hdm hdn
    ((finRotate m) ^ a) hα ((finRotate n) ^ b) hτ]
  have hLeft :
      leftPhase hm2 hdm ⟨(finRotate m) ^ a, hα⟩ = (phaseElem (d := d) a)⁻¹ := by
    simpa [leftPhase] using cyclePhaseHomInv_of_pow m d hm2 hdm a
  have hRight :
      rightPhase hn2 hdn ⟨(finRotate n) ^ b, hτ⟩ = (phaseElem (d := d) b)⁻¹ := by
    simpa [rightPhase] using cyclePhaseHomInv_of_pow n d hn2 hdn b
  rw [hLeft, hRight]
  constructor
  · intro hInv
    exact (phaseElem_eq_iff_modEq (d := d)).1 (inv_inj.mp hInv)
  · intro hmod
    exact inv_inj.mpr ((phaseElem_eq_iff_modEq (d := d)).2 hmod)

theorem leftFactor_pretransitive :
    MulAction.IsPretransitive (leftFactor (m := m)) (Fin m) := by
  refine ⟨?_⟩
  intro i j
  have hcycle : (finRotate m).IsCycle := isCycle_finRotate_of_le hm2
  have hsupp : (finRotate m).support = Finset.univ := by
    simpa using support_finRotate_of_le hm2
  have hi : finRotate m i ≠ i := by
    have himem : i ∈ (finRotate m).support := by simpa [hsupp]
    simpa [Equiv.Perm.mem_support] using himem
  have hj : finRotate m j ≠ j := by
    have hjmem : j ∈ (finRotate m).support := by simpa [hsupp]
    simpa [Equiv.Perm.mem_support] using hjmem
  obtain ⟨z, hz⟩ := hcycle.exists_zpow_eq hi hj
  refine ⟨⟨(finRotate m) ^ z, (leftFactor (m := m)).zpow_mem (Subgroup.mem_zpowers (finRotate m)) z⟩, ?_⟩
  simpa using hz

theorem rightFactor_pretransitive :
    MulAction.IsPretransitive (rightFactor (n := n)) (Fin n) := by
  refine ⟨?_⟩
  intro i j
  have hcycle : (finRotate n).IsCycle := isCycle_finRotate_of_le hn2
  have hsupp : (finRotate n).support = Finset.univ := by
    simpa using support_finRotate_of_le hn2
  have hi : finRotate n i ≠ i := by
    have himem : i ∈ (finRotate n).support := by simpa [hsupp]
    simpa [Equiv.Perm.mem_support] using himem
  have hj : finRotate n j ≠ j := by
    have hjmem : j ∈ (finRotate n).support := by simpa [hsupp]
    simpa [Equiv.Perm.mem_support] using hjmem
  obtain ⟨z, hz⟩ := hcycle.exists_zpow_eq hi hj
  refine ⟨⟨(finRotate n) ^ z, (rightFactor (n := n)).zpow_mem (Subgroup.mem_zpowers (finRotate n)) z⟩, ?_⟩
  simpa using hz

theorem leftEndpoint_symm :
    Sym (regularCycleDirectMap (finRotate m)) = leftFactor (m := m) := by
  have hcycle : (finRotate m).IsCycle := isCycle_finRotate_of_le hm2
  have hsupp : (finRotate m).support = Finset.univ := by
    simpa using support_finRotate_of_le hm2
  simpa [leftFactor] using
    regularCycleDirectMap_symmetry_exact (c := finRotate m) hcycle hsupp

theorem rightEndpoint_symm :
    Sym (regularCycleDirectMap (finRotate n)) = rightFactor (n := n) := by
  have hcycle : (finRotate n).IsCycle := isCycle_finRotate_of_le hn2
  have hsupp : (finRotate n).support = Finset.univ := by
    simpa using support_finRotate_of_le hn2
  simpa [rightFactor] using
    regularCycleDirectMap_symmetry_exact (c := finRotate n) hcycle hsupp

theorem leftEndpoint_endpointSwap :
    EndpointSwap (regularCycleDirectMap (finRotate m)) := by
  refine ⟨?_, ?_⟩
  · have hZeroNotRankOne : (BoolSeq.zero : BoolSeq m).lambda.card ≠ 1 := by
      simp
    simpa using
      (regularCycleDirectMap_of_not_rankOne
        (c := finRotate m) (x := (BoolSeq.zero : BoolSeq m)) hZeroNotRankOne)
  · have hOneNotRankOne : (BoolSeq.one : BoolSeq m).lambda.card ≠ 1 := by
      have hm1 : m ≠ 1 := by
        omega
      simpa [BoolSeq.lambda_one] using hm1
    simpa using
      (regularCycleDirectMap_of_not_rankOne
        (c := finRotate m) (x := (BoolSeq.one : BoolSeq m)) hOneNotRankOne)

theorem rightEndpoint_endpointSwap :
    EndpointSwap (regularCycleDirectMap (finRotate n)) := by
  refine ⟨?_, ?_⟩
  · have hZeroNotRankOne : (BoolSeq.zero : BoolSeq n).lambda.card ≠ 1 := by
      simp
    simpa using
      (regularCycleDirectMap_of_not_rankOne
        (c := finRotate n) (x := (BoolSeq.zero : BoolSeq n)) hZeroNotRankOne)
  · have hOneNotRankOne : (BoolSeq.one : BoolSeq n).lambda.card ≠ 1 := by
      have hn1 : n ≠ 1 := by
        omega
      simpa [BoolSeq.lambda_one] using hn1
    simpa using
      (regularCycleDirectMap_of_not_rankOne
        (c := finRotate n) (x := (BoolSeq.one : BoolSeq n)) hOneNotRankOne)

theorem leftEndpoint_isGMap :
    IsGMap (leftFactor (m := m)) (regularCycleDirectMap (finRotate m)) := by
  intro σ hσ x
  have hσsym : σ ∈ Sym (regularCycleDirectMap (finRotate m)) := by
    simpa [leftEndpoint_symm (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn] using hσ
  exact hσsym x

theorem rightEndpoint_isGMap :
    IsGMap (rightFactor (n := n)) (regularCycleDirectMap (finRotate n)) := by
  intro σ hσ x
  have hσsym : σ ∈ Sym (regularCycleDirectMap (finRotate n)) := by
    simpa [rightEndpoint_symm (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn] using hσ
  exact hσsym x

theorem symm_le_ambient :
    Sym (subdirectSeamCompiledCore m n
      (regularCycleDirectMap (finRotate m))
      (regularCycleDirectMap (finRotate n))
      (phaseSeamSource (sourceRow (m := m) (n := n) (d := d)))
      (phaseSeamOutput
        (sourceRow (m := m) (n := n) (d := d))
        (outputRow (m := m) (n := n) (d := d)))) ≤
      (leftFactor (m := m)).blockDiag (rightFactor (n := n)) := by
  refine subdirectSeamCompiledCore_symm_le_ambient
    (hm := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hm2))
    (hn := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hn2))
    (hLeftSwap := leftEndpoint_endpointSwap (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn)
    (hRightSwap := rightEndpoint_endpointSwap (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn)
    (hLeftSymm := leftEndpoint_symm (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn)
    (hRightSymm := rightEndpoint_symm (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn)
    ?_
  intro x hx
  rcases hx with ⟨a, rfl⟩
  have hOutputNonzero :
      outputRow (m := m) (n := n) (d := d) a ≠ BoolSeq.zero := by
    intro hZero
    haveI : NeZero m := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hm2)⟩
    exact one_ne_zero (n := m) (by simpa [outputRow] using congrArg leftPart hZero)
  simpa [phaseSeamOutput_sourceRow
    (sourceRow (m := m) (n := n) (d := d))
    (outputRow (m := m) (n := n) (d := d))
    (sourceRow_injective (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn) a] using hOutputNonzero

noncomputable def canonicalTwoOrbitCyclicFibreProductData :
    AbelianSubdirectPhaseSeamData (Phase d) m n
      (target hm2 hn2 hd2 hdm hdn) where
  left_nonempty := by
    exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hm2)
  right_nonempty := by
    exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hn2)
  leftFactor := leftFactor (m := m)
  rightFactor := rightFactor (n := n)
  leftEndpoint := regularCycleDirectMap (finRotate m)
  rightEndpoint := regularCycleDirectMap (finRotate n)
  leftEndpoint_fixedPointFree := by
    have hsupp : (finRotate m).support = Finset.univ := by
      simpa using support_finRotate_of_le hm2
    simpa using regularCycleDirectMap_fixedPointFree (c := finRotate m) hm2 hsupp
  rightEndpoint_fixedPointFree := by
    have hsupp : (finRotate n).support = Finset.univ := by
      simpa using support_finRotate_of_le hn2
    simpa using regularCycleDirectMap_fixedPointFree (c := finRotate n) hn2 hsupp
  leftEndpoint_isGMap := leftEndpoint_isGMap (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn
  rightEndpoint_isGMap := rightEndpoint_isGMap (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn
  leftEndpoint_symm := leftEndpoint_symm (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn
  rightEndpoint_symm := rightEndpoint_symm (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn
  leftEndpoint_transitive := leftFactor_pretransitive (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn
  rightEndpoint_transitive := rightFactor_pretransitive (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn
  leftPhase := leftPhase hm2 hdm
  rightPhase := rightPhase hn2 hdn
  sourceRow := sourceRow (m := m) (n := n) (d := d)
  outputRow := outputRow (m := m) (n := n) (d := d)
  sourceRow_injective := sourceRow_injective (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn
  outputRow_injective := outputRow_injective (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn
  sourceRow_mixed := sourceRow_mixed (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn
  outputRow_ne_source := outputRow_ne_source (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn
  outputRow_ne_sourceComplement :=
    outputRow_ne_sourceComplement (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn
  sourceRow_rightAct := sourceRow_rightAct (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn
  outputRow_rightAct := outputRow_rightAct (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn
  target_le_ambient := target_le_ambient (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn
  symm_le_ambient := symm_le_ambient (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn
  mem_target_iff_phase_eq := mem_target_iff_phase_eq (m := m) (n := n) (d := d) hm2 hn2 hd2 hdm hdn

abbrev canonicalTwoOrbitCyclicFibreProductMap :
    BoolSeq (m + n) → BoolSeq (m + n) :=
  (canonicalTwoOrbitCyclicFibreProductData hm2 hn2 hd2 hdm hdn).compiledMap

theorem canonicalTwoOrbitCyclicFibreProduct_symm_exact :
    Sym (canonicalTwoOrbitCyclicFibreProductMap hm2 hn2 hd2 hdm hdn) =
      target hm2 hn2 hd2 hdm hdn := by
  simpa [canonicalTwoOrbitCyclicFibreProductMap] using
    (canonicalTwoOrbitCyclicFibreProductData hm2 hn2 hd2 hdm hdn).compiledMap_symm_eq

theorem canonicalTwoOrbitCyclicFibreProduct_fixedPointFree :
    FixedPointFree
      (canonicalTwoOrbitCyclicFibreProductMap hm2 hn2 hd2 hdm hdn) := by
  simpa [canonicalTwoOrbitCyclicFibreProductMap] using
    (canonicalTwoOrbitCyclicFibreProductData hm2 hn2 hd2 hdm hdn).compiledMap_fixedPointFree

theorem canonicalTwoOrbitCyclicFibreProduct_fpfRepresentable :
    FPFRepresentable
      (target hm2 hn2 hd2 hdm hdn) := by
  simpa using
    (canonicalTwoOrbitCyclicFibreProductData hm2 hn2 hd2 hdm hdn).compiledMap_fpfRepresentable

end CanonicalTwoOrbit

end

end PermGroupBoolean.Q2fpf
