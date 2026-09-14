import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.ProjectivePGLCore
import Mathlib.Algebra.Field.ZMod

/-! Natural projective actions of `PGL(2,5)` and `PGL(2,7)`. -/

open PermGroupBoolean

namespace BooleanFixedPointSymmetry.DanusTransitive

open BoolSeq

noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev F5 := ZMod 5
abbrev PGL25ProjectiveLine := ProjectivePGL.Line F5

 theorem card_PGL25ProjectiveLine : Fintype.card PGL25ProjectiveLine = 6 := by
  rw [Fintype.card_option, ZMod.card]

noncomputable def pgl25LineEquivFin6 : PGL25ProjectiveLine ≃ Fin 6 :=
  (Fintype.equivFin _).trans (finCongr card_PGL25ProjectiveLine)

noncomputable def pgl25Translation (a : F5) : Equiv.Perm PGL25ProjectiveLine :=
  ProjectivePGL.translation a
noncomputable def pgl25Dilation (u : F5ˣ) : Equiv.Perm PGL25ProjectiveLine :=
  ProjectivePGL.dilation u
noncomputable def pgl25Inversion : Equiv.Perm PGL25ProjectiveLine :=
  ProjectivePGL.inversion
noncomputable def pgl25Relabel (σ : Equiv.Perm PGL25ProjectiveLine) :
    Equiv.Perm (Fin 6) := ProjectivePGL.relabel pgl25LineEquivFin6 σ

noncomputable def PGL25FractionalLinearGenerators : Set (Equiv.Perm (Fin 6)) :=
  ProjectivePGL.generators pgl25LineEquivFin6

noncomputable def PGL25Natural : Subgroup (Equiv.Perm (Fin 6)) :=
  ProjectivePGL.Natural pgl25LineEquivFin6

theorem PGL25Natural_eq_fractionalLinearClosure :
    PGL25Natural = Subgroup.closure PGL25FractionalLinearGenerators := rfl

theorem PGL25Natural_transitive (i j : Fin 6) :
    ∃ σ : Equiv.Perm (Fin 6), σ ∈ PGL25Natural ∧ σ i = j :=
  ProjectivePGL.transitive pgl25LineEquivFin6 i j

theorem PGL25Natural_translation_mem (a : F5) :
    pgl25Relabel (pgl25Translation a) ∈ PGL25Natural :=
  ProjectivePGL.translation_mem pgl25LineEquivFin6 a

theorem PGL25Natural_dilation_mem (u : F5ˣ) :
    pgl25Relabel (pgl25Dilation u) ∈ PGL25Natural :=
  ProjectivePGL.dilation_mem pgl25LineEquivFin6 u

theorem PGL25Natural_inversion_mem :
    pgl25Relabel pgl25Inversion ∈ PGL25Natural :=
  ProjectivePGL.inversion_mem pgl25LineEquivFin6

abbrev PGL25OrderedTriple := OrderedDistinctTriple 6

 theorem card_PGL25OrderedTriple : Nat.card PGL25OrderedTriple = 120 := by
  classical
  let J (i : Fin 6) := {j : Fin 6 // j ≠ i}
  let K (i : Fin 6) (j : J i) := {k : Fin 6 // k ≠ i ∧ k ≠ j.1}
  let e : PGL25OrderedTriple ≃ Σ i : Fin 6, Σ j : J i, K i j :=
    { toFun := fun t => ⟨t.1.1, ⟨⟨t.1.2.1, t.2.1.symm⟩,
        ⟨t.1.2.2, t.2.2.1.symm, t.2.2.2.symm⟩⟩⟩
      invFun := fun t => ⟨(t.1,t.2.1.1,t.2.2.1),
        t.2.1.2.symm,t.2.2.2.1.symm,t.2.2.2.2.symm⟩
      left_inv := by intro t; rfl
      right_inv := by intro t; rfl }
  letI : Fintype PGL25OrderedTriple := Fintype.ofEquiv _ e.symm
  have hJ (i : Fin 6) : Fintype.card (J i) = 5 := by
    rw [Fintype.card_subtype_compl (fun j : Fin 6 => j=i)]
    simp
  have hK (i : Fin 6) (j : J i) : Fintype.card (K i j) = 4 := by
    rw [Fintype.card_subtype, Finset.filter_and,Finset.filter_ne',Finset.filter_ne']
    have heq : (Finset.univ.erase i ∩ Finset.univ.erase j.1 : Finset (Fin 6)) =
        (Finset.univ.erase i).erase j.1 := by ext; simp [and_comm]
    rw [heq,Finset.card_erase_of_mem (by simpa [J] using j.2),
      Finset.card_erase_of_mem (by simp)]
    norm_num
  rw [Nat.card_eq_fintype_card,Fintype.card_congr e,Fintype.card_sigma]
  simp_rw [Fintype.card_sigma,hK]
  simp [hJ]

 theorem PGL25Natural_card_dvd_120 : 120 ∣ Nat.card PGL25Natural := by
  letI : Nonempty PGL25OrderedTriple := ⟨ProjectivePGL.standardTriple pgl25LineEquivFin6⟩
  letI : Finite PGL25OrderedTriple := Finite.of_injective Subtype.val Subtype.val_injective
  rw [←card_PGL25OrderedTriple]
  change Nat.card PGL25OrderedTriple ∣
    Nat.card (ProjectivePGL.Natural pgl25LineEquivFin6)
  exact card_dvd_of_finite_pretransitive_action
    (ProjectivePGL.Natural pgl25LineEquivFin6) PGL25OrderedTriple

 theorem PGL25Natural_index_dvd_6 : PGL25Natural.index ∣ 6 := by
  obtain ⟨k,hk⟩ := PGL25Natural_card_dvd_120
  have hperm : Nat.card (Equiv.Perm (Fin 6)) = 720 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm]
    norm_num [Nat.factorial]
  have hgroup : Nat.card PGL25Natural * PGL25Natural.index = 720 := by
    rw [PGL25Natural.card_mul_index,hperm]
  have hmul : 120*(k*PGL25Natural.index) = 120*6 := by
    calc
      _ = (120*k)*PGL25Natural.index := by rw [mul_assoc]
      _ = Nat.card PGL25Natural * PGL25Natural.index := by rw [←hk]
      _ = 720 := hgroup
      _ = 120*6 := by norm_num
  have hki : k*PGL25Natural.index=6 := Nat.eq_of_mul_eq_mul_left (by norm_num) hmul
  exact ⟨k,by simpa [mul_comm] using hki.symm⟩

 theorem PGL25Natural_overgroup_rank_le_two :
    factorMultiplicity PGL25Natural.index ≤ 2 := by
  apply le_trans (factorMultiplicity_le_of_dvd
    (subgroupIndex_ne_zero PGL25Natural) (by norm_num) PGL25Natural_index_dvd_6)
  have h6 : (6:Nat).factorization = Finsupp.single 2 1 + Finsupp.single 3 1 := by
    rw [show (6:Nat)=2^1*3^1 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow (by decide),Nat.Prime.factorization_pow (by decide)]
  rw [factorMultiplicity,h6,Finsupp.sum_add_index (by simp) (by simp)]
  simp

theorem PGL25Natural_nontrivial_layer_motion
    (k : Nat) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (x : BoolSeq 6)
    (hx : x.lambda.card = k) :
    ∃ σ : Equiv.Perm (Fin 6), σ ∈ PGL25Natural ∧ σ ≠ 1 ∧
      x.rightAct σ ≠ x :=
  nontrivial_layer_motion_of_transitive PGL25Natural PGL25Natural_transitive
    k hk1 (by omega) x hx

theorem PGL25Natural_exists_two_retained_layers
    (base : BoolSeq 6 → BoolSeq 6) (hbase : Sym base = PGL25Natural) :
    ∃ layers : List Nat, layers.length ≤ 2 ∧
      retainedLayerSym base layers = PGL25Natural :=
  exists_retained_layers_generic PGL25Natural
    PGL25Natural_overgroup_rank_le_two base hbase

def PGL25ActualListedTerminal : Prop :=
  Representable PGL25Natural → SymmetryBreakingFixedPointRepresentable PGL25Natural

 theorem PGL25_actual_listed_terminal : PGL25ActualListedTerminal :=
  actual_listed_terminal_generic PGL25Natural PGL25Natural_transitive
    PGL25Natural_overgroup_rank_le_two (by norm_num)

/-! Degree eight. -/

abbrev F7 := ZMod 7
abbrev PGL27ProjectiveLine := ProjectivePGL.Line F7

 theorem card_PGL27ProjectiveLine : Fintype.card PGL27ProjectiveLine = 8 := by
  rw [Fintype.card_option,ZMod.card]

noncomputable def pgl27LineEquivFin8 : PGL27ProjectiveLine ≃ Fin 8 :=
  (Fintype.equivFin _).trans (finCongr card_PGL27ProjectiveLine)

noncomputable def pgl27Translation (a : F7) : Equiv.Perm PGL27ProjectiveLine :=
  ProjectivePGL.translation a
noncomputable def pgl27Dilation (u : F7ˣ) : Equiv.Perm PGL27ProjectiveLine :=
  ProjectivePGL.dilation u
noncomputable def pgl27Inversion : Equiv.Perm PGL27ProjectiveLine :=
  ProjectivePGL.inversion
noncomputable def pgl27Relabel (σ : Equiv.Perm PGL27ProjectiveLine) :
    Equiv.Perm (Fin 8) := ProjectivePGL.relabel pgl27LineEquivFin8 σ

noncomputable def PGL27FractionalLinearGenerators : Set (Equiv.Perm (Fin 8)) :=
  ProjectivePGL.generators pgl27LineEquivFin8

noncomputable def PGL27Natural : Subgroup (Equiv.Perm (Fin 8)) :=
  ProjectivePGL.Natural pgl27LineEquivFin8

theorem PGL27Natural_eq_fractionalLinearClosure :
    PGL27Natural = Subgroup.closure PGL27FractionalLinearGenerators := rfl

theorem PGL27Natural_transitive (i j : Fin 8) :
    ∃ σ : Equiv.Perm (Fin 8), σ ∈ PGL27Natural ∧ σ i = j :=
  ProjectivePGL.transitive pgl27LineEquivFin8 i j

theorem PGL27Natural_translation_mem (a : F7) :
    pgl27Relabel (pgl27Translation a) ∈ PGL27Natural :=
  ProjectivePGL.translation_mem pgl27LineEquivFin8 a

theorem PGL27Natural_dilation_mem (u : F7ˣ) :
    pgl27Relabel (pgl27Dilation u) ∈ PGL27Natural :=
  ProjectivePGL.dilation_mem pgl27LineEquivFin8 u

theorem PGL27Natural_inversion_mem :
    pgl27Relabel pgl27Inversion ∈ PGL27Natural :=
  ProjectivePGL.inversion_mem pgl27LineEquivFin8

abbrev PGL27OrderedTriple := OrderedDistinctTriple 8

 theorem card_PGL27OrderedTriple : Nat.card PGL27OrderedTriple = 336 := by
  classical
  let J (i : Fin 8) := {j : Fin 8 // j ≠ i}
  let K (i : Fin 8) (j : J i) := {k : Fin 8 // k ≠ i ∧ k ≠ j.1}
  let e : PGL27OrderedTriple ≃ Σ i : Fin 8, Σ j : J i, K i j :=
    { toFun := fun t => ⟨t.1.1, ⟨⟨t.1.2.1,t.2.1.symm⟩,
        ⟨t.1.2.2,t.2.2.1.symm,t.2.2.2.symm⟩⟩⟩
      invFun := fun t => ⟨(t.1,t.2.1.1,t.2.2.1),
        t.2.1.2.symm,t.2.2.2.1.symm,t.2.2.2.2.symm⟩
      left_inv := by intro t; rfl
      right_inv := by intro t; rfl }
  letI : Fintype PGL27OrderedTriple := Fintype.ofEquiv _ e.symm
  have hJ (i : Fin 8) : Fintype.card (J i)=7 := by
    rw [Fintype.card_subtype_compl (fun j : Fin 8 => j=i)]
    simp
  have hK (i : Fin 8) (j : J i) : Fintype.card (K i j)=6 := by
    rw [Fintype.card_subtype,Finset.filter_and,Finset.filter_ne',Finset.filter_ne']
    have heq : (Finset.univ.erase i ∩ Finset.univ.erase j.1 : Finset (Fin 8)) =
        (Finset.univ.erase i).erase j.1 := by ext; simp [and_comm]
    rw [heq,Finset.card_erase_of_mem (by simpa [J] using j.2),
      Finset.card_erase_of_mem (by simp)]
    decide
  rw [Nat.card_eq_fintype_card,Fintype.card_congr e,Fintype.card_sigma]
  simp_rw [Fintype.card_sigma,hK]
  simp [hJ]

 theorem PGL27Natural_card_dvd_336 : 336 ∣ Nat.card PGL27Natural := by
  letI : Nonempty PGL27OrderedTriple := ⟨ProjectivePGL.standardTriple pgl27LineEquivFin8⟩
  letI : Finite PGL27OrderedTriple := Finite.of_injective Subtype.val Subtype.val_injective
  rw [←card_PGL27OrderedTriple]
  change Nat.card PGL27OrderedTriple ∣
    Nat.card (ProjectivePGL.Natural pgl27LineEquivFin8)
  exact card_dvd_of_finite_pretransitive_action
    (ProjectivePGL.Natural pgl27LineEquivFin8) PGL27OrderedTriple

 theorem PGL27Natural_index_dvd_120 : PGL27Natural.index ∣ 120 := by
  obtain ⟨k,hk⟩ := PGL27Natural_card_dvd_336
  have hperm : Nat.card (Equiv.Perm (Fin 8)) = 40320 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm]
    norm_num [Nat.factorial]
  have hgroup : Nat.card PGL27Natural * PGL27Natural.index = 40320 := by
    rw [PGL27Natural.card_mul_index,hperm]
  have hmul : 336*(k*PGL27Natural.index)=336*120 := by
    calc
      _ = (336*k)*PGL27Natural.index := by rw [mul_assoc]
      _ = Nat.card PGL27Natural * PGL27Natural.index := by rw [←hk]
      _ = 40320 := hgroup
      _ = 336*120 := by norm_num
  have hki : k*PGL27Natural.index=120 := Nat.eq_of_mul_eq_mul_left (by norm_num) hmul
  exact ⟨k,by simpa [mul_comm] using hki.symm⟩

 theorem PGL27Natural_overgroup_rank_le_five :
    factorMultiplicity PGL27Natural.index ≤ 5 := by
  apply le_trans (factorMultiplicity_le_of_dvd
    (subgroupIndex_ne_zero PGL27Natural) (by norm_num) PGL27Natural_index_dvd_120)
  have h120 : (120:Nat).factorization =
      Finsupp.single 2 3 + Finsupp.single 3 1 + Finsupp.single 5 1 := by
    rw [show (120:Nat)=(2^3*3^1)*5^1 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow (by decide),Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide)]
  rw [factorMultiplicity,h120,Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp)]
  simp

theorem PGL27Natural_nontrivial_layer_motion
    (k : Nat) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (x : BoolSeq 8)
    (hx : x.lambda.card = k) :
    ∃ σ : Equiv.Perm (Fin 8), σ ∈ PGL27Natural ∧ σ ≠ 1 ∧
      x.rightAct σ ≠ x :=
  nontrivial_layer_motion_of_transitive PGL27Natural PGL27Natural_transitive
    k hk1 (by omega) x hx

theorem PGL27Natural_exists_five_retained_layers
    (base : BoolSeq 8 → BoolSeq 8) (hbase : Sym base = PGL27Natural) :
    ∃ layers : List Nat, layers.length ≤ 5 ∧
      retainedLayerSym base layers = PGL27Natural :=
  exists_retained_layers_generic PGL27Natural
    PGL27Natural_overgroup_rank_le_five base hbase

def PGL27ActualListedTerminal : Prop :=
  Representable PGL27Natural → SymmetryBreakingFixedPointRepresentable PGL27Natural

 theorem PGL27_actual_listed_terminal : PGL27ActualListedTerminal :=
  actual_listed_terminal_generic PGL27Natural PGL27Natural_transitive
    PGL27Natural_overgroup_rank_le_five (by norm_num)

end

end BooleanFixedPointSymmetry.DanusTransitive
