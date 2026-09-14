import PermGroupBoolean.Q2fpf.FiniteCerts.AGammaL18
import Mathlib.Tactic

open Equiv
open PermGroupBoolean
open scoped BigOperators

namespace PermGroupBoolean.Q2fpf.FiniteCerts

open BoolSeq
open BooleanQ2

noncomputable section

local instance : Fintype F8 := Fintype.ofFinite _
local instance : DecidableEq F8 := Classical.decEq _

/-- Relabelling commutes with inversion. -/
theorem dvsRelabel_inv {X : Type*} {n : ℕ}
    (e : X ≃ Fin n) (σ : Equiv.Perm X) :
    dvsRelabel e σ⁻¹ = (dvsRelabel e σ)⁻¹ := by
  ext i
  simp [dvsRelabel]

private theorem dvsAffinePerm_mul (a c : F8ˣ) (b d : F8) :
    dvsAffinePerm a b * dvsAffinePerm c d =
      dvsAffinePerm (a * c) ((a : F8) * d + b) := by
  ext x
  simp [dvsAffinePerm, mul_add, add_assoc, add_comm, mul_assoc]

private theorem dvsAffinePerm_inv (a : F8ˣ) (b : F8) :
    (dvsAffinePerm a b)⁻¹ =
      dvsAffinePerm a⁻¹ (-(((a⁻¹ : F8ˣ) : F8) * b)) := by
  ext x
  simp [dvsAffinePerm, sub_eq_add_neg, mul_add, add_comm]

/-- The relabelled affine maps already form a subgroup, so the canonical
`AGL(1,8)` closure can be used through an explicit affine normal form. -/
noncomputable def canonicalAGL18AffineSubgroup :
    Subgroup (Equiv.Perm (Fin 8)) where
  carrier := canonicalAGL18Generators
  one_mem' := by
    refine ⟨1, 0, ?_⟩
    ext i
    obtain ⟨x, rfl⟩ := dvsF8EquivFin8.surjective i
    simp [dvsRelabel, dvsAffinePerm]
  mul_mem' := by
    intro σ τ hσ hτ
    rcases hσ with ⟨a, b, rfl⟩
    rcases hτ with ⟨c, d, rfl⟩
    refine ⟨a * c, (a : F8) * d + b, ?_⟩
    ext i
    obtain ⟨x, rfl⟩ := dvsF8EquivFin8.surjective i
    simp [dvsRelabel, dvsAffinePerm, mul_add, add_assoc, add_comm, mul_assoc]
  inv_mem' := by
    intro σ hσ
    rcases hσ with ⟨a, b, rfl⟩
    refine ⟨a⁻¹, -(((a⁻¹ : F8ˣ) : F8) * b), ?_⟩
    ext i
    obtain ⟨x, rfl⟩ := dvsF8EquivFin8.surjective i
    simp [dvsRelabel, dvsAffinePerm, sub_eq_add_neg, mul_add, add_comm]

/-- The canonical literal `AGL(1,8)` closure is exactly the relabelled affine
subgroup. -/
theorem canonicalAGL18Natural_eq_affineSubgroup :
    canonicalAGL18Natural = canonicalAGL18AffineSubgroup := by
  apply le_antisymm
  · rw [canonicalAGL18Natural, Subgroup.closure_le]
    intro σ hσ
    simpa [canonicalAGL18AffineSubgroup] using hσ
  · intro σ hσ
    exact Subgroup.subset_closure (by
      simpa [canonicalAGL18AffineSubgroup] using hσ)

/-- Explicit affine normal form for the canonical literal `AGL(1,8)` action. -/
theorem mem_canonicalAGL18Natural_iff
    {σ : Equiv.Perm (Fin 8)} :
    σ ∈ canonicalAGL18Natural ↔
      ∃ (a : F8ˣ) (b : F8),
        σ = dvsRelabel dvsF8EquivFin8 (dvsAffinePerm a b) := by
  rw [canonicalAGL18Natural_eq_affineSubgroup]
  rfl

private theorem card_F8 : Fintype.card F8 = 8 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
  norm_num

private theorem two_eq_zero : (2 : F8) = 0 := CharP.cast_eq_zero F8 2

private theorem eq_of_add_eq_zero_left {a b : F8} (h : a + b = 0) : a = b := by
  have h' := congrArg (fun t : F8 => t + b) h
  have hbb : b + b = 0 := by
    linear_combination two_eq_zero * b
  calc
    a = a + (b + b) := by rw [hbb, add_zero]
    _ = b := by simpa [add_assoc, add_left_comm, add_comm] using h'

private def rootElt : F8 := canonicalAGammaL18MarkerUnit

private theorem rootElt_ne_zero : rootElt ≠ 0 := Units.ne_zero canonicalAGammaL18MarkerUnit
private theorem rootElt_ne_one : rootElt ≠ 1 := canonicalAGammaL18MarkerUnit_ne_one

private theorem rootElt_cubic : rootElt ^ 3 = rootElt + 1 := by
  simpa [rootElt] using canonicalAGammaL18MarkerUnit_cubic

private theorem pow8 (x : F8) : x ^ 8 = x := by
  rw [← card_F8]
  exact FiniteField.pow_card x

private theorem rootElt_pow4 : rootElt ^ 4 = rootElt ^ 2 + rootElt := by
  calc
    rootElt ^ 4 = rootElt * rootElt ^ 3 := by ring
    _ = rootElt * (rootElt + 1) := by rw [rootElt_cubic]
    _ = rootElt ^ 2 + rootElt := by ring

private theorem rootElt_pow5 : rootElt ^ 5 = rootElt ^ 2 + rootElt + 1 := by
  calc
    rootElt ^ 5 = rootElt * rootElt ^ 4 := by ring
    _ = rootElt * (rootElt ^ 2 + rootElt) := by rw [rootElt_pow4]
    _ = rootElt ^ 3 + rootElt ^ 2 := by ring
    _ = rootElt ^ 2 + rootElt + 1 := by rw [rootElt_cubic]; ring

private theorem rootElt_sq_add_self : rootElt ^ 2 + rootElt = rootElt ^ 4 :=
  rootElt_pow4.symm

private theorem three_eq_one : (3 : F8) = 1 := by
  have h3 : (3 : F8) = 1 + 2 := by norm_num
  rw [h3, two_eq_zero]
  simp

private theorem self_ne_add_one (x : F8) : x ≠ x + 1 := by
  intro h
  have h' := congrArg (fun t : F8 => t + x) h
  simpa [one_add_one_eq_two, two_eq_zero, add_assoc, add_left_comm, add_comm] using h'

private theorem rootElt_pow6 : rootElt ^ 6 = rootElt ^ 2 + 1 := by
  calc
    rootElt ^ 6 = rootElt * rootElt ^ 5 := by ring
    _ = rootElt * (rootElt ^ 2 + rootElt + 1) := by rw [rootElt_pow5]
    _ = rootElt ^ 3 + rootElt ^ 2 + rootElt := by ring
    _ = rootElt ^ 2 + 1 := by
      rw [rootElt_cubic]
      ring_nf
      linear_combination two_eq_zero * rootElt

private theorem rootElt_linear_relation : rootElt + rootElt ^ 2 + rootElt ^ 4 = 0 := by
  rw [rootElt_pow4]
  ring_nf
  linear_combination two_eq_zero * rootElt + two_eq_zero * (rootElt ^ 2)

private theorem rootElt_ne_add_one : rootElt ≠ rootElt + 1 := by
  intro h
  have h' := congrArg (fun t : F8 => t + rootElt) h
  simpa [one_add_one_eq_two, two_eq_zero, add_assoc, add_left_comm, add_comm] using h'

private theorem rootElt_sq_ne : rootElt ^ 2 ≠ rootElt := by
  intro h
  have hc : rootElt ^ 3 = rootElt := by
    calc
      rootElt ^ 3 = rootElt * rootElt ^ 2 := by ring
      _ = rootElt * rootElt := by rw [h]
      _ = rootElt ^ 2 := by ring
      _ = rootElt := h
  rw [rootElt_cubic] at hc
  exact rootElt_ne_add_one hc.symm

private theorem rootElt_pow4_ne : rootElt ^ 4 ≠ rootElt := by
  intro h
  rw [rootElt_pow4] at h
  have hsq : rootElt ^ 2 = 0 := by
    have h' := congrArg (fun t : F8 => t + rootElt) h
    simpa [add_assoc, add_left_comm, add_comm] using h'
  have hmul : rootElt * rootElt = 0 := by simpa [pow_two] using hsq
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact rootElt_ne_zero h0
  · exact rootElt_ne_zero h0

private theorem rootElt_pow4_ne_sq : rootElt ^ 4 ≠ rootElt ^ 2 := by
  intro h
  rw [rootElt_pow4] at h
  have h' := congrArg (fun t : F8 => t + rootElt ^ 2) h
  have : rootElt = 0 := by
    simpa [add_assoc, add_left_comm, add_comm] using h'
  exact rootElt_ne_zero this

private theorem rootElt_sq_ne_add_one : rootElt ^ 2 ≠ rootElt + 1 := by
  intro h
  have hcube : rootElt ^ 3 = 1 := by
    calc
      rootElt ^ 3 = rootElt * rootElt ^ 2 := by ring
      _ = rootElt * (rootElt + 1) := by rw [h]
      _ = rootElt ^ 2 + rootElt := by ring
      _ = 1 := by
        rw [h]
        ring_nf
        linear_combination two_eq_zero * rootElt
  rw [rootElt_cubic] at hcube
  have h' := congrArg (fun t : F8 => t + 1) hcube
  have : rootElt = 0 := by
    simpa [one_add_one_eq_two, two_eq_zero, add_assoc, add_left_comm, add_comm] using h'
  exact rootElt_ne_zero this

private theorem rootElt_ne_sq_add_one : rootElt ≠ rootElt ^ 2 + 1 := by
  intro h
  have h' := congrArg (fun t : F8 => t + 1) h
  have hs : rootElt ^ 2 = rootElt + 1 := by
    simpa [one_add_one_eq_two, two_eq_zero, add_assoc, add_left_comm, add_comm] using h'.symm
  exact rootElt_sq_ne_add_one hs

private theorem rootElt_ne_sq_add_root_add_one : rootElt ≠ rootElt ^ 2 + rootElt + 1 := by
  intro h
  have h' := congrArg (fun t : F8 => t + rootElt) h
  have h0 : rootElt ^ 2 + 1 = 0 := by
    simpa [one_add_one_eq_two, two_eq_zero, add_assoc, add_left_comm, add_comm] using h'.symm
  have hs : rootElt ^ 2 = 1 := eq_of_add_eq_zero_left h0
  have hc : rootElt ^ 3 = rootElt := by
    calc
      rootElt ^ 3 = rootElt * rootElt ^ 2 := by ring
      _ = rootElt * 1 := by rw [hs]
      _ = rootElt := by simp
  rw [rootElt_cubic] at hc
  exact rootElt_ne_add_one hc.symm

private theorem rootElt_sq_ne_sq_add_root_add_one :
    rootElt ^ 2 ≠ rootElt ^ 2 + rootElt + 1 := by
  intro h
  have h' := congrArg (fun t : F8 => t + rootElt ^ 2) h
  have h'' := h'
  ring_nf at h''
  have h0 : rootElt + 1 = 0 := by
    simpa [one_add_one_eq_two, two_eq_zero, add_assoc, add_left_comm, add_comm] using h''.symm
  have : rootElt = 1 := eq_of_add_eq_zero_left h0
  exact rootElt_ne_one this

private theorem rootElt_pow4_ne_add_one : rootElt ^ 4 ≠ rootElt + 1 := by
  intro h
  rw [rootElt_pow4] at h
  have hs : rootElt ^ 2 = 1 := by
    apply add_right_cancel (b := rootElt)
    simpa [add_assoc, add_left_comm, add_comm] using h
  have hc : rootElt ^ 3 = rootElt := by
    calc
      rootElt ^ 3 = rootElt * rootElt ^ 2 := by ring
      _ = rootElt * 1 := by rw [hs]
      _ = rootElt := by simp
  rw [rootElt_cubic] at hc
  exact rootElt_ne_add_one hc.symm

private theorem rootElt_pow4_ne_sq_add_one : rootElt ^ 4 ≠ rootElt ^ 2 + 1 := by
  intro h
  rw [rootElt_pow4] at h
  have : rootElt = 1 := by
    apply add_left_cancel (a := rootElt ^ 2)
    simpa [add_assoc, add_left_comm, add_comm] using h
  exact rootElt_ne_one this

private theorem rootElt_pow4_ne_sq_add_root_add_one :
    rootElt ^ 4 ≠ rootElt ^ 2 + rootElt + 1 := by
  intro h
  rw [rootElt_pow4] at h
  have h' := congrArg (fun t : F8 => t + (rootElt ^ 2 + rootElt)) h
  have : (1 : F8) = 0 := by
    simpa [one_add_one_eq_two, two_eq_zero, add_assoc, add_left_comm, add_comm] using h'
  exact one_ne_zero this

private theorem rootElt_add_one_ne_sq_add_one :
    rootElt + 1 ≠ rootElt ^ 2 + 1 := by
  intro h
  have h' := congrArg (fun t : F8 => t + 1) h
  have : rootElt = rootElt ^ 2 := by
    simpa [one_add_one_eq_two, two_eq_zero, add_assoc, add_left_comm, add_comm] using h'
  exact rootElt_sq_ne this.symm

private theorem rootElt_add_one_ne_sq_add_root_add_one :
    rootElt + 1 ≠ rootElt ^ 2 + rootElt + 1 := by
  intro h
  have h' := congrArg (fun t : F8 => t + (rootElt + 1)) h
  have hs : rootElt ^ 2 = 0 := by
    simpa [one_add_one_eq_two, two_eq_zero, add_assoc, add_left_comm, add_comm] using h'.symm
  have hmul : rootElt * rootElt = 0 := by simpa [pow_two] using hs
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact rootElt_ne_zero h0
  · exact rootElt_ne_zero h0

private theorem rootElt_sq_add_one_ne_sq_add_root_add_one :
    rootElt ^ 2 + 1 ≠ rootElt ^ 2 + rootElt + 1 := by
  intro h
  have h' := congrArg (fun t : F8 => t + (rootElt ^ 2 + 1)) h
  have : rootElt = 0 := by
    simpa [one_add_one_eq_two, two_eq_zero, add_assoc, add_left_comm, add_comm] using h'.symm
  exact rootElt_ne_zero this

private def sourceBase : Finset F8 :=
  insert rootElt (insert (rootElt ^ 2) {rootElt ^ 4})

private def packetBase : Finset F8 :=
  insert (rootElt + 1) (insert (rootElt ^ 2 + 1) {rootElt ^ 2 + rootElt + 1})

private def rootedBase : Finset F8 :=
  insert rootElt packetBase

private theorem sourceBase_card : sourceBase.card = 3 := by
  have h1 : rootElt ^ 4 ∉ ({rootElt ^ 2} : Finset F8) := by
    simpa [eq_comm] using rootElt_pow4_ne_sq
  have h1' : rootElt ^ 2 ∉ ({rootElt ^ 4} : Finset F8) := by
    simpa [eq_comm] using rootElt_pow4_ne_sq
  have h2 : rootElt ∉ ({rootElt ^ 2, rootElt ^ 4} : Finset F8) := by
    intro hmem
    simp at hmem
    rcases hmem with h | h
    · exact rootElt_sq_ne h.symm
    · exact rootElt_pow4_ne h.symm
  have hpair : ({rootElt ^ 2, rootElt ^ 4} : Finset F8).card = 2 := by
    rw [Finset.card_insert_of_notMem h1', Finset.card_singleton]
  calc
    sourceBase.card = ({rootElt ^ 2, rootElt ^ 4} : Finset F8).card + 1 := by
      rw [sourceBase, Finset.card_insert_of_notMem h2]
    _ = 2 + 1 := by rw [hpair]
    _ = 3 := by norm_num

private theorem packetBase_card : packetBase.card = 3 := by
  have h1 : rootElt ^ 2 + rootElt + 1 ∉ ({rootElt ^ 2 + 1} : Finset F8) := by
    simpa [eq_comm] using rootElt_sq_add_one_ne_sq_add_root_add_one
  have h1' : rootElt ^ 2 + 1 ∉ ({rootElt ^ 2 + rootElt + 1} : Finset F8) := by
    simpa [eq_comm] using rootElt_sq_add_one_ne_sq_add_root_add_one
  have h2 : rootElt + 1 ∉ ({rootElt ^ 2 + 1, rootElt ^ 2 + rootElt + 1} : Finset F8) := by
    intro hmem
    simp at hmem
    rcases hmem with h | h
    · exact rootElt_sq_ne h.symm
    · exact rootElt_ne_zero h
  have hpair : ({rootElt ^ 2 + 1, rootElt ^ 2 + rootElt + 1} : Finset F8).card = 2 := by
    rw [Finset.card_insert_of_notMem h1', Finset.card_singleton]
  calc
    packetBase.card = ({rootElt ^ 2 + 1, rootElt ^ 2 + rootElt + 1} : Finset F8).card + 1 := by
      rw [packetBase, Finset.card_insert_of_notMem h2]
    _ = 2 + 1 := by rw [hpair]
    _ = 3 := by norm_num

private theorem rootedBase_card : rootedBase.card = 4 := by
  have hroot : rootElt ∉ packetBase := by
    simp [packetBase, eq_comm, rootElt_ne_add_one, rootElt_ne_sq_add_one,
      rootElt_ne_sq_add_root_add_one]
  calc
    rootedBase.card = packetBase.card + 1 := by
      rw [rootedBase, Finset.card_insert_of_notMem hroot]
    _ = 3 + 1 := by rw [packetBase_card]
    _ = 4 := by norm_num

private theorem sourceBase_sum : ∑ z ∈ sourceBase, z = 0 := by
  have h1 : rootElt ^ 4 ∉ ({rootElt ^ 2} : Finset F8) := by
    simpa [eq_comm] using rootElt_pow4_ne_sq
  have h2 : rootElt ∉ ({rootElt ^ 2, rootElt ^ 4} : Finset F8) := by
    intro hmem
    simp at hmem
    rcases hmem with h | h
    · exact rootElt_sq_ne h.symm
    · exact rootElt_pow4_ne h.symm
  have h1' : rootElt ^ 2 ∉ ({rootElt ^ 4} : Finset F8) := by
    simpa [eq_comm] using rootElt_pow4_ne_sq
  rw [sourceBase, Finset.sum_insert h2, Finset.sum_insert h1', Finset.sum_singleton]
  simpa [add_assoc, add_left_comm, add_comm] using rootElt_linear_relation

private theorem sourceBase_tripleRoot :
    canonicalAGammaL18TripleRoot sourceBase = 1 := by
  rw [canonicalAGammaL18TripleRoot]
  have hse : canonicalAGammaL18SecondElementary sourceBase =
      rootElt * rootElt ^ 2 + rootElt * rootElt ^ 4 + rootElt ^ 2 * rootElt ^ 4 := by
    simpa [sourceBase] using
      (canonicalAGammaL18SecondElementary_three_eq rootElt (rootElt ^ 2) (rootElt ^ 4)
        rootElt_sq_ne.symm rootElt_pow4_ne.symm rootElt_pow4_ne_sq.symm)
  rw [hse]
  have hinner :
      rootElt * rootElt ^ 2 + rootElt * rootElt ^ 4 + rootElt ^ 2 * rootElt ^ 4 = 1 := by
    calc
      rootElt * rootElt ^ 2 + rootElt * rootElt ^ 4 + rootElt ^ 2 * rootElt ^ 4
          = rootElt ^ 3 + rootElt ^ 5 + rootElt ^ 6 := by ring
      _ = 1 := by
        rw [rootElt_cubic, rootElt_pow5, rootElt_pow6]
        ring_nf
        rw [three_eq_one, two_eq_zero]
        simp
  rw [hinner]
  simp

private theorem packetBase_eq_sourceBase_translate_one :
    packetBase = sourceBase.map (dvsAffinePerm (1 : F8ˣ) 1).toEmbedding := by
  ext z
  simp [packetBase, sourceBase, dvsAffinePerm, rootElt_pow4]

private theorem packetBase_tripleRoot :
    canonicalAGammaL18TripleRoot packetBase = 0 := by
  rw [canonicalAGammaL18TripleRoot]
  have hse : canonicalAGammaL18SecondElementary packetBase =
      (rootElt + 1) * (rootElt ^ 2 + 1) +
        (rootElt + 1) * (rootElt ^ 2 + rootElt + 1) +
        (rootElt ^ 2 + 1) * (rootElt ^ 2 + rootElt + 1) := by
    simpa [packetBase] using
      (canonicalAGammaL18SecondElementary_three_eq
        (rootElt + 1) (rootElt ^ 2 + 1) (rootElt ^ 2 + rootElt + 1)
        rootElt_add_one_ne_sq_add_one
        rootElt_add_one_ne_sq_add_root_add_one
        rootElt_sq_add_one_ne_sq_add_root_add_one)
  rw [hse]
  have hinner :
      (rootElt + 1) * (rootElt ^ 2 + 1) +
        (rootElt + 1) * (rootElt ^ 2 + rootElt + 1) +
        (rootElt ^ 2 + 1) * (rootElt ^ 2 + rootElt + 1) = 0 := by
    ring_nf
    rw [rootElt_cubic, rootElt_pow4]
    rw [three_eq_one]
    have h4 : (4 : F8) = 0 := by
      calc
        (4 : F8) = (2 : F8) * 2 := by norm_num
        _ = 0 := by rw [two_eq_zero]; simp
    have h5 : (5 : F8) = 1 := by
      calc
        (5 : F8) = (4 : F8) + 1 := by norm_num
        _ = 1 := by rw [h4]; simp
    rw [h4, h5]
    ring_nf
    rw [two_eq_zero]
    simp
  rw [hinner]
  simp

private theorem sourceBase_inter_rootedBase :
    sourceBase ∩ rootedBase = {rootElt} := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_inter.mp hz with ⟨hzS, hzR⟩
    simp [sourceBase] at hzS
    simp [rootedBase, packetBase, rootElt_sq_add_self] at hzR
    rcases hzS with rfl | rfl | rfl
    · simp
    · rcases hzR with h | h | h | h
      · exact (rootElt_sq_ne h).elim
      · exact (rootElt_sq_ne_add_one h).elim
      · exact (self_ne_add_one (rootElt ^ 2) h).elim
      · exact (rootElt_sq_ne_sq_add_root_add_one (by simpa [rootElt_sq_add_self] using h)).elim
    · rcases hzR with h | h | h | h
      · exact (rootElt_pow4_ne h).elim
      · exact (rootElt_pow4_ne_add_one h).elim
      · exact (rootElt_pow4_ne_sq_add_one h).elim
      · exact (self_ne_add_one (rootElt ^ 4) (by simpa [rootElt_sq_add_self] using h)).elim
  · intro hz
    simp at hz
    rcases hz with rfl
    exact Finset.mem_inter.mpr (by simp [sourceBase, rootedBase, packetBase])

private theorem rootedBase_sdiff_sourceBase :
    rootedBase \ sourceBase = packetBase := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_sdiff.mp hz with ⟨hzR, hzS⟩
    have hzNeRoot : z ≠ rootElt := by
      intro hzEq
      apply hzS
      simp [sourceBase, hzEq, rootElt_sq_ne, rootElt_pow4_ne]
    simp [rootedBase, hzNeRoot] at hzR
    exact hzR
  · intro hzP
    have hzR : z ∈ rootedBase := by simp [rootedBase, hzP]
    have hrootNot : rootElt ∉ packetBase := by
      simp [packetBase, eq_comm, rootElt_ne_add_one, rootElt_ne_sq_add_one,
        rootElt_ne_sq_add_root_add_one]
    have hzS : z ∉ sourceBase := by
      intro hzS
      have hzI : z ∈ sourceBase ∩ rootedBase := Finset.mem_inter.mpr ⟨hzS, hzR⟩
      have hzRoot : z = rootElt := by
        simpa [sourceBase_inter_rootedBase] using hzI
      exact hrootNot (by simpa [hzRoot] using hzP)
    exact Finset.mem_sdiff.mpr ⟨hzR, hzS⟩

/-- Evaluate a rooted packet by combining an affine core with one of the three
Frobenius sectors. Sector `0` is affine, sector `1` adjoins Frobenius, and
sector `2` adjoins its inverse. -/
def canonicalAGL18RootedPacketEval
    (k : Fin 3) (τ : Equiv.Perm (Fin 8)) : Equiv.Perm (Fin 8) :=
  match k.1 with
  | 0 => τ
  | 1 => τ * canonicalAGammaL18Frobenius
  | _ => τ * canonicalAGammaL18Frobenius.symm

/-- Any rooted packet assembled from an affine core lands back in the canonical
semilinear group. -/
theorem canonicalAGL18RootedPacketEval_mem_canonicalAGammaL18Natural
    (k : Fin 3) {τ : Equiv.Perm (Fin 8)}
    (hτ : τ ∈ canonicalAGL18Natural) :
    canonicalAGL18RootedPacketEval k τ ∈ canonicalAGammaL18Natural := by
  have hτ' : τ ∈ canonicalAGammaL18Natural :=
    canonicalAGL18Natural_le_canonicalAGammaL18Natural hτ
  fin_cases k
  · simpa [canonicalAGL18RootedPacketEval] using hτ'
  · simpa [canonicalAGL18RootedPacketEval] using
      canonicalAGammaL18Natural.mul_mem hτ' canonicalAGammaL18Frobenius_mem
  · simpa [canonicalAGL18RootedPacketEval] using
      canonicalAGammaL18Natural.mul_mem hτ'
        (canonicalAGammaL18Natural.inv_mem canonicalAGammaL18Frobenius_mem)

/-- Public rooted-packet bridge: every element of the canonical literal
`AΓL(1,8)` has inverse equal to an affine core followed by exactly one of the
three Frobenius sectors. -/
theorem mem_canonicalAGammaL18Natural_exists_rootedPacket
    {σ : Equiv.Perm (Fin 8)} (hσ : σ ∈ canonicalAGammaL18Natural) :
    ∃ p : Fin 3 × {τ : Equiv.Perm (Fin 8) // τ ∈ canonicalAGL18Natural},
      σ.symm = canonicalAGL18RootedPacketEval p.1 p.2.1 := by
  rcases mem_canonicalAGammaL18Natural_decompose_inv hσ with ⟨k, a, b, hσ'⟩
  refine ⟨⟨k, ⟨dvsRelabel dvsF8EquivFin8 (dvsAffinePerm a b),
      dvsAffinePerm_mem_canonicalAGL18Natural a b⟩⟩, ?_⟩
  fin_cases k <;> simpa [canonicalAGL18RootedPacketEval] using hσ'

/-- Noncomputable compiler that strips a canonical semilinear element down to a
Frobenius sector plus an affine core in `canonicalAGL18Natural`. -/
noncomputable def canonicalAGL18RootedPacketCompile
    (σ : Equiv.Perm (Fin 8)) (hσ : σ ∈ canonicalAGammaL18Natural) :
    Fin 3 × {τ : Equiv.Perm (Fin 8) // τ ∈ canonicalAGL18Natural} :=
  Classical.choose (mem_canonicalAGammaL18Natural_exists_rootedPacket hσ)

/-- Specification theorem for the rooted-packet compiler. -/
theorem canonicalAGL18RootedPacketCompile_spec
    (σ : Equiv.Perm (Fin 8)) (hσ : σ ∈ canonicalAGammaL18Natural) :
    σ.symm =
      canonicalAGL18RootedPacketEval
        (canonicalAGL18RootedPacketCompile σ hσ).1
        (canonicalAGL18RootedPacketCompile σ hσ).2.1 := by
  simpa [canonicalAGL18RootedPacketCompile] using
    Classical.choose_spec (mem_canonicalAGammaL18Natural_exists_rootedPacket hσ)

/-- The source endpoint `p(A)` of a triple. -/
def canonicalAGL18SourceEndpoint (S : Finset F8) : F8 :=
  ∑ z ∈ S, z

/-- The unrooted packet tail endpoint `q(A)` of a triple. -/
def canonicalAGL18TailEndpoint (S : Finset F8) : F8 :=
  canonicalAGammaL18TripleRoot S

/-- The direction parameter `d(A)=q(A)-p(A)=q(A)+p(A)` in characteristic two. -/
def canonicalAGL18Direction (S : Finset F8) : F8 :=
  canonicalAGL18SourceEndpoint S + canonicalAGL18TailEndpoint S

private theorem sum_map_affine_three (a : F8ˣ) (b : F8)
    (S : Finset F8) (hS : S.card = 3) :
    canonicalAGL18SourceEndpoint (S.map (dvsAffinePerm a b).toEmbedding) =
      (a : F8) * canonicalAGL18SourceEndpoint S + b := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS
  simp [canonicalAGL18SourceEndpoint, dvsAffinePerm, hxy, hxz, hyz,
    add_assoc, add_left_comm, add_comm, mul_add, mul_assoc]
  linear_combination two_eq_zero * b

private def sourceTripleCode (p : F8ˣ × F8) :
    {S : Finset F8 // S.card = 3} :=
  ⟨sourceBase.map (dvsAffinePerm p.1 p.2).toEmbedding, by
    simp [sourceBase_card]⟩

private def packetTripleCode (p : F8ˣ × F8) : Finset F8 :=
  packetBase.map (dvsAffinePerm p.1 p.2).toEmbedding

private def rootedTripleCode (p : F8ˣ × F8) : Finset F8 :=
  rootedBase.map (dvsAffinePerm p.1 p.2).toEmbedding

private theorem sourceTripleCode_sourceEndpoint (u : F8ˣ) (b : F8) :
    canonicalAGL18SourceEndpoint (sourceTripleCode (u, b)).1 = b := by
  rw [sourceTripleCode, sum_map_affine_three u b sourceBase sourceBase_card]
  simp [canonicalAGL18SourceEndpoint, sourceBase_sum]

private theorem sourceTripleCode_tailEndpoint (u : F8ˣ) (b : F8) :
    canonicalAGL18TailEndpoint (sourceTripleCode (u, b)).1 = (u : F8) + b := by
  simpa [sourceTripleCode, canonicalAGL18TailEndpoint, sourceBase_tripleRoot, dvsAffinePerm]
    using canonicalAGammaL18TripleRoot_map_affine u b sourceBase sourceBase_card

private theorem sourceTripleCode_direction (u : F8ˣ) (b : F8) :
    canonicalAGL18Direction (sourceTripleCode (u, b)).1 = (u : F8) := by
  rw [canonicalAGL18Direction, sourceTripleCode_sourceEndpoint,
    sourceTripleCode_tailEndpoint]
  ring_nf
  rw [two_eq_zero]
  simp

private theorem packetTripleCode_eq_sourceTripleCode_shift
    (u : F8ˣ) (b : F8) :
    packetTripleCode (u, b) = (sourceTripleCode (u, (u : F8) + b)).1 := by
  have hEmb :
      ((dvsAffinePerm (1 : F8ˣ) 1).toEmbedding.trans
          (dvsAffinePerm u b).toEmbedding) =
        (dvsAffinePerm u ((u : F8) + b)).toEmbedding := by
    ext z
    simp [dvsAffinePerm, mul_add, add_assoc, add_left_comm, add_comm]
  rw [packetTripleCode, packetBase_eq_sourceBase_translate_one, Finset.map_map,
    sourceTripleCode]
  simpa using congrArg (fun f => sourceBase.map f) hEmb

private theorem packetTripleCode_sourceEndpoint (u : F8ˣ) (b : F8) :
    canonicalAGL18SourceEndpoint (packetTripleCode (u, b)) = (u : F8) + b := by
  rw [packetTripleCode_eq_sourceTripleCode_shift]
  simpa [add_comm] using
    sourceTripleCode_sourceEndpoint u ((u : F8) + b)

private theorem packetTripleCode_tailEndpoint (u : F8ˣ) (b : F8) :
    canonicalAGL18TailEndpoint (packetTripleCode (u, b)) = b := by
  rw [packetTripleCode_eq_sourceTripleCode_shift]
  rw [sourceTripleCode_tailEndpoint]
  ring_nf
  rw [two_eq_zero]
  simp

private theorem packetTripleCode_direction (u : F8ˣ) (b : F8) :
    canonicalAGL18Direction (packetTripleCode (u, b)) = (u : F8) := by
  rw [canonicalAGL18Direction, packetTripleCode_sourceEndpoint,
    packetTripleCode_tailEndpoint]
  ring_nf
  rw [two_eq_zero]
  simp

private theorem packetTripleCode_card (u : F8ˣ) (b : F8) :
    (packetTripleCode (u, b)).card = 3 := by
  rw [packetTripleCode_eq_sourceTripleCode_shift]
  simp [sourceTripleCode, sourceBase_card]

private theorem packetTripleCode_injective :
    Function.Injective packetTripleCode := by
  intro p q hpq
  rcases p with ⟨u, b⟩
  rcases q with ⟨v, c⟩
  have htail : b = c := by
    simpa [packetTripleCode_tailEndpoint] using
      congrArg canonicalAGL18TailEndpoint hpq
  have hsource : (u : F8) + b = (v : F8) + c := by
    simpa [packetTripleCode_sourceEndpoint] using
      congrArg canonicalAGL18SourceEndpoint hpq
  have hu : (u : F8) = (v : F8) := by simpa [htail] using hsource
  simp [htail, Units.ext hu]

private theorem sourceTripleCode_injective :
    Function.Injective sourceTripleCode := by
  intro p q hpq
  rcases p with ⟨u, b⟩
  rcases q with ⟨v, c⟩
  have hset : (sourceTripleCode (u, b)).1 = (sourceTripleCode (v, c)).1 :=
    congrArg Subtype.val hpq
  have hb : b = c := by
    simpa [sourceTripleCode_sourceEndpoint] using
      congrArg canonicalAGL18SourceEndpoint hset
  have hq : (u : F8) + b = (v : F8) + c := by
    simpa [sourceTripleCode_tailEndpoint] using
      congrArg canonicalAGL18TailEndpoint hset
  have hu : (u : F8) = (v : F8) := by simpa [hb] using hq
  simp [hb, Units.ext hu]

private theorem sourceTripleCode_bijective :
    Function.Bijective sourceTripleCode := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · exact sourceTripleCode_injective
  · calc
      Fintype.card (F8ˣ × F8) = Fintype.card F8ˣ * Fintype.card F8 := by
        exact Fintype.card_prod F8ˣ F8
      _ = (Fintype.card F8 - 1) * Fintype.card F8 := by
        rw [Fintype.card_units F8]
      _ = (8 - 1) * 8 := by rw [card_F8]
      _ = 56 := by norm_num
      _ = Nat.choose 8 3 := by decide
      _ = Fintype.card { S : Finset F8 // S.card = 3 } := by
        rw [Fintype.card_finset_len, card_F8]

private noncomputable def paramsOfTriple
    (S : {S : Finset F8 // S.card = 3}) : F8ˣ × F8 :=
  Classical.choose (sourceTripleCode_bijective.2 S)

private theorem sourceTripleCode_paramsOfTriple
    (S : {S : Finset F8 // S.card = 3}) :
    sourceTripleCode (paramsOfTriple S) = S :=
  Classical.choose_spec (sourceTripleCode_bijective.2 S)

private theorem paramsOfTriple_sourceTripleCode (p : F8ˣ × F8) :
    paramsOfTriple (sourceTripleCode p) = p := by
  apply sourceTripleCode_bijective.1
  simpa using sourceTripleCode_paramsOfTriple (sourceTripleCode p)

private def composeParam (a : F8ˣ) (b : F8) (p : F8ˣ × F8) : F8ˣ × F8 :=
  (a * p.1, (a : F8) * p.2 + b)

private theorem sourceTripleCode_map_affine (a : F8ˣ) (b : F8) (p : F8ˣ × F8) :
    ((sourceTripleCode p).1).map (dvsAffinePerm a b).toEmbedding =
      (sourceTripleCode (composeParam a b p)).1 := by
  rcases p with ⟨u, c⟩
  have hEmb :
      ((dvsAffinePerm u c).toEmbedding.trans (dvsAffinePerm a b).toEmbedding) =
        (dvsAffinePerm (a * u) ((a : F8) * c + b)).toEmbedding := by
    ext z
    simp [dvsAffinePerm, mul_add, add_assoc, add_left_comm, add_comm, mul_assoc]
  rw [sourceTripleCode, Finset.map_map, sourceTripleCode]
  simpa [composeParam] using congrArg (fun f => sourceBase.map f) hEmb

private theorem packetTripleCode_map_affine (a : F8ˣ) (b : F8) (p : F8ˣ × F8) :
    (packetTripleCode p).map (dvsAffinePerm a b).toEmbedding =
      packetTripleCode (composeParam a b p) := by
  rcases p with ⟨u, c⟩
  have hEmb :
      ((dvsAffinePerm u c).toEmbedding.trans (dvsAffinePerm a b).toEmbedding) =
        (dvsAffinePerm (a * u) ((a : F8) * c + b)).toEmbedding := by
    ext z
    simp [dvsAffinePerm, mul_add, add_assoc, add_left_comm, add_comm, mul_assoc]
  rw [packetTripleCode, Finset.map_map, packetTripleCode]
  simpa [composeParam] using congrArg (fun f => packetBase.map f) hEmb

private theorem rootedTripleCode_map_affine (a : F8ˣ) (b : F8) (p : F8ˣ × F8) :
    (rootedTripleCode p).map (dvsAffinePerm a b).toEmbedding =
      rootedTripleCode (composeParam a b p) := by
  rcases p with ⟨u, c⟩
  have hEmb :
      ((dvsAffinePerm u c).toEmbedding.trans (dvsAffinePerm a b).toEmbedding) =
        (dvsAffinePerm (a * u) ((a : F8) * c + b)).toEmbedding := by
    ext z
    simp [dvsAffinePerm, mul_add, add_assoc, add_left_comm, add_comm, mul_assoc]
  rw [rootedTripleCode, Finset.map_map, rootedTripleCode]
  simpa [composeParam] using congrArg (fun f => rootedBase.map f) hEmb

private theorem rootedTripleCode_card (p : F8ˣ × F8) :
    (rootedTripleCode p).card = 4 := by
  simp [rootedTripleCode, rootedBase_card]

private theorem sourceTripleCode_card (p : F8ˣ × F8) :
    (sourceTripleCode p).1.card = 3 := by
  simp [sourceTripleCode, sourceBase_card]

/-- The unrooted D-packet attached to a triple, and empty off rank `3`. -/
noncomputable def canonicalAGL18PacketDSet (S : Finset F8) : Finset F8 :=
  if hS : S.card = 3 then packetTripleCode (paramsOfTriple ⟨S, hS⟩) else ∅

/-- The rooted point `ρ(A)` of a rank-`3` input. -/
noncomputable def canonicalAGL18RootedPoint
    (S : Finset F8) (hS : S.card = 3) : F8 :=
  dvsAffinePerm (paramsOfTriple ⟨S, hS⟩).1 (paramsOfTriple ⟨S, hS⟩).2 rootElt

/-- The actual rooted packet support map: triples go to `E(A)=D(A)∪{ρ(A)}`,
and every other rank goes to complement. -/
noncomputable def canonicalAGL18RootedPacketSet (S : Finset F8) : Finset F8 :=
  if hS : S.card = 3 then rootedTripleCode (paramsOfTriple ⟨S, hS⟩) else Sᶜ

private theorem rootedPoint_sourceTripleCode (p : F8ˣ × F8) :
    canonicalAGL18RootedPoint (sourceTripleCode p).1 (sourceTripleCode_card p) =
      dvsAffinePerm p.1 p.2 rootElt := by
  simp [canonicalAGL18RootedPoint, paramsOfTriple_sourceTripleCode]

private theorem packetDSet_sourceTripleCode (p : F8ˣ × F8) :
    canonicalAGL18PacketDSet (sourceTripleCode p).1 = packetTripleCode p := by
  simp [canonicalAGL18PacketDSet, sourceTripleCode_card, paramsOfTriple_sourceTripleCode]

private theorem rootedPacketSet_sourceTripleCode (p : F8ˣ × F8) :
    canonicalAGL18RootedPacketSet (sourceTripleCode p).1 = rootedTripleCode p := by
  simp [canonicalAGL18RootedPacketSet, sourceTripleCode_card, paramsOfTriple_sourceTripleCode]

/-- The support of a Boolean row, viewed as a finite subset of `F8`. -/
private def affine8Support (x : BoolSeq 8) : Finset F8 :=
  x.lambda.map dvsF8EquivFin8.symm.toEmbedding

/-- The Boolean row of a finite subset of `F8`. -/
private def affine8Row (S : Finset F8) : BoolSeq 8 :=
  fun i => decide (dvsF8EquivFin8.symm i ∈ S)

@[simp] private theorem affine8Support_row (S : Finset F8) :
    affine8Support (affine8Row S) = S := by
  ext z
  simp [affine8Support, affine8Row]

@[simp] private theorem affine8Row_support (x : BoolSeq 8) :
    affine8Row (affine8Support x) = x := by
  funext i
  simp [affine8Row, affine8Support]

private theorem affine8Support_injective :
    Function.Injective affine8Support := by
  intro x y h
  rw [← affine8Row_support x, ← affine8Row_support y, h]

private noncomputable def affine8Pullback
    (sigma : Equiv.Perm (Fin 8)) : Equiv.Perm F8 :=
  dvsF8EquivFin8.trans (sigma.symm.trans dvsF8EquivFin8.symm)

private theorem affine8Support_rightAct
    (x : BoolSeq 8) (sigma : Equiv.Perm (Fin 8)) :
    affine8Support (x.rightAct sigma) =
      (affine8Support x).map (affine8Pullback sigma).toEmbedding := by
  ext z
  simp [affine8Support, affine8Pullback, BoolSeq.lambda_rightAct]
  constructor
  · intro hz
    refine ⟨(affine8Pullback sigma).symm z, ?_,
      (affine8Pullback sigma).apply_symm_apply z⟩
    simpa [affine8Pullback] using hz
  · rintro ⟨a, ha, haz⟩
    have hcoord := congrArg (fun w : F8 => sigma (dvsF8EquivFin8 w)) haz
    simp at hcoord
    simpa [hcoord] using ha

private theorem affine8Relabel_pullback
    (sigma : Equiv.Perm (Fin 8)) :
    dvsRelabel dvsF8EquivFin8 (affine8Pullback sigma) = sigma.symm := by
  ext i
  obtain ⟨z, rfl⟩ := dvsF8EquivFin8.surjective i
  simp [dvsRelabel, affine8Pullback]

private theorem affine8Pullback_mul
    (sigma tau : Equiv.Perm (Fin 8)) :
    affine8Pullback (sigma * tau) =
      affine8Pullback tau * affine8Pullback sigma := by
  ext z
  simp [affine8Pullback, Equiv.trans_apply]
  change (tau.trans sigma).symm (dvsF8EquivFin8 z) =
    tau.symm (sigma.symm (dvsF8EquivFin8 z))
  exact Equiv.symm_trans_apply tau sigma (dvsF8EquivFin8 z)

@[simp] private theorem map_compl_equiv
    (q : Equiv.Perm F8) (S : Finset F8) :
    Sᶜ.map q.toEmbedding = (S.map q.toEmbedding)ᶜ := by
  ext z
  simp

private theorem affine8Pullback_relabel_affine
    (a : F8ˣ) (b : F8) :
    affine8Pullback
        (dvsRelabel dvsF8EquivFin8 (dvsAffinePerm a b)) =
      dvsAffinePerm a⁻¹ (-((a⁻¹ : F8ˣ) : F8) * b) := by
  ext z
  simp only [affine8Pullback, dvsRelabel,
    Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]
  change ((a⁻¹ : F8ˣ) : F8) * (z - b) =
    ((a⁻¹ : F8ˣ) : F8) * z + -((a⁻¹ : F8ˣ) : F8) * b
  ring

/-- The canonical rooted-packet Boolean map for literal `AGL(1,8)`. -/
noncomputable def canonicalAGL18FixedPointFreeMap : BoolSeq 8 → BoolSeq 8 :=
  fun x => affine8Row (canonicalAGL18RootedPacketSet (affine8Support x))

@[simp] private theorem affine8Support_canonicalAGL18FixedPointFreeMap
    (x : BoolSeq 8) :
    affine8Support (canonicalAGL18FixedPointFreeMap x) =
      canonicalAGL18RootedPacketSet (affine8Support x) := by
  simp [canonicalAGL18FixedPointFreeMap]

private theorem rootedPacketSet_map_pullback
    (sigma : Equiv.Perm (Fin 8))
    (hsigma : sigma ∈ Sym canonicalAGL18FixedPointFreeMap)
    (S : Finset F8) :
    canonicalAGL18RootedPacketSet (S.map (affine8Pullback sigma).toEmbedding) =
      (canonicalAGL18RootedPacketSet S).map (affine8Pullback sigma).toEmbedding := by
  have h := congrArg affine8Support (hsigma (affine8Row S))
  simpa [affine8Support_canonicalAGL18FixedPointFreeMap, affine8Support_rightAct] using h

private theorem rootedTripleCode_eq_insert_packet (p : F8ˣ × F8) :
    rootedTripleCode p =
      insert (dvsAffinePerm p.1 p.2 rootElt) (packetTripleCode p) := by
  rcases p with ⟨u, b⟩
  ext z
  simp [rootedTripleCode, rootedBase, packetTripleCode, packetBase]

private theorem sourceTripleCode_inter_rootedTripleCode (p : F8ˣ × F8) :
    (sourceTripleCode p).1 ∩ rootedTripleCode p =
      {dvsAffinePerm p.1 p.2 rootElt} := by
  rcases p with ⟨u, b⟩
  simpa [sourceTripleCode, rootedTripleCode, sourceBase_inter_rootedBase] using
    (Finset.map_inter (f := (dvsAffinePerm u b).toEmbedding) sourceBase rootedBase).symm

private theorem rootedTripleCode_sdiff_sourceTripleCode (p : F8ˣ × F8) :
    rootedTripleCode p \ (sourceTripleCode p).1 = packetTripleCode p := by
  rcases p with ⟨u, b⟩
  simpa [sourceTripleCode, rootedTripleCode, packetTripleCode, rootedBase_sdiff_sourceBase] using
    (Finset.map_sdiff (f := (dvsAffinePerm u b).toEmbedding) rootedBase sourceBase).symm

private theorem canonicalAGL18RootedPacketSet_map_affine_aux
    (a : F8ˣ) (b : F8) (S : Finset F8) :
    canonicalAGL18RootedPacketSet (S.map (dvsAffinePerm a b).toEmbedding) =
      (canonicalAGL18RootedPacketSet S).map (dvsAffinePerm a b).toEmbedding := by
  by_cases hS : S.card = 3
  · have hmap : (S.map (dvsAffinePerm a b).toEmbedding).card = 3 := by simp [hS]
    let p := paramsOfTriple ⟨S, hS⟩
    have hrepr : S = (sourceTripleCode p).1 := by
      exact (congrArg Subtype.val (sourceTripleCode_paramsOfTriple ⟨S, hS⟩)).symm
    have hparam :
        paramsOfTriple ⟨S.map (dvsAffinePerm a b).toEmbedding, hmap⟩ =
          composeParam a b p := by
      apply sourceTripleCode_bijective.1
      apply Subtype.ext
      have hleft :
          (sourceTripleCode (paramsOfTriple ⟨S.map (dvsAffinePerm a b).toEmbedding, hmap⟩)).1 =
            S.map (dvsAffinePerm a b).toEmbedding := by
        exact congrArg Subtype.val
          (sourceTripleCode_paramsOfTriple ⟨S.map (dvsAffinePerm a b).toEmbedding, hmap⟩)
      rw [hleft]
      simpa [hrepr] using sourceTripleCode_map_affine a b p
    simpa [canonicalAGL18RootedPacketSet, hmap, hS, hparam] using
      (rootedTripleCode_map_affine a b p).symm
  · have hmap : (S.map (dvsAffinePerm a b).toEmbedding).card ≠ 3 := by simpa [hS]
    simpa [canonicalAGL18RootedPacketSet, hmap, hS] using
      (map_compl_equiv (dvsAffinePerm a b) S).symm

/-- The rooted packet support model is affine-equivariant on the literal
degree-8 ground. -/
theorem canonicalAGL18RootedPacketSet_map_affine
    (a : F8ˣ) (b : F8) (S : Finset F8) :
    canonicalAGL18RootedPacketSet (S.map (dvsAffinePerm a b).toEmbedding) =
      (canonicalAGL18RootedPacketSet S).map (dvsAffinePerm a b).toEmbedding :=
  canonicalAGL18RootedPacketSet_map_affine_aux a b S

private theorem canonicalAGL18Natural_le_rootedPacket_sym :
    canonicalAGL18Natural ≤ Sym canonicalAGL18FixedPointFreeMap := by
  rw [canonicalAGL18Natural, Subgroup.closure_le]
  rintro sigma ⟨a, b, rfl⟩ x
  apply affine8Support_injective
  rw [affine8Support_canonicalAGL18FixedPointFreeMap, affine8Support_rightAct,
    affine8Support_rightAct, affine8Support_canonicalAGL18FixedPointFreeMap,
    affine8Pullback_relabel_affine]
  exact canonicalAGL18RootedPacketSet_map_affine _ _ _

/-- The actual rooted packet map is a `canonicalAGL18Natural`-map. -/
theorem canonicalAGL18FixedPointFreeMap_isGMap :
    IsGMap canonicalAGL18Natural canonicalAGL18FixedPointFreeMap := by
  intro sigma hsigma x
  exact canonicalAGL18Natural_le_rootedPacket_sym hsigma x

/-- Every literal affine map preserves the rooted packet witness. -/
theorem canonicalAGL18Natural_le_Sym_canonicalAGL18FixedPointFreeMap :
    canonicalAGL18Natural ≤ Sym canonicalAGL18FixedPointFreeMap :=
  canonicalAGL18Natural_le_rootedPacket_sym

@[simp] theorem canonicalAGL18PacketDSet_triple
    (S : Finset F8) (hS : S.card = 3) :
    canonicalAGL18PacketDSet S = packetTripleCode (paramsOfTriple ⟨S, hS⟩) := by
  simp [canonicalAGL18PacketDSet, hS]

@[simp] theorem canonicalAGL18RootedPacketSet_triple
    (S : Finset F8) (hS : S.card = 3) :
    canonicalAGL18RootedPacketSet S = rootedTripleCode (paramsOfTriple ⟨S, hS⟩) := by
  simp [canonicalAGL18RootedPacketSet, hS]

/-- On a triple, the output/input intersection is exactly the rooted point. -/
theorem canonicalAGL18RootedPacketSet_inter_eq_root
    (S : Finset F8) (hS : S.card = 3) :
    S ∩ canonicalAGL18RootedPacketSet S = {canonicalAGL18RootedPoint S hS} := by
  let p := paramsOfTriple ⟨S, hS⟩
  have hrepr : (sourceTripleCode p).1 = S := by
    exact congrArg Subtype.val (sourceTripleCode_paramsOfTriple ⟨S, hS⟩)
  simpa [canonicalAGL18RootedPacketSet, canonicalAGL18RootedPoint, hS, p, hrepr] using
    sourceTripleCode_inter_rootedTripleCode p

/-- On a triple, removing the input from the rooted output recovers the
unrooted D-packet. -/
theorem canonicalAGL18RootedPacketSet_sdiff_eq_packetD
    (S : Finset F8) (hS : S.card = 3) :
    canonicalAGL18RootedPacketSet S \ S = canonicalAGL18PacketDSet S := by
  let p := paramsOfTriple ⟨S, hS⟩
  have hrepr : (sourceTripleCode p).1 = S := by
    exact congrArg Subtype.val (sourceTripleCode_paramsOfTriple ⟨S, hS⟩)
  simpa [canonicalAGL18RootedPacketSet, canonicalAGL18PacketDSet, hS, p, hrepr] using
    rootedTripleCode_sdiff_sourceTripleCode p

/-- On a triple, the D-packet source endpoint is the original triple-root
endpoint. -/
theorem canonicalAGL18PacketDSet_sourceEndpoint_eq_tailEndpoint
    (S : Finset F8) (hS : S.card = 3) :
    canonicalAGL18SourceEndpoint (canonicalAGL18PacketDSet S) =
      canonicalAGL18TailEndpoint S := by
  generalize hp : paramsOfTriple ⟨S, hS⟩ = p
  rcases p with ⟨u, b⟩
  have hrepr : (sourceTripleCode (u, b)).1 = S := by
    simpa [hp] using congrArg Subtype.val (sourceTripleCode_paramsOfTriple ⟨S, hS⟩)
  rw [canonicalAGL18PacketDSet_triple S hS, hp]
  rw [← hrepr]
  exact (packetTripleCode_sourceEndpoint u b).trans
    (sourceTripleCode_tailEndpoint u b).symm

/-- On a triple, the D-packet triple-root endpoint is the original source
endpoint. -/
theorem canonicalAGL18PacketDSet_tailEndpoint_eq_sourceEndpoint
    (S : Finset F8) (hS : S.card = 3) :
    canonicalAGL18TailEndpoint (canonicalAGL18PacketDSet S) =
      canonicalAGL18SourceEndpoint S := by
  generalize hp : paramsOfTriple ⟨S, hS⟩ = p
  rcases p with ⟨u, b⟩
  have hrepr : (sourceTripleCode (u, b)).1 = S := by
    simpa [hp] using congrArg Subtype.val (sourceTripleCode_paramsOfTriple ⟨S, hS⟩)
  rw [canonicalAGL18PacketDSet_triple S hS, hp]
  rw [← hrepr]
  exact (packetTripleCode_tailEndpoint u b).trans
    (sourceTripleCode_sourceEndpoint u b).symm

/-- On rank `3`, the unrooted packet involution swaps source and tail
endpoints twice and returns the original triple. -/
theorem canonicalAGL18PacketDSet_involutive_on_triples
    (S : Finset F8) (hS : S.card = 3) :
    canonicalAGL18PacketDSet (canonicalAGL18PacketDSet S) = S := by
  generalize hp : paramsOfTriple ⟨S, hS⟩ = p
  rcases p with ⟨u, b⟩
  have hrepr : (sourceTripleCode (u, b)).1 = S := by
    simpa [hp] using congrArg Subtype.val (sourceTripleCode_paramsOfTriple ⟨S, hS⟩)
  rw [canonicalAGL18PacketDSet_triple S hS, hp]
  have hcard : (packetTripleCode (u, b)).card = 3 := packetTripleCode_card u b
  have hparam :
      paramsOfTriple ⟨packetTripleCode (u, b), hcard⟩ = (u, (u : F8) + b) := by
    apply sourceTripleCode_injective
    apply Subtype.ext
    simpa [packetTripleCode_eq_sourceTripleCode_shift] using congrArg Subtype.val
      (sourceTripleCode_paramsOfTriple ⟨packetTripleCode (u, b), hcard⟩)
  rw [← hrepr, canonicalAGL18PacketDSet, dif_pos hcard, hparam]
  have huu : (u : F8) + (u : F8) = 0 := by
    linear_combination two_eq_zero * (u : F8)
  simpa [packetTripleCode_eq_sourceTripleCode_shift, huu,
    add_assoc, add_left_comm, add_comm]

private theorem packetDSet_map_pullback
    (sigma : Equiv.Perm (Fin 8))
    (hsigma : sigma ∈ Sym canonicalAGL18FixedPointFreeMap)
    (S : Finset F8) (hS : S.card = 3) :
    canonicalAGL18PacketDSet (S.map (affine8Pullback sigma).toEmbedding) =
      (canonicalAGL18PacketDSet S).map (affine8Pullback sigma).toEmbedding := by
  have hmap : (S.map (affine8Pullback sigma).toEmbedding).card = 3 := by simp [hS]
  rw [← canonicalAGL18RootedPacketSet_sdiff_eq_packetD _ hmap,
    rootedPacketSet_map_pullback sigma hsigma S,
    ← Finset.map_sdiff (f := (affine8Pullback sigma).toEmbedding),
    canonicalAGL18RootedPacketSet_sdiff_eq_packetD _ hS]

private theorem rootedPoint_fixed_of_fixed_triple
    (sigma : Equiv.Perm (Fin 8))
    (hsigma : sigma ∈ Sym canonicalAGL18FixedPointFreeMap)
    (S : Finset F8) (hS : S.card = 3)
    (hSfix : S.map (affine8Pullback sigma).toEmbedding = S) :
    affine8Pullback sigma (canonicalAGL18RootedPoint S hS) =
      canonicalAGL18RootedPoint S hS := by
  have hEfix :
      (canonicalAGL18RootedPacketSet S).map (affine8Pullback sigma).toEmbedding =
        canonicalAGL18RootedPacketSet S := by
    simpa [hSfix] using (rootedPacketSet_map_pullback sigma hsigma S).symm
  have hsingle :
      ({canonicalAGL18RootedPoint S hS} : Finset F8).map
          (affine8Pullback sigma).toEmbedding =
        {canonicalAGL18RootedPoint S hS} := by
    calc
      ({canonicalAGL18RootedPoint S hS} : Finset F8).map
          (affine8Pullback sigma).toEmbedding
          = (S ∩ canonicalAGL18RootedPacketSet S).map
              (affine8Pullback sigma).toEmbedding := by
              rw [canonicalAGL18RootedPacketSet_inter_eq_root S hS]
      _ = S.map (affine8Pullback sigma).toEmbedding ∩
            (canonicalAGL18RootedPacketSet S).map
              (affine8Pullback sigma).toEmbedding := by
            rw [Finset.map_inter]
      _ = {canonicalAGL18RootedPoint S hS} := by
            rw [hSfix, hEfix, canonicalAGL18RootedPacketSet_inter_eq_root S hS]
  simpa using Finset.singleton_injective hsingle

private theorem packetDSet_fixed_of_fixed_triple
    (sigma : Equiv.Perm (Fin 8))
    (hsigma : sigma ∈ Sym canonicalAGL18FixedPointFreeMap)
    (S : Finset F8) (hS : S.card = 3)
    (hSfix : S.map (affine8Pullback sigma).toEmbedding = S) :
    (canonicalAGL18PacketDSet S).map (affine8Pullback sigma).toEmbedding =
      canonicalAGL18PacketDSet S := by
  simpa [hSfix] using (packetDSet_map_pullback sigma hsigma S hS).symm

private theorem sourceTripleCode_one_zero :
    (sourceTripleCode ((1 : F8ˣ), 0)).1 = sourceBase := by
  ext z
  simp [sourceTripleCode, sourceBase, dvsAffinePerm, rootElt_pow4]

private theorem sourceTripleCode_one_one :
    (sourceTripleCode ((1 : F8ˣ), 1)).1 = packetBase := by
  simpa [sourceTripleCode] using packetBase_eq_sourceBase_translate_one.symm

private def quarterUnit : F8ˣ := canonicalAGammaL18MarkerUnit ^ (4 : Nat)

private theorem quarterUnit_mul_root :
    ((quarterUnit : F8ˣ) : F8) * rootElt = rootElt ^ 2 + rootElt + 1 := by
  calc
    ((quarterUnit : F8ˣ) : F8) * rootElt = rootElt ^ 4 * rootElt := by rfl
    _ = rootElt ^ 5 := by ring
    _ = rootElt ^ 2 + rootElt + 1 := rootElt_pow5

private theorem quarterUnit_mul_rootSq :
    ((quarterUnit : F8ˣ) : F8) * rootElt ^ 2 = rootElt ^ 2 + 1 := by
  calc
    ((quarterUnit : F8ˣ) : F8) * rootElt ^ 2 = rootElt ^ 4 * rootElt ^ 2 := by rfl
    _ = rootElt ^ 6 := by ring
    _ = rootElt ^ 2 + 1 := rootElt_pow6

private theorem quarterUnit_mul_rootPow4 :
    ((quarterUnit : F8ˣ) : F8) * rootElt ^ 4 = rootElt := by
  calc
    ((quarterUnit : F8ˣ) : F8) * rootElt ^ 4 = rootElt ^ 4 * rootElt ^ 4 := by rfl
    _ = rootElt ^ 8 := by ring
    _ = rootElt := pow8 rootElt

private theorem quarterUnit_mul_rootAddOne :
    ((quarterUnit : F8ˣ) : F8) * (rootElt + 1) = 1 := by
  rw [show ((quarterUnit : F8ˣ) : F8) = rootElt ^ 4 by rfl]
  rw [mul_add]
  calc
    rootElt ^ 4 * rootElt + rootElt ^ 4 * 1 = rootElt ^ 5 + rootElt ^ 4 := by ring
    _ = 1 := by
      rw [rootElt_pow5, rootElt_pow4]
      ring_nf
      rw [two_eq_zero]
      simp

private theorem quarterUnit_mul_rootSqAddOne :
    ((quarterUnit : F8ˣ) : F8) * (rootElt ^ 2 + 1) = rootElt + 1 := by
  rw [show ((quarterUnit : F8ˣ) : F8) = rootElt ^ 4 by rfl]
  rw [mul_add]
  calc
    rootElt ^ 4 * rootElt ^ 2 + rootElt ^ 4 * 1 = rootElt ^ 6 + rootElt ^ 4 := by ring
    _ = rootElt + 1 := by
      rw [rootElt_pow6, rootElt_pow4]
      ring_nf
      rw [two_eq_zero]
      simp

private theorem quarterUnit_mul_rootSqAddRootAddOne :
    ((quarterUnit : F8ˣ) : F8) * (rootElt ^ 2 + rootElt + 1) = rootElt ^ 2 := by
  rw [show ((quarterUnit : F8ˣ) : F8) = rootElt ^ 4 by rfl]
  rw [mul_add, mul_add]
  calc
    rootElt ^ 4 * rootElt ^ 2 + rootElt ^ 4 * rootElt + rootElt ^ 4 * 1
        = rootElt ^ 6 + rootElt ^ 5 + rootElt ^ 4 := by ring
    _ = rootElt ^ 2 := by
      rw [rootElt_pow6, rootElt_pow5, rootElt_pow4]
      ring_nf
      rw [three_eq_one, two_eq_zero]
      simp

private theorem quarterUnit_mul_root_add_self :
    ((quarterUnit : F8ˣ) : F8) * rootElt + ((quarterUnit : F8ˣ) : F8) = 1 := by
  simpa [mul_add, add_assoc, add_left_comm, add_comm] using quarterUnit_mul_rootAddOne

private theorem anchorTriple_eq_sourceTripleCode :
    rootedBase.erase (rootElt + 1) = (sourceTripleCode (quarterUnit, 0)).1 := by
  calc
    rootedBase.erase (rootElt + 1) = ({rootElt, rootElt ^ 2 + 1, rootElt ^ 2 + rootElt + 1} : Finset F8) := by
      ext z
      by_cases hz : z = rootElt + 1
      · have hsq : rootElt ≠ rootElt ^ 2 := by
          simpa [eq_comm] using rootElt_sq_ne
        simp [rootedBase, packetBase, hz, hsq, rootElt_ne_zero]
      · simp [rootedBase, packetBase, hz, or_assoc, or_left_comm, or_comm]
    _ = (sourceTripleCode (quarterUnit, 0)).1 := by
      ext z
      simp [sourceTripleCode, sourceBase, dvsAffinePerm, quarterUnit_mul_root,
        quarterUnit_mul_rootSq, quarterUnit_mul_rootPow4, or_assoc, or_left_comm, or_comm]

private theorem anchorTriple_card :
    (rootedBase.erase (rootElt + 1)).card = 3 := by
  rw [anchorTriple_eq_sourceTripleCode]
  simp [sourceTripleCode_card]

private theorem quarterUnit_packetTripleCode :
    packetTripleCode (quarterUnit, 0) = {1, rootElt + 1, rootElt ^ 2} := by
  ext z
  simp [packetTripleCode, packetBase, dvsAffinePerm,
    quarterUnit_mul_rootAddOne, quarterUnit_mul_rootSqAddOne,
    quarterUnit_mul_rootSqAddRootAddOne, or_assoc, or_left_comm, or_comm]

private theorem rootedPacketSet_ne_self (S : Finset F8) :
    canonicalAGL18RootedPacketSet S ≠ S := by
  by_cases hS : S.card = 3
  · let p := paramsOfTriple ⟨S, hS⟩
    simp [canonicalAGL18RootedPacketSet, hS]
    intro h
    have : 4 = 3 := by
      simpa [rootedTripleCode_card p, hS, p] using congrArg Finset.card h
    omega
  · simpa [canonicalAGL18RootedPacketSet, hS]

/-- The actual rooted packet support map has no finite-set fixed point. -/
theorem canonicalAGL18RootedPacketSet_fpf :
    ∀ S : Finset F8, canonicalAGL18RootedPacketSet S ≠ S :=
  rootedPacketSet_ne_self

/-- The canonical literal rooted packet map for `AGL(1,8)` is fixed-point-free. -/
theorem canonicalAGL18FixedPointFreeMap_fpf :
    FixedPointFree canonicalAGL18FixedPointFreeMap := by
  intro x hx
  exact rootedPacketSet_ne_self (affine8Support x) <|
    by simpa using congrArg affine8Support hx

private theorem rootElt_sq_ne_zero : rootElt ^ 2 ≠ 0 := by
  exact pow_ne_zero 2 rootElt_ne_zero

private theorem rootElt_pow4_ne_zero : rootElt ^ 4 ≠ 0 := by
  exact pow_ne_zero 4 rootElt_ne_zero

private theorem rootElt_sq_ne_one : rootElt ^ 2 ≠ 1 := by
  intro h
  have : rootElt = 1 := by
    calc
      rootElt = rootElt ^ 8 := (pow8 rootElt).symm
      _ = (rootElt ^ 2) ^ 4 := by ring
      _ = 1 := by simp [h]
  exact rootElt_ne_one this

private theorem rootElt_pow4_ne_one : rootElt ^ 4 ≠ 1 := by
  intro h
  have : rootElt = 1 := by
    calc
      rootElt = rootElt ^ 8 := (pow8 rootElt).symm
      _ = (rootElt ^ 4) ^ 2 := by ring
      _ = 1 := by simp [h]
  exact rootElt_ne_one this

private theorem neg_one_eq_one : (-1 : F8) = 1 := by
  linear_combination -two_eq_zero

private theorem rootElt_add_one_ne_one : rootElt + 1 ≠ 1 := by
  intro h
  have : rootElt = 0 := by
    linear_combination h
  exact rootElt_ne_zero this

private theorem rootElt_sq_add_self_ne_zero : rootElt ^ 2 + rootElt ≠ 0 := by
  intro h
  have hmul : rootElt * (rootElt + 1) = 0 := by
    simpa [pow_two, mul_add] using h
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact rootElt_ne_zero h0
  · have : rootElt = 1 := eq_of_add_eq_zero_left h1
    exact rootElt_ne_one this

private theorem rootElt_add_one_ne_zero : rootElt + 1 ≠ 0 := by
  intro h
  have : rootElt = 1 := eq_of_add_eq_zero_left h
  exact rootElt_ne_one this

private theorem one_ne_rootElt_sq_add_one : (1 : F8) ≠ rootElt ^ 2 + 1 := by
  intro h
  have h' := congrArg (fun t : F8 => t + 1) h
  have : 0 = rootElt ^ 2 := by
    simpa [one_add_one_eq_two, two_eq_zero, add_assoc, add_left_comm, add_comm] using h'
  exact rootElt_sq_ne_zero this.symm

private theorem rootElt_sq_add_root_add_one_ne_one :
    rootElt ^ 2 + rootElt + 1 ≠ 1 := by
  intro h
  have hpow : rootElt ^ 5 = 1 := by simpa [rootElt_pow5] using h
  have h6 : rootElt ^ 6 = rootElt := by
    calc
      rootElt ^ 6 = rootElt * rootElt ^ 5 := by ring
      _ = rootElt * 1 := by rw [hpow]
      _ = rootElt := by simp
  exact rootElt_ne_sq_add_one (h6.symm.trans rootElt_pow6)

private theorem rootElt_sq_add_one_ne_zero : rootElt ^ 2 + 1 ≠ 0 := by
  intro h
  exact rootElt_sq_ne_one (eq_of_add_eq_zero_left h)

private theorem rootElt_sq_add_root_add_one_ne_zero :
    rootElt ^ 2 + rootElt + 1 ≠ 0 := by
  intro h
  have : rootElt ^ 2 + 1 = rootElt := by
    calc
      rootElt ^ 2 + 1 = rootElt ^ 2 + rootElt + 1 + rootElt := by
        ring_nf
        rw [two_eq_zero]
        simp
      _ = rootElt := by rw [h, zero_add]
  exact rootElt_ne_sq_add_one this.symm

private def nonzeroCarrier : Finset F8 :=
  insert 1 (sourceBase ∪ packetBase)

private theorem sourceBase_disjoint_packetBase :
    Disjoint sourceBase packetBase := by
  rw [Finset.disjoint_left]
  intro z hzS hzP
  have hzI : z ∈ sourceBase ∩ rootedBase :=
    Finset.mem_inter.mpr ⟨hzS, by simp [rootedBase, hzP]⟩
  have hzRoot : z = rootElt := by
    simpa [sourceBase_inter_rootedBase] using hzI
  have hroot : rootElt ∉ packetBase := by
    simp [packetBase, eq_comm, rootElt_ne_add_one, rootElt_ne_sq_add_one,
      rootElt_ne_sq_add_root_add_one]
  exact hroot (by simpa [hzRoot] using hzP)

private theorem one_not_mem_sourceBase_union_packetBase :
    (1 : F8) ∉ sourceBase ∪ packetBase := by
  intro h
  rw [Finset.mem_union] at h
  rcases h with h | h
  · rw [sourceBase] at h
    rcases Finset.mem_insert.mp h with h | h
    · exact rootElt_ne_one h.symm
    rcases Finset.mem_insert.mp h with h | h
    · exact rootElt_sq_ne_one h.symm
    · have hEq : (1 : F8) = rootElt ^ 4 := by simpa using h
      exact rootElt_pow4_ne_one hEq.symm
  · rw [packetBase] at h
    rcases Finset.mem_insert.mp h with h | h
    · exact rootElt_add_one_ne_one h.symm
    rcases Finset.mem_insert.mp h with h | h
    · exact one_ne_rootElt_sq_add_one h
    · have hEq : (1 : F8) = rootElt ^ 2 + rootElt + 1 := by simpa using h
      exact rootElt_sq_add_root_add_one_ne_one hEq.symm

private theorem nonzeroCarrier_card :
    nonzeroCarrier.card = 7 := by
  have hUnion : (sourceBase ∪ packetBase).card = 6 := by
    simpa [sourceBase_card, packetBase_card] using
      Finset.card_union_of_disjoint sourceBase_disjoint_packetBase
  calc
    nonzeroCarrier.card = (sourceBase ∪ packetBase).card + 1 := by
      rw [nonzeroCarrier, Finset.card_insert_of_notMem one_not_mem_sourceBase_union_packetBase]
    _ = 7 := by rw [hUnion]

private theorem zero_not_mem_nonzeroCarrier :
    (0 : F8) ∉ nonzeroCarrier := by
  intro h
  rw [nonzeroCarrier, Finset.mem_insert, Finset.mem_union] at h
  rcases h with h | h
  · exact zero_ne_one h
  · rcases h with h | h
    · rw [sourceBase] at h
      rcases Finset.mem_insert.mp h with h | h
      · exact rootElt_ne_zero h.symm
      rcases Finset.mem_insert.mp h with h | h
      · exact rootElt_sq_ne_zero h.symm
      · have hEq : (0 : F8) = rootElt ^ 4 := by simpa using h
        exact rootElt_pow4_ne_zero hEq.symm
    · rw [packetBase] at h
      rcases Finset.mem_insert.mp h with h | h
      · exact rootElt_add_one_ne_zero h.symm
      rcases Finset.mem_insert.mp h with h | h
      · exact rootElt_sq_add_one_ne_zero h.symm
      · have hEq : (0 : F8) = rootElt ^ 2 + rootElt + 1 := by simpa using h
        exact rootElt_sq_add_root_add_one_ne_zero hEq.symm

private theorem insert_zero_nonzeroCarrier_eq_univ :
    insert 0 nonzeroCarrier = (Finset.univ : Finset F8) := by
  apply (Finset.card_eq_iff_eq_univ (insert 0 nonzeroCarrier)).1
  rw [Finset.card_insert_of_notMem zero_not_mem_nonzeroCarrier, nonzeroCarrier_card, card_F8]

private theorem nonzeroCarrier_compl_eq_singleton_zero :
    nonzeroCarrierᶜ = ({0} : Finset F8) := by
  ext z
  by_cases hz : z = 0
  · simp [hz, zero_not_mem_nonzeroCarrier]
  · have hzmem : z ∈ nonzeroCarrier := by
      have : z ∈ insert 0 nonzeroCarrier := by
        rw [insert_zero_nonzeroCarrier_eq_univ]
        simp
      simpa [hz] using this
    simp [hz, hzmem]

private theorem point_cases (z : F8) :
    z = 0 ∨ z = 1 ∨ z = rootElt ∨ z = rootElt ^ 2 ∨ z = rootElt ^ 4 ∨
      z = rootElt + 1 ∨ z = rootElt ^ 2 + 1 ∨ z = rootElt ^ 2 + rootElt + 1 := by
  have hz : z ∈ insert 0 nonzeroCarrier := by
    rw [insert_zero_nonzeroCarrier_eq_univ]
    simp
  simpa [nonzeroCarrier, sourceBase, packetBase, or_assoc, or_left_comm, or_comm] using hz

private theorem map_erase_fixed
    (q : Equiv.Perm F8) {S : Finset F8} {a : F8}
    (hS : S.map q.toEmbedding = S) (ha : q a = a) :
    (S.erase a).map q.toEmbedding = S.erase a := by
  rw [Finset.map_erase, hS]
  exact congrArg (fun t : F8 => S.erase t) ha

private theorem fixed_third_of_set3
    (q : Equiv.Perm F8) {a b c : F8}
    (hset : ({a, b, c} : Finset F8).map q.toEmbedding = {a, b, c})
    (ha : q a = a) (hb : q b = b)
    (hca : c ≠ a) (hcb : c ≠ b) :
    q c = c := by
  have hmem : q c ∈ ({a, b, c} : Finset F8) := by
    have : q c ∈ ({a, b, c} : Finset F8).map q.toEmbedding := by
      exact Finset.mem_map.mpr ⟨c, by simp, rfl⟩
    simpa [hset] using this
  have hneqa : q c ≠ a := by
    intro h
    exact hca (q.injective <| by simpa [ha] using h)
  have hneqb : q c ≠ b := by
    intro h
    exact hcb (q.injective <| by simpa [hb] using h)
  simpa [Finset.mem_insert, hneqa, hneqb] using hmem

private theorem sym_eq_one_of_sourceBase_fixed
    (sigma : Equiv.Perm (Fin 8))
    (hsigma : sigma ∈ Sym canonicalAGL18FixedPointFreeMap)
    (hbase : sourceBase.map (affine8Pullback sigma).toEmbedding = sourceBase) :
    sigma = 1 := by
  let q := affine8Pullback sigma
  have hpacketOneZero : packetTripleCode ((1 : F8ˣ), 0) = packetBase := by
    ext z
    simp [packetTripleCode, packetBase, dvsAffinePerm]
  have hrootedOneZero : rootedTripleCode ((1 : F8ˣ), 0) = rootedBase := by
    ext z
    simp [rootedTripleCode, rootedBase, packetBase, dvsAffinePerm]
  have hsourceRoot : canonicalAGL18RootedPoint sourceBase sourceBase_card = rootElt := by
    simpa [sourceTripleCode_one_zero, rootedPoint_sourceTripleCode, dvsAffinePerm] using
      (rootedPoint_sourceTripleCode ((1 : F8ˣ), 0))
  have hsourcePacket : canonicalAGL18PacketDSet sourceBase = packetBase := by
    simpa [sourceTripleCode_one_zero, packetDSet_sourceTripleCode, hpacketOneZero] using
      (packetDSet_sourceTripleCode ((1 : F8ˣ), 0))
  have hsourceRooted : canonicalAGL18RootedPacketSet sourceBase = rootedBase := by
    simpa [sourceTripleCode_one_zero, rootedPacketSet_sourceTripleCode, hrootedOneZero] using
      (rootedPacketSet_sourceTripleCode ((1 : F8ˣ), 0))
  have hpacketRoot : canonicalAGL18RootedPoint packetBase packetBase_card = rootElt + 1 := by
    simpa [sourceTripleCode_one_one, rootedPoint_sourceTripleCode, dvsAffinePerm] using
      (rootedPoint_sourceTripleCode ((1 : F8ˣ), 1))
  have hquarterSourceRoot :
      canonicalAGL18RootedPoint ((sourceTripleCode (quarterUnit, 0)).1)
          (sourceTripleCode_card (quarterUnit, 0)) =
        rootElt ^ 2 + rootElt + 1 := by
    simpa [rootedPoint_sourceTripleCode, quarterUnit_mul_root, dvsAffinePerm] using
      (rootedPoint_sourceTripleCode (quarterUnit, 0))
  have hquarterPacketRoot :
      canonicalAGL18RootedPoint (packetTripleCode (quarterUnit, 0))
          (packetTripleCode_card quarterUnit 0) = 1 := by
    simpa [packetTripleCode_eq_sourceTripleCode_shift, rootedPoint_sourceTripleCode,
      dvsAffinePerm, quarterUnit_mul_root_add_self] using
      (rootedPoint_sourceTripleCode (quarterUnit, (quarterUnit : F8) + 0))
  have hroot : q rootElt = rootElt := by
    simpa [q, hsourceRoot] using
      rootedPoint_fixed_of_fixed_triple sigma hsigma sourceBase sourceBase_card hbase
  have hpacketFix : packetBase.map q.toEmbedding = packetBase := by
    simpa [q, hsourcePacket] using
        packetDSet_fixed_of_fixed_triple sigma hsigma sourceBase sourceBase_card hbase
  have hrootedFix : rootedBase.map q.toEmbedding = rootedBase := by
    simpa [q, hbase, hsourceRooted] using
        (rootedPacketSet_map_pullback sigma hsigma sourceBase).symm
  have hrootAddOne : q (rootElt + 1) = rootElt + 1 := by
    simpa [q, hpacketRoot] using
      rootedPoint_fixed_of_fixed_triple sigma hsigma packetBase packetBase_card hpacketFix
  have hquarterSourceFix :
      ((sourceTripleCode (quarterUnit, 0)).1).map q.toEmbedding =
        (sourceTripleCode (quarterUnit, 0)).1 := by
    simpa [q, anchorTriple_eq_sourceTripleCode] using
      map_erase_fixed q hrootedFix hrootAddOne
  have hanchorRoot : q (rootElt ^ 2 + rootElt + 1) = rootElt ^ 2 + rootElt + 1 := by
    simpa [q, hquarterSourceRoot] using
      rootedPoint_fixed_of_fixed_triple sigma hsigma
        (sourceTripleCode (quarterUnit, 0)).1
        (sourceTripleCode_card (quarterUnit, 0)) hquarterSourceFix
  have hquarterPacketFix :
      (packetTripleCode (quarterUnit, 0)).map q.toEmbedding =
        packetTripleCode (quarterUnit, 0) := by
    simpa [q, packetDSet_sourceTripleCode] using
      packetDSet_fixed_of_fixed_triple sigma hsigma
        (sourceTripleCode (quarterUnit, 0)).1
        (sourceTripleCode_card (quarterUnit, 0)) hquarterSourceFix
  have hone : q 1 = 1 := by
    simpa [q, hquarterPacketRoot] using
      rootedPoint_fixed_of_fixed_triple sigma hsigma
        (packetTripleCode (quarterUnit, 0))
        (packetTripleCode_card quarterUnit 0) hquarterPacketFix
  have hrootSq : q (rootElt ^ 2) = rootElt ^ 2 := by
    exact fixed_third_of_set3 q
      (by simpa [quarterUnit_packetTripleCode] using hquarterPacketFix)
      hone hrootAddOne rootElt_sq_ne_one rootElt_sq_ne_add_one
  have hrootPow4 : q (rootElt ^ 4) = rootElt ^ 4 := by
    exact fixed_third_of_set3 q
      (by simpa [sourceBase] using hbase)
      hroot hrootSq rootElt_pow4_ne rootElt_pow4_ne_sq
  have hrootSqAddOne : q (rootElt ^ 2 + 1) = rootElt ^ 2 + 1 := by
    exact fixed_third_of_set3 q
      (by
        ext z
        have hz := congrArg (fun s : Finset F8 => z ∈ s) hquarterSourceFix
        simpa [sourceTripleCode, sourceBase, dvsAffinePerm, quarterUnit_mul_root,
          quarterUnit_mul_rootSq, quarterUnit_mul_rootPow4,
          or_assoc, or_left_comm, or_comm] using hz)
      hroot hanchorRoot
      (by simpa [eq_comm] using rootElt_ne_sq_add_one)
      rootElt_sq_add_one_ne_sq_add_root_add_one
  have hnonzeroFix : nonzeroCarrier.map q.toEmbedding = nonzeroCarrier := by
    calc
      nonzeroCarrier.map q.toEmbedding
          = insert (q 1) ((sourceBase ∪ packetBase).map q.toEmbedding) := by
              simp [nonzeroCarrier]
      _ = insert 1 (sourceBase ∪ packetBase) := by
              rw [hone, Finset.map_union, hbase, hpacketFix]
      _ = nonzeroCarrier := rfl
  have hzeroSingletonFix : ({0} : Finset F8).map q.toEmbedding = {0} := by
    calc
      ({0} : Finset F8).map q.toEmbedding = (nonzeroCarrierᶜ).map q.toEmbedding := by
        rw [nonzeroCarrier_compl_eq_singleton_zero]
      _ = (nonzeroCarrier.map q.toEmbedding)ᶜ := by
        rw [map_compl_equiv]
      _ = {0} := by rw [hnonzeroFix, nonzeroCarrier_compl_eq_singleton_zero]
  have hzero : q 0 = 0 := by
    simpa using Finset.singleton_injective hzeroSingletonFix
  have hqid : q = 1 := by
    ext z
    rcases point_cases z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hzero
    · exact hone
    · exact hroot
    · exact hrootSq
    · exact hrootPow4
    · exact hrootAddOne
    · exact hrootSqAddOne
    · exact hanchorRoot
  have hsymm : sigma.symm = 1 := by
    simpa [q, hqid, dvsRelabel] using (affine8Relabel_pullback sigma).symm
  simpa using congrArg (fun π : Equiv.Perm (Fin 8) => π.symm) hsymm

private theorem sym_marker_le_canonicalAGL18Natural :
    Sym canonicalAGL18FixedPointFreeMap ≤ canonicalAGL18Natural := by
  intro sigma hsigma
  let T := sourceBase.map (affine8Pullback sigma).toEmbedding
  have hT : T.card = 3 := by
    simpa [T, sourceBase_card]
  let p := paramsOfTriple ⟨T, hT⟩
  let tau : Equiv.Perm (Fin 8) :=
    dvsRelabel dvsF8EquivFin8 (dvsAffinePerm p.1 p.2)
  have htau : tau ∈ canonicalAGL18Natural := dvsAffinePerm_mem_canonicalAGL18Natural p.1 p.2
  have hnuSigma : sigma * tau ∈ Sym canonicalAGL18FixedPointFreeMap := by
    exact (Sym canonicalAGL18FixedPointFreeMap).mul_mem hsigma
      (canonicalAGL18Natural_le_Sym_canonicalAGL18FixedPointFreeMap htau)
  have hTrepr : (sourceTripleCode p).1 = T := by
    exact congrArg Subtype.val (sourceTripleCode_paramsOfTriple ⟨T, hT⟩)
  have hTback : T.map (affine8Pullback tau).toEmbedding = sourceBase := by
    rw [← hTrepr, affine8Pullback_relabel_affine]
    simpa [composeParam, sourceTripleCode_one_zero] using
      sourceTripleCode_map_affine p.1⁻¹ (-((p.1⁻¹ : F8ˣ) : F8) * p.2) p
  have hnuBase : sourceBase.map (affine8Pullback (sigma * tau)).toEmbedding = sourceBase := by
    calc
      sourceBase.map (affine8Pullback (sigma * tau)).toEmbedding
          = (sourceBase.map (affine8Pullback sigma).toEmbedding).map
              (affine8Pullback tau).toEmbedding := by
                rw [affine8Pullback_mul]
                change sourceBase.map
                    ((affine8Pullback sigma).toEmbedding.trans (affine8Pullback tau).toEmbedding) =
                  (sourceBase.map (affine8Pullback sigma).toEmbedding).map
                    (affine8Pullback tau).toEmbedding
                rw [Finset.map_map]
      _ = sourceBase := by simpa [T] using hTback
  have hnuOne : sigma * tau = 1 := sym_eq_one_of_sourceBase_fixed (sigma * tau) hnuSigma hnuBase
  have hsigmaEq : sigma = tau⁻¹ := by
    have h := congrArg (fun π : Equiv.Perm (Fin 8) => π * tau⁻¹) hnuOne
    simpa [mul_assoc] using h
  rw [hsigmaEq]
  exact canonicalAGL18Natural.inv_mem htau

/-- Exact same-ground symmetry theorem for the canonical literal rooted packet
construction. -/
theorem Sym_canonicalAGL18FixedPointFreeMap_eq_natural :
    Sym canonicalAGL18FixedPointFreeMap = canonicalAGL18Natural :=
  le_antisymm sym_marker_le_canonicalAGL18Natural
    canonicalAGL18Natural_le_Sym_canonicalAGL18FixedPointFreeMap

/-- The canonical literal `AGL(1,8)` subgroup is fixed-point-free representable
by the rooted packet map on `Fin 8`. -/
theorem canonicalAGL18_fixedPointFreeRepresentable :
    _root_.BooleanQ2.FPFRepresentable canonicalAGL18Natural := by
  exact ⟨canonicalAGL18FixedPointFreeMap,
    Sym_canonicalAGL18FixedPointFreeMap_eq_natural,
    canonicalAGL18FixedPointFreeMap_fpf⟩

end

end PermGroupBoolean.Q2fpf.FiniteCerts
