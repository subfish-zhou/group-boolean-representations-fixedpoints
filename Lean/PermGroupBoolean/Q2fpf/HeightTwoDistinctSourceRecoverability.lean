import Mathlib.Algebra.Group.Subgroup.Basic
import PermGroupBoolean.Q2fpf.MaximalOutsideRecoverability
import PermGroupBoolean.Q2fpf.KActExactDischarge

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Transparent height-two hypothesis on the outside interval `G ≤ K ≤ outsideStab G`.

The second clause is intentionally explicit: callers can case-split on whether an
interval subgroup is one of the endpoints or a strict intermediate subgroup
without hiding that trichotomy behind a structure field.  The fourth clause uses
mathlib's relative normality predicate `(K.subgroupOf (outsideStab G)).Normal`,
so the normality is genuinely taken inside the ambient permutation group and then
restricted to the interval top `outsideStab G`. -/
def HeightTwoOutside
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  G < outsideStab G ∧
  (∀ K, G ≤ K → K ≤ outsideStab G →
      K = G ∨ K = outsideStab G ∨ (G < K ∧ K < outsideStab G)) ∧
  (∀ K L,
      G < K → K < outsideStab G →
      G < L → L < outsideStab G →
      K ≠ L → K ⊓ L = G) ∧
  (∀ K, G ≤ K → K ≤ outsideStab G →
      (K.subgroupOf (outsideStab G)).Normal)

theorem HeightTwoOutside.proper
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : HeightTwoOutside G) :
    G < outsideStab G :=
  h.1

theorem HeightTwoOutside.interval_cases
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : HeightTwoOutside G)
    (K : Subgroup (Equiv.Perm (Fin n)))
    (hGK : G ≤ K) (hKU : K ≤ outsideStab G) :
    K = G ∨ K = outsideStab G ∨ (G < K ∧ K < outsideStab G) :=
  h.2.1 K hGK hKU

theorem HeightTwoOutside.strict_middle_inf_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : HeightTwoOutside G)
    (K L : Subgroup (Equiv.Perm (Fin n)))
    (hK : G < K) (hKU : K < outsideStab G)
    (hL : G < L) (hLU : L < outsideStab G)
    (hKL : K ≠ L) :
    K ⊓ L = G :=
  h.2.2.1 K L hK hKU hL hLU hKL

theorem HeightTwoOutside.normal_subgroupOf_outside
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : HeightTwoOutside G)
    (K : Subgroup (Equiv.Perm (Fin n)))
    (hGK : G ≤ K) (hKU : K ≤ outsideStab G) :
    (K.subgroupOf (outsideStab G)).Normal :=
  h.2.2.2 K hGK hKU

theorem conj_mem_of_mem_of_normal_subgroupOf
    {H K : Subgroup (Equiv.Perm (Fin n))}
    (hHK : H ≤ K)
    (hNormal : (H.subgroupOf K).Normal)
    {h : Equiv.Perm (Fin n)} (hh : h ∈ H)
    {k : Equiv.Perm (Fin n)} (hk : k ∈ K) :
    k * h * k⁻¹ ∈ H :=
  (Subgroup.normal_subgroupOf_iff hHK).mp hNormal h k hh hk

theorem mem_of_conj_mem_of_normal_subgroupOf
    {H K : Subgroup (Equiv.Perm (Fin n))}
    (hHK : H ≤ K)
    (hNormal : (H.subgroupOf K).Normal)
    {h k : Equiv.Perm (Fin n)} (hk : k ∈ K)
    (hhConj : k * h * k⁻¹ ∈ H) :
    h ∈ H := by
  have hkInv : k⁻¹ ∈ K := K.inv_mem hk
  have hBack :
      k⁻¹ * (k * h * k⁻¹) * k ∈ H :=
    conj_mem_of_mem_of_normal_subgroupOf hHK hNormal hhConj hkInv
  simpa [mul_assoc] using hBack

theorem exists_activeLabel_not_mem_of_mem_outside_not_mem
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hK : KActExact G)
    {σ : Equiv.Perm (Fin n)}
    (hσU : σ ∈ outsideStab G)
    (hσNotG : σ ∉ G) :
    ∃ α : ActiveFPFLabel G, σ ∉ activeLabelStab α := by
  classical
  by_contra hNo
  push_neg at hNo
  exact hσNotG <|
    hK σ hσU fun α =>
      preservesLabel_of_mem_activeLabelStab α (hNo α)

theorem activeLabelStab_eq_or_eq_or_strictMiddle
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : HeightTwoOutside G)
    (α : ActiveFPFLabel G) :
    activeLabelStab α = G ∨
      activeLabelStab α = outsideStab G ∨
      (G < activeLabelStab α ∧ activeLabelStab α < outsideStab G) :=
  h.interval_cases (activeLabelStab α)
    (le_activeLabelStab α) (activeLabelStab_le_outsideStab α)

/-- Height-two extraction: either some active label already cuts the outside
interval down to `G`, or two explicit active labels land in distinct strict
intermediate stabilizers whose meet is exactly `G`. -/
theorem exists_singleton_or_distinct_pair_of_kActExact_of_heightTwoOutside
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : HeightTwoOutside G)
    (hK : KActExact G) :
    (∃ α : ActiveFPFLabel G, activeLabelStab α = G) ∨
      ∃ α β : ActiveFPFLabel G,
        G < activeLabelStab α ∧
        activeLabelStab α < outsideStab G ∧
        G < activeLabelStab β ∧
        activeLabelStab β < outsideStab G ∧
        activeLabelStab α ≠ activeLabelStab β ∧
        α ≠ β ∧
        activeLabelStab α ⊓ activeLabelStab β = G := by
  classical
  by_cases hSingle : ∃ α : ActiveFPFLabel G, activeLabelStab α = G
  · exact Or.inl hSingle
  · have hProper : G < outsideStab G := h.proper
    obtain ⟨σ, hσU, hσNotG⟩ := SetLike.exists_of_lt hProper
    obtain ⟨α, hσNotα⟩ :=
      exists_activeLabel_not_mem_of_mem_outside_not_mem hK hσU hσNotG
    have hαNeG : activeLabelStab α ≠ G := by
      intro hEq
      exact hSingle ⟨α, hEq⟩
    have hαNeU : activeLabelStab α ≠ outsideStab G := by
      intro hEq
      exact hσNotα (by simpa [hEq] using hσU)
    have hαMid : G < activeLabelStab α ∧ activeLabelStab α < outsideStab G := by
      rcases activeLabelStab_eq_or_eq_or_strictMiddle h α with hEq | hEq | hMid
      · exact False.elim (hαNeG hEq)
      · exact False.elim (hαNeU hEq)
      · exact hMid
    obtain ⟨τ, hτα, hτNotG⟩ := SetLike.exists_of_lt hαMid.1
    have hτU : τ ∈ outsideStab G := activeLabelStab_le_outsideStab α hτα
    obtain ⟨β, hτNotβ⟩ :=
      exists_activeLabel_not_mem_of_mem_outside_not_mem hK hτU hτNotG
    have hβNeG : activeLabelStab β ≠ G := by
      intro hEq
      exact hSingle ⟨β, hEq⟩
    have hβNeU : activeLabelStab β ≠ outsideStab G := by
      intro hEq
      exact hτNotβ (by simpa [hEq] using hτU)
    have hβMid : G < activeLabelStab β ∧ activeLabelStab β < outsideStab G := by
      rcases activeLabelStab_eq_or_eq_or_strictMiddle h β with hEq | hEq | hMid
      · exact False.elim (hβNeG hEq)
      · exact False.elim (hβNeU hEq)
      · exact hMid
    have hStabNe : activeLabelStab α ≠ activeLabelStab β := by
      intro hEq
      exact hτNotβ (hEq ▸ hτα)
    have hLabelsNe : α ≠ β := by
      intro hEq
      exact hStabNe (hEq ▸ rfl)
    have hInf :
        activeLabelStab α ⊓ activeLabelStab β = G :=
      h.strict_middle_inf_eq
        (activeLabelStab α) (activeLabelStab β)
        hαMid.1 hαMid.2 hβMid.1 hβMid.2 hStabNe
    exact Or.inr ⟨α, β, hαMid.1, hαMid.2, hβMid.1, hβMid.2, hStabNe, hLabelsNe, hInf⟩

def transportActiveLabel
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (σ : Equiv.Perm (Fin n))
    (hσU : σ ∈ outsideStab G)
    (hGNormal : (G.subgroupOf (outsideStab G)).Normal) :
    ActiveFPFLabel G where
  source := { y | y.rightAct σ⁻¹ ∈ α.source }
  label := fun y => (α.label (y.rightAct σ⁻¹)).rightAct σ
  source_outside := by
    intro y hy hyF
    have hσinvU : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσU
    have hyFix : y.rightAct σ⁻¹ = y := hσinvU y hyF
    exact α.source_outside hy (by simpa [hyFix] using hyF)
  source_invariant := by
    intro y hy g hg
    have hconj :
        σ * g * σ⁻¹ ∈ G :=
      conj_mem_of_mem_of_normal_subgroupOf
        (le_outsideStab G) hGNormal hg hσU
    change (y.rightAct g).rightAct σ⁻¹ ∈ α.source
    have hy' : y.rightAct σ⁻¹ ∈ α.source := hy
    have hmem : (y.rightAct σ⁻¹).rightAct (σ * g * σ⁻¹) ∈ α.source :=
      α.source_invariant _ hy' _ hconj
    have hEq :
        (y.rightAct g).rightAct σ⁻¹ =
          (y.rightAct σ⁻¹).rightAct (σ * g * σ⁻¹) := by
      rw [← BoolSeq.rightAct_mul, ← BoolSeq.rightAct_mul]
      simp [mul_assoc]
    exact hEq ▸ hmem
  source_transitive := by
    intro y hy z hz
    obtain ⟨g, hgEq⟩ := α.source_transitive (y.rightAct σ⁻¹) hy (z.rightAct σ⁻¹) hz
    have hconjInv :
        σ⁻¹ * (g : Equiv.Perm (Fin n)) * σ ∈ G :=
      conj_mem_of_mem_of_normal_subgroupOf
        (le_outsideStab G) hGNormal g.property ((outsideStab G).inv_mem hσU)
    refine ⟨⟨σ⁻¹ * (g : Equiv.Perm (Fin n)) * σ, hconjInv⟩, ?_⟩
    calc
      z = (z.rightAct σ⁻¹).rightAct σ := by
        rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]
      _ = ((y.rightAct σ⁻¹).rightAct (g : Equiv.Perm (Fin n))).rightAct σ := by
        rw [hgEq]
      _ = y.rightAct ((σ⁻¹ * (g : Equiv.Perm (Fin n))) * σ) := by
        simp [BoolSeq.rightAct_mul]
      _ = y.rightAct (σ⁻¹ * (g : Equiv.Perm (Fin n)) * σ) := by
        rw [mul_assoc]
      _ = y.rightAct ((⟨σ⁻¹ * (g : Equiv.Perm (Fin n)) * σ, hconjInv⟩ : G) :
            Equiv.Perm (Fin n)) := rfl
  equivariant := by
    intro g hg y hy
    have hconj :
        σ * g * σ⁻¹ ∈ G :=
      conj_mem_of_mem_of_normal_subgroupOf
        (le_outsideStab G) hGNormal hg hσU
    change (α.label ((y.rightAct g).rightAct σ⁻¹)).rightAct σ =
      ((α.label (y.rightAct σ⁻¹)).rightAct σ).rightAct g
    have hEq :
        ((y.rightAct g).rightAct σ⁻¹) =
          (y.rightAct σ⁻¹).rightAct (σ * g * σ⁻¹) := by
      rw [← BoolSeq.rightAct_mul, ← BoolSeq.rightAct_mul]
      simp [mul_assoc]
    calc
      (α.label ((y.rightAct g).rightAct σ⁻¹)).rightAct σ
          = (α.label ((y.rightAct σ⁻¹).rightAct (σ * g * σ⁻¹))).rightAct σ := by
              rw [hEq]
      _ = ((α.label (y.rightAct σ⁻¹)).rightAct (σ * g * σ⁻¹)).rightAct σ := by
            rw [α.equivariant _ hconj _ hy]
      _ = (α.label (y.rightAct σ⁻¹)).rightAct (σ * g) := by
            rw [← BoolSeq.rightAct_mul]
            simp [mul_assoc]
      _ = ((α.label (y.rightAct σ⁻¹)).rightAct σ).rightAct g := by
            rw [BoolSeq.rightAct_mul]
  fpf := by
    intro y hy
    have hy' : y.rightAct σ⁻¹ ∈ α.source := hy
    intro hEq
    have hApp := congrArg (fun w => w.rightAct σ⁻¹) hEq
    have hEq' :
        α.label (y.rightAct σ⁻¹) = y.rightAct σ⁻¹ := by
      have hLeft :
          ((α.label (y.rightAct σ⁻¹)).rightAct σ).rightAct σ⁻¹ =
            α.label (y.rightAct σ⁻¹) := by
        rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
      exact hLeft.symm.trans hApp
    exact α.fpf _ hy' hEq'
  active := by
    obtain ⟨x, hx, hActive⟩ := α.active
    refine ⟨x.rightAct σ, ?_, ?_⟩
    · show (x.rightAct σ).rightAct σ⁻¹ ∈ α.source
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
      exact hx
    · show (α.label ((x.rightAct σ).rightAct σ⁻¹)).rightAct σ ∉ fullyFixed G
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
      exact outside_rightAct_not_fullyFixed hσU hActive

theorem mem_labelGraph_transportActiveLabel_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    {σ : Equiv.Perm (Fin n)}
    (hσU : σ ∈ outsideStab G)
    (hGNormal : (G.subgroupOf (outsideStab G)).Normal)
    {q : BoolSeq n × BoolSeq n} :
    q ∈ labelGraph (transportActiveLabel α σ hσU hGNormal) ↔
      ∃ p ∈ labelGraph α, q = pairRightAct p σ := by
  constructor
  · intro hq
    refine ⟨(q.1.rightAct σ⁻¹, α.label (q.1.rightAct σ⁻¹)), ?_, ?_⟩
    · exact ⟨hq.1, rfl⟩
    · apply Prod.ext
      · rw [pairRightAct]
        rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]
      · exact hq.2
  · rintro ⟨p, hp, rfl⟩
    refine ⟨?_, ?_⟩
    · show ((p.1.rightAct σ).rightAct σ⁻¹) ∈ α.source
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
      exact hp.1
    · change p.2.rightAct σ = (α.label ((p.1.rightAct σ).rightAct σ⁻¹)).rightAct σ
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm, hp.2]

theorem mem_transportActiveLabelStab_of_conj_mem_activeLabelStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    {σ τ : Equiv.Perm (Fin n)}
    (hσU : σ ∈ outsideStab G)
    (hτU : τ ∈ outsideStab G)
    (hGNormal : (G.subgroupOf (outsideStab G)).Normal)
    (hConj : σ * τ * σ⁻¹ ∈ activeLabelStab α) :
    τ ∈ activeLabelStab (transportActiveLabel α σ hσU hGNormal) := by
  refine ⟨hτU, ?_, ?_⟩
  · intro q hq
    rcases (mem_labelGraph_transportActiveLabel_iff α hσU hGNormal).1 hq with
      ⟨p, hp, rfl⟩
    have hPres :
        pairRightAct p (σ * τ * σ⁻¹) ∈ labelGraph α :=
      hConj.2.1 p hp
    refine (mem_labelGraph_transportActiveLabel_iff α hσU hGNormal).2 ?_
    refine ⟨pairRightAct p (σ * τ * σ⁻¹), hPres, ?_⟩
    ext <;> simp [pairRightAct, BoolSeq.rightAct_mul, mul_assoc]
  · intro q hq
    rcases (mem_labelGraph_transportActiveLabel_iff α hσU hGNormal).1 hq with
      ⟨p, hp, rfl⟩
    have hPres :
        pairRightAct p ((σ * τ * σ⁻¹)⁻¹) ∈ labelGraph α := by
      simpa [mul_assoc] using hConj.2.2 p hp
    refine (mem_labelGraph_transportActiveLabel_iff α hσU hGNormal).2 ?_
    refine ⟨pairRightAct p ((σ * τ * σ⁻¹)⁻¹), hPres, ?_⟩
    ext <;> simp [pairRightAct, BoolSeq.rightAct_mul, mul_assoc]

theorem conj_mem_activeLabelStab_of_mem_transportActiveLabelStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    {σ τ : Equiv.Perm (Fin n)}
    (hσU : σ ∈ outsideStab G)
    (hGNormal : (G.subgroupOf (outsideStab G)).Normal)
    (hτ :
      τ ∈ activeLabelStab (transportActiveLabel α σ hσU hGNormal)) :
    σ * τ * σ⁻¹ ∈ activeLabelStab α := by
  refine ⟨?_, ?_, ?_⟩
  · exact (outsideStab G).mul_mem
      ((outsideStab G).mul_mem hσU hτ.1)
      ((outsideStab G).inv_mem hσU)
  · intro p hp
    have hq :
        pairRightAct p σ ∈ labelGraph (transportActiveLabel α σ hσU hGNormal) :=
      (mem_labelGraph_transportActiveLabel_iff α hσU hGNormal).2 ⟨p, hp, rfl⟩
    have hq' :=
      hτ.2.1 (pairRightAct p σ) hq
    rcases (mem_labelGraph_transportActiveLabel_iff α hσU hGNormal).1 hq' with
      ⟨r, hr, hEq⟩
    have hEq' : pairRightAct p (σ * τ * σ⁻¹) = r := by
      apply Prod.ext
      · have hFirst := congrArg Prod.fst hEq
        have hFirst' := congrArg (fun y => y.rightAct σ⁻¹) hFirst
        have hLeft :
            ((p.1.rightAct σ).rightAct τ).rightAct σ⁻¹ =
              p.1.rightAct (σ * τ * σ⁻¹) := by
          rw [← BoolSeq.rightAct_mul, ← BoolSeq.rightAct_mul]
          rw [mul_assoc]
        have hRight :
            (r.1.rightAct σ).rightAct σ⁻¹ = r.1 := by
          rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
        exact hLeft.symm.trans (hFirst'.trans hRight)
      · have hSecond := congrArg Prod.snd hEq
        have hSecond' := congrArg (fun y => y.rightAct σ⁻¹) hSecond
        have hLeft :
            ((p.2.rightAct σ).rightAct τ).rightAct σ⁻¹ =
              p.2.rightAct (σ * τ * σ⁻¹) := by
          rw [← BoolSeq.rightAct_mul, ← BoolSeq.rightAct_mul]
          rw [mul_assoc]
        have hRight :
            (r.2.rightAct σ).rightAct σ⁻¹ = r.2 := by
          rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
        exact hLeft.symm.trans (hSecond'.trans hRight)
    change pairRightAct p (σ * τ * σ⁻¹) ∈ labelGraph α
    rw [hEq']
    exact hr
  · intro p hp
    have hq :
        pairRightAct p σ ∈ labelGraph (transportActiveLabel α σ hσU hGNormal) :=
      (mem_labelGraph_transportActiveLabel_iff α hσU hGNormal).2 ⟨p, hp, rfl⟩
    have hq' :=
      hτ.2.2 (pairRightAct p σ) hq
    rcases (mem_labelGraph_transportActiveLabel_iff α hσU hGNormal).1 hq' with
      ⟨r, hr, hEq⟩
    have hEq' : pairRightAct p ((σ * τ * σ⁻¹)⁻¹) = r := by
      apply Prod.ext
      · have hFirst := congrArg Prod.fst hEq
        have hFirst' := congrArg (fun y => y.rightAct σ⁻¹) hFirst
        have hLeft :
            ((p.1.rightAct σ).rightAct τ⁻¹).rightAct σ⁻¹ =
              p.1.rightAct ((σ * τ * σ⁻¹)⁻¹) := by
          rw [← BoolSeq.rightAct_mul, ← BoolSeq.rightAct_mul]
          simp [mul_assoc]
        have hRight :
            (r.1.rightAct σ).rightAct σ⁻¹ = r.1 := by
          rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
        exact hLeft.symm.trans (hFirst'.trans hRight)
      · have hSecond := congrArg Prod.snd hEq
        have hSecond' := congrArg (fun y => y.rightAct σ⁻¹) hSecond
        have hLeft :
            ((p.2.rightAct σ).rightAct τ⁻¹).rightAct σ⁻¹ =
              p.2.rightAct ((σ * τ * σ⁻¹)⁻¹) := by
          rw [← BoolSeq.rightAct_mul, ← BoolSeq.rightAct_mul]
          simp [mul_assoc]
        have hRight :
            (r.2.rightAct σ).rightAct σ⁻¹ = r.2 := by
          rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
        exact hLeft.symm.trans (hSecond'.trans hRight)
    change pairRightAct p ((σ * τ * σ⁻¹)⁻¹) ∈ labelGraph α
    rw [hEq']
    exact hr

theorem activeLabelStab_transportActiveLabel_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    {σ : Equiv.Perm (Fin n)}
    (hσU : σ ∈ outsideStab G)
    (hGNormal : (G.subgroupOf (outsideStab G)).Normal)
    (hαNormal :
      (activeLabelStab α).subgroupOf (outsideStab G) |>.Normal) :
    activeLabelStab (transportActiveLabel α σ hσU hGNormal) =
      activeLabelStab α := by
  ext τ
  constructor
  · intro hτ
    have hConj :
        σ * τ * σ⁻¹ ∈ activeLabelStab α :=
      conj_mem_activeLabelStab_of_mem_transportActiveLabelStab
        α hσU hGNormal hτ
    exact mem_of_conj_mem_of_normal_subgroupOf
      (activeLabelStab_le_outsideStab α) hαNormal hσU hConj
  · intro hτ
    have hτU : τ ∈ outsideStab G :=
      activeLabelStab_le_outsideStab α hτ
    have hConj :
        σ * τ * σ⁻¹ ∈ activeLabelStab α :=
      conj_mem_of_mem_of_normal_subgroupOf
        (activeLabelStab_le_outsideStab α) hαNormal hτ hσU
    exact mem_transportActiveLabelStab_of_conj_mem_activeLabelStab
      α hσU hτU hGNormal hConj

theorem labelGraph_eq_of_source_eq_and_label_eq_at_point
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFPFLabel G)
    (hSource : α.source = β.source)
    {x : BoolSeq n} (hx : x ∈ α.source)
    (hLabel : α.label x = β.label x) :
    labelGraph α = labelGraph β := by
  have hxβ : x ∈ β.source := by simpa [hSource] using hx
  have hLabelAll : ∀ y ∈ α.source, α.label y = β.label y := by
    intro y hy
    obtain ⟨g, hgEq⟩ := α.source_transitive x hx y hy
    have hyβ : y ∈ β.source := by simpa [hSource] using hy
    calc
      α.label y = α.label (x.rightAct (g : Equiv.Perm (Fin n))) := by rw [hgEq]
      _ = (α.label x).rightAct (g : Equiv.Perm (Fin n)) :=
        α.equivariant g g.property x hx
      _ = (β.label x).rightAct (g : Equiv.Perm (Fin n)) := by rw [hLabel]
      _ = β.label (x.rightAct (g : Equiv.Perm (Fin n))) := by
        symm
        exact β.equivariant g g.property x hxβ
      _ = β.label y := by rw [hgEq]
  ext p
  constructor
  · rintro ⟨hpSource, hpLabel⟩
    have hpSource' : p.1 ∈ β.source := by simpa [hSource] using hpSource
    refine ⟨hpSource', ?_⟩
    calc
      p.2 = α.label p.1 := hpLabel
      _ = β.label p.1 := hLabelAll _ hpSource
  · rintro ⟨hpSource, hpLabel⟩
    have hpSource' : p.1 ∈ α.source := by simpa [hSource] using hpSource
    refine ⟨hpSource', ?_⟩
    calc
      p.2 = β.label p.1 := hpLabel
      _ = α.label p.1 := (hLabelAll _ hpSource').symm

theorem activeLabelStab_eq_of_source_eq_and_label_eq_at_point
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFPFLabel G)
    (hSource : α.source = β.source)
    {x : BoolSeq n} (hx : x ∈ α.source)
    (hLabel : α.label x = β.label x) :
    activeLabelStab α = activeLabelStab β := by
  unfold activeLabelStab
  rw [labelGraph_eq_of_source_eq_and_label_eq_at_point α β hSource hx hLabel]

theorem labelGraph_disjoint_pairSaturation_of_ne_activeLabelStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : HeightTwoOutside G)
    (α β : ActiveFPFLabel G)
    (hStabNe : activeLabelStab α ≠ activeLabelStab β) :
    Disjoint (labelGraph β)
      (pairSaturation (outsideStab G) (labelGraph α)) := by
  rw [Set.disjoint_left]
  intro q hqβ hqSat
  obtain ⟨p, hp, σ, hσU, hqEq⟩ := hqSat
  subst hqEq
  have hGNormal :
      (G.subgroupOf (outsideStab G)).Normal :=
    h.normal_subgroupOf_outside G le_rfl (le_outsideStab G)
  have hαNormal :
      (activeLabelStab α).subgroupOf (outsideStab G) |>.Normal :=
    h.normal_subgroupOf_outside
      (activeLabelStab α)
      (le_activeLabelStab α)
      (activeLabelStab_le_outsideStab α)
  have hqTransport :
      pairRightAct p σ ∈
        labelGraph (transportActiveLabel α σ hσU hGNormal) :=
    (mem_labelGraph_transportActiveLabel_iff α hσU hGNormal).2 ⟨p, hp, rfl⟩
  have hSource :
      β.source =
        (transportActiveLabel α σ hσU hGNormal).source :=
    activeFPFLabel_source_eq_of_mem_mem
      β (transportActiveLabel α σ hσU hGNormal)
      hqβ.1 hqTransport.1
  have hPoint :
      β.label (pairRightAct p σ).1 =
        (transportActiveLabel α σ hσU hGNormal).label (pairRightAct p σ).1 := by
    rw [← hqβ.2, ← hqTransport.2]
  have hStabEqTransport :
      activeLabelStab β =
        activeLabelStab (transportActiveLabel α σ hσU hGNormal) :=
    activeLabelStab_eq_of_source_eq_and_label_eq_at_point
      β (transportActiveLabel α σ hσU hGNormal)
      hSource hqβ.1 hPoint
  have hTransportEq :
      activeLabelStab (transportActiveLabel α σ hσU hGNormal) =
        activeLabelStab α :=
    activeLabelStab_transportActiveLabel_eq
      α hσU hGNormal hαNormal
  exact hStabNe (hStabEqTransport.trans hTransportEq).symm

theorem pair_label_component_separation_left
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : HeightTwoOutside G)
    (α β : ActiveFPFLabel G)
    (hStabNe : activeLabelStab α ≠ activeLabelStab β) :
    residualGraphOf [α, β] ∩
      pairSaturation (outsideStab G) (labelGraph α) =
        labelGraph α := by
  ext q
  constructor
  · rintro ⟨hqRes, hqSat⟩
    have hqOut : q.2 ∉ fullyFixed G :=
      pairSaturation_labelGraph_target_outside α hqSat
    rcases hqRes with hqSel | hqZero
    · rcases hqSel with ⟨γ, hγ, hqγ⟩
      have hγ' : γ = α ∨ γ = β := by simpa using hγ
      cases hγ' with
      | inl hγα =>
          simpa [hγα] using hqγ
      | inr hγβ =>
          have hDisj :=
            labelGraph_disjoint_pairSaturation_of_ne_activeLabelStab
              h α β hStabNe
          exact False.elim ((Set.disjoint_left.mp hDisj) (by simpa [hγβ] using hqγ) hqSat)
    · have hqF : q.2 ∈ fullyFixed G := by
        rw [hqZero.2.2]
        exact zero_in_fullyFixed G
      exact False.elim (hqOut hqF)
  · intro hq
    refine ⟨Or.inl ⟨α, by simp, hq⟩, ?_⟩
    exact ⟨q, hq, 1, (outsideStab G).one_mem, by
      simp [pairRightAct, BoolSeq.rightAct_one_perm]⟩

theorem pair_label_component_separation_right
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : HeightTwoOutside G)
    (α β : ActiveFPFLabel G)
    (hStabNe : activeLabelStab α ≠ activeLabelStab β) :
    residualGraphOf [α, β] ∩
      pairSaturation (outsideStab G) (labelGraph β) =
        labelGraph β := by
  ext q
  constructor
  · rintro ⟨hqRes, hqSat⟩
    have hqOut : q.2 ∉ fullyFixed G :=
      pairSaturation_labelGraph_target_outside β hqSat
    rcases hqRes with hqSel | hqZero
    · rcases hqSel with ⟨γ, hγ, hqγ⟩
      have hγ' : γ = α ∨ γ = β := by simpa using hγ
      cases hγ' with
      | inl hγα =>
          have hDisj :=
            labelGraph_disjoint_pairSaturation_of_ne_activeLabelStab
              h β α hStabNe.symm
          exact False.elim ((Set.disjoint_left.mp hDisj) (by simpa [hγα] using hqγ) hqSat)
      | inr hγβ =>
          simpa [hγβ] using hqγ
    · have hqF : q.2 ∈ fullyFixed G := by
        rw [hqZero.2.2]
        exact zero_in_fullyFixed G
      exact False.elim (hqOut hqF)
  · intro hq
    refine ⟨Or.inl ⟨β, by simp, hq⟩, ?_⟩
    exact ⟨q, hq, 1, (outsideStab G).one_mem, by
      simp [pairRightAct, BoolSeq.rightAct_one_perm]⟩

theorem pairSaturation_zeroBackground_target_zero
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    {q : BoolSeq n × BoolSeq n}
    (hq : q ∈ pairSaturation (outsideStab G) (zeroBackground labels)) :
    q.2 = BoolSeq.zero := by
  rcases hq with ⟨p, hp, σ, hσU, rfl⟩
  change p.2.rightAct σ = BoolSeq.zero
  rw [hp.2.2, zero_rightAct_eq_zero_of_mem_outsideStab hσU]

theorem pair_zero_component_separation
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFPFLabel G) :
    residualGraphOf [α, β] ∩
      pairSaturation (outsideStab G) (zeroBackground [α, β]) =
        zeroBackground [α, β] := by
  ext q
  constructor
  · rintro ⟨hqRes, hqSat⟩
    have hqZero :
        q.2 = BoolSeq.zero :=
      pairSaturation_zeroBackground_target_zero [α, β] hqSat
    rcases hqRes with hqSel | hqZeroBg
    · have hqOut : q.2 ∉ fullyFixed G :=
        selected_targets_outside_F (labels := [α, β]) hqSel
      have hqF : q.2 ∈ fullyFixed G := by
        rw [hqZero]
        exact zero_in_fullyFixed G
      exact False.elim (hqOut hqF)
    · exact hqZeroBg
  · intro hqZeroBg
    refine ⟨Or.inr hqZeroBg, ?_⟩
    exact ⟨q, hqZeroBg, 1, (outsideStab G).one_mem, by
      simp [pairRightAct, BoolSeq.rightAct_one_perm]⟩

theorem pair_unionGraphSeparation_of_distinct_activeLabelStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : HeightTwoOutside G)
    (α β : ActiveFPFLabel G)
    (hStabNe : activeLabelStab α ≠ activeLabelStab β) :
    UnionGraphSeparation [α, β] := by
  refine ⟨?_, pair_zero_component_separation α β⟩
  intro γ hγ
  have hγ' : γ = α ∨ γ = β := by simpa using hγ
  cases hγ' with
  | inl hγα =>
      simpa [hγα] using pair_label_component_separation_left h α β hStabNe
  | inr hγβ =>
      simpa [hγβ] using pair_label_component_separation_right h α β hStabNe

theorem sourcePairwiseDisjoint_pair_of_source_ne
    {G : Subgroup (Equiv.Perm (Fin n))}
    {α β : ActiveFPFLabel G}
    (hSourceNe : α.source ≠ β.source) :
    sourcePairwiseDisjoint [α, β] := by
  intro γ hγ δ hδ hγδ
  have hγ' : γ = α ∨ γ = β := by simpa using hγ
  have hδ' : δ = α ∨ δ = β := by simpa using hδ
  cases hγ' with
  | inl hγα =>
      cases hδ' with
      | inl hδα =>
          exact False.elim (hγδ (hγα.trans hδα.symm))
      | inr hδβ =>
          exact (activeFPFLabel_source_disjoint_or_eq α β).elim
            (fun hDisj => by simpa [hγα, hδβ] using hDisj)
            (fun hEq => False.elim (hSourceNe hEq))
  | inr hγβ =>
      cases hδ' with
      | inl hδα =>
          exact (activeFPFLabel_source_disjoint_or_eq β α).elim
            (fun hDisj => by simpa [hγβ, hδα] using hDisj)
            (fun hEq => False.elim (hSourceNe hEq.symm))
      | inr hδβ =>
          exact False.elim (hγδ (hγβ.trans hδβ.symm))

theorem listNamedMeet_pair_eq_inf
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFPFLabel G) :
    listNamedMeet [α, β] = activeLabelStab α ⊓ activeLabelStab β := by
  apply le_antisymm
  · intro σ hσ
    rw [Subgroup.mem_inf]
    constructor
    · rw [listNamedMeet, Subgroup.mem_iInf] at hσ
      exact hσ ⟨α, by simp⟩
    · rw [listNamedMeet, Subgroup.mem_iInf] at hσ
      exact hσ ⟨β, by simp⟩
  · intro σ hσ
    rw [Subgroup.mem_inf] at hσ
    rw [listNamedMeet, Subgroup.mem_iInf]
    rintro ⟨γ, hγ⟩
    have hγ' : γ = α ∨ γ = β := by simpa using hγ
    cases hγ' with
    | inl hγα =>
        simpa [hγα] using hσ.1
    | inr hγβ =>
        simpa [hγβ] using hσ.2

theorem recoverable_of_singleton_activeLabelStab_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {α : ActiveFPFLabel G}
    (hExact : activeLabelStab α = G) :
    RecoverableActiveBaseSelection G := by
  have hMeet : listNamedMeet [α] = G := by
    rw [listNamedMeet_singleton_eq_activeLabelStab α, hExact]
  exact recoverable_of_unionGraphSeparation
    [α]
    (by simp)
    (singleton_sourcePairwiseDisjoint α)
    (singleton_unionGraphSeparation α)
    hMeet

theorem recoverable_of_distinct_source_pair
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : HeightTwoOutside G)
    {α β : ActiveFPFLabel G}
    (hStabNe : activeLabelStab α ≠ activeLabelStab β)
    (hInf : activeLabelStab α ⊓ activeLabelStab β = G)
    (hSourceNe : α.source ≠ β.source) :
    RecoverableActiveBaseSelection G := by
  have hSep : UnionGraphSeparation [α, β] :=
    pair_unionGraphSeparation_of_distinct_activeLabelStab h α β hStabNe
  have hDisj : sourcePairwiseDisjoint [α, β] :=
    sourcePairwiseDisjoint_pair_of_source_ne hSourceNe
  have hMeet : listNamedMeet [α, β] = G := by
    rw [listNamedMeet_pair_eq_inf α β, hInf]
  exact recoverable_of_unionGraphSeparation
    [α, β]
    (by simp)
    hDisj
    hSep
    hMeet

/-- Conditional height-two recoverability.  The only remaining caller-side
condition beyond `HeightTwoOutside` and `KActExact` is an explicit promise that
the extracted pair of strict intermediate labels really comes from distinct
source orbits; once that is supplied, the pair branch closes by the uncoloured
union separation theorem above. -/
theorem recoverable_of_kActExact_of_heightTwoOutside
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : HeightTwoOutside G)
    (hK : KActExact G)
    (hPairSourceNe :
      ∀ {α β : ActiveFPFLabel G},
        G < activeLabelStab α →
        activeLabelStab α < outsideStab G →
        G < activeLabelStab β →
        activeLabelStab β < outsideStab G →
        activeLabelStab α ≠ activeLabelStab β →
        activeLabelStab α ⊓ activeLabelStab β = G →
        α.source ≠ β.source) :
    RecoverableActiveBaseSelection G := by
  rcases exists_singleton_or_distinct_pair_of_kActExact_of_heightTwoOutside h hK with
    hSingle | ⟨α, β, hα, hαU, hβ, hβU, hStabNe, _hLabelsNe, hInf⟩
  · obtain ⟨α, hαEq⟩ := hSingle
    exact recoverable_of_singleton_activeLabelStab_eq hαEq
  · exact recoverable_of_distinct_source_pair
      h hStabNe hInf
      (hPairSourceNe hα hαU hβ hβU hStabNe hInf)

end PermGroupBoolean.Q2fpf
