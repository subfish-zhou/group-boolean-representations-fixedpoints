import PermGroupBoolean.Next.OrbitSwap
import PermGroupBoolean.Next.NinePalette
import Mathlib.Data.Fintype.Option

namespace LayerRepair
open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open Triple

variable {n k : ℕ}

def graph (t : BoolSeq n → BoolSeq n) (A : RankSource n k) : Triple n :=
  (A.val, t A.val, t A.val.complement)

theorem graph_related_of_sourceClass_eq (t : BoolSeq n → BoolSeq n)
    {A B : RankSource n k}
    (h : sourceClass (Sym t) k A = sourceClass (Sym t) k B) :
    Related (graph t A) (graph t B) := by
  obtain ⟨σ, hσ, hAB⟩ := (sourceClass_eq_iff _ _ _ _).mp h
  refine ⟨σ, Prod.ext hAB (Prod.ext ?_ ?_)⟩
  · change (t A.val).rightAct σ = t B.val
    rw [← hAB]
    exact (hσ A.val).symm
  · change (t A.val.complement).rightAct σ = t B.val.complement
    rw [← hAB, PairPaths.complement_act]
    exact (hσ A.val.complement).symm

noncomputable def target (A b : BoolSeq n) (s : NinePalette.Slot) : Triple n :=
  (A, NinePalette.enc A b s)

theorem target_safe (A b : BoolSeq n) (h0 : A ≠ BoolSeq.zero)
    (h1 : A ≠ BoolSeq.one) (s : NinePalette.Slot) : Safe (target A b s) :=
  NinePalette.enc_nonzero A b h0 h1 s

theorem target_separates (A b : BoolSeq n) (h0 : A ≠ BoolSeq.zero)
    (h1 : A ≠ BoolSeq.one) {s r : NinePalette.Slot}
    (h : Related (target A b s) (target A b r)) : s = r := by
  obtain ⟨σ, hσ⟩ := h
  exact NinePalette.enc_separates A b h0 h1 s r σ
    (congrArg Prod.fst hσ)
    (congrArg (fun z : Triple n => z.2.1) hσ)
    (congrArg (fun z : Triple n => z.2.2) hσ)

theorem option_slot_card : Fintype.card (Option NinePalette.Slot) = 10 := by
  simp [NinePalette.Slot, Fintype.card_prod]

/-- The extra `none` orbit is the bad source, disjoint from all nine safe targets. -/
theorem occupied_palette_injection (t : BoolSeq n → BoolSeq n)
    (A0 : RankSource n k) (hbad : ¬ Safe (graph t A0))
    (b : BoolSeq n) (h0 : A0.val ≠ BoolSeq.zero) (h1 : A0.val ≠ BoolSeq.one)
    (hocc : ∀ s : NinePalette.Slot, ∃ A : RankSource n k,
      Related (target A0.val b s) (graph t A)) :
    ∃ f : Option NinePalette.Slot → SourceOrbit (Sym t) k, Function.Injective f := by
  classical
  choose roots hroots using hocc
  let f : Option NinePalette.Slot → SourceOrbit (Sym t) k :=
    fun o => match o with
      | none => sourceClass (Sym t) k A0
      | some s => sourceClass (Sym t) k (roots s)
  have hne (s : NinePalette.Slot) :
      sourceClass (Sym t) k A0 ≠ sourceClass (Sym t) k (roots s) := by
    intro h
    have hsafe : Safe (graph t (roots s)) :=
      (safe_of_related (hroots s)).mp (target_safe _ _ h0 h1 s)
    exact hbad ((safe_of_related (graph_related_of_sourceClass_eq t h)).mpr hsafe)
  have hinj : Function.Injective f := by
    intro o p h
    cases o with
    | none =>
      cases p with
      | none => rfl
      | some s => exact False.elim (hne s h)
    | some s =>
      cases p with
      | none => exact False.elim (hne s h.symm)
      | some r =>
        have hsr := related_trans (hroots s)
          (related_trans (graph_related_of_sourceClass_eq t h) (related_symm (hroots r)))
        exact congrArg some (target_separates _ _ h0 h1 hsr)
  exact ⟨f, hinj⟩

theorem ten_source_orbits_of_occupied_palette (t : BoolSeq n → BoolSeq n)
    (A0 : RankSource n k) (hbad : ¬ Safe (graph t A0))
    (b : BoolSeq n) (h0 : A0.val ≠ BoolSeq.zero) (h1 : A0.val ≠ BoolSeq.one)
    (hocc : ∀ s : NinePalette.Slot, ∃ A : RankSource n k,
      Related (target A0.val b s) (graph t A)) :
    10 ≤ Fintype.card (SourceOrbit (Sym t) k) := by
  obtain ⟨f, hf⟩ := occupied_palette_injection t A0 hbad b h0 h1 hocc
  have hcard := Fintype.card_le_of_injective f hf
  rwa [option_slot_card] at hcard

/-- Freshness follows from the source-orbit bound; it is not an additional input. -/
theorem exists_fresh_palette (t : BoolSeq n → BoolSeq n)
    (hbound : Fintype.card (SourceOrbit (Sym t) k) ≤ 9)
    (A0 : RankSource n k) (hbad : ¬ Safe (graph t A0))
    (b : BoolSeq n) (h0 : A0.val ≠ BoolSeq.zero) (h1 : A0.val ≠ BoolSeq.one) :
    ∃ s : NinePalette.Slot, ∀ A : RankSource n k,
      ¬ Related (target A0.val b s) (graph t A) := by
  classical
  by_contra hfresh
  have hocc : ∀ s : NinePalette.Slot, ∃ A : RankSource n k,
      Related (target A0.val b s) (graph t A) := by
    simpa only [not_exists, not_forall, not_not] using hfresh
  have hcard := ten_source_orbits_of_occupied_palette t A0 hbad b h0 h1 hocc
  omega

noncomputable def badPayload (z : Triple n) : BoolSeq n := by
  classical
  exact if z.2.1 = BoolSeq.zero then z.2.2 else z.2.1

theorem badPayload_stabilizer (z : Triple n) (hbad : ¬ Safe z) :
    SameStabilizer z (z.1, BoolSeq.zero, badPayload z) := by
  classical
  intro σ
  by_cases ha : z.2.1 = BoolSeq.zero
  · simp [act, Prod.ext_iff, badPayload, ha]
  · have hb : z.2.2 = BoolSeq.zero := by
      by_contra hb
      exact hbad ⟨ha, hb⟩
    simp [act, Prod.ext_iff, badPayload, ha, hb]

theorem target_stabilizer (A b : BoolSeq n) (s : NinePalette.Slot) :
    SameStabilizer (A, BoolSeq.zero, b) (target A b s) := by
  intro σ
  simpa only [act, target, Prod.ext_iff] using
    (NinePalette.enc_rooted_stabilizer A b s σ).symm

theorem source_ne_one (hklt : k < n) (A : RankSource n k) :
    A.val ≠ BoolSeq.one := by
  intro h
  have hc : A.val.complement = BoolSeq.zero := by
    rw [h]
    rfl
  have hz := (lambda_card_eq_zero_iff A.val.complement).mpr hc
  rw [lambda_card_complement, A.property] at hz
  omega

/-- An actual safe, unused triple with the same root and exactly the same stabilizer. -/
theorem exists_safe_fresh (t : BoolSeq n → BoolSeq n)
    (hkpos : 0 < k) (hklt : k < n)
    (hbound : Fintype.card (SourceOrbit (Sym t) k) ≤ 9)
    (A0 : RankSource n k) (hbad : ¬ Safe (graph t A0)) :
    ∃ y : Triple n, y.1 = A0.val ∧ Safe y ∧
      SameStabilizer (graph t A0) y ∧
      (∀ A : RankSource n k, ¬ Related y (graph t A)) := by
  let b := badPayload (graph t A0)
  have h0 := PairPaths.source_ne_zero hkpos A0.property
  have h1 := source_ne_one hklt A0
  obtain ⟨s, hs⟩ := exists_fresh_palette t hbound A0 hbad b h0 h1
  refine ⟨target A0.val b s, rfl, target_safe _ _ h0 h1 s, ?_, hs⟩
  intro σ
  exact (badPayload_stabilizer (graph t A0) hbad σ).trans
    (target_stabilizer A0.val b s σ)

end LayerRepair
