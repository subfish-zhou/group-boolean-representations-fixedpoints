import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2Small

/-!
# An omitted recognizable actual two-point-block profile
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq

variable {n : Nat}

/-- The actual bounded profile indices in the recognizable six-singleton slice. -/
def RecognizableProfileIndex (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) :=
  {t : ProfileIndex G himp //
    (t.1 : Nat) + (t.2.1 : Nat) + (t.2.2 : Nat) = blockCount G himp ∧
    0 < (t.1 : Nat) ∧ 0 < (t.2.2 : Nat) ∧
    (t.2.1 : Nat) ∈ recognizableSingletonCounts}

noncomputable instance recognizableProfileIndexFintype
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Fintype (RecognizableProfileIndex G himp) := by
  classical
  exact Fintype.ofInjective Subtype.val Subtype.val_injective

/-- All bounded positive nondegenerate triples at block count `s`.  This is a
purely arithmetic finite type; at the actual block count its values are actual
`ProfileIndex` values. -/
def PositiveNondegenerateProfileIndex (s : Nat) :=
  {t : Fin (s + 1) × Fin (s + 1) × Fin (s + 1) //
    (t.1 : Nat) + (t.2.1 : Nat) + (t.2.2 : Nat) = s ∧
    0 < (t.1 : Nat) ∧ 0 < (t.2.2 : Nat) ∧
    4 * (t.1 : Nat) * (t.2.2 : Nat) ≠ (t.2.1 : Nat) * ((t.2.1 : Nat) - 1)}

set_option maxSynthPendingDepth 10 in
instance (s : Nat) : Fintype (PositiveNondegenerateProfileIndex s) := by
  unfold PositiveNondegenerateProfileIndex
  infer_instance

/-- The family of all actual positive nondegenerate profile indices. -/
abbrev AllPositiveNondegenerateProfiles
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :=
  PositiveNondegenerateProfileIndex (blockCount G himp)

/-- Every member of the old six-singleton slice belongs to the full positive
nondegenerate family. -/
def recognizableProfileIndexToAllPositiveNondegenerate
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    RecognizableProfileIndex G himp → AllPositiveNondegenerateProfiles G himp :=
  fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1,
    recognizableSingletonCounts_nondegenerate t.2.2.1 t.2.2.2.1 t.2.2.2.2⟩

theorem recognizableProfileIndexToAllPositiveNondegenerate_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Function.Injective (recognizableProfileIndexToAllPositiveNondegenerate G himp) := by
  intro x y hxy
  apply Subtype.ext
  have h := congrArg (fun z : AllPositiveNondegenerateProfiles G himp => z.1) hxy
  simpa [recognizableProfileIndexToAllPositiveNondegenerate] using h

/-- One of the six displayed singleton-block counts. -/
abbrev RecognizableSingletonCount :=
  {b : Nat // b ∈ recognizableSingletonCounts}

noncomputable instance : Fintype RecognizableSingletonCount := by
  classical
  exact Fintype.subtype recognizableSingletonCounts (fun _ => Iff.rfl)

/-- Parameters for the six recognizable slices: the singleton count and the
zero-block count minus one. -/
def RecognizableProfileParameter (s : Nat) :=
  (b : RecognizableSingletonCount) × Fin (s - b.1 - 1)

noncomputable instance (s : Nat) : Fintype (RecognizableProfileParameter s) := by
  classical
  unfold RecognizableProfileParameter
  infer_instance

private noncomputable def recognizableProfileIndexEquivParameter
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : 18 ≤ blockCount G himp) :
    RecognizableProfileIndex G himp ≃
      RecognizableProfileParameter (blockCount G himp) where
  toFun t := by
    let a := t.1.1.1
    let b := t.1.2.1.1
    let c := t.1.2.2.1
    have hsplit : a + b + c = blockCount G himp := t.2.1
    have ha : 0 < a := t.2.2.1
    have hc : 0 < c := t.2.2.2.1
    have hab : a < blockCount G himp - b := by omega
    have hk : a - 1 < blockCount G himp - b - 1 := by omega
    exact ⟨⟨b, t.2.2.2.2⟩, ⟨a - 1, hk⟩⟩
  invFun p := by
    let s := blockCount G himp
    let b := p.1.1
    let a := p.2.1 + 1
    let c := s - b - a
    have hbmem : b ∈ recognizableSingletonCounts := p.1.2
    have hb : b ≤ 10 := by
      rw [mem_recognizableSingletonCounts_iff] at hbmem
      omega
    have ha : 0 < a := by simp [a]
    have ha_lt : a < s - b := by
      dsimp [a, s, b]
      omega
    have hc : 0 < c := by
      dsimp [c]
      omega
    have hsplit : a + b + c = s := by
      dsimp [c]
      omega
    refine ⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩), ?_⟩
    exact ⟨hsplit, ha, hc, hbmem⟩
  left_inv t := by
    have hsplit := t.2.1
    have ha := t.2.2.1
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      dsimp
      omega
    · apply Prod.ext
      · apply Fin.ext
        rfl
      · apply Fin.ext
        dsimp
        omega
  right_inv p := by
    rcases p with ⟨b, k⟩
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Fin.ext
      dsimp

/-- The recognizable actual profile indices have the advertised symbolic
cardinality; the proof counts the six displayed singleton values. -/
theorem card_RecognizableProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : 18 ≤ blockCount G himp) :
    Fintype.card (RecognizableProfileIndex G himp) =
      recognizableProfileCount (blockCount G himp) := by
  classical
  rw [Fintype.card_congr (recognizableProfileIndexEquivParameter G himp hs)]
  unfold RecognizableProfileParameter
  rw [Fintype.card_sigma]
  rw [show (Finset.univ : Finset RecognizableSingletonCount) =
      {⟨1, by simp [recognizableSingletonCounts]⟩,
       ⟨2, by simp [recognizableSingletonCounts]⟩,
       ⟨3, by simp [recognizableSingletonCounts]⟩,
       ⟨6, by simp [recognizableSingletonCounts]⟩,
       ⟨7, by simp [recognizableSingletonCounts]⟩,
       ⟨10, by simp [recognizableSingletonCounts]⟩} by
    ext b
    simp only [Finset.mem_univ, true_iff]
    simpa [Subtype.ext_iff] using (mem_recognizableSingletonCounts_iff b.1)]
  simp only [Fintype.card_fin]
  simp [recognizableProfileCount, add_assoc]

/-- At least eighteen blocks give more recognizable actual profiles than the
`4s-3` channel budget. -/
theorem four_mul_blockCount_sub_three_lt_card_RecognizableProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : 18 ≤ blockCount G himp) :
    4 * blockCount G himp - 3 <
      Fintype.card (RecognizableProfileIndex G himp) := by
  rw [card_RecognizableProfileIndex G himp hs]
  exact recognizableProfileCount_exceeds_control hs

private def BasicProfileParameter (m s : Nat) :=
  (b : Fin m) × Fin (s - b - 1)

set_option maxSynthPendingDepth 10 in
private noncomputable instance (m s : Nat) :
    Fintype (BasicProfileParameter m s) := by
  unfold BasicProfileParameter
  infer_instance

private def positiveProfileOfCounts (s a b : Nat) (ha : 0 < a)
    (hab : a + b < s)
    (hnd : 4 * a * (s - a - b) ≠ b * (b - 1)) :
    PositiveNondegenerateProfileIndex s := by
  let c := s - a - b
  have hc : 0 < c := by
    dsimp [c]
    omega
  refine ⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩), ?_⟩
  exact ⟨by dsimp [c]; omega, ha, hc, by simpa [c] using hnd⟩

private theorem low_singleton_count_nondegenerate {s a b : Nat} (ha : 0 < a)
    (hc : 0 < s - a - b) (hb : b < 4) :
    4 * a * (s - a - b) ≠ b * (b - 1) := by
  intro hdeg
  by_cases hb1 : b ≤ 1
  · have hsub : b - 1 = 0 := by omega
    rw [hsub, Nat.mul_zero] at hdeg
    have : 0 < 4 * a * (s - a - b) :=
      Nat.mul_pos (Nat.mul_pos (by omega) ha) hc
    omega
  · have hdvd : 4 ∣ b * (b - 1) := by
      refine ⟨a * (s - a - b), ?_⟩
      simpa [Nat.mul_assoc] using hdeg.symm
    by_cases hb2 : b = 2
    · subst b
      norm_num at hdvd
    · have hb3 : b = 3 := by omega
      subst b
      norm_num at hdvd

private def lowSingletonProfileParameterToPositive (s : Nat) :
    BasicProfileParameter 4 s → PositiveNondegenerateProfileIndex s :=
  fun p => by
    let a := p.2.1 + 1
    let b := p.1.1
    have hab : a + b < s := by
      have hk := p.2.2
      dsimp [a, b]
      omega
    apply positiveProfileOfCounts s a b (by simp [a]) hab
    apply low_singleton_count_nondegenerate (by simp [a])
    · omega
    · exact p.1.2

private theorem lowSingletonProfileParameterToPositive_injective (s : Nat) :
    Function.Injective (lowSingletonProfileParameterToPositive s) := by
  rintro ⟨b, k⟩ ⟨b', k'⟩ h
  have hval := congrArg (fun t : PositiveNondegenerateProfileIndex s => t.1) h
  have hbval : b.1 = b'.1 := congrArg (fun t => t.2.1.1) hval
  have hb : b = b' := Fin.ext hbval
  subst b'
  have haval : k.1 + 1 = k'.1 + 1 := by
    simpa [lowSingletonProfileParameterToPositive, positiveProfileOfCounts] using
      congrArg (fun t : PositiveNondegenerateProfileIndex s => t.1.1.1) h
  have hk : k = k' := Fin.ext (by omega)
  subst k'
  rfl

private def WreathProfileParameter (s : Nat) :=
  BasicProfileParameter 4 s ⊕ Unit

private noncomputable instance (s : Nat) :
    Fintype (WreathProfileParameter s) := by
  unfold WreathProfileParameter
  infer_instance

private def wreathProfileParameterToPositive (s : Nat) (hs : 7 ≤ s) :
    WreathProfileParameter s → PositiveNondegenerateProfileIndex s
  | Sum.inl p => lowSingletonProfileParameterToPositive s p
  | Sum.inr _ => positiveProfileOfCounts s 2 4 (by omega) (by omega) (by
      intro h
      norm_num [Nat.mul_assoc] at h
      omega)

private theorem wreathProfileParameterToPositive_injective (s : Nat)
    (hs : 7 ≤ s) :
    Function.Injective (wreathProfileParameterToPositive s hs) := by
  intro p q hpq
  cases p with
  | inl p =>
      cases q with
      | inl q =>
          exact congrArg Sum.inl
            (lowSingletonProfileParameterToPositive_injective s hpq)
      | inr q =>
          have hval := congrArg
            (fun t : PositiveNondegenerateProfileIndex s => t.1.2.1.1) hpq
          dsimp [wreathProfileParameterToPositive,
            lowSingletonProfileParameterToPositive, positiveProfileOfCounts] at hval
          omega
  | inr p =>
      cases q with
      | inl q =>
          have hval := congrArg
            (fun t : PositiveNondegenerateProfileIndex s => t.1.2.1.1) hpq
          dsimp [wreathProfileParameterToPositive,
            lowSingletonProfileParameterToPositive, positiveProfileOfCounts] at hval
          omega
      | inr q =>
          congr

private theorem card_WreathProfileParameter (s : Nat) (hs : 7 ≤ s) :
    Fintype.card (WreathProfileParameter s) = 4 * s - 9 := by
  simp [WreathProfileParameter, BasicProfileParameter, Fintype.card_sigma,
    Fin.sum_univ_succ]
  omega

private def GreedyProfileExtra := Fin 4 ⊕ Fin 2 ⊕ Fin 2

private noncomputable instance : Fintype GreedyProfileExtra := by
  unfold GreedyProfileExtra
  infer_instance

private theorem four_singletons_nondegenerate (s a : Nat) (hs : 9 ≤ s)
    (ha : 0 < a) (hale : a ≤ 4) :
    4 * a * (s - a - 4) ≠ 4 * (4 - 1) := by
  intro hdeg
  have hc : 0 < s - a - 4 := by omega
  have hsum : 5 ≤ a + (s - a - 4) := by omega
  have hmul := Nat.add_sub_one_le_mul (Nat.ne_of_gt ha) (Nat.ne_of_gt hc)
  have hac : a * (s - a - 4) = 3 := by
    norm_num [Nat.mul_assoc] at hdeg
    omega
  omega

private def greedyProfileExtraToPositive (s : Nat) (hs : 9 ≤ s) :
    GreedyProfileExtra → PositiveNondegenerateProfileIndex s
  | Sum.inl k =>
      positiveProfileOfCounts s (k.1 + 1) 4 (by omega) (by omega)
        (four_singletons_nondegenerate s (k.1 + 1) hs (by omega) (by omega))
  | Sum.inr (Sum.inl k) =>
      positiveProfileOfCounts s (k.1 + 2) 5 (by omega) (by omega) (by
        intro hdeg
        have hac : (k.1 + 2) * (s - (k.1 + 2) - 5) = 5 := by
          norm_num [Nat.mul_assoc] at hdeg
          omega
        have hadvd : k.1 + 2 ∣ 5 :=
          ⟨s - (k.1 + 2) - 5, hac.symm⟩
        have hprime := (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hadvd
        omega)
  | Sum.inr (Sum.inr k) =>
      positiveProfileOfCounts s (k.1 + 1) 6 (by omega) (by omega) (by
        intro h
        have hdvd : 4 ∣ 6 * (6 - 1) := by
          refine ⟨(k.1 + 1) * (s - (k.1 + 1) - 6), ?_⟩
          simpa [Nat.mul_assoc] using h.symm
        norm_num at hdvd)

private theorem greedyProfileExtraToPositive_injective (s : Nat) (hs : 9 ≤ s) :
    Function.Injective (greedyProfileExtraToPositive s hs) := by
  intro p q hpq
  unfold GreedyProfileExtra at p q ⊢
  rcases p with p | (p | p) <;> rcases q with q | (q | q)
  all_goals
    have ha := congrArg
      (fun t : PositiveNondegenerateProfileIndex s => t.1.1.1) hpq
    have hb := congrArg
      (fun t : PositiveNondegenerateProfileIndex s => t.1.2.1.1) hpq
    dsimp [greedyProfileExtraToPositive, positiveProfileOfCounts] at ha hb
  all_goals try omega
  all_goals
    congr 2
    apply Fin.ext
    omega

private def GreedyProfileParameter (s : Nat) :=
  BasicProfileParameter 4 s ⊕ GreedyProfileExtra

private noncomputable instance (s : Nat) :
    Fintype (GreedyProfileParameter s) := by
  unfold GreedyProfileParameter
  infer_instance

private def greedyProfileParameterToPositive (s : Nat) (hs : 9 ≤ s) :
    GreedyProfileParameter s → PositiveNondegenerateProfileIndex s
  | Sum.inl p => lowSingletonProfileParameterToPositive s p
  | Sum.inr p => greedyProfileExtraToPositive s hs p

private theorem greedyProfileParameterToPositive_injective (s : Nat)
    (hs : 9 ≤ s) :
    Function.Injective (greedyProfileParameterToPositive s hs) := by
  intro p q hpq
  cases p with
  | inl p =>
      cases q with
      | inl q =>
          exact congrArg Sum.inl
            (lowSingletonProfileParameterToPositive_injective s hpq)
      | inr q =>
          rcases q with q | (q | q)
          all_goals
            have hb := congrArg
              (fun t : PositiveNondegenerateProfileIndex s => t.1.2.1.1) hpq
            dsimp [greedyProfileParameterToPositive,
              lowSingletonProfileParameterToPositive,
              greedyProfileExtraToPositive, positiveProfileOfCounts] at hb
            omega
  | inr p =>
      cases q with
      | inl q =>
          rcases p with p | (p | p)
          all_goals
            have hb := congrArg
              (fun t : PositiveNondegenerateProfileIndex s => t.1.2.1.1) hpq
            dsimp [greedyProfileParameterToPositive,
              lowSingletonProfileParameterToPositive,
              greedyProfileExtraToPositive, positiveProfileOfCounts] at hb
            omega
      | inr q =>
          exact congrArg Sum.inr
            (greedyProfileExtraToPositive_injective s hs hpq)

private theorem card_GreedyProfileParameter (s : Nat) (hs : 9 ≤ s) :
    Fintype.card (GreedyProfileParameter s) = 4 * s - 2 := by
  simp [GreedyProfileParameter, GreedyProfileExtra, BasicProfileParameter,
    Fintype.card_sigma, Fin.sum_univ_succ]
  omega

private theorem small_profile_nondegenerate {s a b : Nat} (hshi : s ≤ 6)
    (ha : 0 < a) (hc : 0 < s - a - b) (hb : b < 5) :
    4 * a * (s - a - b) ≠ b * (b - 1) := by
  intro hdeg
  by_cases hb1 : b ≤ 1
  · have hsub : b - 1 = 0 := by omega
    rw [hsub, Nat.mul_zero] at hdeg
    have : 0 < 4 * a * (s - a - b) :=
      Nat.mul_pos (Nat.mul_pos (by omega) ha) hc
    omega
  · have hdvd : 4 ∣ b * (b - 1) := by
      refine ⟨a * (s - a - b), ?_⟩
      simpa [Nat.mul_assoc] using hdeg.symm
    by_cases hb2 : b = 2
    · subst b
      norm_num at hdvd
    · by_cases hb3 : b = 3
      · subst b
        norm_num at hdvd
      · have hb4 : b = 4 := by omega
        subst b
        have ha1 : a = 1 := by omega
        have hc1 : s - a - 4 = 1 := by omega
        subst a
        norm_num [hc1] at hdeg

private def smallProfileParameterToPositive (s : Nat) (hshi : s ≤ 6) :
    BasicProfileParameter 5 s → PositiveNondegenerateProfileIndex s :=
  fun p => by
    let a := p.2.1 + 1
    let b := p.1.1
    have hab : a + b < s := by
      have hk := p.2.2
      dsimp [a, b]
      omega
    apply positiveProfileOfCounts s a b (by simp [a]) hab
    apply small_profile_nondegenerate hshi (by simp [a])
    · omega
    · exact p.1.2

private theorem smallProfileParameterToPositive_injective (s : Nat)
    (hshi : s ≤ 6) :
    Function.Injective (smallProfileParameterToPositive s hshi) := by
  rintro ⟨b, k⟩ ⟨b', k'⟩ h
  have hval := congrArg (fun t : PositiveNondegenerateProfileIndex s => t.1) h
  have hbval : b.1 = b'.1 := congrArg (fun t => t.2.1.1) hval
  have hb : b = b' := Fin.ext hbval
  subst b'
  have haval : k.1 + 1 = k'.1 + 1 := by
    simpa [smallProfileParameterToPositive, positiveProfileOfCounts] using
      congrArg (fun t : PositiveNondegenerateProfileIndex s => t.1.1.1) h
  have hk : k = k' := Fin.ext (by omega)
  subst k'
  rfl

/-- Up to six blocks, bounded singleton counts parameterize enough positive
nondegenerate profiles for every active small frontier. -/
theorem small_profile_card_lower (s : Nat) (hslo : 3 ≤ s) (hshi : s ≤ 6) :
    (s - 1) + (s - 2) + (s - 3) + (s - 4) + (s - 5) ≤
      Fintype.card (PositiveNondegenerateProfileIndex s) := by
  have hcard :
      Fintype.card (BasicProfileParameter 5 s) =
        (s - 1) + (s - 2) + (s - 3) + (s - 4) + (s - 5) := by
    simp [BasicProfileParameter, Fintype.card_sigma, Fin.sum_univ_succ]
    omega
  rw [← hcard]
  exact Fintype.card_le_of_injective (smallProfileParameterToPositive s hshi)
    (smallProfileParameterToPositive_injective s hshi)

/-- From nine blocks onward, all positive nondegenerate actual profiles exceed
the `4s-3` greedy channel budget. -/
theorem four_mul_blockCount_sub_three_lt_card_AllPositiveNondegenerateProfiles
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : 9 ≤ blockCount G himp) :
    4 * blockCount G himp - 3 <
      Fintype.card (AllPositiveNondegenerateProfiles G himp) := by
  change 4 * blockCount G himp - 3 <
    Fintype.card (PositiveNondegenerateProfileIndex (blockCount G himp))
  calc
    4 * blockCount G himp - 3 <
        Fintype.card (GreedyProfileParameter (blockCount G himp)) := by
      rw [card_GreedyProfileParameter (blockCount G himp) hs]
      omega
    _ ≤ Fintype.card (PositiveNondegenerateProfileIndex (blockCount G himp)) :=
      Fintype.card_le_of_injective
        (greedyProfileParameterToPositive (blockCount G himp) hs)
        (greedyProfileParameterToPositive_injective (blockCount G himp) hs)

/-- From seven blocks onward, the positive nondegenerate family exceeds the
sharper `3s-3` wreath-extension budget. -/
theorem three_mul_blockCount_sub_three_lt_card_AllPositiveNondegenerateProfiles
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : 7 ≤ blockCount G himp) :
    3 * blockCount G himp - 3 <
      Fintype.card (AllPositiveNondegenerateProfiles G himp) := by
  change 3 * blockCount G himp - 3 <
    Fintype.card (PositiveNondegenerateProfileIndex (blockCount G himp))
  calc
    3 * blockCount G himp - 3 <
        Fintype.card (WreathProfileParameter (blockCount G himp)) := by
      rw [card_WreathProfileParameter (blockCount G himp) hs]
      omega
    _ ≤ Fintype.card (PositiveNondegenerateProfileIndex (blockCount G himp)) :=
      Fintype.card_le_of_injective
        (wreathProfileParameterToPositive (blockCount G himp) hs)
        (wreathProfileParameterToPositive_injective (blockCount G himp) hs)

/-- Any family within the greedy budget omits a recognizable actual profile. -/
theorem exists_recognizableProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : 18 ≤ blockCount G himp)
    (S : Finset (ProfileIndex G himp))
    (hS : S.card ≤ 4 * blockCount G himp - 3) :
    ∃ t : RecognizableProfileIndex G himp, t.1 ∉ S := by
  classical
  by_contra h
  push_neg at h
  have hle : Fintype.card (RecognizableProfileIndex G himp) ≤ S.card := by
    let f : RecognizableProfileIndex G himp → S := fun t => ⟨t.1, h t⟩
    simpa using Fintype.card_le_of_injective f (by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z : S => z.1) hxy)
  exact (Nat.not_lt_of_ge (hle.trans hS))
    (four_mul_blockCount_sub_three_lt_card_RecognizableProfileIndex G himp hs)

/-- Any family within the greedy budget omits an actual positive nondegenerate
profile once there are at least nine blocks. -/
theorem exists_allPositiveNondegenerateProfile_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : 9 ≤ blockCount G himp)
    (S : Finset (ProfileIndex G himp))
    (hS : S.card ≤ 4 * blockCount G himp - 3) :
    ∃ t : AllPositiveNondegenerateProfiles G himp, t.1 ∉ S := by
  classical
  by_contra h
  push_neg at h
  have hle : Fintype.card (AllPositiveNondegenerateProfiles G himp) ≤ S.card := by
    let f : AllPositiveNondegenerateProfiles G himp → S := fun t => ⟨t.1, h t⟩
    simpa using Fintype.card_le_of_injective f (by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z : S => z.1) hxy)
  exact (Nat.not_lt_of_ge (hle.trans hS))
    (four_mul_blockCount_sub_three_lt_card_AllPositiveNondegenerateProfiles G himp hs)

/-- Any family within the sharper wreath budget omits an actual positive
nondegenerate profile from seven blocks onward. -/
theorem exists_allPositiveNondegenerateProfile_not_mem_of_three_mul
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : 7 ≤ blockCount G himp)
    (S : Finset (ProfileIndex G himp))
    (hS : S.card ≤ 3 * blockCount G himp - 3) :
    ∃ t : AllPositiveNondegenerateProfiles G himp, t.1 ∉ S := by
  classical
  by_contra h
  push_neg at h
  have hle : Fintype.card (AllPositiveNondegenerateProfiles G himp) ≤ S.card := by
    let f : AllPositiveNondegenerateProfiles G himp → S := fun t => ⟨t.1, h t⟩
    simpa using Fintype.card_le_of_injective f (by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z : S => z.1) hxy)
  exact (Nat.not_lt_of_ge (hle.trans hS))
    (three_mul_blockCount_sub_three_lt_card_AllPositiveNondegenerateProfiles G himp hs)

private theorem exists_allPositiveNondegenerateProfile_not_mem_of_card_lower
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (k : Nat)
    (hcard : k ≤ Fintype.card (AllPositiveNondegenerateProfiles G himp))
    (S : Finset (ProfileIndex G himp)) (hS : S.card < k) :
    ∃ t : AllPositiveNondegenerateProfiles G himp, t.1 ∉ S := by
  classical
  by_contra h
  push_neg at h
  have hle : Fintype.card (AllPositiveNondegenerateProfiles G himp) ≤ S.card := by
    let f : AllPositiveNondegenerateProfiles G himp → S := fun t => ⟨t.1, h t⟩
    simpa using Fintype.card_le_of_injective f (by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z : S => z.1) hxy)
  exact (Nat.not_lt_of_ge (hcard.trans hle)) hS

/-- A family below three channels omits a usable actual profile at three blocks. -/
theorem exists_allPositiveNondegenerateProfile_not_mem_of_three
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 3)
    (S : Finset (ProfileIndex G himp)) (hS : S.card < 3) :
    ∃ t : AllPositiveNondegenerateProfiles G himp, t.1 ∉ S := by
  apply exists_allPositiveNondegenerateProfile_not_mem_of_card_lower
    G himp 3 ?_ S hS
  change 3 ≤ Fintype.card (PositiveNondegenerateProfileIndex (blockCount G himp))
  simpa [hs] using small_profile_card_lower (blockCount G himp) (by omega) (by omega)

/-- A family below six channels omits a usable actual profile at four blocks. -/
theorem exists_allPositiveNondegenerateProfile_not_mem_of_four
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 4)
    (S : Finset (ProfileIndex G himp)) (hS : S.card < 6) :
    ∃ t : AllPositiveNondegenerateProfiles G himp, t.1 ∉ S := by
  apply exists_allPositiveNondegenerateProfile_not_mem_of_card_lower
    G himp 6 ?_ S hS
  change 6 ≤ Fintype.card (PositiveNondegenerateProfileIndex (blockCount G himp))
  simpa [hs] using small_profile_card_lower (blockCount G himp) (by omega) (by omega)

/-- A family below ten channels omits a usable actual profile at five blocks. -/
theorem exists_allPositiveNondegenerateProfile_not_mem_of_five
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 5)
    (S : Finset (ProfileIndex G himp)) (hS : S.card < 10) :
    ∃ t : AllPositiveNondegenerateProfiles G himp, t.1 ∉ S := by
  apply exists_allPositiveNondegenerateProfile_not_mem_of_card_lower
    G himp 10 ?_ S hS
  change 10 ≤ Fintype.card (PositiveNondegenerateProfileIndex (blockCount G himp))
  simpa [hs] using small_profile_card_lower (blockCount G himp) (by omega) (by omega)

/-- A family strictly below the sharp fifteen-channel budget omits an actual
positive nondegenerate profile at six blocks. -/
theorem exists_allPositiveNondegenerateProfile_not_mem_of_six
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 6)
    (S : Finset (ProfileIndex G himp)) (hS : S.card < 15) :
    ∃ t : AllPositiveNondegenerateProfiles G himp, t.1 ∉ S := by
  apply exists_allPositiveNondegenerateProfile_not_mem_of_card_lower
    G himp 15 ?_ S hS
  change 15 ≤ Fintype.card (PositiveNondegenerateProfileIndex (blockCount G himp))
  simpa [hs] using small_profile_card_lower (blockCount G himp) (by omega) (by omega)

/-- Every recognizable bounded index denotes a genuinely inhabited relation of
actual Boolean rows. -/
theorem recognizable_indexedProfile_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (t : RecognizableProfileIndex G himp) :
    (indexedProfile G himp t.1).Nonempty := by
  classical
  let a : Nat := t.1.1
  let b : Nat := t.1.2.1
  let c : Nat := t.1.2.2
  have hsplit : a + b + c = blockCount G himp := t.2.1
  have ha : a ≤ blockCount G himp := by omega
  have hb : b ≤ blockCount G himp - a := by omega
  have hcard : 0 < Fintype.card
      (BlockStateChoice (MinimalBlockIndex G himp) a b) := by
    rw [card_BlockStateChoice]
    exact Nat.mul_pos
      (Nat.mul_pos (Nat.choose_pos ha) (Nat.choose_pos hb)) (pow_pos (by decide) _)
  let q : BlockStateChoice (MinimalBlockIndex G himp) a b :=
    Classical.choice (Fintype.card_pos_iff.mp hcard)
  let x := (profileEquivBlockStateChoice G himp h2 a b c hsplit).symm q
  exact ⟨x.1, x.2⟩

/-- Positive zero- and full-block counts force every row in a recognizable
profile to take both Boolean values. -/
theorem recognizable_indexedProfile_nonconstant
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (t : RecognizableProfileIndex G himp) (x : BoolSeq n)
    (hx : x ∈ indexedProfile G himp t.1) :
    (∃ i, x i = false) ∧ ∃ j, x j = true := by
  classical
  change x ∈ Profile G himp t.1.1 t.1.2.1 t.1.2.2 at hx
  have hzpos : 0 < Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧
      onesInBlock x C = 0} := by
    rw [hx.1]
    exact t.2.2.1
  obtain ⟨C, hCorbit, hCzero⟩ := (Set.ncard_pos).mp hzpos
  let Cidx : MinimalBlockIndex G himp := ⟨C, hCorbit⟩
  have hCnonempty : C.Nonempty := (Set.ncard_pos).mp (by
    rw [minimalBlockIndex_ncard_eq G himp h2 Cidx]
    decide)
  obtain ⟨i, hiC⟩ := hCnonempty
  have hi : x i = false := eq_false_of_onesInBlock_eq_zero x C hCzero i hiC
  have hfpos : 0 < Set.ncard {D | D ∈ blockOrbit G (minimalBlock G himp) ∧
      onesInBlock x D = 2} := by
    rw [hx.2.2]
    exact t.2.2.2.1
  obtain ⟨D, hDorbit, hDfull⟩ := (Set.ncard_pos).mp hfpos
  let Didx : MinimalBlockIndex G himp := ⟨D, hDorbit⟩
  have hDnonempty : D.Nonempty := (Set.ncard_pos).mp (by
    rw [minimalBlockIndex_ncard_eq G himp h2 Didx]
    decide)
  obtain ⟨j, hjD⟩ := hDnonempty
  have hj : x j = true :=
    eq_true_of_onesInBlock_eq_two G himp h2 x Didx hDfull j hjD
  exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩

/-- Every row in a recognizable actual profile is moved by a nonidentity
element of the transitive group. -/
theorem recognizable_indexedProfile_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (t : RecognizableProfileIndex G himp) :
    ∀ x ∈ indexedProfile G himp t.1,
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  intro x hx
  obtain ⟨hx0, hx1⟩ := recognizable_indexedProfile_nonconstant G himp h2 t x hx
  exact exists_mover_of_transitive_of_nonconstant G himp.1 x hx0 hx1

/-- Recognizability puts the concrete relation stabilizer inside the full
actual block-system stabilizer. -/
theorem recognizable_indexedProfile_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (t : RecognizableProfileIndex G himp) :
    relationStabilizer (indexedProfile G himp t.1) ≤
      blockSystemStabilizer G himp := by
  exact relationStabilizer_Profile_le_blockSystemStabilizer G himp h2
    t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

/-- Every positive nondegenerate bounded index denotes an inhabited actual
profile. -/
theorem allPositiveNondegenerate_indexedProfile_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (t : AllPositiveNondegenerateProfiles G himp) :
    (indexedProfile G himp t.1).Nonempty := by
  classical
  let a : Nat := t.1.1
  let b : Nat := t.1.2.1
  let c : Nat := t.1.2.2
  have hsplit : a + b + c = blockCount G himp := t.2.1
  have ha : a ≤ blockCount G himp := by omega
  have hb : b ≤ blockCount G himp - a := by omega
  have hcard : 0 < Fintype.card
      (BlockStateChoice (MinimalBlockIndex G himp) a b) := by
    rw [card_BlockStateChoice]
    exact Nat.mul_pos
      (Nat.mul_pos (Nat.choose_pos ha) (Nat.choose_pos hb)) (pow_pos (by decide) _)
  let q : BlockStateChoice (MinimalBlockIndex G himp) a b :=
    Classical.choice (Fintype.card_pos_iff.mp hcard)
  let x := (profileEquivBlockStateChoice G himp h2 a b c hsplit).symm q
  exact ⟨x.1, x.2⟩

/-- Positive zero- and full-block counts force a row in the full family to take
both Boolean values. -/
theorem allPositiveNondegenerate_indexedProfile_nonconstant
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (t : AllPositiveNondegenerateProfiles G himp) (x : BoolSeq n)
    (hx : x ∈ indexedProfile G himp t.1) :
    (∃ i, x i = false) ∧ ∃ j, x j = true := by
  classical
  change x ∈ Profile G himp t.1.1 t.1.2.1 t.1.2.2 at hx
  have hzpos : 0 < Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧
      onesInBlock x C = 0} := by
    rw [hx.1]
    exact t.2.2.1
  obtain ⟨C, hCorbit, hCzero⟩ := (Set.ncard_pos).mp hzpos
  let Cidx : MinimalBlockIndex G himp := ⟨C, hCorbit⟩
  obtain ⟨i, hiC⟩ := (Set.ncard_pos).mp (by
    rw [minimalBlockIndex_ncard_eq G himp h2 Cidx]
    decide : 0 < C.ncard)
  have hi : x i = false := eq_false_of_onesInBlock_eq_zero x C hCzero i hiC
  have hfpos : 0 < Set.ncard {D | D ∈ blockOrbit G (minimalBlock G himp) ∧
      onesInBlock x D = 2} := by
    rw [hx.2.2]
    exact t.2.2.2.1
  obtain ⟨D, hDorbit, hDfull⟩ := (Set.ncard_pos).mp hfpos
  let Didx : MinimalBlockIndex G himp := ⟨D, hDorbit⟩
  obtain ⟨j, hjD⟩ := (Set.ncard_pos).mp (by
    rw [minimalBlockIndex_ncard_eq G himp h2 Didx]
    decide : 0 < D.ncard)
  have hj : x j = true :=
    eq_true_of_onesInBlock_eq_two G himp h2 x Didx hDfull j hjD
  exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩

/-- Every row in the full positive nondegenerate family is moved. -/
theorem allPositiveNondegenerate_indexedProfile_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (t : AllPositiveNondegenerateProfiles G himp) :
    ∀ x ∈ indexedProfile G himp t.1,
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  intro x hx
  obtain ⟨hx0, hx1⟩ :=
    allPositiveNondegenerate_indexedProfile_nonconstant G himp h2 t x hx
  exact exists_mover_of_transitive_of_nonconstant G himp.1 x hx0 hx1

/-- Nondegeneracy recognizes the actual block system for every member of the
full family. -/
theorem allPositiveNondegenerate_indexedProfile_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (t : AllPositiveNondegenerateProfiles G himp) :
    relationStabilizer (indexedProfile G himp t.1) ≤
      blockSystemStabilizer G himp := by
  exact relationStabilizer_Profile_le_blockSystemStabilizer_of_nondegenerate
    G himp h2 t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

/-- The greedy selected channels and an omitted, inhabited, moving,
recognizable actual profile, returned directly without a certificate record. -/
theorem exists_selected_channels_and_omitted_recognizable_profile
    (HB : BooleanQ2.DanusIntransitive.HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : 18 ≤ blockCount G himp)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card ≤ 4 * blockCount G himp - 3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (profileChannel G himp base u)) → τ ∈ G) ∧
      ∃ t : RecognizableProfileIndex G himp,
        t.1 ∉ S ∧
        (indexedProfile G himp t.1).Nonempty ∧
        (∀ x ∈ indexedProfile G himp t.1,
          ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) ∧
        relationStabilizer (indexedProfile G himp t.1) ≤
          blockSystemStabilizer G himp := by
  obtain ⟨S, hS, hrecover⟩ :=
    exists_selected_profileChannels_card_le_four_mul_blockCount_sub_three
      HB G himp h2 (by omega) base hexact
  obtain ⟨t, htS⟩ := exists_recognizableProfileIndex_not_mem G himp hs S hS
  exact ⟨S, hS, hrecover, t, htS,
    recognizable_indexedProfile_nonempty G himp h2 t,
    recognizable_indexedProfile_every_row_moved G himp h2 t,
    recognizable_indexedProfile_stabilizer_le G himp h2 t⟩

/-- The selected channels and an omitted profile from the full positive
nondegenerate family, at the nine-block threshold. -/
theorem exists_selected_channels_and_omitted_allPositiveNondegenerate_profile
    (HB : BooleanQ2.DanusIntransitive.HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : 9 ≤ blockCount G himp)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card ≤ 4 * blockCount G himp - 3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (profileChannel G himp base u)) → τ ∈ G) ∧
      ∃ t : AllPositiveNondegenerateProfiles G himp,
        t.1 ∉ S ∧
        (indexedProfile G himp t.1).Nonempty ∧
        (∀ x ∈ indexedProfile G himp t.1,
          ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) ∧
        relationStabilizer (indexedProfile G himp t.1) ≤
          blockSystemStabilizer G himp := by
  obtain ⟨S, hS, hrecover⟩ :=
    exists_selected_profileChannels_card_le_four_mul_blockCount_sub_three
      HB G himp h2 (by omega) base hexact
  obtain ⟨t, htS⟩ := exists_allPositiveNondegenerateProfile_not_mem G himp hs S hS
  exact ⟨S, hS, hrecover, t, htS,
    allPositiveNondegenerate_indexedProfile_nonempty G himp h2 t,
    allPositiveNondegenerate_indexedProfile_every_row_moved G himp h2 t,
    allPositiveNondegenerate_indexedProfile_stabilizer_le G himp h2 t⟩

/-- The sharper wreath budget supplies an omitted usable profile from seven
blocks onward. -/
theorem exists_selected_channels_and_omitted_allPositiveNondegenerate_profile_of_seven
    (HB : BooleanQ2.DanusIntransitive.HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : 7 ≤ blockCount G himp)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card ≤ 3 * blockCount G himp - 3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (profileChannel G himp base u)) → τ ∈ G) ∧
      ∃ t : AllPositiveNondegenerateProfiles G himp,
        t.1 ∉ S ∧
        (indexedProfile G himp t.1).Nonempty ∧
        (∀ x ∈ indexedProfile G himp t.1,
          ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) ∧
        relationStabilizer (indexedProfile G himp t.1) ≤
          blockSystemStabilizer G himp := by
  obtain ⟨S, hS, hrecover⟩ :=
    exists_selected_profileChannels_card_le_three_mul_blockCount_sub_three
      HB G himp h2 (by omega) base hexact
  obtain ⟨t, htS⟩ :=
    exists_allPositiveNondegenerateProfile_not_mem_of_three_mul G himp hs S hS
  exact ⟨S, hS, hrecover, t, htS,
    allPositiveNondegenerate_indexedProfile_nonempty G himp h2 t,
    allPositiveNondegenerate_indexedProfile_every_row_moved G himp h2 t,
    allPositiveNondegenerate_indexedProfile_stabilizer_le G himp h2 t⟩

/-- At six blocks, nontriviality prepends the bottom subgroup to the greedy
chain, forcing one of the exactly fifteen usable profiles to be omitted. -/
theorem exists_selected_channels_and_omitted_allPositiveNondegenerate_profile_of_six
    (HB : BooleanQ2.DanusIntransitive.HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 6) (hne : G ≠ ⊥)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card < 15 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (profileChannel G himp base u)) → τ ∈ G) ∧
      ∃ t : AllPositiveNondegenerateProfiles G himp,
        t.1 ∉ S ∧
        (indexedProfile G himp t.1).Nonempty ∧
        (∀ x ∈ indexedProfile G himp t.1,
          ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) ∧
        relationStabilizer (indexedProfile G himp t.1) ≤
          blockSystemStabilizer G himp := by
  obtain ⟨S, hS, hrecover⟩ :=
    exists_selected_profileChannels_card_lt_three_mul_blockCount_sub_three
      HB G himp h2 (by omega) hne base hexact
  have hS15 : S.card < 15 := by omega
  obtain ⟨t, htS⟩ :=
    exists_allPositiveNondegenerateProfile_not_mem_of_six G himp hs S hS15
  exact ⟨S, hS15, hrecover, t, htS,
    allPositiveNondegenerate_indexedProfile_nonempty G himp h2 t,
    allPositiveNondegenerate_indexedProfile_every_row_moved G himp h2 t,
    allPositiveNondegenerate_indexedProfile_stabilizer_le G himp h2 t⟩

/-- The exact small wreath budget supplies an omitted usable profile at five
blocks, without enumerating groups or Boolean maps. -/
theorem exists_selected_channels_and_omitted_allPositiveNondegenerate_profile_of_five
    (HB : BooleanQ2.DanusIntransitive.HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 5) (hne : G ≠ ⊥)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card < 10 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (profileChannel G himp base u)) → τ ∈ G) ∧
      ∃ t : AllPositiveNondegenerateProfiles G himp,
        t.1 ∉ S ∧
        (indexedProfile G himp t.1).Nonempty ∧
        (∀ x ∈ indexedProfile G himp t.1,
          ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) ∧
        relationStabilizer (indexedProfile G himp t.1) ≤
          blockSystemStabilizer G himp := by
  obtain ⟨S, hS, hrecover⟩ :=
    exists_selected_profileChannels_card_lt_ten_of_five
      HB G himp h2 hs hne base hexact
  obtain ⟨t, htS⟩ :=
    exists_allPositiveNondegenerateProfile_not_mem_of_five G himp hs S hS
  exact ⟨S, hS, hrecover, t, htS,
    allPositiveNondegenerate_indexedProfile_nonempty G himp h2 t,
    allPositiveNondegenerate_indexedProfile_every_row_moved G himp h2 t,
    allPositiveNondegenerate_indexedProfile_stabilizer_le G himp h2 t⟩

/-- At four blocks, transitivity supplies three prime factors in the relative
budget, forcing one of the six usable actual profiles to be omitted. -/
theorem exists_selected_channels_and_omitted_allPositiveNondegenerate_profile_of_four
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 4) (hne : G ≠ ⊥)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card < 6 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (profileChannel G himp base u)) → τ ∈ G) ∧
      ∃ t : AllPositiveNondegenerateProfiles G himp,
        t.1 ∉ S ∧
        (indexedProfile G himp t.1).Nonempty ∧
        (∀ x ∈ indexedProfile G himp t.1,
          ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) ∧
        relationStabilizer (indexedProfile G himp t.1) ≤
          blockSystemStabilizer G himp := by
  obtain ⟨S, hS, hrecover⟩ :=
    exists_selected_profileChannels_card_lt_six_of_four
      G himp h2 hs hne base hexact
  obtain ⟨t, htS⟩ :=
    exists_allPositiveNondegenerateProfile_not_mem_of_four G himp hs S hS
  exact ⟨S, hS, hrecover, t, htS,
    allPositiveNondegenerate_indexedProfile_nonempty G himp h2 t,
    allPositiveNondegenerate_indexedProfile_every_row_moved G himp h2 t,
    allPositiveNondegenerate_indexedProfile_stabilizer_le G himp h2 t⟩

/-- In the nonregular three-block branch, relative prime rank forces omission
of one of the three actual positive nondegenerate profiles. -/
theorem exists_selected_channels_and_omitted_allPositiveNondegenerate_profile_of_three
    (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 3) (hne : G ≠ ⊥)
    (hrank : 3 ≤ cardPrimeRank (Nat.card G))
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card < 3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (profileChannel G himp base u)) → τ ∈ G) ∧
      ∃ t : AllPositiveNondegenerateProfiles G himp,
        t.1 ∉ S ∧
        (indexedProfile G himp t.1).Nonempty ∧
        (∀ x ∈ indexedProfile G himp t.1,
          ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) ∧
        relationStabilizer (indexedProfile G himp t.1) ≤
          blockSystemStabilizer G himp := by
  obtain ⟨S, hS, hrecover⟩ :=
    exists_selected_profileChannels_card_lt_three_of_three_of_rank_ge_three
      G himp h2 hs hne hrank base hexact
  obtain ⟨t, htS⟩ :=
    exists_allPositiveNondegenerateProfile_not_mem_of_three G himp hs S hS
  exact ⟨S, hS, hrecover, t, htS,
    allPositiveNondegenerate_indexedProfile_nonempty G himp h2 t,
    allPositiveNondegenerate_indexedProfile_every_row_moved G himp h2 t,
    allPositiveNondegenerate_indexedProfile_stabilizer_le G himp h2 t⟩

end BooleanQ2.DanusTransitive
