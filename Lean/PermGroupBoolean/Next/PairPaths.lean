import PermGroupBoolean.Q2fpf.CommonPunctureTransform
import PermGroupBoolean.Q2fpf.ProtectedRelationSealOverlay

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf

namespace PairPaths

variable {n : ℕ}

noncomputable def pathA (X a b : BoolSeq n) : BoolSeq n × BoolSeq n :=
  if a = BoolSeq.zero then (b, X)
  else if b = X then (X, a)
  else (a, b)

noncomputable def pathB (X a b : BoolSeq n) : BoolSeq n × BoolSeq n :=
  if a = BoolSeq.zero then (b, X)
  else if b = X then (X, a)
  else if a = X then (b, b)
  else (a, b)

noncomputable def readA (X u w : BoolSeq n) : BoolSeq n × BoolSeq n :=
  if w = X then (BoolSeq.zero, u)
  else if u = X then (w, X)
  else (u, w)

noncomputable def readB (X u w : BoolSeq n) : BoolSeq n × BoolSeq n :=
  if w = X then (BoolSeq.zero, u)
  else if u = X then (w, X)
  else if u = w then (X, u)
  else (u, w)

abbrev PairRule (n : ℕ) :=
  BoolSeq n → BoolSeq n → BoolSeq n → BoolSeq n × BoolSeq n

/-- The second branch reads the oriented pair at the complement of its input. -/
noncomputable def liftPair (k : ℕ) (P : PairRule n)
    (t : BoolSeq n → BoolSeq n) (A : BoolSeq n) : BoolSeq n :=
  if A.lambda.card = k then (P A (t A) (t A.complement)).1
  else if A.complement.lambda.card = k then
    (P A.complement (t A.complement) (t A)).2
  else t A

noncomputable def transformA (k : ℕ) (t : BoolSeq n → BoolSeq n) :=
  liftPair k pathA t

noncomputable def transformB (k : ℕ) (t : BoolSeq n → BoolSeq n) :=
  liftPair k pathB t

noncomputable def decoderA (k : ℕ) (v : BoolSeq n → BoolSeq n) :=
  liftPair k readA v

noncomputable def decoderB (k : ℕ) (v : BoolSeq n → BoolSeq n) :=
  liftPair k readB v

theorem complement_rank_ne {k : ℕ} (hk : k ≠ n - k)
    {X : BoolSeq n} (hX : X.lambda.card = k) :
    X.complement.lambda.card ≠ k := by
  rw [lambda_card_complement, hX]
  exact Ne.symm hk

theorem source_ne_companion {k : ℕ} (hk : k ≠ n - k)
    {X Y : BoolSeq n} (hX : X.lambda.card = k) (hY : Y.lambda.card = k) :
    X ≠ Y.complement := by
  intro h
  exact complement_rank_ne hk hY (h ▸ hX)

theorem source_pairs_disjoint {k : ℕ} (hk : k ≠ n - k)
    {X Y : BoolSeq n} (hX : X.lambda.card = k) (hY : Y.lambda.card = k)
    (hXY : X ≠ Y) :
    Disjoint ({X, X.complement} : Set (BoolSeq n)) {Y, Y.complement} := by
  rw [Set.disjoint_left]
  intro A hAX hAY
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hAX hAY
  rcases hAX with rfl | rfl
  · rcases hAY with h | h
    · exact hXY h
    · exact source_ne_companion hk hX hY h
  · rcases hAY with h | h
    · exact source_ne_companion hk hY hX h.symm
    · apply hXY
      have hc := congrArg BoolSeq.complement h
      simpa only [BoolSeq.complement_complement] using hc

theorem liftPair_at_source (k : ℕ) (P : PairRule n)
    (t : BoolSeq n → BoolSeq n) {X : BoolSeq n} (hX : X.lambda.card = k) :
    liftPair k P t X = (P X (t X) (t X.complement)).1 := by
  simp [liftPair, hX]

theorem liftPair_at_companion {k : ℕ} (hk : k ≠ n - k) (P : PairRule n)
    (t : BoolSeq n → BoolSeq n) {X : BoolSeq n} (hX : X.lambda.card = k) :
    liftPair k P t X.complement = (P X (t X) (t X.complement)).2 := by
  simp only [liftPair, if_neg (complement_rank_ne hk hX),
    BoolSeq.complement_complement, if_pos hX]

theorem liftPair_outside (k : ℕ) (P : PairRule n)
    (t : BoolSeq n → BoolSeq n) {A : BoolSeq n}
    (hA : A.lambda.card ≠ k) (hC : A.complement.lambda.card ≠ k) :
    liftPair k P t A = t A := by
  simp only [liftPair, if_neg hA, if_neg hC]

theorem transformA_pair {k : ℕ} (hk : k ≠ n - k)
    (t : BoolSeq n → BoolSeq n) {X : BoolSeq n} (hX : X.lambda.card = k) :
    (transformA k t X, transformA k t X.complement) = pathA X (t X) (t X.complement) := by
  simp only [transformA, liftPair_at_source k pathA t hX,
    liftPair_at_companion hk pathA t hX]

theorem transformB_pair {k : ℕ} (hk : k ≠ n - k)
    (t : BoolSeq n → BoolSeq n) {X : BoolSeq n} (hX : X.lambda.card = k) :
    (transformB k t X, transformB k t X.complement) = pathB X (t X) (t X.complement) := by
  simp only [transformB, liftPair_at_source k pathB t hX,
    liftPair_at_companion hk pathB t hX]

private theorem companion_rank_ne_of_outside {k : ℕ} {A : BoolSeq n}
    (hA : A.lambda.card ≠ n - k) : A.complement.lambda.card ≠ k := by
  intro hC
  apply hA
  have h := lambda_card_complement A.complement
  simpa only [BoolSeq.complement_complement, hC] using h

theorem transformA_outside (k : ℕ) (t : BoolSeq n → BoolSeq n) {A : BoolSeq n}
    (hA : A.lambda.card ≠ k) (hC : A.lambda.card ≠ n - k) :
    transformA k t A = t A :=
  liftPair_outside k pathA t hA (companion_rank_ne_of_outside hC)

theorem transformB_outside (k : ℕ) (t : BoolSeq n → BoolSeq n) {A : BoolSeq n}
    (hA : A.lambda.card ≠ k) (hC : A.lambda.card ≠ n - k) :
    transformB k t A = t A :=
  liftPair_outside k pathB t hA (companion_rank_ne_of_outside hC)

theorem source_ne_zero {k : ℕ} (hkpos : 0 < k)
    {X : BoolSeq n} (hX : X.lambda.card = k) : X ≠ BoolSeq.zero := by
  intro hz
  have := (lambda_card_eq_zero_iff X).mpr hz
  omega

theorem companion_payload_ne_zero {t : BoolSeq n → BoolSeq n} {k : ℕ}
    (hzero : ∀ A, t A = BoolSeq.zero → A.lambda.card = k)
    (hk : k ≠ n - k) {X : BoolSeq n} (hX : X.lambda.card = k) :
    t X.complement ≠ BoolSeq.zero := by
  intro hz
  exact complement_rank_ne hk hX (hzero _ hz)

theorem pathA_nonzero (X a b : BoolSeq n)
    (hX : X ≠ BoolSeq.zero) (hb : b ≠ BoolSeq.zero) :
    (pathA X a b).1 ≠ BoolSeq.zero ∧ (pathA X a b).2 ≠ BoolSeq.zero := by
  unfold pathA
  split_ifs <;> simp_all

theorem pathB_nonzero (X a b : BoolSeq n)
    (hX : X ≠ BoolSeq.zero) (hb : b ≠ BoolSeq.zero) :
    (pathB X a b).1 ≠ BoolSeq.zero ∧ (pathB X a b).2 ≠ BoolSeq.zero := by
  unfold pathB
  split_ifs <;> simp_all

theorem readA_pathA (X a b : BoolSeq n) (hNI : a ≠ X) :
    readA X (pathA X a b).1 (pathA X a b).2 = (a, b) := by
  by_cases hz : a = BoolSeq.zero
  · simp [pathA, hz, readA]
  · by_cases hc : b = X
    · simp [pathA, hz, hc, readA, hNI]
    · simp [pathA, hz, hc, readA, hNI]

theorem readB_pathB (X a b : BoolSeq n) (hND : a ≠ b) :
    readB X (pathB X a b).1 (pathB X a b).2 = (a, b) := by
  by_cases hz : a = BoolSeq.zero
  · simp [pathB, hz, readB]
  · by_cases hc : b = X
    · have ha : a ≠ X := by
        intro h
        exact hND (h.trans hc.symm)
      simp [pathB, hz, hc, readB, ha]
    · by_cases hi : a = X
      · rw [pathB, if_neg hz, if_neg hc, if_pos hi]
        simp [readB, hc, hi]
      · simp [pathB, hz, hc, hi, readB, hND]

theorem pathA_zero_marker (X : BoolSeq n) :
    pathA X BoolSeq.zero X = (X, X) ∧ readA X X X = (BoolSeq.zero, X) := by
  simp [pathA, readA]

theorem pathB_zero_marker (X : BoolSeq n) :
    pathB X BoolSeq.zero X = (X, X) ∧ readB X X X = (BoolSeq.zero, X) := by
  simp [pathB, readB]

def pairAct (σ : Equiv.Perm (Fin n)) (p : BoolSeq n × BoolSeq n) :
    BoolSeq n × BoolSeq n := (p.1.rightAct σ, p.2.rightAct σ)

theorem act_eq_iff (σ : Equiv.Perm (Fin n)) (a b : BoolSeq n) :
    a.rightAct σ = b.rightAct σ ↔ a = b := by
  constructor
  · intro h
    funext i
    simpa [BoolSeq.rightAct] using congrFun h (σ.symm i)
  · rintro rfl
    rfl

theorem complement_act (A : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (A.rightAct σ).complement = A.complement.rightAct σ := rfl

theorem pathA_natural (σ : Equiv.Perm (Fin n)) (X a b : BoolSeq n) :
    pathA (X.rightAct σ) (a.rightAct σ) (b.rightAct σ) =
      pairAct σ (pathA X a b) := by
  simp only [pathA, rightAct_eq_zero_iff, act_eq_iff]
  split_ifs <;> rfl

theorem pathB_natural (σ : Equiv.Perm (Fin n)) (X a b : BoolSeq n) :
    pathB (X.rightAct σ) (a.rightAct σ) (b.rightAct σ) =
      pairAct σ (pathB X a b) := by
  simp only [pathB, rightAct_eq_zero_iff, act_eq_iff]
  split_ifs <;> rfl

theorem readA_natural (σ : Equiv.Perm (Fin n)) (X u w : BoolSeq n) :
    readA (X.rightAct σ) (u.rightAct σ) (w.rightAct σ) =
      pairAct σ (readA X u w) := by
  simp only [readA, act_eq_iff]
  split_ifs <;> rfl

theorem readB_natural (σ : Equiv.Perm (Fin n)) (X u w : BoolSeq n) :
    readB (X.rightAct σ) (u.rightAct σ) (w.rightAct σ) =
      pairAct σ (readB X u w) := by
  simp only [readB, act_eq_iff]
  split_ifs <;> rfl

theorem liftPair_natural (k : ℕ) (P : PairRule n) (σ : Equiv.Perm (Fin n))
    (hP : ∀ X a b, P (X.rightAct σ) (a.rightAct σ) (b.rightAct σ) =
      pairAct σ (P X a b))
    (s t : BoolSeq n → BoolSeq n)
    (hst : ∀ A, s (A.rightAct σ) = (t A).rightAct σ) (A : BoolSeq n) :
    liftPair k P s (A.rightAct σ) = (liftPair k P t A).rightAct σ := by
  simp only [liftPair, complement_act, lambda_card_rightAct, hst, hP]
  split_ifs <;> rfl

/-- Relabel an arbitrary full-domain map by an arbitrary ground permutation. -/
def conjugate (σ : Equiv.Perm (Fin n)) (t : BoolSeq n → BoolSeq n)
    (A : BoolSeq n) : BoolSeq n :=
  (t (A.rightAct σ.symm)).rightAct σ

theorem act_symm_cancel (σ : Equiv.Perm (Fin n)) (A : BoolSeq n) :
    (A.rightAct σ).rightAct σ.symm = A := by
  funext i
  simp [BoolSeq.rightAct]

theorem conjugate_apply_act (σ : Equiv.Perm (Fin n))
    (t : BoolSeq n → BoolSeq n) (A : BoolSeq n) :
    conjugate σ t (A.rightAct σ) = (t A).rightAct σ := by
  simp only [conjugate, act_symm_cancel]

theorem liftPair_conjugate (k : ℕ) (P : PairRule n) (σ : Equiv.Perm (Fin n))
    (hP : ∀ X a b, P (X.rightAct σ) (a.rightAct σ) (b.rightAct σ) =
      pairAct σ (P X a b))
    (t : BoolSeq n → BoolSeq n) :
    liftPair k P (conjugate σ t) = conjugate σ (liftPair k P t) := by
  funext A
  have h := liftPair_natural k P σ hP (conjugate σ t) t
    (conjugate_apply_act σ t) (A.rightAct σ.symm)
  have hcancel : (A.rightAct σ.symm).rightAct σ = A := by
    simpa using act_symm_cancel σ.symm A
  simpa only [hcancel, conjugate] using h

theorem transformA_natural (k : ℕ) (σ : Equiv.Perm (Fin n))
    (t : BoolSeq n → BoolSeq n) :
    transformA k (conjugate σ t) = conjugate σ (transformA k t) :=
  liftPair_conjugate k pathA σ (pathA_natural σ) t

theorem transformB_natural (k : ℕ) (σ : Equiv.Perm (Fin n))
    (t : BoolSeq n → BoolSeq n) :
    transformB k (conjugate σ t) = conjugate σ (transformB k t) :=
  liftPair_conjugate k pathB σ (pathB_natural σ) t

theorem decoderA_natural (k : ℕ) (σ : Equiv.Perm (Fin n))
    (v : BoolSeq n → BoolSeq n) :
    decoderA k (conjugate σ v) = conjugate σ (decoderA k v) :=
  liftPair_conjugate k readA σ (readA_natural σ) v

theorem decoderB_natural (k : ℕ) (σ : Equiv.Perm (Fin n))
    (v : BoolSeq n → BoolSeq n) :
    decoderB k (conjugate σ v) = conjugate σ (decoderB k v) :=
  liftPair_conjugate k readB σ (readB_natural σ) v

private theorem liftPair_leftInverse {k : ℕ} (hk : k ≠ n - k)
    (P Q : PairRule n) (t : BoolSeq n → BoolSeq n)
    (hinv : ∀ X, X.lambda.card = k →
      Q X (P X (t X) (t X.complement)).1 (P X (t X) (t X.complement)).2 =
        (t X, t X.complement)) :
    liftPair k Q (liftPair k P t) = t := by
  funext A
  by_cases hA : A.lambda.card = k
  · rw [liftPair_at_source k Q _ hA, liftPair_at_source k P t hA,
      liftPair_at_companion hk P t hA, hinv A hA]
  · by_cases hC : A.complement.lambda.card = k
    · have h := liftPair_at_companion hk Q (liftPair k P t) hC
      simp only [BoolSeq.complement_complement] at h
      rw [h]
      have hinvC := hinv A.complement hC
      simp only [BoolSeq.complement_complement] at hinvC
      rw [liftPair_at_source k P t hC]
      have hsecond := liftPair_at_companion hk P t hC
      simp only [BoolSeq.complement_complement] at hsecond
      rw [hsecond]
      simpa only [BoolSeq.complement_complement] using congrArg Prod.snd hinvC
    · rw [liftPair_outside k Q _ hA hC, liftPair_outside k P t hA hC]

theorem decoderA_transformA {t : BoolSeq n → BoolSeq n} {k : ℕ}
    (hk : k ≠ n - k)
    (hNI : ∀ X, X.lambda.card = k → t X ≠ X) :
    decoderA k (transformA k t) = t :=
  liftPair_leftInverse hk pathA readA t
    (fun X hX => readA_pathA X (t X) (t X.complement) (hNI X hX))

theorem decoderB_transformB {t : BoolSeq n → BoolSeq n} {k : ℕ}
    (hk : k ≠ n - k)
    (hND : ∀ X, X.lambda.card = k → t X ≠ t X.complement) :
    decoderB k (transformB k t) = t :=
  liftPair_leftInverse hk pathB readB t
    (fun X hX => readB_pathB X (t X) (t X.complement) (hND X hX))

private theorem liftPair_nowhereZero {t : BoolSeq n → BoolSeq n} {k : ℕ}
    (hzero : ∀ A, t A = BoolSeq.zero → A.lambda.card = k)
    (hkpos : 0 < k) (hk : k ≠ n - k) (P : PairRule n)
    (hP : ∀ X a b, X ≠ BoolSeq.zero → b ≠ BoolSeq.zero →
      (P X a b).1 ≠ BoolSeq.zero ∧ (P X a b).2 ≠ BoolSeq.zero) :
    ∀ A, liftPair k P t A ≠ BoolSeq.zero := by
  intro A
  have hp (X : BoolSeq n) (hX : X.lambda.card = k) :=
    hP X (t X) (t X.complement) (source_ne_zero hkpos hX)
      (companion_payload_ne_zero hzero hk hX)
  by_cases hA : A.lambda.card = k
  · rw [liftPair_at_source k P t hA]
    exact (hp A hA).1
  · by_cases hC : A.complement.lambda.card = k
    · have h := liftPair_at_companion hk P t hC
      simp only [BoolSeq.complement_complement] at h
      rw [h]
      simpa only [BoolSeq.complement_complement] using (hp A.complement hC).2
    · rw [liftPair_outside k P t hA hC]
      exact fun hz => hA (hzero A hz)

theorem transformA_nowhereZero {t : BoolSeq n → BoolSeq n} {k : ℕ}
    (hzero : ∀ A, t A = BoolSeq.zero → A.lambda.card = k)
    (hkpos : 0 < k) (hk : k ≠ n - k) :
    ∀ A, transformA k t A ≠ BoolSeq.zero :=
  liftPair_nowhereZero hzero hkpos hk pathA pathA_nonzero

theorem transformB_nowhereZero {t : BoolSeq n → BoolSeq n} {k : ℕ}
    (hzero : ∀ A, t A = BoolSeq.zero → A.lambda.card = k)
    (hkpos : 0 < k) (hk : k ≠ n - k) :
    ∀ A, transformB k t A ≠ BoolSeq.zero :=
  liftPair_nowhereZero hzero hkpos hk pathB pathB_nonzero

private theorem sym_le_liftPair (k : ℕ) (P : PairRule n)
    (hP : ∀ (σ : Equiv.Perm (Fin n)) X a b,
      P (X.rightAct σ) (a.rightAct σ) (b.rightAct σ) = pairAct σ (P X a b))
    (t : BoolSeq n → BoolSeq n) : Sym t ≤ Sym (liftPair k P t) := by
  intro σ hσ A
  exact liftPair_natural k P σ (hP σ) t t hσ A

theorem sym_transformA_eq {t : BoolSeq n → BoolSeq n} {k : ℕ}
    (hk : k ≠ n - k)
    (hNI : ∀ X, X.lambda.card = k → t X ≠ X) :
    Sym (transformA k t) = Sym t := by
  apply le_antisymm _ (sym_le_liftPair k pathA pathA_natural t)
  have h := sym_le_liftPair k readA readA_natural (transformA k t)
  change Sym (transformA k t) ≤ Sym (decoderA k (transformA k t)) at h
  rwa [decoderA_transformA hk hNI] at h

theorem sym_transformB_eq {t : BoolSeq n → BoolSeq n} {k : ℕ}
    (hk : k ≠ n - k)
    (hND : ∀ X, X.lambda.card = k → t X ≠ t X.complement) :
    Sym (transformB k t) = Sym t := by
  apply le_antisymm _ (sym_le_liftPair k pathB pathB_natural t)
  have h := sym_le_liftPair k readB readB_natural (transformB k t)
  change Sym (transformB k t) ≤ Sym (decoderB k (transformB k t)) at h
  rwa [decoderB_transformB hk hND] at h

noncomputable def hA (k : ℕ) (t : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  commonPunctureTransform (transformA k t)

noncomputable def hB (k : ℕ) (t : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  commonPunctureTransform (transformB k t)

theorem exact_fpf_A {t : BoolSeq n → BoolSeq n} {k : ℕ}
    (hzero : ∀ A, t A = BoolSeq.zero → A.lambda.card = k)
    (hkpos : 0 < k) (hk : k ≠ n - k)
    (hNI : ∀ X, X.lambda.card = k → t X ≠ X) :
    Sym (hA k t) = Sym t ∧ FixedPointFree (hA k t) := by
  constructor
  · rw [hA, Sym_commonPunctureTransform, sym_transformA_eq hk hNI]
  · exact (fixedPointFree_commonPunctureTransform_iff _).mpr
      (transformA_nowhereZero hzero hkpos hk)

theorem exact_fpf_B {t : BoolSeq n → BoolSeq n} {k : ℕ}
    (hzero : ∀ A, t A = BoolSeq.zero → A.lambda.card = k)
    (hkpos : 0 < k) (hk : k ≠ n - k)
    (hND : ∀ X, X.lambda.card = k → t X ≠ t X.complement) :
    Sym (hB k t) = Sym t ∧ FixedPointFree (hB k t) := by
  constructor
  · rw [hB, Sym_commonPunctureTransform, sym_transformB_eq hk hND]
  · exact (fixedPointFree_commonPunctureTransform_iff _).mpr
      (transformB_nowhereZero hzero hkpos hk)

#check @exact_fpf_A
#check @exact_fpf_B
#print axioms exact_fpf_A
#print axioms exact_fpf_B

end PairPaths
