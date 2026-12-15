import Std

/-!
  Local verifications for the proof on Boolean permutation groups.
  Standalone Lean 4.34.1, with Std only. No dependency on Mathlib or on the
  repository. The paper's global theorem is not a declaration of this file.
-/

set_option autoImplicit false
namespace FPFChecks
universe u v w

/-! ## Compression over an abelian quotient (Lemma 8)

  τ names the orbits, and G and B are membership tests on transformations of X.
  We use only the action properties needed in the proof. The input swap holds
  when each commutator of B preserves all τ-fibres. It asks for equality of
  orbit names after the two orders of application, not for commuting maps.
-/

namespace Binary
variable {X : Type u} {I : Type v}

def Preserves (τ : X → I) (i : I) (f : X → X) : Prop :=
  ∀ x, τ x = i ↔ τ (f x) = i

def Detects (τ : X → I) (B : (X → X) → Prop) (s : List I) : Prop :=
  ∀ f, B f → (∀ i ∈ s, Preserves τ i f) → ∀ x, τ (f x) = τ x

private theorem minimal_list [DecidableEq I] (P : List I → Prop)
    (L : List I) (h : P L) :
    ∃ s : List I, P s ∧ ∀ i ∈ s, ¬ P (s.erase i) := by
  classical
  by_cases a : ∃ i ∈ L, P (L.erase i)
  · obtain ⟨i, hi, hpi⟩ := a
    have lt : (L.erase i).length < L.length := by
      have := List.length_pos_of_mem hi
      rw [List.length_erase_of_mem hi]
      omega
    exact minimal_list P (L.erase i) hpi
  · exact ⟨L, h, fun i hi hp => a ⟨i, hi, hp⟩⟩
termination_by L.length

/-- A subfamily of orbit names can be marked with one bit. Its B-stabilizer
    fixes all the original fibres. No action of B on the names is assumed. -/
theorem one_bit
    (τ : X → I) (names : List I) (listed : ∀ x, τ x ∈ names)
    (G B : (X → X) → Prop)
    (invariant : ∀ g, G g → ∀ x, τ (g x) = τ x)
    (trans : ∀ x y, τ x = τ y → ∃ g, G g ∧ g x = y)
    (inv : ∀ f, B f → ∃ v, B v ∧ ∀ x, v (f x) = x)
    (norm : ∀ g, G g → ∀ k, B k → ∃ k', B k' ∧ ∀ x, g (k' x) = k (g x))
    (swap : ∀ k, B k → ∀ l, B l → ∀ x, τ (k (l x)) = τ (l (k x))) :
    ∃ s : List I, ∀ k, B k →
      ((∀ x, τ x ∈ s ↔ τ (k x) ∈ s) ↔ ∀ x, τ (k x) = τ x) := by
  classical
  have start : Detects τ B names := fun f _ hf x =>
    (hf (τ x) (listed x) x).mp rfl
  obtain ⟨s, hs, hmin⟩ := minimal_list (Detects τ B) names start
  refine ⟨s, ?_⟩
  intro k hk
  refine ⟨fun stable => ?_, fun fix x => by rw [fix]⟩
  have unmoved : ∀ u, τ u ∈ s → τ (k u) = τ u := by
    intro u hu
    apply Classical.byContradiction
    intro moved
    have hv : τ (k u) ∈ s := (stable u).mp hu
    have hv' : τ (k u) ∈ s.erase (τ u) :=
      (List.mem_erase_of_ne moved).mpr hv
    have step : ∀ l, B l → (∀ a ∈ s.erase (τ u), Preserves τ a l) →
        ∀ x, τ x = τ u → τ (l x) = τ u := by
      intro l hl aux x hx
      obtain ⟨g,hg,gx⟩ := trans x u hx
      obtain ⟨k',hk',eq⟩ := norm g hg k hk
      have conj (z : X) : τ (k' z) = τ (k (g z)) := by
        rw [← invariant g hg (k' z), eq]
      have atj : τ (k' x) = τ (k u) := by rw [conj, gx]
      have back : τ (k (g (l x))) = τ (k u) := by
        rw [← conj, swap k' hk' l hl]
        exact (aux _ hv' (k' x)).mp atj
      have inside : τ (l x) ∈ s := by
        rw [← invariant g hg (l x)]
        exact (stable _).mpr (back.symm ▸ hv)
      apply Classical.byContradiction
      intro out
      have old := (aux _ ((List.mem_erase_of_ne out).mpr inside) x).mpr rfl
      exact out (old.symm.trans hx)
    apply hmin _ hu
    intro l hl old
    obtain ⟨v, hvb, left⟩ := inv l hl
    have vold : ∀ a ∈ s.erase (τ u), Preserves τ a v := by
      intro a ha z
      have he := old a ha (v z)
      have right : l (v z) = z := by
        obtain ⟨w, _, wv⟩ := inv v hvb
        have hlw : l (v z) = w (v (l (v z))) := (wv _).symm
        rw [hlw, left, wv]
      rw [right] at he
      exact he.symm
    apply hs l hl
    intro a ha
    by_cases e : a = τ u
    · subst a
      intro z
      refine ⟨step l hl old z, fun hz => ?_⟩
      have hr := step v hvb vold (l z) hz
      rwa [left] at hr
    · exact old a ((List.mem_erase_of_ne e).mpr ha)
  apply hs k hk
  intro i hi x
  exact ⟨fun e => (unmoved x (e.symm ▸ hi)).trans e,
         fun e => (unmoved x ((stable x).mpr (e.symm ▸ hi))).symm.trans e⟩

end Binary
#print axioms Binary.one_bit
end FPFChecks

namespace FPFChecks
/-! ## Comparison inside two blocks (Lemma 11)

  X consists of candidate subsets of the model block. Y carries the simple
  factor elements, including their positions. T is the simple group viewed
  as a type. A label W records both a position and a twist.
  The input "matchPair" is the restricted transport statement (6)-(7) for
  a common destination class C and its preimage E. It allows both possible
  permutations of the blocks. It will be used to derive a conflict between
  the labels for E, not to assume the existence of a conflict.
-/

namespace Compare
universe u₁ u₂ u₃ u₄ u₅ u₆
variable {X : Type u₁} {Y : Type u₂} {T : Type u₃} {W : Type u₄}
  {D : Type u₅} {I : Type u₆}

structure LocalAction (X : Type u₁) (Y : Type u₂) where
  onSet : X → X
  onFactor : Y → Y

def Closed (A : LocalAction X Y → Prop) : Prop :=
  (∀ u v, A u → A v →
       A ⟨fun x => u.onSet (v.onSet x), fun z => u.onFactor (v.onFactor z)⟩) ∧
  (∀ u, A u → ∃ v, A v ∧ (∀ x, v.onSet (u.onSet x) = x) ∧
                           (∀ z, v.onFactor (u.onFactor z) = z))

/-- If two transports agree on a shared source factor onto the same target
    factor, their ratio cancels there. The order chosen below gives the inverse
    of the element z in the paper. -/
theorem cancel
    {A : LocalAction X Y → Prop} (hA : Closed A)
    (S : X) (source target : T → Y) (theta beta : T → T)
    (onto : ∀ z, ∃ t, beta t = z)
    (u v s t : LocalAction X Y) (hu : A u) (hv : A v) (hs : A s) (ht : A t)
    (bu : ∀ z, u.onFactor (target z) = target (theta z))
    (bv : ∀ z, v.onFactor (target z) = target z)
    (su : s.onSet S = u.onSet S) (tv : t.onSet S = v.onSet S)
    (es : ∀ z, s.onFactor (source z) = target (beta z))
    (et : ∀ z, t.onFactor (source z) = target (beta z)) :
    ∃ h, A h ∧ h.onSet S = S ∧ ∀ z, h.onFactor (target z) = target (theta z) := by
  obtain ⟨si, hsi, siSet, siFac⟩ := hA.2 s hs
  obtain ⟨vi, hvi, viSet, viFac⟩ := hA.2 v hv
  refine ⟨_, hA.1 _ _ hvi (hA.1 _ _ ht (hA.1 _ _ hsi hu)), ?_, ?_⟩
  · change vi.onSet (t.onSet (si.onSet (u.onSet S))) = S
    rw [← su, siSet, tv, viSet]
  · intro z
    change vi.onFactor (t.onFactor (si.onFactor (u.onFactor (target z)))) = _
    obtain ⟨w, hw⟩ := onto (theta z)
    have a := viFac (target (theta z))
    rw [bv] at a
    rw [bu, ← hw, ← es, siFac, et, hw, a, es, hw]

def Conflict (dom : List D) (labels : I → D → Option W) (i j : I) : Prop :=
  ∃ e ∈ dom, ∃ a b, labels i e = some a ∧ labels j e = some b ∧ a ≠ b

/-- Each chosen block comes from a different old diagonal class inside C.
    Visibility is Lemma 9 applied to the normalizer. Independence uses the
    old product, while matchPair uses membership of the two-set test in
    one G-orbit and the parameterization of the new product. -/
theorem incompatible
    (A : LocalAction X Y → Prop) (hA : Closed A)
    (dom : List D) (C : D) (labels : I → D → Option W)
    (inc : W → T → Y) (inner : (T → T) → Prop)
    (visible : ∀ a, ∃ S : X, ∃ theta, inner theta ∧
      ¬ ∃ z, A z ∧ z.onSet S = S ∧ ∀ x, z.onFactor (inc a x) = inc a (theta x))
    (permitted : I → I → LocalAction X Y → LocalAction X Y → Prop)
    (independent : ∀ i j, i ≠ j → ∀ a b, labels i C = some a → labels j C = some b →
       ∀ theta, inner theta → ∃ u v, A u ∧ A v ∧ permitted i j u v ∧
       (∀ x, u.onFactor (inc a x) = inc a (theta x)) ∧
       (∀ x, v.onFactor (inc b x) = inc b x))
    (matchPair : ∀ i j, i ≠ j → ∀ u v, permitted i j u v →
       ∀ a b, labels i C = some a → labels j C = some b →
       ∀ S, ∃ s t, A s ∧ A t ∧ s.onSet S = u.onSet S ∧ t.onSet S = v.onSet S ∧
       ∃ E ∈ dom, ∃ a' b', labels i E = some a' ∧ labels j E = some b' ∧
       ∃ beta : T → T, (∀ z, ∃ x, beta x = z) ∧
         (((∀ z, s.onFactor (inc a' z) = inc a (beta z)) ∧
           (∀ z, t.onFactor (inc b' z) = inc b (beta z))) ∨
          ((∀ z, s.onFactor (inc b' z) = inc a (beta z)) ∧
           (∀ z, t.onFactor (inc a' z) = inc b (beta z)))))
    (hC : C ∈ dom) (allC : ∀ i, ∃ a, labels i C = some a) :
    ∀ i j, i ≠ j → Conflict dom labels i j := by
  intro i j ne
  obtain ⟨a, ai⟩ := allC i
  obtain ⟨b, bj⟩ := allC j
  by_cases ab : a = b
  · subst b
    obtain ⟨S, theta, innerTheta, denied⟩ := visible a
    obtain ⟨u, v, hu, hv, ok, bu, bv⟩ := independent i j ne a a ai bj theta innerTheta
    obtain ⟨s,t,hs,ht,su,tv,E,hE,a',b',ai',bj',beta,onto,ways⟩ :=
      matchPair i j ne u v ok a a ai bj S
    by_cases src : a' = b'
    · subst b'
      exfalso
      apply denied
      exact cancel hA S (inc a') (inc a) theta beta onto u v s t hu hv hs ht
        bu bv su tv (ways.elim id id).1 (ways.elim id id).2
    · exact ⟨E,hE,a',b',ai',bj',src⟩
  · exact ⟨C,hC,a,b,ai,bj,ab⟩
end Compare

#print axioms Compare.cancel
#print axioms Compare.incompatible

end FPFChecks


namespace FPFChecks
namespace Packing
universe u v w

/-! ## The extension bound (5)

D lists coordinates, W lists letters, rows are the chosen blocks.
We allow an arbitrary finite list of coordinates, and derive the bound
by disjointness of the sets of extensions, without a probability oracle.
-/

variable {D : Type u} {W : Type v} {I : Type w}

private def total {α : Type u} (l : List α) (f : α → Nat) : Nat :=
  (l.map f).sum

private theorem scalar {α : Type u} (l : List α) (v : Nat) :
    total l (fun _ => v) = l.length * v := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    change v + total l _ = (l.length + 1) * v
    rw [ih, Nat.succ_mul, Nat.add_comm]

private theorem total_lt {α : Type u} (l : List α) (f : α → Nat) (v : Nat)
    (h : ∀ a ∈ l, f a ≤ v) : total l f ≤ l.length * v := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    change f a + total l f ≤ (l.length + 1) * v
    rw [Nat.succ_mul, Nat.add_comm _ v]
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem combine {α : Type u} (l : List α) (f g : α → Nat) :
    total l (fun a => f a + g a) = total l f + total l g := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    change f a + g a + total l _ = f a + total l f + (g a + total l g)
    rw [ih]
    omega

private theorem one_letter [DecidableEq W] (alphabet : List W) (v : W)
    (hn : alphabet.Nodup) (hv : v ∈ alphabet) (b : Nat) :
    total alphabet (fun w => if v = w then b else 0) = b := by
  induction alphabet with
  | nil => simp at hv
  | cons h l ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp hn
    change (if v = h then b else 0) + total l _ = b
    by_cases eq : v = h
    · subst h
      have same : total l (fun w => if v = w then b else 0) = total l (fun _ => 0) := by
        apply congrArg List.sum
        exact List.map_congr_left fun a ha => ite_eq_right (fun e : v = a => hn (e.symm ▸ ha))
      rw [ite_eq_left rfl, same, scalar]
      simp
    · rw [ite_eq_right eq, Nat.zero_add]
      exact ih hnd ((List.mem_cons.mp hv).resolve_left eq)

private def weight (k : Nat) (labels : I → D → Option W) (dom : List D) (i : I) : Nat :=
  k ^ dom.countP (fun d => (labels i d).isNone)

private def allows [DecidableEq W] (o : Option W) (w : W) : Bool :=
  match o with
  | none => true
  | some v => decide (v = w)

private theorem split [DecidableEq W] (alphabet : List W) (labels : I → D → Option W)
    (hn : alphabet.Nodup) (hall : ∀ a, a ∈ alphabet)
    (dom : List D) (d : D) (l : List I) :
    total alphabet (fun w =>
       total (l.filter (fun i => allows (labels i d) w)) (weight alphabet.length labels dom))
       = total l (weight alphabet.length labels (d :: dom)) := by
  induction l with
  | nil =>
    change total alphabet (fun _ => 0) = 0
    rw [scalar, Nat.mul_zero]
  | cons i l ih =>
    let f := weight alphabet.length labels dom
    let g := fun w => total (l.filter (fun a => allows (labels a d) w)) f
    let add := fun w => if allows (labels i d) w then f i else 0
    have rewriteOne (w : W) :
        total ((i :: l).filter (fun a => allows (labels a d) w)) f = add w + g w := by
      cases hr : allows (labels i d) w <;> simp [add, g, total, hr]
    have hsum : total alphabet add = weight alphabet.length labels (d :: dom) i := by
      cases hl : labels i d with
      | none =>
        simp only [add, hl, allows, ite_true, scalar]
        simp [weight, hl, f, Nat.pow_succ, Nat.mul_comm]
      | some a =>
        simp only [add, hl, allows, decide_eq_true_eq]
        rw [one_letter alphabet a hn (hall a)]
        simp [f, weight, hl]
    change total alphabet (fun w =>
        total ((i :: l).filter (fun a => allows (labels a d) w)) f) =
        weight alphabet.length labels (d :: dom) i + total l _
    rw [funext rewriteOne, combine, hsum]
    exact congrArg (_ + ·) ih

private theorem extension_sum (alphabet : List W) (labels : I → D → Option W)
    (hn : alphabet.Nodup) (hall : ∀ a, a ∈ alphabet) (dom : List D) (l : List I)
    (sep : l.Pairwise (Compare.Conflict dom labels)) :
    total l (weight alphabet.length labels dom) ≤ alphabet.length ^ dom.length := by
  classical
  induction dom generalizing l with
  | nil =>
    cases l with
    | nil => simp [total]
    | cons i l =>
      cases l with
      | nil => simp [total, weight]
      | cons j l =>
        have bad := (List.pairwise_cons.mp sep).1 j (by simp)
        simp [Compare.Conflict] at bad
  | cons d dom ih =>
    rw [← split alphabet labels hn hall dom d, List.length_cons, Nat.pow_succ, Nat.mul_comm]
    apply total_lt
    intro w _
    apply ih
    have hf := sep.filter (fun i => allows (labels i d) w)
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb hab
    have hi := List.getElem_mem (l := l.filter (fun i => allows (labels i d) w)) ha
    have hj := List.getElem_mem (l := l.filter (fun i => allows (labels i d) w)) hb
    have hw := (List.mem_filter.mp hi).2
    have hw' := (List.mem_filter.mp hj).2
    obtain ⟨e,he,x,y,hx,hy,hxy⟩ := List.pairwise_iff_getElem.mp hf a b ha hb hab
    rcases List.mem_cons.mp he with he | he
    · subst e
      rw [hx] at hw
      rw [hy] at hw'
      simp only [allows, decide_eq_true_eq] at hw hw'
      exact False.elim (hxy (hw.trans hw'.symm))
    · exact ⟨e,he,x,y,hx,hy,hxy⟩

theorem extension_bound (alphabet : List W) (labels : I → D → Option W)
    (hn : alphabet.Nodup) (hall : ∀ a, a ∈ alphabet) (pos : 0 < alphabet.length)
    (dom : List D) (l : List I) (m : Nat)
    (size : ∀ i ∈ l, dom.countP (fun d => (labels i d).isNone) + m = dom.length)
    (sep : l.Pairwise (Compare.Conflict dom labels)) :
    l.length ≤ alphabet.length ^ m := by
  have bound := extension_sum alphabet labels hn hall dom l sep
  have hw : total l (weight alphabet.length labels dom) =
      total l (fun _ => alphabet.length ^ (dom.length - m)) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have hh := size i hi
    unfold weight
    rw [← hh, Nat.add_sub_cancel]
  rw [hw, scalar] at bound
  have mpos : dom.length ≤ (dom.length - m) + m := by omega
  have hb := Nat.le_trans bound (Nat.pow_le_pow_right pos mpos)
  rw [Nat.pow_add, Nat.mul_comm l.length] at hb
  exact Nat.le_of_mul_le_mul_left hb (Nat.pow_pos pos)

end Packing
#print axioms Packing.extension_bound
end FPFChecks


namespace FPFChecks.Compare
universe u₁ u₂ u₃ u₄ u₅ u₆
variable {X : Type u₁} {Y : Type u₂} {T : Type u₃} {W : Type u₄}
  {D : Type u₅} {I : Type u₆}

/-- The numerical conclusion of the comparison under the local hypotheses.
    Here chosen lists one block from each old diagonal class inside C. -/
theorem comparison_bound
    (A : LocalAction X Y → Prop) (hA : Closed A)
    (dom : List D) (C : D) (labels : I → D → Option W)
    (inc : W → T → Y) (inner : (T → T) → Prop)
    (visible : ∀ a, ∃ S : X, ∃ theta, inner theta ∧
      ¬ ∃ z, A z ∧ z.onSet S = S ∧ ∀ x, z.onFactor (inc a x) = inc a (theta x))
    (permitted : I → I → LocalAction X Y → LocalAction X Y → Prop)
    (independent : ∀ i j, i ≠ j → ∀ a b, labels i C = some a → labels j C = some b →
       ∀ theta, inner theta → ∃ u v, A u ∧ A v ∧ permitted i j u v ∧
       (∀ x, u.onFactor (inc a x) = inc a (theta x)) ∧
       (∀ x, v.onFactor (inc b x) = inc b x))
    (matchPair : ∀ i j, i ≠ j → ∀ u v, permitted i j u v →
       ∀ a b, labels i C = some a → labels j C = some b →
       ∀ S, ∃ s t, A s ∧ A t ∧ s.onSet S = u.onSet S ∧ t.onSet S = v.onSet S ∧
       ∃ E ∈ dom, ∃ a' b', labels i E = some a' ∧ labels j E = some b' ∧
       ∃ beta : T → T, (∀ z, ∃ x, beta x = z) ∧
         (((∀ z, s.onFactor (inc a' z) = inc a (beta z)) ∧
           (∀ z, t.onFactor (inc b' z) = inc b (beta z))) ∨
          ((∀ z, s.onFactor (inc b' z) = inc a (beta z)) ∧
           (∀ z, t.onFactor (inc a' z) = inc b (beta z)))))
    (hC : C ∈ dom) (allC : ∀ i, ∃ a, labels i C = some a)
    (alphabet : List W) (hn : alphabet.Nodup) (hall : ∀ a, a ∈ alphabet)
    (pos : 0 < alphabet.length) (chosen : List I) (distinct : chosen.Nodup)
    (m : Nat)
    (size : ∀ i ∈ chosen, dom.countP (fun d => (labels i d).isNone) + m = dom.length) :
    chosen.length ≤ alphabet.length ^ m := by
  apply Packing.extension_bound alphabet labels hn hall pos dom chosen m size
  exact (List.nodup_iff_pairwise_ne.mp distinct).imp
    (fun {i j} ne => incompatible A hA dom C labels inc inner visible permitted
      independent matchPair hC allC i j ne)
end FPFChecks.Compare

#print axioms FPFChecks.Compare.comparison_bound

namespace FPFChecks.Slices
/-!
## The transport and reverse inclusion in Lemma 6

F contains arbitrary colorings of the positions on a model block. H contains
binary colorings. L relates the two actions of the same coordinate relabeling.
Y is the parameter space, name gives its orbit names, and tag is the coloring.
The input "oldNames" uses the fact that on an old slice even the orbit of a
single pointed subset (x,∅) determines the orbit name of its parameter. The input
"detect" is proved separately in the paper. The code and its three properties
come from the induction at a smaller degree and conjugation of local groups.
-/
universe u v w x y z
variable {F : Type u} {H : Type v} {Y : Type w} {W : Type x} {N : Type y} {C : Type z}

def Keeps (move : W → Y → Y) (act : W → Y → F → F) (f : Y → F) (s : W) : Prop :=
  ∀ a, act s a (f a) = f (move s a)

private theorem cancel_iff {X : Type u} {p q : X → X}
    (h : ∀ x, q (p x) = x) (h' : ∀ x, p (q x) = x) (x y : X) :
    x = p y ↔ q x = y := by
  constructor
  · rintro rfl
    exact h _
  · intro e
    rw [← e, h']

theorem replace (L : (F → F) → (H → H) → Prop)
    (comp : ∀ p p', L p p' → ∀ q q', L q q' →
       L (fun z => p (q z)) (fun z => p' (q' z)))
    (inv : ∀ p p', L p p' → ∃ q q', L q q' ∧
       (∀ z, q (p z) = z) ∧ (∀ z, p (q z) = z) ∧
       (∀ z, q' (p' z) = z) ∧ (∀ z, p' (q' z) = z))
    (good : H → Prop) (stable : ∀ p p', L p p' → ∀ z, good z → good (p' z))
    (code : C → F → H)
    (safe : ∀ c f, good (code c f))
    (exactLocal : ∀ p p', L p p' → ∀ c f, p' (code c f) = code c f ↔ p f = f)
    (separate : ∀ p p', L p p' → ∀ c d f h, p' (code c f) = code d h → c = d)
    (move : W → Y → Y) (actF : W → Y → F → F) (actH : W → Y → H → H)
    (local_ok : ∀ s a, L (actF s a) (actH s a))
    (old : Y → F) (name : Y → N) (onto : ∀ i, ∃ a, name a = i)
    (oldNames : ∀ a b p p', L p p' → p (old a) = old b → name a = name b)
    (transport : ∀ a b, name a = name b → ∃ p p', L p p' ∧ p (old a) = old b)
    (tag : Y → C) (tagConst : ∀ a b, name a = name b → tag a = tag b)
    (detect : ∀ s, (∀ a, tag a = tag (move s a)) → ∀ a, name a = name (move s a)) :
    ∃ new : Y → H, (∀ a, good (new a)) ∧
      (∀ s, Keeps move actH new s ↔ Keeps move actF old s) := by
  let rep := fun i => Classical.choose (onto i)
  have rep_eq (i : N) : name (rep i) = i := Classical.choose_spec (onto i)
  have pick (a : Y) := transport (rep (name a)) a (rep_eq (name a))
  let p := fun a => Classical.choose (pick a)
  let q := fun a => Classical.choose (Classical.choose_spec (pick a))
  have hp (a : Y) : L (p a) (q a) ∧ p a (old (rep (name a))) = old a :=
    Classical.choose_spec (Classical.choose_spec (pick a))
  let base := fun i => old (rep i)
  let new := fun a => q a (code (tag a) (base (name a)))
  refine ⟨new, fun a => stable _ _ (hp a).1 _ (safe _ _), ?_⟩
  have colors (a b : Y) (u : F → F) (u' : H → H) (hu : L u u')
      (eq : u' (new a) = new b) : tag a = tag b := by
    obtain ⟨v,v',lv,_,_,vinv',_⟩ := inv _ _ (hp b).1
    apply separate _ _ (comp _ _ lv _ _ (comp _ _ hu _ _ (hp a).1))
      _ _ (base (name a)) (base (name b))
    change v' (u' (new a)) = _
    rw [eq]
    exact vinv' _
  have reflectEq (a b : Y) (u : F → F) (u' : H → H) (hu : L u u')
      (ab : name a = name b) : u' (new a) = new b ↔ u (old a) = old b := by
    obtain ⟨v,v',lv,vinv,invv,vinv',invv'⟩ := inv _ _ (hp b).1
    have pa : old a = p a (base (name a)) := (hp a).2.symm
    have pb : old b = p b (base (name b)) := (hp b).2.symm
    unfold new
    rw [pa,pb,ab,tagConst a b ab,cancel_iff vinv' invv',cancel_iff vinv invv]
    exact exactLocal _ _ (comp _ _ lv _ _ (comp _ _ hu _ _ (hp a).1)) _ _
  intro s
  constructor
  · intro h
    have horb := detect s (fun a => colors a _ _ _ (local_ok s a) (h a))
    exact fun a => (reflectEq _ _ _ _ (local_ok s a) (horb a)).mp (h a)
  · intro h a
    have ab := oldNames a _ _ _ (local_ok s a) (h a)
    exact (reflectEq _ _ _ _ (local_ok s a) ab).mpr (h a)

end FPFChecks.Slices
#print axioms FPFChecks.Slices.replace
