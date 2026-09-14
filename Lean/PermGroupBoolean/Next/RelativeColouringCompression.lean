import PermGroupBoolean.Next.RelativeColouringAction

namespace RelativeColouring

universe u v

variable {A : Type u} [Group A] {X : Type v}

section QuotientAction

variable (ρ : A →* Equiv.Perm X) (N : Subgroup A) [hN : N.Normal]

def quotientAct (a : A) : OrbitQuotient ρ N → OrbitQuotient ρ N :=
  Quotient.map (sa := orbitSetoid ρ N) (sb := orbitSetoid ρ N) (ρ a) (by
    rintro x y ⟨b, hb, rfl⟩
    refine ⟨a * b * a⁻¹, hN.conj_mem b hb a, ?_⟩
    simp)

@[simp] theorem quotientAct_class (a : A) (x : X) :
    quotientAct ρ N a (orbitClass ρ N x) = orbitClass ρ N (ρ a x) := rfl

@[simp] theorem quotientAct_one (q : OrbitQuotient ρ N) :
    quotientAct ρ N 1 q = q := by
  induction q using Quotient.inductionOn with
  | h x =>
    change orbitClass ρ N (ρ 1 x) = orbitClass ρ N x
    simp

theorem quotientAct_mul (a b : A) (q : OrbitQuotient ρ N) :
    quotientAct ρ N (a * b) q = quotientAct ρ N a (quotientAct ρ N b q) := by
  induction q using Quotient.inductionOn with
  | h x =>
    change orbitClass ρ N (ρ (a * b) x) = orbitClass ρ N (ρ a (ρ b x))
    simp

def quotientAction : A →* Equiv.Perm (OrbitQuotient ρ N) where
  toFun a :=
    { toFun := quotientAct ρ N a
      invFun := quotientAct ρ N a⁻¹
      left_inv := fun q => by rw [← quotientAct_mul, inv_mul_cancel, quotientAct_one]
      right_inv := fun q => by rw [← quotientAct_mul, mul_inv_cancel, quotientAct_one] }
  map_one' := Equiv.Perm.ext (quotientAct_one ρ N)
  map_mul' a b := Equiv.Perm.ext (quotientAct_mul ρ N a b)

@[simp] theorem quotientAction_class (a : A) (x : X) :
    quotientAction ρ N a (orbitClass ρ N x) = orbitClass ρ N (ρ a x) := rfl

theorem quotient_action_closed {B : Subgroup A} (hNB : N ≤ B)
    (hclosed : ActionOrbitClosed ρ B) : ActionOrbitClosed (quotientAction ρ N) B := by
  intro a ha
  apply hclosed a
  intro x
  obtain ⟨b, hb, heq⟩ := ha (orbitClass ρ N x)
  obtain ⟨n, hn, hnx⟩ := (orbitClass_eq_iff ρ N _ _).mp heq
  exact ⟨n * b, B.mul_mem (hNB hn) hb, by simpa using hnx⟩

theorem quotient_kernel_le {B : Subgroup A} (hNB : N ≤ B)
    (hclosed : ActionOrbitClosed ρ B) : (quotientAction ρ N).ker ≤ B :=
  action_kernel_le (quotient_action_closed ρ N hNB hclosed)

def InvariantColouring (k : ℕ) (ρ : A →* Equiv.Perm X) (B : Subgroup A) :=
  {c : X → Fin k // ∀ b ∈ B, ∀ x, c (ρ b x) = c x}

noncomputable def descendColouring {k : ℕ} {B : Subgroup A} (hNB : N ≤ B)
    (c : InvariantColouring k ρ B) : OrbitQuotient ρ N → Fin k :=
  Quotient.lift c.val (by
    rintro x y ⟨n, hn, rfl⟩
    exact (c.property n (hNB hn) x).symm)

omit hN in
@[simp] theorem descendColouring_class {k : ℕ} {B : Subgroup A} (hNB : N ≤ B)
    (c : InvariantColouring k ρ B) (x : X) :
    descendColouring ρ N hNB c (orbitClass ρ N x) = c.val x := rfl

theorem descend_preserves_iff {k : ℕ} {B : Subgroup A} (hNB : N ≤ B)
    (c : InvariantColouring k ρ B) (a : A) :
    (∀ q, descendColouring ρ N hNB c (quotientAction ρ N a q) =
      descendColouring ρ N hNB c q) ↔ (∀ x, c.val (ρ a x) = c.val x) := by
  constructor
  · intro h x
    exact h (orbitClass ρ N x)
  · intro h q
    induction q using Quotient.inductionOn with
    | h x => exact h x

noncomputable def quotientInvariantEquiv (k : ℕ) (B : Subgroup A) (hNB : N ≤ B) :
    InvariantColouring k ρ B ≃ InvariantColouring k (quotientAction ρ N) B where
  toFun c :=
    ⟨descendColouring ρ N hNB c, fun b hb =>
      (descend_preserves_iff ρ N hNB c b).mpr (c.property b hb)⟩
  invFun c :=
    ⟨fun x => c.val (orbitClass ρ N x), fun b hb x =>
      c.property b hb (orbitClass ρ N x)⟩
  left_inv c := by
    apply Subtype.ext
    rfl
  right_inv c := by
    apply Subtype.ext
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl

omit hN in
theorem descendColouring_unique {k : ℕ} {B : Subgroup A} (hNB : N ≤ B)
    (c : InvariantColouring k ρ B) (d : OrbitQuotient ρ N → Fin k)
    (hd : ∀ x, d (orbitClass ρ N x) = c.val x) :
    d = descendColouring ρ N hNB c := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => exact hd x

theorem quotient_action_exact_iff (k : ℕ) {B : Subgroup A} (hNB : N ≤ B) :
    ActionExactColouring k ρ B ↔ ActionExactColouring k (quotientAction ρ N) B := by
  constructor
  · rintro ⟨c, hc⟩
    let ci : InvariantColouring k ρ B :=
      ⟨c, fun b hb => (hc b).mpr hb⟩
    exact ⟨descendColouring ρ N hNB ci,
      fun a => (descend_preserves_iff ρ N hNB ci a).trans (hc a)⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun x => c (orbitClass ρ N x), fun a => ?_⟩
    constructor
    · intro h
      apply (hc a).mp
      intro q
      induction q using Quotient.inductionOn with
      | h x => exact h x
    · intro ha x
      exact (hc a).mpr ha (orbitClass ρ N x)

theorem normal_compression [Fintype X] (B : Subgroup A) (hNB : N ≤ B)
    (hclosed : ActionOrbitClosed ρ B) :
    (quotientAction ρ N).ker ≤ B ∧
      OrbitClosed (quotientAction ρ N).range (B.map (quotientAction ρ N)) ∧
      ∀ k, ActionExactColouring k ρ B ↔
        ExactColouring k (quotientAction ρ N).range (B.map (quotientAction ρ N)) := by
  have hq := quotient_action_closed ρ N hNB hclosed
  exact ⟨action_kernel_le hq, action_image_orbitClosed hq,
    fun k => (quotient_action_exact_iff ρ N k hNB).trans
      (action_exact_iff_image k (action_kernel_le hq))⟩

end QuotientAction

theorem normal_compression_perm [Fintype X] (H G : Subgroup (Equiv.Perm X))
    (hGH : G ≤ H) (N : Subgroup H) [N.Normal] (hNG : N ≤ G.subgroupOf H)
    (hclosed : OrbitClosed H G) :
    (quotientAction H.subtype N).ker ≤ G.subgroupOf H ∧
      OrbitClosed (quotientAction H.subtype N).range
        ((G.subgroupOf H).map (quotientAction H.subtype N)) ∧
      ∀ k, ExactColouring k H G ↔
        ExactColouring k (quotientAction H.subtype N).range
          ((G.subgroupOf H).map (quotientAction H.subtype N)) := by
  have h := normal_compression H.subtype N (G.subgroupOf H) hNG
    ((perm_action_closed_iff H G hGH).mpr hclosed)
  exact ⟨h.1, h.2.1, fun k => (perm_action_exact_iff k H G).symm.trans (h.2.2 k)⟩

end RelativeColouring
