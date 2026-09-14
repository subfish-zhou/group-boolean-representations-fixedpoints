import Mathlib.Tactic

namespace PermGroupBoolean.Q2fpf

/-- A signed complete graph on the vertex set `Fin 4`. The sign is encoded by a
Boolean edge label, with symmetry and trivial diagonal built in. -/
structure SignedK4 where
  sign : Fin 4 → Fin 4 → Bool
  symm : ∀ i j, sign i j = sign j i
  diag : ∀ i, sign i i = false

/-- The XOR of the three edge signs of a triangle. -/
def triangleXorRaw (a b c : Bool) : Bool :=
  Bool.xor a (Bool.xor b c)

/-- Triangle XOR in a signed `K₄`. -/
def triangleXor (G : SignedK4) (i j k : Fin 4) : Bool :=
  triangleXorRaw (G.sign i j) (G.sign j k) (G.sign k i)

/-- Every triangle is balanced when the XOR of its three edge signs is `false`.
We quantify over all triples; degenerate triples are harmless because the graph
is symmetric and loopless. -/
def triangleBalanced (G : SignedK4) : Prop :=
  ∀ i j k, triangleXor G i j k = false

/-- A signed `K₄` is a coboundary when its edge signs come from a vertex
potential `s`, normalized by forcing the vertex `0` to carry sign `false`. -/
def Coboundary (G : SignedK4) : Prop :=
  ∃ s : Fin 4 → Bool, s 0 = false ∧ ∀ i j, G.sign i j = Bool.xor (s i) (s j)

/-- The canonical potential anchored at vertex `0`. -/
def canonicalPotential (G : SignedK4) : Fin 4 → Bool :=
  fun i => G.sign 0 i

@[simp] theorem canonicalPotential_zero (G : SignedK4) :
    canonicalPotential G 0 = false := by
  exact G.diag 0

@[simp] private theorem bool_xor_false_right (a : Bool) :
    Bool.xor a false = a := by
  cases a <;> rfl

@[simp] private theorem bool_xor_false_left (a : Bool) :
    Bool.xor false a = a := by
  cases a <;> rfl

@[simp] private theorem bool_xor_self (a : Bool) :
    Bool.xor a a = false := by
  cases a <;> rfl

private theorem bool_xor_comm (a b : Bool) :
    Bool.xor a b = Bool.xor b a := by
  cases a <;> cases b <;> rfl

private theorem bool_xor_eq_false_iff (a b : Bool) :
    Bool.xor a b = false ↔ a = b := by
  cases a <;> cases b <;> simp

private theorem triangleXorRaw_of_coboundary (u v w : Bool) :
    triangleXorRaw (Bool.xor u v) (Bool.xor v w) (Bool.xor w u) = false := by
  cases u <;> cases v <;> cases w <;> rfl

/-- Switching by a vertex potential toggles every incident edge by XOR. -/
def switch (G : SignedK4) (t : Fin 4 → Bool) : SignedK4 where
  sign i j := Bool.xor (G.sign i j) (Bool.xor (t i) (t j))
  symm i j := by
    rw [G.symm i j, bool_xor_comm (t i) (t j)]
  diag i := by
    simp [G.diag i]

private theorem triangleXorRaw_switch
    (a b c x y z : Bool) :
    triangleXorRaw
        (Bool.xor a (Bool.xor x y))
        (Bool.xor b (Bool.xor y z))
        (Bool.xor c (Bool.xor z x)) =
      triangleXorRaw a b c := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> rfl

/-- Explicit switching identity: the XOR on a triangle is unchanged by
switching. -/
theorem triangleXor_switch
    (G : SignedK4) (t : Fin 4 → Bool) (i j k : Fin 4) :
    triangleXor (switch G t) i j k = triangleXor G i j k := by
  simpa [switch, triangleXor, triangleXorRaw] using
    triangleXorRaw_switch
      (G.sign i j) (G.sign j k) (G.sign k i) (t i) (t j) (t k)

/-- Triangle balance is invariant under switching. -/
theorem triangleBalanced_switch_iff
    (G : SignedK4) (t : Fin 4 → Bool) :
    triangleBalanced (switch G t) ↔ triangleBalanced G := by
  constructor
  · intro h i j k
    have hijk := h i j k
    simpa [triangleXor_switch (G := G) (t := t) (i := i) (j := j) (k := k)] using hijk
  · intro h i j k
    rw [triangleXor_switch (G := G) (t := t) (i := i) (j := j) (k := k)]
    exact h i j k

/-- Balanced triangles yield the canonical normalized potential
`s i = sign 0 i`. -/
theorem coboundary_of_triangleBalanced
    {G : SignedK4} (hBal : triangleBalanced G) :
    Coboundary G := by
  refine ⟨canonicalPotential G, canonicalPotential_zero G, ?_⟩
  intro i j
  have hTri : Bool.xor (G.sign i j) (Bool.xor (G.sign j 0) (G.sign 0 i)) = false := by
    simpa [triangleXor, triangleXorRaw] using hBal i j 0
  have hEdge : G.sign i j = Bool.xor (G.sign j 0) (G.sign 0 i) :=
    (bool_xor_eq_false_iff _ _).1 hTri
  simpa [canonicalPotential, G.symm j 0, bool_xor_comm] using hEdge

/-- Coboundaries have balanced triangles. -/
theorem triangleBalanced_of_coboundary
    {G : SignedK4} (hCob : Coboundary G) :
    triangleBalanced G := by
  rcases hCob with ⟨s, _, hs⟩
  intro i j k
  rw [triangleXor, hs i j, hs j k, hs k i]
  exact triangleXorRaw_of_coboundary (s i) (s j) (s k)

/-- Headline theorem: on `Fin 4`, a signed complete graph is balanced exactly
when it is a normalized coboundary. -/
theorem triangleBalanced_iff_coboundary
    (G : SignedK4) :
    triangleBalanced G ↔ Coboundary G := by
  constructor
  · exact coboundary_of_triangleBalanced
  · exact triangleBalanced_of_coboundary

/-- The normalized potential obtained after switching a coboundary by `t`. The
extra XOR with `t 0` restores the normalization at the base vertex. -/
def switchedPotential (s t : Fin 4 → Bool) : Fin 4 → Bool :=
  fun i => Bool.xor (Bool.xor (s i) (t i)) (t 0)

@[simp] theorem switchedPotential_zero
    {s t : Fin 4 → Bool} (hs0 : s 0 = false) :
    switchedPotential s t 0 = false := by
  simp [switchedPotential, hs0]

private theorem switchedPotential_edge_raw
    (a b x y z : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor x y) =
      Bool.xor (Bool.xor (Bool.xor a x) z) (Bool.xor (Bool.xor b y) z) := by
  cases a <;> cases b <;> cases x <;> cases y <;> cases z <;> rfl

/-- Explicit potential identity for switching a coboundary presentation. -/
theorem switchedPotential_spec
    {G : SignedK4} {s t : Fin 4 → Bool}
    (hs : ∀ i j, G.sign i j = Bool.xor (s i) (s j)) :
    ∀ i j, (switch G t).sign i j =
      Bool.xor (switchedPotential s t i) (switchedPotential s t j) := by
  intro i j
  change Bool.xor (G.sign i j) (Bool.xor (t i) (t j)) =
    Bool.xor (switchedPotential s t i) (switchedPotential s t j)
  rw [hs i j]
  simpa [switch, switchedPotential] using
    switchedPotential_edge_raw (s i) (s j) (t i) (t j) (t 0)

/-- Coboundary structure is preserved by switching, with the normalized
potential given by `switchedPotential`. -/
theorem coboundary_switch
    {G : SignedK4} {t : Fin 4 → Bool}
    (hCob : Coboundary G) :
    Coboundary (switch G t) := by
  rcases hCob with ⟨s, hs0, hs⟩
  refine ⟨switchedPotential s t, switchedPotential_zero hs0, ?_⟩
  exact switchedPotential_spec hs

end PermGroupBoolean.Q2fpf
