/-
# Q2B2.Probes.DegreeTwoOnFin4Sanity — `#eval`-level sanity probe

Iter 34 (Noi 2026-07-01 DegreeTwoVennGraphLemma close, `#eval` probe request):
documentary sanity check for the finite graph fact underlying `DegreeTwoVennGraphLemma`:

  "on Fin 4, every simple graph with all vertices of degree 2 is C4 (up to relabeling)."

## Design

Explicit `Fin 4 → Fin 4 → Bool` encoding via 6-bit adjacency (upper triangle:
slots (0,1), (0,2), (0,3), (1,2), (1,3), (2,3)). Enumerate `n : List.range 64`;
filter by all-vertex-degree = 2.

**Not a theorem** — only `#eval` output. Kernel `decide` fails on
`SimpleGraph (Fin 4) × Equiv.Perm (Fin 4)` iso enumeration (heartbeat timeout);
`native_decide` fails because `Classical.decRel` is noncomputable. This file
uses computable Bool encoding to bypass both blockers.

## Result

`twoRegularCount` = 3 (three labeled all-degree-2 graphs on Fin 4).

Their adjacency codes are `[30, 45, 51]`:

- `n=30 = 011110₂`: edges {(0,2), (0,3), (1,2), (1,3)} — 4-cycle 0-2-1-3-0
- `n=45 = 101101₂`: edges {(0,1), (0,3), (1,2), (2,3)} — 4-cycle 0-1-2-3-0 (canonical C4)
- `n=51 = 110011₂`: edges {(0,1), (0,2), (1,3), (2,3)} — 4-cycle 0-1-3-2-0

All three are labeled representatives of the unique unlabeled 4-cycle. There are
3 = |S_4| / |Aut(C_4)| = 24 / 8 relabelings (each of the 8 automorphisms of C4
identifies a labeled graph with 3 = 24/8 orbits).

## Confirms Noi §3 conclusion

"finite simple graph in which every vertex has degree 2 is disjoint union of cycles.
On four vertices the only cycle decomposition is a single 4-cycle."

The 3 codes above are exactly the 3 orbit representatives of `S_4` action on
labeled C4s, matching the theoretical count.

## Not landed as theorem

This is a documentary probe file: `#eval` output only, no theorem statement,
no import from A90 or elsewhere in Q2B2 chain. `degreeTwoVennGraphClassified`
in A90 remains a paper `Prop` caller field.
-/

namespace PermGroupBoolean.Q2nono.Q2B2.Probes.DegreeTwoOnFin4

/-- Bit `i` of natural number `n`. -/
def bit (n : Nat) (i : Nat) : Bool := (n / (2 ^ i)) % 2 = 1

/-- Adjacency of vertices `u v : Fin 4` under 6-bit encoding of a simple graph on Fin 4.
Upper triangle slots: (0,1)→bit 0, (0,2)→bit 1, (0,3)→bit 2, (1,2)→bit 3,
(1,3)→bit 4, (2,3)→bit 5. -/
def adjOf (n : Nat) (u v : Fin 4) : Bool :=
  if u.val == v.val then false
  else
    let (a, b) := if u.val < v.val then (u.val, v.val) else (v.val, u.val)
    let i := if a = 0 && b = 1 then 0
             else if a = 0 && b = 2 then 1
             else if a = 0 && b = 3 then 2
             else if a = 1 && b = 2 then 3
             else if a = 1 && b = 3 then 4
             else 5
    bit n i

/-- Degree of vertex `v` under adjacency code `n`. -/
def degOf (n : Nat) (v : Fin 4) : Nat :=
  (adjOf n v 0).toNat + (adjOf n v 1).toNat + (adjOf n v 2).toNat + (adjOf n v 3).toNat

/-- All 2-regular graph codes on Fin 4 (adjacency-code list). -/
def twoRegular : List Nat := (List.range 64).filter (fun n =>
  degOf n 0 == 2 && degOf n 1 == 2 && degOf n 2 == 2 && degOf n 3 == 2)

/-- Count of 2-regular simple graphs on `Fin 4` (labeled). Expected: 3
(three orbit representatives of `S_4 / Aut(C_4)`). -/
def twoRegularCount : Nat := twoRegular.length

/-- Edge list of adjacency code `n` (upper triangle). -/
def edgesOf (n : Nat) : List (Nat × Nat) :=
  (if bit n 0 then [(0, 1)] else []) ++
  (if bit n 1 then [(0, 2)] else []) ++
  (if bit n 2 then [(0, 3)] else []) ++
  (if bit n 3 then [(1, 2)] else []) ++
  (if bit n 4 then [(1, 3)] else []) ++
  (if bit n 5 then [(2, 3)] else [])

/-! ### Evaluation output (`#eval` these to confirm)

Expected outputs (verified 2026-07-01):
- `#eval twoRegularCount` → `3`
- `#eval twoRegular` → `[30, 45, 51]`
- `#eval twoRegular.map edgesOf` → `[[(0,2),(0,3),(1,2),(1,3)], [(0,1),(0,3),(1,2),(2,3)], [(0,1),(0,2),(1,3),(2,3)]]`

The three edge lists are the three labeled representatives of the unique
unlabeled 4-cycle:
- code 30: 0-2-1-3-0
- code 45: 0-1-2-3-0 (canonical C4)
- code 51: 0-1-3-2-0
-/

#eval twoRegularCount

#eval twoRegular

#eval twoRegular.map edgesOf

end PermGroupBoolean.Q2nono.Q2B2.Probes.DegreeTwoOnFin4
