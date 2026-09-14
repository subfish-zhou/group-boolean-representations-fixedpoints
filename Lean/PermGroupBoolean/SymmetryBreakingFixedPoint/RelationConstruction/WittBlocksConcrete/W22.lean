/-
Concrete Witt S(3,6,22) block data.
Generated mechanically from the round49c WIP certificate split to keep Lean memory bounded.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic

set_option maxRecDepth 4096

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert

/-- Helper: build a `Finset (Fin n)` from a list of Nat indices. -/
private def natsToFinset (n : Nat) (xs : List Nat) : Finset (Fin n) :=
  (xs.filterMap (fun i => if h : i < n then some ⟨i, h⟩ else none)).toFinset

/-- Raw Nat-list representation of the W22 blocks. -/
private def Witt22BlockLists : List (List Nat) :=
  [
    [0, 1, 2, 4, 13, 16],
    [0, 1, 3, 12, 15, 21],
    [0, 1, 5, 6, 18, 20],
    [0, 1, 7, 10, 11, 17],
    [0, 1, 8, 9, 14, 19],
    [0, 2, 3, 10, 18, 19],
    [0, 2, 5, 7, 9, 12],
    [0, 2, 6, 8, 15, 17],
    [0, 2, 11, 14, 20, 21],
    [0, 3, 4, 6, 7, 14],
    [0, 3, 5, 8, 11, 16],
    [0, 3, 9, 13, 17, 20],
    [0, 4, 5, 17, 19, 21],
    [0, 4, 8, 10, 12, 20],
    [0, 4, 9, 11, 15, 18],
    [0, 5, 10, 13, 14, 15],
    [0, 6, 9, 10, 16, 21],
    [0, 6, 11, 12, 13, 19],
    [0, 7, 8, 13, 18, 21],
    [0, 7, 15, 16, 19, 20],
    [0, 12, 14, 16, 17, 18],
    [1, 2, 3, 7, 8, 20],
    [1, 2, 5, 11, 15, 19],
    [1, 2, 6, 10, 12, 14],
    [1, 2, 9, 17, 18, 21],
    [1, 3, 4, 5, 9, 10],
    [1, 3, 6, 16, 17, 19],
    [1, 3, 11, 13, 14, 18],
    [1, 4, 6, 8, 11, 21],
    [1, 4, 7, 12, 18, 19],
    [1, 4, 14, 15, 17, 20],
    [1, 5, 7, 14, 16, 21],
    [1, 5, 8, 12, 13, 17],
    [1, 6, 7, 9, 13, 15],
    [1, 8, 10, 15, 16, 18],
    [1, 9, 11, 12, 16, 20],
    [1, 10, 13, 19, 20, 21],
    [2, 3, 4, 11, 12, 17],
    [2, 3, 5, 6, 13, 21],
    [2, 3, 9, 14, 15, 16],
    [2, 4, 5, 8, 14, 18],
    [2, 4, 6, 9, 19, 20],
    [2, 4, 7, 10, 15, 21],
    [2, 5, 10, 16, 17, 20],
    [2, 6, 7, 11, 16, 18],
    [2, 7, 13, 14, 17, 19],
    [2, 8, 9, 10, 11, 13],
    [2, 8, 12, 16, 19, 21],
    [2, 12, 13, 15, 18, 20],
    [3, 4, 8, 13, 15, 19],
    [3, 4, 16, 18, 20, 21],
    [3, 5, 7, 15, 17, 18],
    [3, 5, 12, 14, 19, 20],
    [3, 6, 8, 9, 12, 18],
    [3, 6, 10, 11, 15, 20],
    [3, 7, 9, 11, 19, 21],
    [3, 7, 10, 12, 13, 16],
    [3, 8, 10, 14, 17, 21],
    [4, 5, 6, 12, 15, 16],
    [4, 5, 7, 11, 13, 20],
    [4, 6, 10, 13, 17, 18],
    [4, 7, 8, 9, 16, 17],
    [4, 9, 12, 13, 14, 21],
    [4, 10, 11, 14, 16, 19],
    [5, 6, 7, 8, 10, 19],
    [5, 6, 9, 11, 14, 17],
    [5, 8, 9, 15, 20, 21],
    [5, 9, 13, 16, 18, 19],
    [5, 10, 11, 12, 18, 21],
    [6, 7, 12, 17, 20, 21],
    [6, 8, 13, 14, 16, 20],
    [6, 14, 15, 18, 19, 21],
    [7, 8, 11, 12, 14, 15],
    [7, 9, 10, 14, 18, 20],
    [8, 11, 17, 18, 19, 20],
    [9, 10, 12, 15, 17, 19],
    [11, 13, 15, 16, 17, 21]
  ]

/-- The Steiner system `S(3,6,22)` derived from `W23`. -/
def Witt22Blocks : Finset (Finset (Fin 22)) :=
  (Witt22BlockLists.map (natsToFinset 22)).toFinset

/-- Every W22 block has the expected size. -/
theorem Witt22_block_sizes :
    ∀ B ∈ Witt22Blocks, B.card = 6 := by
  native_decide

/-- The concrete W22 block family has the expected number of blocks. -/
theorem Witt22Blocks_card : Witt22Blocks.card = 77 := by
  native_decide

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert
