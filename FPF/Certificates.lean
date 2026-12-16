import FPF.Positive
import FPF.Negative

/-!
# The finite list in Dalla Volta and Siemons

Each model is the concrete action of the generators in Positive or
Negative, up to a bijection of the ground set. The seven positive
certificates and the three strict extension certificates are evaluated
by the kernel. This module uses no classification premise.
-/

open Equiv
namespace FPF
universe u

open Cert in
def Exceptional {X : Type u} (H : Subgroup (Perm X)) : Prop :=
  Model H 5 cyclic5 ∨ Model H 5 aff5 ∨ Model H 8 aff8 ∨ Model H 8 semi8 ∨
  Model H 9 psemi8 ∨ Model H 9 aff9 ∨ Model H 9 spec3 ∨
  Model H 6 proj5 ∨ Model H 9 proj8 ∨ Model H 10 proj9

variable {V : Type u} {G : Subgroup (Perm V)}

open Cert in
theorem Exceptional.many [Finite V] (h : Exceptional G) (hc : Closed G) :
    ManyBinary G (2 ^ Nat.card V) := by
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact cyclic5_many h
  · exact aff5_many h
  · exact aff8_many h
  · exact semi8_many h
  · exact psemi8_many h
  · exact aff9_many h
  · exact spec3_many h
  · exact (proj5_not_closed h hc).elim
  · exact (proj8_not_closed h hc).elim
  · exact (proj9_not_closed h hc).elim

end FPF
