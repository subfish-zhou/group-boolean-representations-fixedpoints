import PermGroupBoolean.Next.RegularNormalChart

namespace RegularNormal

universe u

variable {X : Type u} [Finite X]

theorem exists_three (H : Subgroup (Equiv.Perm X)) (R : Subgroup H) [R.Normal]
    (hreg : Regular H R)
    (hcomm : ∀ r s : R, r * s = s * r)
    (hquot : ∀ a b : H ⧸ R, a * b = b * a)
    (hcop : Nat.Coprime (Nat.card R) (Nat.card (H ⧸ R)))
    (G : Subgroup (Equiv.Perm X)) (hGH : G ≤ H)
    (hclosed : RelativeColouring.OrbitClosed H G) :
    RelativeColouring.ExactColouring 3 H G := by
  classical
  letI : Fintype X := Fintype.ofFinite X
  by_cases hx : Nonempty X
  · let x0 : X := Classical.choice hx
    letI : CommGroup R := regularCommGroup H R hcomm
    letI : CommGroup (stabilizer H x0) := stabilizerCommGroup H R hreg x0 hquot
    letI : Fintype R := Fintype.ofFinite R
    exact AffineConjugacy.exists_three (coordinates H R hreg x0) (slope H R x0)
      (slope_injective H R hreg x0) (stabilizer_coprime H R hreg x0 hcop)
      H G hGH hclosed (chart_eq H R hreg x0 hcomm)
  · letI : IsEmpty X := not_nonempty_iff.mp hx
    refine ⟨fun x => isEmptyElim x, fun σ hσ => ?_⟩
    constructor
    · intro _
      exact hclosed σ hσ (fun x => isEmptyElim x)
    · intro _ x
      exact isEmptyElim x

end RegularNormal
