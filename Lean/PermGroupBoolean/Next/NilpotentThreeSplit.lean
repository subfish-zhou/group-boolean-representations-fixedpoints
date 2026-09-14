import PermGroupBoolean.Next.NilpotentThreeBasics

namespace NilpotentThreeColors

theorem threeRigid_of_split {X : Type} (K : Subgroup (Equiv.Perm X))
    (p : X → Prop) (hp : ∀ (s : K) x, p (s.val x) ↔ p x)
    (hc : ThreeRigid (restrictHom K p hp).range)
    (hd : ThreeRigid (restrictHom K (fun x => ¬p x)
      (fun s x => not_congr (hp s x))).range) : ThreeRigid K := by
  classical
  obtain ⟨c, hc⟩ := hc
  obtain ⟨d, hd⟩ := hd
  let f := restrictHom K p hp
  let g := restrictHom K (fun x => ¬p x) (fun s x => not_congr (hp s x))
  let e : Fin 3 → X → Fin 3 := fun i x =>
    if hx : p x then c i ⟨x, hx⟩ else d i ⟨x, hx⟩
  refine ⟨e, ?_⟩
  intro i j s h
  have hcp : ∀ x, c i ((f s) x) = c j x := by
    intro x
    have hx := h x.val
    simpa only [e, dif_pos x.property, dif_pos ((hp s x.val).2 x.property)] using hx
  have hdp : ∀ x, d i ((g s) x) = d j x := by
    intro x
    have hx := h x.val
    simpa only [e, dif_neg x.property,
      dif_neg ((not_congr (hp s x.val)).2 x.property)] using hx
  obtain ⟨hij, hcs⟩ := hc i j (f.rangeRestrict s) hcp
  obtain ⟨_, hds⟩ := hd i j (g.rangeRestrict s) hdp
  refine ⟨hij, ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro x
  by_cases hx : p x
  · exact congrArg (fun t : f.range => (t.val ⟨x, hx⟩).val) hcs
  · exact congrArg (fun t : g.range => (t.val ⟨x, hx⟩).val) hds

end NilpotentThreeColors
