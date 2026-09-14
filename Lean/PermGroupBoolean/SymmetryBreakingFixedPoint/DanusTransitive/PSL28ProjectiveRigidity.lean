import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.ProjectivePGLCore

/-!
# Projective rigidity of the natural `PSL(2,8)` action

Every element of the generator closure is represented by an invertible
homogeneous two-by-two matrix.  This proves sharp three-transitivity and the
affine normal form for the stabilizer of infinity without enumerating the
group.  These are the rigidity inputs for the weight-four nucleus argument.
-/

namespace BooleanFixedPointSymmetry.DanusTransitive
noncomputable section
local instance projectiveRigidityFintypeF8 : Fintype F8 := Fintype.ofFinite _

private def hrep : PSL28ProjectiveLine → F8 × F8
  | none => (1, 0)
  | some x => (x, 1)

private def pscale (v w : F8 × F8) : Prop :=
  ∃ u : F8, u ≠ 0 ∧ v = (u * w.1, u * w.2)

private theorem pscale_refl (v : F8 × F8) : pscale v v := by
  exact ⟨1, one_ne_zero, by simp⟩

private theorem pscale_trans {v w q : F8 × F8} :
    pscale v w → pscale w q → pscale v q := by
  rintro ⟨u, hu, rfl⟩ ⟨t, ht, rfl⟩
  exact ⟨u*t, mul_ne_zero hu ht, by ext <;> simp [mul_assoc]⟩

private theorem pscale_symm {v w : F8 × F8} : pscale v w → pscale w v := by
  rintro ⟨u, hu, rfl⟩
  exact ⟨u⁻¹, inv_ne_zero hu, by ext <;> simp [hu]⟩

private def mapply (a b c d : F8) (v : F8 × F8) : F8 × F8 :=
  (a*v.1+b*v.2, c*v.1+d*v.2)

private theorem mapply_scale (a b c d u : F8) (v : F8 × F8) :
    mapply a b c d (u*v.1,u*v.2) =
      (u*(mapply a b c d v).1,u*(mapply a b c d v).2) := by
  ext <;> simp [mapply] <;> ring

private def projectiveLinear (σ : Equiv.Perm PSL28ProjectiveLine) : Prop :=
  ∃ a b c d : F8, a*d-b*c ≠ 0 ∧
    ∀ z, pscale (hrep (σ z)) (mapply a b c d (hrep z))

private theorem projectiveLinear_one : projectiveLinear (1 : Equiv.Perm PSL28ProjectiveLine) := by
  refine ⟨1,0,0,1,by simp,?_⟩
  intro z
  simpa [mapply] using pscale_refl (hrep z)

private theorem projectiveLinear_mul {σ τ : Equiv.Perm PSL28ProjectiveLine}
    (hσ : projectiveLinear σ) (hτ : projectiveLinear τ) :
    projectiveLinear (σ * τ) := by
  obtain ⟨a,b,c,d,hdet,hσ⟩ := hσ
  obtain ⟨e,f,g,h,hdet',hτ⟩ := hτ
  refine ⟨a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h,?_,?_⟩
  · have heq :
        (a*e+b*g)*(c*f+d*h)-(a*f+b*h)*(c*e+d*g) =
          (a*d-b*c) * (e*h-f*g) := by ring
    rw [heq]
    exact mul_ne_zero hdet hdet'
  · intro z
    have hzτ := hτ z
    have hzσ := hσ (τ z)
    apply pscale_trans hzσ
    obtain ⟨u,hu,heu⟩ := hzτ
    apply pscale_trans (show pscale (mapply a b c d (hrep (τ z)))
      (mapply a b c d (mapply e f g h (hrep z))) by
        refine ⟨u,hu,?_⟩
        rw [heu,mapply_scale])
    have hm : mapply (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) (hrep z) =
        mapply a b c d (mapply e f g h (hrep z)) := by
      ext <;> simp [mapply] <;> ring
    rw [hm]
    apply pscale_refl

private theorem projectiveLinear_inv {σ : Equiv.Perm PSL28ProjectiveLine}
    (hσ : projectiveLinear σ) : projectiveLinear σ⁻¹ := by
  obtain ⟨a,b,c,d,hdet,hσ⟩ := hσ
  refine ⟨d,-b,-c,a,?_,?_⟩
  · have heq : d*a-(-b)*(-c) = a*d-b*c := by ring
    rw [heq]
    exact hdet
  · intro z
    have hz := hσ (σ⁻¹ z)
    obtain ⟨u,hu,heu⟩ := hz
    have hsig : σ (σ⁻¹ z) = z := Equiv.apply_symm_apply σ z
    rw [hsig] at heu
    let q := u * (a*d-b*c)
    have hq : q ≠ 0 := mul_ne_zero hu hdet
    refine ⟨q⁻¹,inv_ne_zero hq,?_⟩
    rw [heu]
    dsimp [q, mapply]
    ext <;> field_simp <;> ring

private theorem projectiveLinear_translation (x : F8) :
    projectiveLinear (psl28Translation x) := by
  refine ⟨1,x,0,1,by simp,?_⟩
  intro z
  rcases z with _ | z
  · exact ⟨1,one_ne_zero,by simp [hrep,mapply,psl28Translation]⟩
  · exact ⟨1,one_ne_zero,by simp [hrep,mapply,psl28Translation]⟩

private theorem projectiveLinear_dilation (u : F8ˣ) :
    projectiveLinear (psl28Dilation u) := by
  refine ⟨u,0,0,1,by simp,?_⟩
  intro z
  rcases z with _ | z
  · refine ⟨(u:F8)⁻¹,inv_ne_zero (Units.ne_zero u),?_⟩
    simp [hrep,mapply,psl28Dilation]
  · exact ⟨1,one_ne_zero,by simp [hrep,mapply,psl28Dilation]⟩

private theorem projectiveLinear_inversion : projectiveLinear psl28Inversion := by
  refine ⟨0,1,1,0,by simp,?_⟩
  intro z
  rcases z with _ | z
  · exact ⟨1,one_ne_zero,by simp [hrep,mapply]⟩
  · by_cases hz : z=0
    · subst z
      exact ⟨1,one_ne_zero,by simp [hrep,mapply]⟩
    · refine ⟨z⁻¹,inv_ne_zero hz,?_⟩
      simp [hrep,mapply,psl28Inversion_some_of_ne_zero z hz,hz]

private noncomputable def psl28Unrelabel (σ : Equiv.Perm (Fin 9)) :
    Equiv.Perm PSL28ProjectiveLine :=
  psl28LineEquivFin9.trans (σ.trans psl28LineEquivFin9.symm)

private theorem psl28Unrelabel_relabel (σ : Equiv.Perm PSL28ProjectiveLine) :
    psl28Unrelabel (psl28Relabel σ) = σ := by
  ext z
  simp [psl28Unrelabel,psl28Relabel]

private theorem psl28Unrelabel_mul (σ τ : Equiv.Perm (Fin 9)) :
    psl28Unrelabel (σ*τ) = psl28Unrelabel σ * psl28Unrelabel τ := by
  ext z
  simp [psl28Unrelabel]

private theorem psl28Unrelabel_inv (σ : Equiv.Perm (Fin 9)) :
    psl28Unrelabel σ⁻¹ = (psl28Unrelabel σ)⁻¹ := by
  apply Equiv.ext
  intro z
  apply psl28LineEquivFin9.injective
  simp [psl28Unrelabel]

private theorem PSL28Natural_projectiveLinear (σ : Equiv.Perm (Fin 9))
    (hσ : σ ∈ PSL28Natural) : projectiveLinear (psl28Unrelabel σ) := by
  apply Subgroup.closure_induction (p := fun σ _ => projectiveLinear (psl28Unrelabel σ)) _ _ _ _ hσ
  · intro σ h
    rcases h with (⟨x,rfl⟩|⟨u,rfl⟩)|rfl
    · rw [psl28Unrelabel_relabel]
      exact projectiveLinear_translation x
    · rw [psl28Unrelabel_relabel]
      exact projectiveLinear_dilation u
    · rw [psl28Unrelabel_relabel]
      exact projectiveLinear_inversion
  · rw [show psl28Unrelabel 1=1 by ext z; simp [psl28Unrelabel]]
    exact projectiveLinear_one
  · intro σ τ _ _ hσ hτ
    rw [psl28Unrelabel_mul]
    exact projectiveLinear_mul hσ hτ
  · intro σ _ hσ
    rw [psl28Unrelabel_inv]
    exact projectiveLinear_inv hσ

theorem PSL28Natural_fixing_three_points_eq_one
    (σ : Equiv.Perm (Fin 9)) (hσ : σ ∈ PSL28Natural)
    (hinf : σ (psl28LineEquivFin9 none) = psl28LineEquivFin9 none)
    (h0 : σ (psl28LineEquivFin9 (some 0)) = psl28LineEquivFin9 (some 0))
    (h1 : σ (psl28LineEquivFin9 (some 1)) = psl28LineEquivFin9 (some 1)) : σ=1 := by
  obtain ⟨a,b,c,d,hdet,hlin⟩ := PSL28Natural_projectiveLinear σ hσ
  have huinf := hlin none
  have hu0 := hlin (some 0)
  have hu1 := hlin (some 1)
  have hUinf : psl28Unrelabel σ none=none := by
    apply psl28LineEquivFin9.injective
    simpa [psl28Unrelabel] using hinf
  have hU0 : psl28Unrelabel σ (some 0)=some 0 := by
    apply psl28LineEquivFin9.injective
    simpa [psl28Unrelabel] using h0
  have hU1 : psl28Unrelabel σ (some 1)=some 1 := by
    apply psl28LineEquivFin9.injective
    simpa [psl28Unrelabel] using h1
  rw [hUinf] at huinf
  rw [hU0] at hu0
  rw [hU1] at hu1
  obtain ⟨uinf,huinf0,heinf⟩ := huinf
  obtain ⟨u0,hu00,he0⟩ := hu0
  obtain ⟨u1,hu10,he1⟩ := hu1
  have hc : c=0 := by
    have h := congrArg Prod.snd heinf
    simp [hrep,mapply] at h
    exact h.resolve_left huinf0
  have hb : b=0 := by
    have h := congrArg Prod.fst he0
    simp [hrep,mapply] at h
    exact h.resolve_left hu00
  have had : a=d := by
    have hx := congrArg Prod.fst he1
    have hy := congrArg Prod.snd he1
    simp [hrep,mapply,hb,hc] at hx hy
    exact mul_left_cancel₀ hu10 (hx.symm.trans hy)
  apply Equiv.ext
  intro i
  let z := psl28LineEquivFin9.symm i
  rw [← show psl28LineEquivFin9 z=i by simp [z]]
  have hzfix : psl28Unrelabel σ z=z := by
    have hz := hlin z
    rw [hb,hc,had] at hdet hz
    have hd : d≠0 := by
      intro hd
      apply hdet
      simp [hd]
    rcases z with _|z
    · obtain ⟨u,hu,he⟩ := hz
      rcases hval : psl28Unrelabel σ none with _|w
      · rfl
      · simp [hrep,mapply,hval] at he
    · obtain ⟨u,hu,he⟩ := hz
      have hey := congrArg Prod.snd he
      have hex := congrArg Prod.fst he
      rcases hval : psl28Unrelabel σ (some z) with _|w
      · simp [hrep,mapply,hval] at hey
        exact (hey.elim hu hd).elim
      · simp [hrep,mapply,hval] at hey hex ⊢
        have huD : u*d=1 := by simpa using hey.symm
        calc w = u*(d*z) := hex
             _ = (u*d)*z := by ring
             _ = z := by rw [huD]; simp
  simpa [psl28Unrelabel] using congrArg psl28LineEquivFin9 hzfix

theorem PSL28Natural_fixing_infinity_affine
    (σ : Equiv.Perm (Fin 9)) (hσ : σ ∈ PSL28Natural)
    (hinf : σ (psl28LineEquivFin9 none) = psl28LineEquivFin9 none) :
    ∃ u : F8, u ≠ 0 ∧ ∃ v : F8, ∀ z : F8,
      σ (psl28LineEquivFin9 (some z)) =
        psl28LineEquivFin9 (some (u*z+v)) := by
  obtain ⟨a,b,c,d,hdet,hlin⟩ := PSL28Natural_projectiveLinear σ hσ
  have hUinf : psl28Unrelabel σ none=none := by
    apply psl28LineEquivFin9.injective
    simpa [psl28Unrelabel] using hinf
  obtain ⟨t,ht,he⟩ := hlin none
  rw [hUinf] at he
  have hc : c=0 := by
    have h := congrArg Prod.snd he
    simp [hrep,mapply] at h
    exact h.resolve_left ht
  have ha : a≠0 := by
    intro ha
    apply hdet
    simp [ha,hc]
  have hd : d≠0 := by
    intro hd
    apply hdet
    simp [hd,hc]
  refine ⟨a*d⁻¹,mul_ne_zero ha (inv_ne_zero hd),b*d⁻¹,?_⟩
  intro z
  have hz := hlin (some z)
  obtain ⟨q,hq,heq⟩ := hz
  rw [hc] at heq
  rcases hw : psl28Unrelabel σ (some z) with _|w
  · have hs := congrArg Prod.snd heq
    simp [hrep,mapply,hw] at hs
    exact (hs.elim hq hd).elim
  · have hs := congrArg Prod.snd heq
    have hf := congrArg Prod.fst heq
    simp [hrep,mapply,hw] at hs hf
    have hqd : q*d=1 := by simpa using hs.symm
    have hweq : w=(a*d⁻¹)*z+b*d⁻¹ := by
      calc
        w = q*(a*z+b) := hf
        _ = (q*d)*(a*d⁻¹*z+b*d⁻¹) := by field_simp
        _ = _ := by rw [hqd,one_mul]
    simpa [psl28Unrelabel,hweq] using congrArg psl28LineEquivFin9 hw

end
end BooleanFixedPointSymmetry.DanusTransitive
