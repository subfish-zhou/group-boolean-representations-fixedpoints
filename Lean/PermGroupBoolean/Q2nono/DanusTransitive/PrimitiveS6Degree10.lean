import PermGroupBoolean.Q2nono.DanusTransitive.ProjectivePGLCore

/-! The faithful action of `S₆` on unordered `3+3` bipartitions. -/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq

noncomputable section

/-- A `3+3` bipartition, represented by the unique block containing `0`. -/
def S6Bipartition :=
  {s : Finset (Fin 6) // s.card = 3 ∧ (0 : Fin 6) ∈ s}

instance : Finite S6Bipartition :=
  Finite.of_injective Subtype.val Subtype.val_injective

noncomputable instance : Fintype S6Bipartition := Fintype.ofFinite _

private def bipartitionCanon (s : Finset (Fin 6)) : Finset (Fin 6) :=
  if (0 : Fin 6) ∈ s then s else sᶜ

private theorem card_bipartitionCanon (s : Finset (Fin 6)) (hs : s.card = 3) :
    (bipartitionCanon s).card = 3 := by
  classical
  by_cases h0 : (0 : Fin 6) ∈ s
  · simp [bipartitionCanon, h0, hs]
  · simp [bipartitionCanon, h0, Finset.card_compl, hs]

private theorem zero_mem_bipartitionCanon (s : Finset (Fin 6)) :
    (0 : Fin 6) ∈ bipartitionCanon s := by
  classical
  by_cases h0 : (0 : Fin 6) ∈ s
  · simp [bipartitionCanon, h0]
  · simp [bipartitionCanon, h0]

private def canonThree (s : Finset (Fin 6)) (hs : s.card = 3) : S6Bipartition :=
  ⟨bipartitionCanon s, card_bipartitionCanon s hs,
    zero_mem_bipartitionCanon s⟩

private def permMap (σ : Equiv.Perm (Fin 6)) (s : Finset (Fin 6)) : Finset (Fin 6) :=
  s.map σ.toEmbedding

private theorem card_permMap (σ : Equiv.Perm (Fin 6)) (s : Finset (Fin 6)) :
    (permMap σ s).card = s.card := by simp [permMap]

private theorem permMap_compl (σ : Equiv.Perm (Fin 6)) (s : Finset (Fin 6)) :
    permMap σ sᶜ = (permMap σ s)ᶜ := by
  classical
  ext x
  simp [permMap]

private theorem canon_compl (s : Finset (Fin 6)) :
    bipartitionCanon sᶜ = bipartitionCanon s := by
  classical
  by_cases h0 : (0 : Fin 6) ∈ s
  · simp [bipartitionCanon, h0]
  · simp [bipartitionCanon, h0]

private theorem canon_permMap_canon (σ : Equiv.Perm (Fin 6))
    (s : Finset (Fin 6)) :
    bipartitionCanon (permMap σ (bipartitionCanon s)) =
      bipartitionCanon (permMap σ s) := by
  classical
  by_cases h0 : (0 : Fin 6) ∈ s
  · simp [bipartitionCanon, h0]
  · rw [show bipartitionCanon s = sᶜ by simp [bipartitionCanon, h0],
      permMap_compl, canon_compl]

private theorem permMap_mul (σ τ : Equiv.Perm (Fin 6)) (s : Finset (Fin 6)) :
    permMap (σ * τ) s = permMap σ (permMap τ s) := by
  classical
  simp only [permMap, Finset.map_map]
  congr 1

/-- The natural permutation of the ten bipartitions induced by `σ ∈ S₆`. -/
def s6BipartitionPerm (σ : Equiv.Perm (Fin 6)) : Equiv.Perm S6Bipartition where
  toFun b := canonThree (permMap σ b.1) (by simpa [card_permMap] using b.2.1)
  invFun b := canonThree (permMap σ⁻¹ b.1) (by simpa [card_permMap] using b.2.1)
  left_inv b := by
    apply Subtype.ext
    simp only [canonThree]
    rw [canon_permMap_canon, ← permMap_mul, inv_mul_cancel]
    have hm : permMap 1 b.1 = b.1 := by ext x; simp [permMap]
    rw [hm]
    simp [bipartitionCanon, b.2.2]
  right_inv b := by
    apply Subtype.ext
    simp only [canonThree]
    rw [canon_permMap_canon, ← permMap_mul, mul_inv_cancel]
    have hm : permMap 1 b.1 = b.1 := by ext x; simp [permMap]
    rw [hm]
    simp [bipartitionCanon, b.2.2]

/-- The action homomorphism `S₆ → S₁₀` before relabelling the ten points. -/
def s6BipartitionAction : Equiv.Perm (Fin 6) →* Equiv.Perm S6Bipartition where
  toFun := s6BipartitionPerm
  map_one' := by
    ext b
    apply Subtype.ext
    change bipartitionCanon (permMap 1 b.1) = b.1
    have hm : permMap 1 b.1 = b.1 := by ext x; simp [permMap]
    rw [hm]
    simp [bipartitionCanon, b.2.2]
  map_mul' σ τ := by
    ext b
    apply Subtype.ext
    change bipartitionCanon (permMap (σ * τ) b.1) =
      bipartitionCanon (permMap σ (bipartitionCanon (permMap τ b.1)))
    rw [canon_permMap_canon, ← permMap_mul]

private theorem canon_eq_canon_iff (s t : Finset (Fin 6))
    (h : bipartitionCanon s = bipartitionCanon t) : s = t ∨ s = tᶜ := by
  classical
  by_cases hs : (0 : Fin 6) ∈ s <;> by_cases ht : (0 : Fin 6) ∈ t
  · exact Or.inl (by simpa [bipartitionCanon, hs, ht] using h)
  · exact Or.inr (by simpa [bipartitionCanon, hs, ht] using h)
  · right
    have h' : sᶜ = t := by simpa [bipartitionCanon, hs, ht] using h
    rw [← h', compl_compl]
  · left
    have h' : sᶜ = tᶜ := by simpa [bipartitionCanon, hs, ht] using h
    have := congrArg (fun u : Finset (Fin 6) => uᶜ) h'
    simpa using this

/-- Structural faithfulness: fixing every `3+3` partition forces a permutation
pointwise fixed.  No permutation-group enumeration or order identification is used. -/
theorem s6BipartitionAction_injective : Function.Injective s6BipartitionAction := by
  intro σ τ hστ
  apply Equiv.ext
  intro i
  have hk : s6BipartitionAction (τ⁻¹ * σ) = 1 := by
    rw [map_mul, hστ, map_inv, inv_mul_cancel]
  suffices (τ⁻¹ * σ) i = i by
    have h := congrArg τ this
    simpa using h
  let ρ := τ⁻¹ * σ
  by_contra hij
  let j := ρ i
  have hji : j ≠ i := hij
  let R := {x : Fin 6 // x ≠ i ∧ x ≠ j}
  have hcardR : Fintype.card R = 4 := by
    classical
    rw [Fintype.card_subtype, Finset.filter_and,
      Finset.filter_ne', Finset.filter_ne']
    have heq : (Finset.univ.erase i ∩ Finset.univ.erase j : Finset (Fin 6)) =
        (Finset.univ.erase i).erase j := by ext; simp [and_comm]
    rw [heq, Finset.card_erase_of_mem (by simp [hji]),
      Finset.card_erase_of_mem (by simp)]
    decide
  let e : R ≃ Fin 4 := (Fintype.equivFin R).trans (finCongr hcardR)
  let a : Fin 6 := (e.symm 0).1
  let b : Fin 6 := (e.symm 1).1
  let c : Fin 6 := (e.symm 2).1
  let d : Fin 6 := (e.symm 3).1
  have ha : a ≠ i ∧ a ≠ j := (e.symm 0).2
  have hb : b ≠ i ∧ b ≠ j := (e.symm 1).2
  have hc : c ≠ i ∧ c ≠ j := (e.symm 2).2
  have hd : d ≠ i ∧ d ≠ j := (e.symm 3).2
  have hab : a ≠ b := by
    intro h; have : (0 : Fin 4) = 1 := e.symm.injective (Subtype.ext h); omega
  have hac : a ≠ c := by
    intro h; have : (0 : Fin 4) = 2 := e.symm.injective (Subtype.ext h); omega
  have had : a ≠ d := by
    intro h; have : (0 : Fin 4) = 3 := e.symm.injective (Subtype.ext h); omega
  have hbc : b ≠ c := by
    intro h; have : (1 : Fin 4) = 2 := e.symm.injective (Subtype.ext h); omega
  have hbd : b ≠ d := by
    intro h; have : (1 : Fin 4) = 3 := e.symm.injective (Subtype.ext h); omega
  have hcd : c ≠ d := by
    intro h; have : (2 : Fin 4) = 3 := e.symm.injective (Subtype.ext h); omega
  have image_compl (u v : Fin 6) (hui : u ≠ i) (huj : u ≠ j)
      (hvi : v ≠ i) (hvj : v ≠ j) (huv : u ≠ v) :
      permMap ρ {i, u, v} = {i, u, v}ᶜ := by
    let A : Finset (Fin 6) := {i, u, v}
    have hcardA : A.card = 3 := by simp [A, hui.symm, hvi.symm, huv]
    have hfix := congrArg (fun q : Equiv.Perm S6Bipartition =>
      (q (canonThree A hcardA)).1) hk
    have hcanon : bipartitionCanon (permMap ρ A) = bipartitionCanon A := by
      rw [← canon_permMap_canon]
      simpa [ρ, s6BipartitionAction, s6BipartitionPerm, canonThree] using hfix
    rcases canon_eq_canon_iff _ _ hcanon with heq | heq
    · have hjmap : j ∈ permMap ρ A := by
        rw [permMap, Finset.mem_map]
        exact ⟨i, by simp [A], rfl⟩
      rw [heq] at hjmap
      simp [A, hji, huj.symm, hvj.symm] at hjmap
    · exact heq
  have hAB := image_compl a b ha.1 ha.2 hb.1 hb.2 hab
  have hAC := image_compl a c ha.1 ha.2 hc.1 hc.2 hac
  have hAD := image_compl a d ha.1 ha.2 hd.1 hd.2 had
  have hρaAB : ρ a ∈ ({i, a, b} : Finset (Fin 6))ᶜ := by
    rw [← hAB, permMap, Finset.mem_map]; exact ⟨a, by simp, rfl⟩
  have hρaAC : ρ a ∈ ({i, a, c} : Finset (Fin 6))ᶜ := by
    rw [← hAC, permMap, Finset.mem_map]; exact ⟨a, by simp, rfl⟩
  have hρaAD : ρ a ∈ ({i, a, d} : Finset (Fin 6))ᶜ := by
    rw [← hAD, permMap, Finset.mem_map]; exact ⟨a, by simp, rfl⟩
  have hρaj : ρ a = j := by
    by_contra hne
    have hr : ρ a ≠ i ∧ ρ a ≠ a ∧ ρ a ≠ b ∧ ρ a ≠ c ∧ ρ a ≠ d := by
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at hρaAB hρaAC hρaAD
      aesop
    have hall : ({i, j, a, b, c, d} : Finset (Fin 6)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by
            simp [hji.symm, ha.1.symm, hb.1.symm, hc.1.symm, hd.1.symm]),
          Finset.card_insert_of_notMem (by
            simp [ha.2.symm, hb.2.symm, hc.2.symm, hd.2.symm]),
          Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]),
          Finset.card_insert_of_notMem (by simp [hcd])]
      simp
    have hm : ρ a ∈ ({i, j, a, b, c, d} : Finset (Fin 6)) := by rw [hall]; simp
    simp [hr.1, hne, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2] at hm
  have hρij : ρ i = j := rfl
  exact ha.1 (ρ.injective (hρaj.trans hρij.symm))

/-- There are `C(6,3)/2 = C(5,2) = 10` unordered `3+3` bipartitions. -/
theorem card_S6Bipartition : Fintype.card S6Bipartition = 10 := by
  classical
  unfold S6Bipartition
  rw [Fintype.card_subtype]
  let P := (Finset.univ : Finset (Finset (Fin 6))).filter
    (fun s => s.card = 3 ∧ (0 : Fin 6) ∈ s)
  let Q := (Finset.univ.erase (0 : Fin 6)).powersetCard 2
  change P.card = 10
  have hPQ : P.card = Q.card := by
    apply Finset.card_bij (fun s _ => s.erase 0)
    · intro s hs
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [Finset.mem_powersetCard]
      exact ⟨by intro x hx; simp only [Finset.mem_erase]; exact ⟨by
        intro h; subst x; simpa using hx, Finset.mem_univ _⟩,
        by rw [Finset.card_erase_of_mem hs.2]; omega⟩
    · intro s hs t ht heq
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
      rw [← Finset.insert_erase hs.2, ← Finset.insert_erase ht.2, heq]
    · intro t ht
      refine ⟨insert 0 t, ?_, ?_⟩
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.mem_powersetCard] at ht
        have h0 : (0 : Fin 6) ∉ t := by
          intro h; exact (Finset.mem_erase.mp (ht.1 h)).1 rfl
        exact ⟨by simp [h0, ht.2], by simp⟩
      · rw [Finset.erase_insert]
        intro h
        rw [Finset.mem_powersetCard] at ht
        exact (Finset.mem_erase.mp (ht.1 h)).1 rfl
  rw [hPQ]
  simp [Q]
  norm_num [Nat.choose]

noncomputable def s6BipartitionEquivFin10 : S6Bipartition ≃ Fin 10 :=
  (Fintype.equivFin _).trans (finCongr card_S6Bipartition)

private noncomputable def relabelS6Bipartition
    (π : Equiv.Perm S6Bipartition) : Equiv.Perm (Fin 10) :=
  s6BipartitionEquivFin10.symm.trans (π.trans s6BipartitionEquivFin10)

private noncomputable def relabelS6BipartitionHom :
    Equiv.Perm S6Bipartition →* Equiv.Perm (Fin 10) where
  toFun := relabelS6Bipartition
  map_one' := by ext x; simp [relabelS6Bipartition]
  map_mul' σ τ := by ext x; simp [relabelS6Bipartition]

/-- The faithful named degree-ten action, relabelled onto `Fin 10`. -/
noncomputable def S6Degree10Action : Equiv.Perm (Fin 6) →* Equiv.Perm (Fin 10) :=
  relabelS6BipartitionHom.comp s6BipartitionAction

/-- The named copy of `S₆` in `S₁₀`. -/
noncomputable def S6Degree10 : Subgroup (Equiv.Perm (Fin 10)) :=
  S6Degree10Action.range

/-- Relabelling is injective, so the degree-ten action remains faithful. -/
theorem S6Degree10Action_injective : Function.Injective S6Degree10Action := by
  have hrelabel : Function.Injective relabelS6Bipartition := by
    intro π ρ h
    apply Equiv.ext
    intro b
    have h' := congrArg
      (fun q : Equiv.Perm (Fin 10) =>
        s6BipartitionEquivFin10.symm (q (s6BipartitionEquivFin10 b))) h
    simpa [relabelS6Bipartition] using h'
  exact hrelabel.comp s6BipartitionAction_injective

/-- The range has the cardinality of `S₆`, obtained from faithfulness rather
than from an identification of an abstract group by its order. -/
theorem card_S6Degree10 : Nat.card S6Degree10 = 720 := by
  let e := Equiv.ofInjective S6Degree10Action S6Degree10Action_injective
  have he : Nat.card (Equiv.Perm (Fin 6)) = Nat.card S6Degree10 :=
    Nat.card_congr e
  rw [Nat.card_eq_fintype_card, Fintype.card_perm] at he
  norm_num [Nat.factorial] at he ⊢
  exact he.symm

/-- The faithful copy of `S₆` has index `10!/6! = 5040` in `S₁₀`. -/
theorem S6Degree10_index : S6Degree10.index = 5040 := by
  have hperm : Nat.card (Equiv.Perm (Fin 10)) = 3628800 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    norm_num [Nat.factorial]
  have h := S6Degree10.card_mul_index
  rw [card_S6Degree10, hperm] at h
  omega

/-- The index factorization gives an eight-step overgroup bound. -/
theorem S6Degree10_overgroup_rank_le_eight :
    factorMultiplicity S6Degree10.index ≤ 8 := by
  rw [S6Degree10_index]
  have h5040 : (5040 : Nat).factorization =
      Finsupp.single 2 4 + Finsupp.single 3 2 +
        Finsupp.single 5 1 + Finsupp.single 7 1 := by
    rw [show (5040 : Nat) = ((2 ^ 4 * 3 ^ 2) * 5 ^ 1) * 7 ^ 1 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide)]
  rw [factorMultiplicity, h5040]
  rw [Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp)]
  simp

/-- Any two normalized representatives of unordered `3+3` bipartitions are
carried to one another by a permutation of the six underlying points. -/
theorem s6BipartitionAction_transitive (b c : S6Bipartition) :
    ∃ σ : Equiv.Perm (Fin 6), s6BipartitionAction σ b = c := by
  classical
  let e : {x // x ∈ b.1} ≃ {x // x ∈ c.1} :=
    Finset.equivOfCardEq (b.2.1.trans c.2.1.symm)
  let σ : Equiv.Perm (Fin 6) := Equiv.extendSubtype e
  have hmap : permMap σ b.1 = c.1 := by
    apply Finset.Subset.antisymm
    · intro y hy
      rw [permMap, Finset.mem_map] at hy
      obtain ⟨x, hxb, rfl⟩ := hy
      have hs : σ x = (e ⟨x, hxb⟩ : Fin 6) := by
        simpa [σ] using Equiv.extendSubtype_apply_of_mem e x hxb
      change σ x ∈ c.1
      rw [hs]
      exact (e ⟨x, hxb⟩).2
    · intro y hy
      let x := e.symm ⟨y, hy⟩
      have hxb : x.1 ∈ b.1 := x.2
      rw [permMap, Finset.mem_map]
      refine ⟨x.1, hxb, ?_⟩
      have hs : σ x.1 = (e ⟨x.1, hxb⟩ : Fin 6) := by
        simpa [σ] using Equiv.extendSubtype_apply_of_mem e x.1 hxb
      change σ x.1 = y
      rw [hs]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  refine ⟨σ, ?_⟩
  apply Subtype.ext
  change bipartitionCanon (permMap σ b.1) = c.1
  rw [hmap]
  simp [bipartitionCanon, c.2.2]

/-- The relabelled action is transitive on its ten-point ground. -/
theorem S6Degree10_transitive (i j : Fin 10) :
    ∃ σ : Equiv.Perm (Fin 10), σ ∈ S6Degree10 ∧ σ i = j := by
  let b := s6BipartitionEquivFin10.symm i
  let c := s6BipartitionEquivFin10.symm j
  obtain ⟨τ, hτ⟩ := s6BipartitionAction_transitive b c
  refine ⟨S6Degree10Action τ, ⟨τ, rfl⟩, ?_⟩
  change s6BipartitionEquivFin10
      (s6BipartitionAction τ (s6BipartitionEquivFin10.symm i)) = j
  rw [show s6BipartitionEquivFin10.symm i = b by rfl, hτ]
  simp [c]

/-- Every nonconstant Hamming layer is moved by the named action. -/
theorem S6Degree10_nontrivial_layer_motion
    (k : Nat) (hk1 : 1 ≤ k) (hk9 : k ≤ 9) (x : BoolSeq 10)
    (hx : x.lambda.card = k) :
    ∃ σ : Equiv.Perm (Fin 10),
      σ ∈ S6Degree10 ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x :=
  nontrivial_layer_motion_of_transitive S6Degree10 S6Degree10_transitive
    k hk1 (by omega) x hx

/-- All eleven degree-ten Hamming layers recover the full symmetry group. -/
theorem S6Degree10_sym_eq_retainedLayerSym_range_eleven
    (base : BoolSeq 10 → BoolSeq 10) :
    Sym base = retainedLayerSym base (List.range 11) := by
  simpa using sym_eq_retainedLayerSym_range_succ base

/-- Greedy intersection reaches the named group using at most eight layers. -/
theorem S6Degree10_exists_eight_retained_layers
    (base : BoolSeq 10 → BoolSeq 10) (hbase : Sym base = S6Degree10) :
    ∃ layers : List Nat,
      layers.length ≤ 8 ∧ retainedLayerSym base layers = S6Degree10 :=
  exists_retained_layers_generic S6Degree10
    S6Degree10_overgroup_rank_le_eight base hbase

/-- Every required nonconstant degree-ten layer is inhabited. -/
theorem S6Degree10_exists_boolSeq10_of_lambda_card
    (k : Nat) (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    ∃ x : BoolSeq 10, x.lambda.card = k :=
  exists_boolSeq_of_lambda_card (by omega)

/-- The faithful degree-ten `S6` standalone terminal, with no residual parameters. -/
theorem S6Degree10_actual_listed_terminal :
    Representable S6Degree10 → NoNoRepresentable S6Degree10 := by
  exact actual_listed_terminal_generic S6Degree10 S6Degree10_transitive
    S6Degree10_overgroup_rank_le_eight (by omega)

end

end BooleanQ2.DanusTransitive
