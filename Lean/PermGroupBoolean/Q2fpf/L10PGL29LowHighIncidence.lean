import PermGroupBoolean.Q2fpf.L10PGL29ProjectiveCore

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf.L10PGL29

noncomputable section
open BoolSeq

/-- Pointwise form of ordered-triple transitivity. -/
theorem PGL29Natural_three_transitive
    (a b c A B C : Fin 10)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ∃ g : Equiv.Perm (Fin 10), g ∈ PGL29Natural ∧
      g a = A ∧ g b = B ∧ g c = C := by
  let s : PGL29OrderedTriple := ⟨(a, b, c), hab, hac, hbc⟩
  let t : PGL29OrderedTriple := ⟨(A, B, C), hAB, hAC, hBC⟩
  obtain ⟨g, hg⟩ :=
    (inferInstance : MulAction.IsPretransitive PGL29Natural PGL29OrderedTriple).exists_smul_eq s t
  refine ⟨g.1, g.2, ?_⟩
  have hv := congrArg Subtype.val hg
  exact ⟨congrArg Prod.fst hv,
    congrArg (fun q => q.2.1) hv, congrArg (fun q => q.2.2) hv⟩

/-- Interpolate an arbitrary permutation on at most three points by a
fractional-linear transformation. -/
theorem PGL29Natural_agrees_on_small_subset
    (u : Finset (Fin 10)) (hu : u.card ≤ 3) (π : Equiv.Perm (Fin 10)) :
    ∃ g : Equiv.Perm (Fin 10), g ∈ PGL29Natural ∧ ∀ i ∈ u, g i = π i := by
  classical
  obtain ⟨t, hut, ht⟩ :=
    Finset.exists_superset_card_eq hu (by norm_num : 3 ≤ Fintype.card (Fin 10))
  let e : Fin 3 ≃ ↥t := Fintype.equivOfCardEq (by simpa using ht.symm)
  let a : Fin 10 := (e 0).1
  let b : Fin 10 := (e 1).1
  let c : Fin 10 := (e 2).1
  have hab : a ≠ b := by
    intro h; have : (0 : Fin 3) = 1 := e.injective (Subtype.ext h); omega
  have hac : a ≠ c := by
    intro h; have : (0 : Fin 3) = 2 := e.injective (Subtype.ext h); omega
  have hbc : b ≠ c := by
    intro h; have : (1 : Fin 3) = 2 := e.injective (Subtype.ext h); omega
  obtain ⟨g, hg, hga, hgb, hgc⟩ := PGL29Natural_three_transitive
    a b c (π a) (π b) (π c) hab hac hbc
    (π.injective.ne hab) (π.injective.ne hac) (π.injective.ne hbc)
  refine ⟨g, hg, ?_⟩
  intro i hi
  have hit : i ∈ t := hut hi
  let q : Fin 3 := e.symm ⟨i, hit⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hq with hq | hq | hq
  · have hi' : i = a := by
      have := congrArg (fun z : Fin 3 => (e z).1) hq
      simpa [q, a] using this
    simpa [hi'] using hga
  · have hi' : i = b := by
      have := congrArg (fun z : Fin 3 => (e z).1) hq
      simpa [q, b] using this
    simpa [hi'] using hgb
  · have hi' : i = c := by
      have := congrArg (fun z : Fin 3 => (e z).1) hq
      simpa [q, c] using this
    simpa [hi'] using hgc

/-- For a source block of size at most two, its setwise stabilizer is transitive
on each membership block. -/
theorem PGL29Natural_card_le_two_stabilizer_moves
    (s : Finset (Fin 10)) (hs : s.card ≤ 2) (i j : Fin 10)
    (hsame : (i ∈ s ↔ j ∈ s)) :
    ∃ g : Equiv.Perm (Fin 10), g ∈ PGL29Natural ∧
      Finset.map g.toEmbedding s = s ∧ g i = j := by
  classical
  let π : Equiv.Perm (Fin 10) := Equiv.swap i j
  let u := insert i s
  have hu : u.card ≤ 3 := (Finset.card_insert_le i s).trans (by omega)
  obtain ⟨g, hg, hagree⟩ := PGL29Natural_agrees_on_small_subset u hu π
  have hgi : g i = j := by rw [hagree i (by simp [u])]; simp [π]
  have hmaps : ∀ z ∈ s, g z ∈ s := by
    intro z hz
    rw [hagree z (by simp [u, hz])]
    by_cases hzi : z = i
    · subst z; simpa [π] using hsame.mp hz
    · by_cases hzj : z = j
      · subst z; simpa [π] using hsame.mpr hz
      · simpa [π, Equiv.swap_apply_def, hzi, hzj] using hz
  refine ⟨g, hg, ?_, hgi⟩
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    rw [Finset.mem_map_equiv] at hz
    have := hmaps (g.symm z) hz
    simpa using this
  · simp

/-- The same statement for a source or its complement of size at most two. -/
theorem PGL29Natural_endpoint_stabilizer_moves
    (s : Finset (Fin 10)) (hsize : s.card ≤ 2 ∨ sᶜ.card ≤ 2)
    (i j : Fin 10) (hsame : (i ∈ s ↔ j ∈ s)) :
    ∃ g : Equiv.Perm (Fin 10), g ∈ PGL29Natural ∧
      Finset.map g.toEmbedding s = s ∧ g i = j := by
  classical
  rcases hsize with hs | hs
  · exact PGL29Natural_card_le_two_stabilizer_moves s hs i j hsame
  · obtain ⟨g, hg, hgc, hij⟩ :=
      PGL29Natural_card_le_two_stabilizer_moves sᶜ hs i j (by
        simpa only [Finset.mem_compl, not_congr] using not_congr hsame)
    refine ⟨g, hg, ?_, hij⟩
    ext z
    have hc : (g.symm z ∈ sᶜ ↔ z ∈ sᶜ) := by
      have he := congrArg (fun u => z ∈ u) hgc
      simp only [Finset.mem_map_equiv] at he
      exact iff_of_eq he
    simp only [Finset.mem_map_equiv, Finset.mem_compl] at hc ⊢
    tauto

private theorem boolSeq_eq_of_lambda_eq {x z : BoolSeq 10}
    (h : x.lambda = z.lambda) : x = z := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simpa only [← BoolSeq.mem_lambda, h]

private theorem rightAct_eq_of_map_lambda_eq
    (x : BoolSeq 10) (g : Equiv.Perm (Fin 10))
    (h : Finset.map g.toEmbedding x.lambda = x.lambda) :
    x.rightAct g = x := by
  apply boolSeq_eq_of_lambda_eq
  rw [BoolSeq.lambda_rightAct]
  have h' := congrArg (Finset.map g.symm.toEmbedding) h
  simpa [Finset.map_map] using h'.symm

/-- Source transport on endpoint families (`0,1,2,8,9,10`). -/
theorem PGL29Natural_endpoint_source_transport
    (x : BoolSeq 10) (σ : Equiv.Perm (Fin 10))
    (hsize : x.lambda.card ≤ 2 ∨ x.lambdaᶜ.card ≤ 2) :
    ∃ g : Equiv.Perm (Fin 10), g ∈ PGL29Natural ∧
      x.rightAct σ = x.rightAct g := by
  classical
  let b : Finset (Fin 10) := if x.lambda.card ≤ 2 then x.lambda else x.lambdaᶜ
  have hb : b.card ≤ 2 := by
    dsimp [b]
    split
    · assumption
    · exact hsize.resolve_left (by assumption)
  let u := Finset.map σ.symm.toEmbedding b
  have hu : u.card ≤ 3 := by simpa [u] using hb.trans (by omega)
  obtain ⟨g, hg, hagree⟩ := PGL29Natural_agrees_on_small_subset u hu σ
  refine ⟨g, hg, ?_⟩
  funext i
  have hblock : (σ i ∈ b ↔ g i ∈ b) := by
    have hmap : Finset.map g.toEmbedding u = b := by
      calc
        Finset.map g.toEmbedding u = Finset.map σ.toEmbedding u := by
          ext z
          simp only [Finset.mem_map_equiv]
          constructor
          · intro hz
            have he := hagree (g.symm z) hz
            have he' : σ (g.symm z) = z := by simpa using he.symm
            rw [← he', σ.symm_apply_apply]
            exact hz
          · intro hz
            have he := hagree (σ.symm z) hz
            have he' : g (σ.symm z) = z := by simpa using he
            rw [← he', g.symm_apply_apply]
            exact hz
        _ = b := by simp [u, Finset.map_map]
    have he := congrArg (fun v => g i ∈ v) hmap
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at he
    have hiu : (i ∈ u ↔ σ i ∈ b) := by simp [u, Finset.mem_map_equiv]
    exact hiu.symm.trans (iff_of_eq he)
  apply Bool.eq_iff_iff.mpr
  simp only [BoolSeq.rightAct_apply, ← BoolSeq.mem_lambda]
  dsimp [b] at hblock
  split at hblock
  · exact hblock
  · simpa only [Finset.mem_compl, not_iff_not] using hblock

/-- Same-`g` incidence for endpoint source weights. -/
theorem PGL29Natural_endpoint_same_g_incidence
    (x : BoolSeq 10) (σ : Equiv.Perm (Fin 10))
    (hsize : x.lambda.card ≤ 2 ∨ x.lambdaᶜ.card ≤ 2) :
    ∃ g : Equiv.Perm (Fin 10), g ∈ PGL29Natural ∧
      x.rightAct σ = x.rightAct g ∧
      ∀ y : BoolSeq 10,
        (∀ τ : Equiv.Perm (Fin 10), τ ∈ PGL29Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct σ = y.rightAct g := by
  obtain ⟨g, hg, hxg⟩ := PGL29Natural_endpoint_source_transport x σ hsize
  refine ⟨g, hg, hxg, ?_⟩
  intro y hy
  funext i
  have hsame : (x (σ i) = true ↔ x (g i) = true) := by
    have he := congrFun hxg i
    simpa only [BoolSeq.rightAct_apply] using Bool.eq_iff_iff.mp he
  obtain ⟨τ, hτ, hτx, hmove⟩ :=
    PGL29Natural_endpoint_stabilizer_moves x.lambda hsize (σ i) (g i) (by
      simpa only [BoolSeq.mem_lambda] using hsame)
  have hxτ : x.rightAct τ = x := rightAct_eq_of_map_lambda_eq x τ hτx
  have hyτ := congrFun (hy τ hτ hxτ) (σ i)
  simpa only [BoolSeq.rightAct_apply, hmove] using hyτ.symm

/-- Frobenius specialization for endpoint layers. -/
theorem PGL29Natural_frobenius_endpoint_fixedTargetGood
    (x : BoolSeq 10) (hweight : x.lambda.card ≤ 2 ∨ 8 ≤ x.lambda.card) :
    ∃ g : Equiv.Perm (Fin 10), g ∈ PGL29Natural ∧
      x.rightAct pgammaL29Frobenius = x.rightAct g ∧
      ∀ y : BoolSeq 10,
        (∀ τ : Equiv.Perm (Fin 10), τ ∈ PGL29Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct pgammaL29Frobenius = y.rightAct g := by
  apply PGL29Natural_endpoint_same_g_incidence x pgammaL29Frobenius
  rcases hweight with h | h
  · exact Or.inl h
  · right
    rw [Finset.card_compl]
    simp only [Fintype.card_fin]
    omega

end

end L10PGL29
