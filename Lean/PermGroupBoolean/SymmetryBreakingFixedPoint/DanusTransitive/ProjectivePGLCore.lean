import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PrimitivePSL28

/-! Generic finite-field projective action and retained-layer surgery. -/

open PermGroupBoolean

namespace BooleanFixedPointSymmetry.DanusTransitive

open BoolSeq

noncomputable section

namespace ProjectivePGL

variable {K : Type} [Field K]

abbrev Line (K : Type) := Option K

noncomputable def translation (a : K) : Equiv.Perm (Line K) :=
  Equiv.optionCongr (Equiv.addRight a)

noncomputable def dilation (u : Kˣ) : Equiv.Perm (Line K) :=
  Equiv.optionCongr
    { toFun := fun x => (u : K) * x
      invFun := fun x => (↑u⁻¹ : K) * x
      left_inv := by intro x; simp [← mul_assoc]
      right_inv := by intro x; simp [← mul_assoc] }

private noncomputable def invPoint : Line K → Line K := by
  classical
  exact fun z => match z with
    | none => some 0
    | some x => if x = 0 then none else some x⁻¹

private theorem invPoint_involutive : Function.Involutive (invPoint (K := K)) := by
  classical
  intro z
  rcases z with _ | x
  · simp [invPoint]
  · by_cases hx : x = 0
    · simp [invPoint, hx]
    · simp [invPoint, hx, inv_ne_zero hx]

noncomputable def inversion : Equiv.Perm (Line K) :=
  { toFun := invPoint
    invFun := invPoint
    left_inv := invPoint_involutive
    right_inv := invPoint_involutive }

@[simp] theorem inversion_none : inversion (K := K) none = some 0 := rfl

@[simp] theorem inversion_zero : inversion (K := K) (some 0) = none := by
  simp [inversion, invPoint]

@[simp] theorem inversion_some (x : K) (hx : x ≠ 0) :
    inversion (K := K) (some x) = some x⁻¹ := by
  simp [inversion, invPoint, hx]

variable {n : Nat} (e : Line K ≃ Fin n)

noncomputable def relabel (σ : Equiv.Perm (Line K)) : Equiv.Perm (Fin n) :=
  e.symm.trans (σ.trans e)

noncomputable def generators : Set (Equiv.Perm (Fin n)) :=
  ({σ | ∃ a : K, σ = relabel e (translation a)} ∪
   {σ | ∃ u : Kˣ, σ = relabel e (dilation u)} ∪
   {relabel e inversion})

noncomputable def Natural : Subgroup (Equiv.Perm (Fin n)) :=
  Subgroup.closure (generators e)

 theorem translation_mem (a : K) : relabel e (translation a) ∈ Natural e := by
  apply Subgroup.subset_closure
  exact Or.inl (Or.inl ⟨a, rfl⟩)

 theorem dilation_mem (u : Kˣ) : relabel e (dilation u) ∈ Natural e := by
  apply Subgroup.subset_closure
  exact Or.inl (Or.inr ⟨u, rfl⟩)

 theorem inversion_mem : relabel e (inversion (K := K)) ∈ Natural e := by
  apply Subgroup.subset_closure
  exact Or.inr (Set.mem_singleton _)

 theorem transitive (i j : Fin n) :
    ∃ σ : Equiv.Perm (Fin n), σ ∈ Natural e ∧ σ i = j := by
  classical
  let x := e.symm i
  let y := e.symm j
  have hi : e x = i := by simp [x]
  have hj : e y = j := by simp [y]
  rcases x with _ | x
  · rcases y with _ | y
    · exact ⟨1, (Natural e).one_mem, hi.symm.trans hj⟩
    · let τ := relabel e (translation y)
      let ι := relabel e (inversion (K := K))
      refine ⟨τ * ι, (Natural e).mul_mem (translation_mem e y) (inversion_mem e), ?_⟩
      rw [← hi, ← hj]
      simp [τ, ι, relabel, translation, inversion, invPoint]
  · rcases y with _ | y
    · let τ := relabel e (translation (-x))
      let ι := relabel e (inversion (K := K))
      refine ⟨ι * τ, (Natural e).mul_mem (inversion_mem e) (translation_mem e (-x)), ?_⟩
      rw [← hi, ← hj]
      simp [τ, ι, relabel, translation, inversion, invPoint]
    · let τ := relabel e (translation (y - x))
      refine ⟨τ, translation_mem e (y - x), ?_⟩
      rw [← hi, ← hj]
      simp [τ, relabel, translation, sub_eq_add_neg, add_assoc]

private theorem normalize_from_infinity (y z : K) (hyz : y ≠ z) :
    ∃ g : Natural e,
      g.1 (e none) = e none ∧ g.1 (e (some y)) = e (some 0) ∧
      g.1 (e (some z)) = e (some 1) := by
  classical
  have hd : z - y ≠ 0 := sub_ne_zero.mpr hyz.symm
  let u : Kˣ := Units.mk0 (z - y) hd
  let τ := relabel e (translation (-y))
  let δ := relabel e (dilation u⁻¹)
  refine ⟨⟨δ * τ, (Natural e).mul_mem (dilation_mem e u⁻¹)
    (translation_mem e (-y))⟩, ?_⟩
  simp [δ, τ, relabel, translation, dilation, u, sub_eq_add_neg]
  exact inv_mul_cancel₀ (by simpa [sub_eq_add_neg] using hd)

private noncomputable def moveToInfinity (x : K) : Natural e :=
  ⟨relabel e inversion * relabel e (translation (-x)),
    (Natural e).mul_mem (inversion_mem e) (translation_mem e (-x))⟩

private theorem moveToInfinity_self (x : K) :
    (moveToInfinity e x).1 (e (some x)) = e none := by
  simp [moveToInfinity, relabel, translation, inversion, invPoint]

private theorem moveToInfinity_none (x : K) :
    (moveToInfinity e x).1 (e none) = e (some 0) := by
  simp [moveToInfinity, relabel, translation, inversion, invPoint]

private theorem moveToInfinity_other (x y : K) (h : y ≠ x) :
    (moveToInfinity e x).1 (e (some y)) = e (some (y - x)⁻¹) := by
  have hn : y + -x ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.mpr h
  simp [moveToInfinity, relabel, translation, inversion, invPoint,
    sub_eq_add_neg, hn]

 theorem normalizes_projective_triple
    (x y z : Line K) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ g : Natural e,
      g.1 (e x) = e none ∧ g.1 (e y) = e (some 0) ∧
      g.1 (e z) = e (some 1) := by
  classical
  rcases x with _ | x
  · rcases y with _ | y
    · exact (hxy rfl).elim
    · rcases z with _ | z
      · exact (hxz rfl).elim
      · exact normalize_from_infinity e y z (by intro h; apply hyz; simp [h])
  · let q := moveToInfinity e x
    rcases y with _ | y
    · rcases z with _ | z
      · exact (hyz rfl).elim
      · have hzx : z ≠ x := by intro h; apply hxz; simp [h]
        obtain ⟨g, hg0, hgy, hgz⟩ := normalize_from_infinity e 0 (z-x)⁻¹
          (inv_ne_zero (sub_ne_zero.mpr hzx)).symm
        refine ⟨g * q, ?_⟩
        simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
        rw [moveToInfinity_self, moveToInfinity_none,
          moveToInfinity_other e x z hzx, hg0, hgy, hgz]
        simp
    · have hyx : y ≠ x := by intro h; apply hxy; simp [h]
      rcases z with _ | z
      · obtain ⟨g, hg0, hgy, hgz⟩ := normalize_from_infinity e (y-x)⁻¹ 0
          (inv_ne_zero (sub_ne_zero.mpr hyx))
        refine ⟨g * q, ?_⟩
        simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
        rw [moveToInfinity_self, moveToInfinity_other e x y hyx,
          moveToInfinity_none, hg0, hgy, hgz]
        simp
      · have hzx : z ≠ x := by intro h; apply hxz; simp [h]
        have hInv : (y-x)⁻¹ ≠ (z-x)⁻¹ := by
          intro h
          have h' : y-x = z-x := inv_injective h
          have : y = z := by
            apply add_right_cancel (b := -x)
            simpa [sub_eq_add_neg] using h'
          exact hyz (congrArg Option.some this)
        obtain ⟨g, hg0, hgy, hgz⟩ := normalize_from_infinity e (y-x)⁻¹ (z-x)⁻¹ hInv
        refine ⟨g * q, ?_⟩
        simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
        rw [moveToInfinity_self, moveToInfinity_other e x y hyx,
          moveToInfinity_other e x z hzx, hg0, hgy, hgz]
        simp

end ProjectivePGL

/-- Ordered distinct triples on `Fin n`. -/
def OrderedDistinctTriple (n : Nat) :=
  {t : Fin n × Fin n × Fin n //
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}

namespace ProjectivePGL

variable {K : Type} [Field K] {n : Nat} (e : Line K ≃ Fin n)

instance : MulAction (Natural e) (OrderedDistinctTriple n) where
  smul g t := ⟨(g.1 t.1.1, g.1 t.1.2.1, g.1 t.1.2.2),
    g.1.injective.ne t.2.1, g.1.injective.ne t.2.2.1,
    g.1.injective.ne t.2.2.2⟩
  one_smul t := by
    apply Subtype.ext
    change (((1 : Natural e).1 t.1.1), ((1 : Natural e).1 t.1.2.1),
      ((1 : Natural e).1 t.1.2.2)) = t.1
    simp
  mul_smul g h t := by
    apply Subtype.ext
    change ((g.1 * h.1) t.1.1, (g.1 * h.1) t.1.2.1,
      (g.1 * h.1) t.1.2.2) =
      (g.1 (h.1 t.1.1), g.1 (h.1 t.1.2.1), g.1 (h.1 t.1.2.2))
    simp

noncomputable def standardTriple : OrderedDistinctTriple n :=
  ⟨(e none, e (some 0), e (some 1)), by simp⟩

 theorem normalizes_ordered_triple (t : OrderedDistinctTriple n) :
    ∃ g : Natural e, g • t = standardTriple e := by
  classical
  let x := e.symm t.1.1
  let y := e.symm t.1.2.1
  let z := e.symm t.1.2.2
  have hxy : x ≠ y := by
    intro h; apply t.2.1; simpa [x,y] using congrArg e h
  have hxz : x ≠ z := by
    intro h; apply t.2.2.1; simpa [x,z] using congrArg e h
  have hyz : y ≠ z := by
    intro h; apply t.2.2.2; simpa [y,z] using congrArg e h
  obtain ⟨g,hgx,hgy,hgz⟩ := normalizes_projective_triple e x y z hxy hxz hyz
  refine ⟨g, Subtype.ext ?_⟩
  change (g.1 t.1.1, g.1 t.1.2.1, g.1 t.1.2.2) =
    (e none, e (some 0), e (some 1))
  have hgx' : g.1 t.1.1 = e none := by simpa [x] using hgx
  have hgy' : g.1 t.1.2.1 = e (some 0) := by simpa [y] using hgy
  have hgz' : g.1 t.1.2.2 = e (some 1) := by simpa [z] using hgz
  rw [hgx',hgy',hgz']

instance orderedTriple_isPretransitive :
    MulAction.IsPretransitive (Natural e) (OrderedDistinctTriple n) := by
  constructor
  intro t u
  obtain ⟨g,hgt⟩ := normalizes_ordered_triple e t
  obtain ⟨h,hhu⟩ := normalizes_ordered_triple e u
  refine ⟨h⁻¹*g, ?_⟩
  rw [mul_smul,hgt,←hhu,inv_smul_smul]

end ProjectivePGL

/-- Orbit--stabilizer divisibility from any finite pretransitive action. -/
theorem card_dvd_of_finite_pretransitive_action
    (G Ω : Type) [Group G] [Finite G] [MulAction G Ω]
    [MulAction.IsPretransitive G Ω] [Nonempty Ω] [Finite Ω] :
    Nat.card Ω ∣ Nat.card G := by
  let b : Ω := Classical.choice (inferInstance : Nonempty Ω)
  let H := MulAction.stabilizer G b
  have horbit : Nat.card Ω = Nat.card ↥(MulAction.orbit G b) := by
    rw [MulAction.orbit_eq_univ]
    exact (Nat.card_congr (Equiv.Set.univ Ω)).symm
  have hindex : Nat.card ↥(MulAction.orbit G b) = H.index := by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G b)]
    exact H.index_eq_card.symm
  rw [horbit,hindex]
  exact ⟨Nat.card H, H.index_mul_card.symm⟩

/-! Generic retained-layer descent. -/

theorem sym_eq_retainedLayerSym_range_succ {n : Nat}
    (base : BoolSeq n → BoolSeq n) :
    Sym base = retainedLayerSym base (List.range (n+1)) := by
  apply le_antisymm
  · intro σ hσ
    rw [mem_retainedLayerSym_iff]
    intro k _ x _
    exact hσ x
  · intro σ hσ x
    rw [mem_retainedLayerSym_iff] at hσ
    have hxle : x.lambda.card ≤ n := by simpa using x.lambda.card_le_univ
    exact hσ x.lambda.card (by simp; omega) x rfl

def descendLayerSymGeneric {n : Nat} (base : BoolSeq n → BoolSeq n) :
    Subgroup (Equiv.Perm (Fin n)) → List Nat → Subgroup (Equiv.Perm (Fin n))
  | H, [] => H
  | H, k::ks => descendLayerSymGeneric base (H ⊓ layerSym base k) ks

theorem descendLayerSymGeneric_eq_inf_retained {n : Nat}
    (base : BoolSeq n → BoolSeq n) (H : Subgroup (Equiv.Perm (Fin n)))
    (layers : List Nat) :
    descendLayerSymGeneric base H layers = H ⊓ retainedLayerSym base layers := by
  induction layers generalizing H with
  | nil => simp [descendLayerSymGeneric,retainedLayerSym]
  | cons k ks ih =>
      rw [descendLayerSymGeneric,ih,retainedLayerSym]
      simp only [inf_assoc,inf_left_comm,inf_comm]

theorem target_le_descendLayerSymGeneric {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (base : BoolSeq n → BoolSeq n)
    (hbase : Sym base = G) (H : Subgroup (Equiv.Perm (Fin n))) (hGH : G ≤ H)
    (layers : List Nat) : G ≤ descendLayerSymGeneric base H layers := by
  induction layers generalizing H with
  | nil => simpa [descendLayerSymGeneric]
  | cons k ks ih =>
      apply ih (H := H ⊓ layerSym base k)
      refine le_inf hGH ?_
      intro σ hσ x _
      have : σ ∈ Sym base := by simpa [hbase]
      exact this x

theorem exists_strict_hamming_descent_generic {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (base : BoolSeq n → BoolSeq n)
    (hbase : Sym base = G) (H : Subgroup (Equiv.Perm (Fin n)))
    (hGH : G ≤ H) (hne : H ≠ G) :
    ∃ k ∈ List.range (n+1), H ⊓ layerSym base k < H := by
  classical
  by_contra h
  push_neg at h
  have hHlayer : ∀ k ∈ List.range (n+1), H ≤ layerSym base k := by
    intro k hk
    have hle : H ⊓ layerSym base k ≤ H := inf_le_left
    have hnlt := h k hk
    have heq : H ⊓ layerSym base k = H := by
      apply le_antisymm hle
      by_contra hnle
      have hne' : H ⊓ layerSym base k ≠ H := by
        intro heq
        apply hnle
        rw [heq]
      exact hnlt (lt_of_le_of_ne hle hne')
    rw [←heq]
    exact inf_le_right
  have hHall : H ≤ retainedLayerSym base (List.range (n+1)) := by
    intro σ hσ
    rw [mem_retainedLayerSym_iff]
    intro k hk
    exact hHlayer k hk hσ
  have hHG : H ≤ G := by
    rw [←hbase,sym_eq_retainedLayerSym_range_succ]
    exact hHall
  exact hne (le_antisymm hHG hGH)

theorem exists_greedy_retained_layers_generic {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (base : BoolSeq n → BoolSeq n)
    (hbase : Sym base = G) (H : Subgroup (Equiv.Perm (Fin n))) (hGH : G ≤ H) :
    ∃ layers : List Nat,
      descendLayerSymGeneric base H layers = G ∧
      layers.length ≤ factorMultiplicity G.index - factorMultiplicity H.index := by
  classical
  let rG := factorMultiplicity G.index
  have aux : ∀ d : Nat, ∀ K : Subgroup (Equiv.Perm (Fin n)),
      G ≤ K → rG - factorMultiplicity K.index = d →
      ∃ layers : List Nat, descendLayerSymGeneric base K layers = G ∧ layers.length ≤ d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro K hGK hd
      by_cases hKG : K = G
      · subst K; exact ⟨[],by simp [descendLayerSymGeneric],by simp⟩
      · obtain ⟨k,_hk,hstrict⟩ := exists_strict_hamming_descent_generic G base hbase K hGK hKG
        let K' := K ⊓ layerSym base k
        have hGK' : G ≤ K' := target_le_descendLayerSymGeneric G base hbase K hGK [k]
        have hrise : factorMultiplicity K.index < factorMultiplicity K'.index :=
          factorMultiplicity_index_lt_of_strictSubgroup hstrict
        have hrK' : factorMultiplicity K'.index ≤ rG := by
          apply factorMultiplicity_le_of_dvd (subgroupIndex_ne_zero K') (subgroupIndex_ne_zero G)
          exact Subgroup.index_dvd_of_le hGK'
        have hdiff : rG - factorMultiplicity K'.index < d := by omega
        obtain ⟨layers,hend,hlen⟩ := ih _ hdiff K' hGK' rfl
        refine ⟨k::layers,?_,by simp; omega⟩
        simpa [descendLayerSymGeneric,K'] using hend
  exact aux (rG-factorMultiplicity H.index) H hGH rfl

theorem exists_retained_layers_generic {n budget : Nat}
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hrank : factorMultiplicity G.index ≤ budget)
    (base : BoolSeq n → BoolSeq n) (hbase : Sym base = G) :
    ∃ layers : List Nat, layers.length ≤ budget ∧ retainedLayerSym base layers = G := by
  obtain ⟨layers,hend,hlen⟩ := exists_greedy_retained_layers_generic G base hbase ⊤ le_top
  refine ⟨layers,?_,?_⟩
  · have htop : factorMultiplicity (⊤ : Subgroup (Equiv.Perm (Fin n))).index = 0 := by
      have hi : (⊤ : Subgroup (Equiv.Perm (Fin n))).index = 1 := by simp
      rw [hi,factorMultiplicity,Nat.factorization_one]
      rfl
    rw [htop,Nat.sub_zero] at hlen
    exact hlen.trans hrank
  · rw [descendLayerSymGeneric_eq_inf_retained] at hend
    simpa using hend

theorem omitted_nontrivial_layer_generic {n budget : Nat} (hbudget : budget < n-1)
    (layers : List Nat) (hlen : layers.length ≤ budget) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ n-1 ∧ k ∉ layers := by
  classical
  by_contra h
  push_neg at h
  have hsub : Finset.Icc 1 (n-1) ⊆ layers.toFinset := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    simpa using h k hk.1 hk.2
  have hc := Finset.card_le_card hsub
  have ht := List.toFinset_card_le layers
  rw [Nat.card_Icc] at hc
  omega

theorem nontrivial_layer_motion_of_transitive {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n)))
    (htrans : ∀ i j : Fin n, ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ i = j)
    (k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n-1) (x : BoolSeq n)
    (hx : x.lambda.card = k) :
    ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  classical
  have hne : x.lambda.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have : k=0 := by simpa [he] using hx.symm
    omega
  obtain ⟨i,hi⟩ := hne
  have hnall : x.lambda ≠ Finset.univ := by
    intro h
    have hc := congrArg Finset.card h
    simp at hc
    omega
  obtain ⟨j,hj⟩ : ∃ j : Fin n, j ∉ x.lambda := by
    simpa [Finset.eq_univ_iff_forall] using hnall
  obtain ⟨σ,hσG,hσji⟩ := htrans j i
  refine ⟨σ,hσG,?_,?_⟩
  · intro hσ
    have : j=i := by simpa [hσ] using hσji
    exact hj (this ▸ hi)
  · intro heq
    have hback : σ.symm i = j := by apply σ.injective; simpa using hσji.symm
    have hmem : j ∈ (x.rightAct σ).lambda := by
      rw [BoolSeq.lambda_rightAct]
      exact Finset.mem_map.mpr ⟨i,hi,hback⟩
    rw [heq] at hmem
    exact hj hmem

theorem exists_boolSeq_of_lambda_card {n k : Nat} (hk : k ≤ n) :
    ∃ x : BoolSeq n, x.lambda.card = k := by
  classical
  have hk' : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa
  obtain ⟨s,_hs,hscard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) hk'
  let x : BoolSeq n := fun i => decide (i∈s)
  refine ⟨x,?_⟩
  have : x.lambda=s := by ext i; simp [x,BoolSeq.lambda]
  rw [this,hscard]

theorem actual_listed_terminal_generic {n budget : Nat} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (htrans : ∀ i j : Fin n, ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ i = j)
    (hrank : factorMultiplicity G.index ≤ budget) (hbudget : budget < n-1) :
    Representable G → SymmetryBreakingFixedPointRepresentable G := by
  intro hrep
  letI : Fintype G := Fintype.ofFinite G
  exact BooleanFixedPointSymmetry.TailFSurgery.symmetryBreakingFixedPointRepresentable_of_representable_of_exactFixedPointFreeTerminal
      (G := G) hrep fun base hbaseSym hbaseFixedPointFree => by
      obtain ⟨layers,hlen,hretain⟩ := exists_retained_layers_generic G hrank base hbaseSym
      obtain ⟨k,hk1,hkn,hknot⟩ := omitted_nontrivial_layer_generic hbudget layers hlen
      exact symmetryBreakingFixedPointRepresentable_of_exact_fixedPointFree_retained_layers G base hbaseSym hbaseFixedPointFree
        layers k hknot hretain (exists_boolSeq_of_lambda_card (by omega))
        (nontrivial_layer_motion_of_transitive G htrans k hk1 hkn)

end

end BooleanFixedPointSymmetry.DanusTransitive
