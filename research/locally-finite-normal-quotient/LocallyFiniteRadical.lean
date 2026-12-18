import Target
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.GroupTheory.Schreier
import Mathlib.Order.Zorn

namespace TwoGroupFiniteSubgroups

open Subgroup commutatorElement

/- The finite-subgroup quotient lemma and finite generation lemma are adapted from
ElonSG's contribution to Kourovka 18.61. See README.md. -/

/-- The class bound on the finite subgroups of the original proposition. -/
def FiniteClassBound (G : Type*) [Group G] (c : ℕ) : Prop :=
  ∀ H : Subgroup G, Finite H → Group.IsNilpotent H ∧ Group.nilpotencyClass H ≤ c

/-- A finite subgroup bound passes to a quotient with locally finite kernel. -/
theorem finite_class_bound_quotient {G : Type*} [Group G] {c : ℕ}
    (N : Subgroup G) [N.Normal] (hN : ∀ K : Subgroup N, K.FG → Finite K)
    (hG : FiniteClassBound G c) : FiniteClassBound (G ⧸ N) c := by
  classical
  intro H hH
  let π := QuotientGroup.mk' N
  let lift (x : H) : G := Function.surjInv (QuotientGroup.mk'_surjective N) x
  have hπ (x : H) : π (lift x) = x :=
    Function.rightInverse_surjInv (QuotientGroup.mk'_surjective N) x
  let S : Set G := Set.range lift
  let J := closure S
  have hS : S.Finite := Set.finite_range lift
  let : Finite S := Set.finite_coe_iff.mpr hS
  let : Group.FG J := Group.closure_finite_fg S
  have hmap : J.map π = H := by
    rw [MonoidHom.map_closure]
    apply closure_eq_of_le
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      rw [hπ]
      exact x.property
    · intro x hx
      exact subset_closure ⟨lift ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hπ ⟨x, hx⟩⟩
  let f := π.comp J.subtype
  have hrange : f.range = H := by simpa only [f, MonoidHom.range_comp, range_subtype] using hmap
  let : Finite f.range := hrange.symm ▸ hH
  let : Group.FG f.ker := fg_of_index_ne_zero _
  let e : f.ker →* N :=
    (J.subtype.comp f.ker.subtype).codRestrict N fun x => by
      have hx : π (x.val.val) = 1 := x.property
      exact (QuotientGroup.eq_one_iff _).mp hx
  have hEinj : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : N => (z : G)) h
  let : Group.FG e.range := Group.fg_of_surjective e.rangeRestrict_surjective
  let : Finite e.range := hN e.range inferInstance
  have hk : Finite f.ker :=
    Finite.of_injective e.rangeRestrict (fun _ _ h => hEinj (congrArg Subtype.val h))
  let : Finite J := f.finite_iff_finite_ker_range.mpr ⟨hk, inferInstance⟩
  obtain ⟨hnil, hclass⟩ := hG J inferInstance
  let : Group.IsNilpotent J := hnil
  rw [← hrange]
  exact ⟨Group.nilpotent_of_surjective f.rangeRestrict f.rangeRestrict_surjective,
    (Group.nilpotencyClass_le_of_surjective f.rangeRestrict
      f.rangeRestrict_surjective).trans hclass⟩

open scoped Pointwise

private theorem finite_fg_commutative_pGroup {G : Type*} [Group G]
    [IsMulCommutative G] [Group.FG G] (hp : IsPGroup 2 G) : Finite G := by
  classical
  obtain ⟨S, htop, hS⟩ := (Group.fg_iff (G := G)).mp inferInstance
  have aux (T : Finset G) : (closure (T : Set G) : Set G).Finite := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert x T _ ih =>
      rw [Finset.coe_insert, ← Set.singleton_union, closure_union, ← zpowers_eq_closure,
        mul_normal]
      exact (Set.finite_coe_iff.mp ((hp.isOfFinOrder (by decide) x).finite_zpowers)).mul ih
  have htopfin : (↑(⊤ : Subgroup G) : Set G).Finite := by
    simpa only [Set.Finite.coe_toFinset, htop] using aux hS.toFinset
  exact Set.finite_univ_iff.mp (by simpa using htopfin)

/-- A finitely generated nilpotent 2-group is finite. -/
theorem finite_fg_nilpotent_pGroup (G : Type*) [Group G] [Group.IsNilpotent G]
    [Group.FG G] (hp : IsPGroup 2 G) : Finite G := by
  revert hp ‹Group.FG G›
  apply Group.nilpotent_center_quotient_ind (P := fun K _ _ =>
    Group.FG K → IsPGroup 2 K → Finite K) G
  · intro K _ _ _ _
    infer_instance
  · intro K _ _ ih hfg hp
    let : Group.FG K := hfg
    let Z := center K
    let : Finite (K ⧸ Z) := ih inferInstance (hp.to_quotient Z)
    let : Z.FiniteIndex := finiteIndex_of_finite_quotient
    let : Group.FG Z := fg_of_index_ne_zero _
    exact (finite_iff_finite_and_finiteIndex Z).mpr
      ⟨finite_fg_commutative_pGroup (hp.to_subgroup Z), inferInstance⟩

theorem class_three_of_four_element_sets {G : Type*} [Group G]
    (hbound : FiniteClassBound G 3)
    (hfour : ∀ a b c d : G, Finite (closure ({a, b, c, d} : Set G))) :
    Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ 3 := by
  have htop : upperCentralSeries G 3 = ⊤ := by
    rw [eq_top_iff]
    intro a _
    rw [mem_upperCentralSeries_succ_iff]
    intro b
    rw [mem_upperCentralSeries_succ_iff]
    intro c
    rw [mem_upperCentralSeries_succ_iff]
    intro d
    rw [upperCentralSeries_zero, mem_bot]
    let H := closure ({a, b, c, d} : Set G)
    let aH : H := ⟨a, subset_closure (by simp)⟩
    let bH : H := ⟨b, subset_closure (by simp)⟩
    let cH : H := ⟨c, subset_closure (by simp)⟩
    let dH : H := ⟨d, subset_closure (by simp)⟩
    obtain ⟨hH, hclass⟩ := hbound H (hfour a b c d)
    let : Group.IsNilpotent H := hH
    have htopH : upperCentralSeries H 3 = ⊤ :=
      upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr hclass
    have haH : aH ∈ upperCentralSeries H 3 := htopH.symm ▸ mem_top aH
    have hcomm : ⁅⁅⁅aH, bH⁆, cH⁆, dH⁆ = 1 := by
      rw [mem_upperCentralSeries_succ_iff] at haH
      have hbH := haH bH
      rw [mem_upperCentralSeries_succ_iff] at hbH
      have hcH := hbH cH
      rw [mem_upperCentralSeries_succ_iff] at hcH
      simpa only [upperCentralSeries_zero, mem_bot] using hcH dH
    exact congrArg H.subtype hcomm
  let : Group.IsNilpotent G := ⟨3, htop⟩
  exact ⟨inferInstance, upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp htop⟩

def LocallyFinite (G : Type*) [Group G] : Prop :=
  ∀ K : Subgroup G, K.FG → Finite K

private theorem fg_map_of_fg {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (K : Subgroup G) (fgK : K.FG) : (K.map f).FG := by
  obtain ⟨S, rfl, hS⟩ := (Subgroup.fg_iff K).mp fgK
  rw [MonoidHom.map_closure]
  exact (Subgroup.fg_iff _).mpr ⟨f '' S, rfl, hS.image f⟩

private theorem locallyFinite_injective {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (inj : Function.Injective f) (localQ : LocallyFinite Q) :
    LocallyFinite G := by
  intro K fgK
  have finiteImage := localQ (K.map f) (fg_map_of_fg f K fgK)
  let e := K.equivMapOfInjective f inj
  exact Finite.of_injective e e.injective

private theorem locallyFinite_extension {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (localKernel : LocallyFinite f.ker) (localQ : LocallyFinite Q) :
    LocallyFinite G := by
  intro K fgK
  let g := f.comp K.subtype
  have : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr fgK
  have : Finite g.range := by
    rw [show g = f.comp K.subtype from rfl, MonoidHom.range_comp, Subgroup.range_subtype]
    exact localQ (K.map f) (fg_map_of_fg f K fgK)
  have : Group.FG g.ker := fg_of_index_ne_zero _
  let e : g.ker →* f.ker :=
    (K.subtype.comp g.ker.subtype).codRestrict _ (fun x => x.property)
  have inj : Function.Injective e := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => (z : G)) h))
  have : Group.FG e.range := Group.fg_of_surjective e.rangeRestrict_surjective
  have finiteImage := localKernel e.range ((Group.fg_iff_subgroup_fg e.range).mp inferInstance)
  have finiteKernel : Finite g.ker :=
    Finite.of_injective e.rangeRestrict (fun _ _ h => inj (congrArg Subtype.val h))
  exact g.finite_iff_finite_ker_range.mpr ⟨finiteKernel, inferInstance⟩

theorem nonnilpotent_quotient_of_locallyFinite_normal
    {G : Type*} [Group G] (hp : IsPGroup 2 G) (bound : FiniteClassBound G 3)
    (N : Subgroup G) [N.Normal] (localN : LocallyFinite N) (nonnil : ¬ Group.IsNilpotent G) :
    IsPGroup 2 (G ⧸ N) ∧ FiniteClassBound (G ⧸ N) 3 ∧ ¬ Group.IsNilpotent (G ⧸ N) := by
  have pQuotient := hp.to_quotient N
  refine ⟨pQuotient, finite_class_bound_quotient N localN bound, ?_⟩
  intro nilQuotient
  have localQuotient : LocallyFinite (G ⧸ N) := by
    intro K fgK
    let : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr fgK
    exact finite_fg_nilpotent_pGroup K (pQuotient.to_subgroup K)
  let q := QuotientGroup.mk' N
  let e : q.ker →* N := q.ker.subtype.codRestrict N (fun x =>
    (QuotientGroup.eq_one_iff x.val).mp x.property)
  have inj : Function.Injective e := fun _ _ eq => Subtype.ext
    (congrArg (fun n : N => (n : G)) eq)
  have localG := locallyFinite_extension q (locallyFinite_injective e inj localN) localQuotient
  exact nonnil (class_three_of_four_element_sets bound fun a b c d =>
    localG _ ((Subgroup.fg_iff _).mpr ⟨{a, b, c, d}, rfl, by simp⟩)).1

private theorem locallyFinite_sSup_of_directed
    {G : Type*} [Group G] (family : Set (Subgroup G))
    (nonempty : family.Nonempty) (directed : DirectedOn (· ≤ ·) family)
    (localFamily : ∀ A ∈ family, LocallyFinite A) : LocallyFinite (sSup family : Subgroup G) := by
  intro J fgJ
  let M := sSup family
  let A := J.map M.subtype
  obtain ⟨S, generates, finiteS⟩ := (Subgroup.fg_iff A).mp (fg_map_of_fg M.subtype J fgJ)
  have subM : S ⊆ (M : Set G) := fun _ hx => by
    have inA := Subgroup.subset_closure hx
    rw [generates] at inA
    obtain ⟨y, _, rfl⟩ := Subgroup.mem_map.mp inA
    exact y.property
  let sets := (fun B : Subgroup G => (B : Set G)) '' family
  have nonemptySets : sets.Nonempty := nonempty.image _
  have directedSets : DirectedOn (· ⊆ ·) sets := by
    rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩
    obtain ⟨D, hD, hBD, hCD⟩ := directed B hB C hC
    exact ⟨D, ⟨D, hD, rfl⟩, hBD, hCD⟩
  have subUnion : S ⊆ ⋃₀ sets := by
    intro x hx
    obtain ⟨B, hB, hb⟩ := (Subgroup.mem_sSup_of_directedOn nonempty directed).mp (subM hx)
    exact Set.mem_sUnion.mpr ⟨B, ⟨B, hB, rfl⟩, hb⟩
  obtain ⟨_, ⟨B, hB, rfl⟩, subB⟩ :=
    directedSets.exists_mem_subset_of_finite_of_subset_sUnion nonemptySets finiteS subUnion
  have leB : A ≤ B := by
    rw [← generates, Subgroup.closure_le]
    exact subB
  let e := Subgroup.subgroupOfEquivOfLe leB
  have fgA : Group.FG A := (Group.fg_iff_subgroup_fg A).mpr (fg_map_of_fg M.subtype J fgJ)
  have : Group.FG (A.subgroupOf B) := Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have finiteSub := localFamily B hB (A.subgroupOf B)
    ((Group.fg_iff_subgroup_fg (A.subgroupOf B)).mp inferInstance)
  have finiteA : Finite A := Finite.of_injective e.symm e.symm.injective
  let mapJ := J.equivMapOfInjective M.subtype M.subtype_injective
  exact Finite.of_injective mapJ mapJ.injective

theorem exists_maximal_locallyFinite_normal {G : Type*} [Group G] :
    ∃ N : Subgroup G, N.Normal ∧ LocallyFinite N ∧
      ∀ M : Subgroup G, M.Normal → LocallyFinite M → N ≤ M → M = N := by
  classical
  let eligible : Set (Subgroup G) := {N | N.Normal ∧ LocallyFinite N}
  have botEligible : (⊥ : Subgroup G) ∈ eligible :=
    ⟨inferInstance, fun _ _ => inferInstance⟩
  obtain ⟨N, _, maximal⟩ := zorn_le_nonempty₀ eligible (fun family sub chain B hB => by
    have nonempty : family.Nonempty := ⟨B, hB⟩
    refine ⟨sSup family, ⟨Subgroup.sSup_normal _ (fun C hC => (sub hC).1), ?_⟩,
      fun C hC => le_sSup hC⟩
    exact locallyFinite_sSup_of_directed family nonempty chain.directedOn
      (fun C hC => (sub hC).2)) ⊥ botEligible
  exact ⟨N, maximal.1.1, maximal.1.2,
    fun M normal localM hNM => le_antisymm (maximal.2 ⟨normal, localM⟩ hNM) hNM⟩

theorem locallyFinite_normal_quotient_trivial
    {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (localN : LocallyFinite N)
    (maximal : ∀ M : Subgroup G, M.Normal → LocallyFinite M → N ≤ M → M = N)
    (K : Subgroup (G ⧸ N)) [K.Normal] (localK : LocallyFinite K) : K = ⊥ := by
  let q := QuotientGroup.mk' N
  let M := K.comap q
  let f : M →* K := (q.comp M.subtype).codRestrict K (fun x => x.property)
  have hN : N ≤ M := by
    intro x hx
    change q x ∈ K
    have qx : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [qx]
    exact K.one_mem
  let e : f.ker →* N := (M.subtype.comp f.ker.subtype).codRestrict N
    (fun x => (QuotientGroup.eq_one_iff x.val.val).mp
      (congrArg (fun z : K => z.val) x.property))
  have inj : Function.Injective e := fun _ _ eq =>
    Subtype.ext (Subtype.ext (congrArg (fun n : N => n.val) eq))
  have localM := locallyFinite_extension f (locallyFinite_injective e inj localN) localK
  have eqN := maximal M inferInstance localM hN
  apply le_antisymm _ bot_le
  intro y hy
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
  have hg : g ∈ M := hy
  rw [eqN] at hg
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr hg)

theorem counterexample_with_no_nontrivial_locallyFinite_normal
    {G : Type*} [Group G] (hp : IsPGroup 2 G) (bound : FiniteClassBound G 3)
    (nonnil : ¬ Group.IsNilpotent G) :
    ∃ N : Subgroup G, ∃ _h : N.Normal, IsPGroup 2 (G ⧸ N) ∧
      FiniteClassBound (G ⧸ N) 3 ∧ ¬ Group.IsNilpotent (G ⧸ N) ∧
      ∀ K : Subgroup (G ⧸ N), K.Normal → LocallyFinite K → K = ⊥ := by
  obtain ⟨N, normal, localN, maximal⟩ := exists_maximal_locallyFinite_normal (G := G)
  obtain ⟨hP, hBound, hNon⟩ := nonnilpotent_quotient_of_locallyFinite_normal hp bound N localN nonnil
  exact ⟨N, normal, hP, hBound, hNon, fun K _ localK =>
    locallyFinite_normal_quotient_trivial N localN maximal K localK⟩

end TwoGroupFiniteSubgroups

#print axioms TwoGroupFiniteSubgroups.nonnilpotent_quotient_of_locallyFinite_normal
#print axioms TwoGroupFiniteSubgroups.counterexample_with_no_nontrivial_locallyFinite_normal
