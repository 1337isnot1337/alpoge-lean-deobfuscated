/- Reading edition
Establishes properties of regular scalar multiplication and complementary approximate
idempotent families under p-adic scaling, proving distributivity with joins and regular
maps and additivity of relative distance across the splitting.
-/

module
public import P.ZeroEstimates.I.IdempotentFamilySplittingProperties
public import P.Auxiliary.S.ShiftCalculusOnClosedSubobjects
public import P.Auxiliary.S.ShiftedLatticeJoinUnitLemmas
public import P.Auxiliary.T.TwistedRelativeRankIdentities
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2
public import P.ZeroEstimates.R.RegularRepresentationAlgebra
public import P.Auxiliary.R.RelativeHeightCalculusInMeasuredSystems

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem pow_dvd_reg_smul_sub {P N : ℕ} {a b : O} (h : a - b ∈ Ideal.span {(P : O) ^ N}) (k i : κ × D) :
    ((P : ℤ) ^ N) ∣ reg2 ω (a • (1 : Matrix κ κ O)) k i - reg2 ω (b • (1 : Matrix κ κ O)) k i := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
  refine ⟨ω.repr (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) k.2, ?_⟩
  simp only [reg2, Matrix.smul_apply, smul_eq_mul]
  rw [← Finsupp.sub_apply, ← map_sub, ← sub_mul, ← sub_mul, ← hd]
  have e : d * (P : O) ^ N * (1 : Matrix κ κ O) k.1 i.1 * ω i.2
      = ((P : ℤ) ^ N) • (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem regSmul_mono (a : O) {S S' : T.Sub (κ × D)} (h : S ≤ S') : regSmul T ω a S ≤ regSmul T ω a S' :=
  SubmoduleModel.Sub.map_mono2 _ h

theorem regSmul_sup (a : O) (S S' : T.Sub (κ × D)) :
    regSmul T ω a (S ⊔ S') = regSmul T ω a S ⊔ regSmul T ω a S' :=
  SubmoduleModel.Sub.map_sup2 _ _ _

theorem regSmul_zero (S : T.Sub (κ × D)) : regSmul T ω (0 : O) S = ⊥ := by
  have e : reg2 ω ((0 : O) • (1 : Matrix κ κ O)) = 0 := by
    ext p q; simp [reg2]
  simp only [regSmul, regMap, e, SubmoduleModel.Sub.map_zero2]

theorem regSmul_regSmul (a b : O) (S : T.Sub (κ × D)) :
    regSmul T ω a (regSmul T ω b S) = regSmul T ω (a * b) S := by
  classical
  have e : reg2 ω (a • (1 : Matrix κ κ O)) * reg2 ω (b • (1 : Matrix κ κ O)) = reg2 ω ((a * b) • (1 : Matrix κ κ O)) := by
    rw [← reg_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  simp only [regSmul, regMap, SubmoduleModel.Sub.map_map2, e]

theorem le_regSmul_sup_of_add_eq_one (a b : O) (hab : a + b = 1) (X : T.Sub (κ × D)) :
    X ≤ regSmul T ω a X ⊔ regSmul T ω b X := by
  classical
  have h1 : reg2 ω (a • (1 : Matrix κ κ O)) + reg2 ω (b • (1 : Matrix κ κ O)) = 1 := by
    rw [← reg_add2, ← add_smul, hab, one_smul, reg_one]
  rw [SubmoduleModel.Sub.le_iff_mem]
  intro x hx
  refine SubmoduleModel.Sub.mem_sup2.mpr ⟨_, SubmoduleModel.Sub.mem_map2.mpr ⟨x, hx, rfl⟩, _, SubmoduleModel.Sub.mem_map2.mpr ⟨x, hx, rfl⟩, ?_⟩
  letI : Module ℤ T.W := T.mod
  rw [← arithmeticAction_add_apply, h1, arithmeticAction_one_apply]

theorem padicValInt_prime_pow (P : Nat.Primes) (N : ℕ) :
    padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ N) = N := by
  haveI := Fact.mk P.2
  simp [padicValInt, Int.natAbs_pow, padicValNat.prime_pow]

theorem isApproxIdempotentSeq_one_sub {P : ℕ} {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε) : IsApproxIdempotentSeq P (fun N => 1 - ε N) := by
  intro N
  refine ⟨?_, ?_⟩
  · convert (hε N).1 using 1; ring
  · convert neg_mem (hε N).2 using 1; ring

theorem sup_inf_of_le {ι : Type} [Fintype ι] {X Z : T.Sub ι} (Y : T.Sub ι) (h : X ≤ Z) :
    (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z) := by
  refine le_antisymm ?_ (le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right))
  rw [SubmoduleModel.Sub.le_iff_mem]
  intro x hx
  obtain ⟨hxy, hz⟩ := SubmoduleModel.Sub.mem_inf2.mp hx
  obtain ⟨a, ha, b, hb, rfl⟩ := SubmoduleModel.Sub.mem_sup2.mp hxy
  have hbMem : b ∈ Z.1 := by
    have := sub_mem hz ((SubmoduleModel.Sub.le_iff_mem.mp h) a ha)
    rwa [add_sub_cancel_left] at this
  exact SubmoduleModel.Sub.mem_sup2.mpr ⟨a, ha, b, SubmoduleModel.Sub.mem_inf2.mpr ⟨hb, hbMem⟩, rfl⟩

theorem regSmul_idempotent_le_tensorPow {P : Nat.Primes} (hT : T.isPadicScaling P) {η : ℕ → O}
    {v : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hWitness : IsIdempotentFamily2 T ω η v) (a : O) (N : ℕ)
    (h : a * η N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    regSmul T ω a (v κ) ≤ T.scale2 N (T.o.pow (κ × D)) := by
  have h1 : v κ ≤ regSmul T ω (η N) (T.o.pow (κ × D)) ⊔ T.scale2 N (T.o.pow (κ × D)) := by
    rw [← ((hWitness κ).2 N)]; exact le_sup_left
  refine (regSmul_mono T ω a h1).trans ?_
  rw [regSmul_sup, regSmul_regSmul]
  refine sup_le ?_ (ClosedSubmoduleTheory.map_shifted_unit_le (T := T) (N : ℝ) (reg2 ω (a • (1 : Matrix κ κ O))))
  have h2 := EvaluationDefects.map_le_sup_of_entrywise_dvd_sub (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := reg2 ω ((a * η N) • (1 : Matrix κ κ O))) (t' := reg2 ω ((0 : O) • (1 : Matrix κ κ O)))
    (fun k i => pow_dvd_reg_smul_sub ω (by rwa [sub_zero]) k i) (le_refl (T.o.pow (κ × D)))
  rw [padicValInt_prime_pow] at h2
  refine h2.trans (sup_le ?_ le_rfl)
  have h3 := regSmul_zero T ω (T.o.pow (κ × D))
  simp only [regSmul, regMap] at h3
  rw [h3]
  exact bot_le

theorem sup_inf_idempotent_le {P : Nat.Primes} (hT : T.isPadicScaling P) {η η' : ℕ → O}
    (hsum : ∀ N, η N + η' N = 1) (hProdMem7 : ∀ N, η N * η' N ∈ Ideal.span {((P : ℕ) : O) ^ N})
    {v v' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hWitness : IsIdempotentFamily2 T ω η v)
    (hv' : IsIdempotentFamily2 T ω η' v') (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSubAdmissible : IsScalarInvariant T ω S) :
    (S ⊔ v' κ) ⊓ v κ ≤ S := by
  have hmem : (S ⊔ v' κ) ⊓ v κ ∈ T.C (κ × D) :=
    (T.C _).inf_mem ((T.C _).sup_mem hS (hv' κ).1) (hWitness κ).1
  refine Closed2.le_of_le_joinShiftedUnit hmem hS fun N => ?_
  refine (le_regSmul_sup_of_add_eq_one T ω (η N) (η' N) (hsum N) _).trans (sup_le ?_ ?_)
  · refine (regSmul_mono T ω _ inf_le_left).trans ?_
    rw [regSmul_sup]
    exact sup_le_sup (hSubAdmissible _) (regSmul_idempotent_le_tensorPow T ω hT hv' _ N (hProdMem7 N))
  · exact ((regSmul_mono T ω _ inf_le_right).trans
      (regSmul_idempotent_le_tensorPow T ω hT hWitness _ N (by rw [mul_comm]; exact hProdMem7 N))).trans le_sup_right

theorem eq_sup_inf_complementary_projections {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u)
    (hu' : IsIdempotentFamily2 T ω (fun N => 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSubAdmissible : IsScalarInvariant T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    S = (S ⊓ u κ) ⊔ (S ⊓ u' κ) := by
  have p1 : ∀ N, ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N => by
    convert neg_mem (hε N).1 using 1; ring
  have hA := sup_inf_idempotent_le T ω hT (η := ε) (η' := fun N => 1 - ε N)
    (fun N => add_sub_cancel _ _) p1 hu hu' S hS hSubAdmissible
  have hB := sup_inf_idempotent_le T ω hT (η := fun N => 1 - ε N) (η' := ε)
    (fun N => sub_add_cancel _ _) (fun N => by rw [mul_comm]; exact p1 N) hu' hu S hS hSubAdmissible
  have hc : (u κ ⊔ u' κ).1 = (T.o.pow (κ × D)).1 :=
    congrArg Subtype.val (idempotentFamily_sup_inf_compl T ω hT hε hu hu' (κ := κ)).1
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  rw [SubmoduleModel.Sub.le_iff_mem]
  intro x hx
  have hxo : x ∈ (u κ ⊔ u' κ).1 := by
    rw [hc]; exact hSo hx
  obtain ⟨y, hy, z, hz, rfl⟩ := SubmoduleModel.Sub.mem_sup2.mp hxo
  have hyS : y ∈ S.1 := hA (SubmoduleModel.Sub.mem_inf2.mpr
    ⟨SubmoduleModel.Sub.mem_sup2.mpr ⟨y + z, hx, -z, neg_mem hz, by abel⟩, hy⟩)
  have hzMem : z ∈ S.1 := hB (SubmoduleModel.Sub.mem_inf2.mpr
    ⟨SubmoduleModel.Sub.mem_sup2.mpr ⟨y + z, hx, -y, neg_mem hy, by abel⟩, hz⟩)
  exact SubmoduleModel.Sub.mem_sup2.mpr ⟨y, SubmoduleModel.Sub.mem_inf2.mpr ⟨hyS, hy⟩, z, SubmoduleModel.Sub.mem_inf2.mpr ⟨hzMem, hz⟩, rfl⟩

theorem sup_inf_projection_distrib {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u)
    (hu' : IsIdempotentFamily2 T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSubAdmissible : IsScalarInvariant T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (hSPrimeCondition : IsScalarInvariant T ω S') (hSPrimeLePow : S' ≤ T.o.pow (κ × D)) :
    (S ⊔ S') ⊓ u κ = (S ⊓ u κ) ⊔ (S' ⊓ u κ) := by
  have hc := idempotentFamily_sup_inf_compl T ω hT hε hu hu' (κ := κ)
  have e1 := eq_sup_inf_complementary_projections T ω hT hε hu hu' S hS hSubAdmissible hSo
  have e2 := eq_sup_inf_complementary_projections T ω hT hε hu hu' S' hS' hSPrimeCondition hSPrimeLePow
  have hX : (S ⊓ u κ) ⊔ (S' ⊓ u κ) ≤ u κ := sup_le inf_le_right inf_le_right
  have hY : ((S ⊓ u' κ) ⊔ (S' ⊓ u' κ)) ⊓ u κ = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ (sup_le inf_le_right inf_le_right)).trans
      (le_of_eq (by rw [inf_comm, hc.2])))
  have hExpEqPow2 : S ⊔ S' = ((S ⊓ u κ) ⊔ (S' ⊓ u κ)) ⊔ ((S ⊓ u' κ) ⊔ (S' ⊓ u' κ)) := by
    conv_lhs => rw [e1, e2]
    exact sup_sup_sup_comm _ _ _ _
  rw [hExpEqPow2, sup_inf_of_le T _ hX, hY, sup_bot_eq]

theorem regMap_inf_idempotent {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u)
    (hu' : IsIdempotentFamily2 T ω (fun N => 1 - ε N) u')
    (t : Matrix κ' κ O) (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSubAdmissible : IsScalarInvariant T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    regMap T ω t S ⊓ u κ' = regMap T ω t (S ⊓ u κ) := by
  have hc := idempotentFamily_sup_inf_compl T ω hT hε hu hu' (κ := κ')
  have e1 := eq_sup_inf_complementary_projections T ω hT hε hu hu' S hS hSubAdmissible hSo
  have hX : regMap T ω t (S ⊓ u κ) ≤ u κ' :=
    (SubmoduleModel.Sub.map_mono2 _ inf_le_right).trans (regMap_idempotentFamily_le T ω hT hε hu t)
  have hY : regMap T ω t (S ⊓ u' κ) ≤ u' κ' :=
    (SubmoduleModel.Sub.map_mono2 _ inf_le_right).trans (regMap_idempotentFamily_le T ω hT (isApproxIdempotentSeq_one_sub hε) hu' t)
  have e2 : regMap T ω t S = regMap T ω t (S ⊓ u κ) ⊔ regMap T ω t (S ⊓ u' κ) := by
    conv_lhs => rw [e1]
    exact SubmoduleModel.Sub.map_sup2 _ _ _
  have hExpEqPow2 : regMap T ω t (S ⊓ u' κ) ⊓ u κ' = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ hY).trans (le_of_eq (by rw [inf_comm, hc.2])))
  rw [e2, sup_inf_of_le T _ hX, hExpEqPow2, sup_bot_eq]

theorem rel_eq_add_inf_idempotent_of_le {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u)
    (hu' : IsIdempotentFamily2 T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSubAdmissible : IsScalarInvariant T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (hSPrimeCondition : IsScalarInvariant T ω S') (hSPrimeLePow : S' ≤ T.o.pow (κ × D)) (hle : S' ≤ S) :
    T.rel S S' = T.rel (S ⊓ u κ) (S' ⊓ u κ) + T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
  have hc := (idempotentFamily_sup_inf_compl T ω hT hε hu hu' (κ := κ)).2
  have hDisjoint : ∀ {A B : T.Sub (κ × D)}, A ≤ u κ → B ≤ u' κ → A ⊓ B = ⊥ := fun hA hB =>
    eq_bot_iff.mpr ((inf_le_inf hA hB).trans (le_of_eq hc))
  have hInfLeLeft : S' ⊓ u κ ≤ S ⊓ u κ := inf_le_inf_right _ hle
  have hInfLeRight : S' ⊓ u' κ ≤ S ⊓ u' κ := inf_le_inf_right _ hle
  have hDisjoint6 : (S ⊓ u' κ) ⊓ (S ⊓ u κ) = ⊥ := by rw [inf_comm]; exact hDisjoint inf_le_right inf_le_right
  have hDisjointSwap : (S' ⊓ u κ) ⊓ (S ⊓ u' κ) = ⊥ := hDisjoint inf_le_right inf_le_right
  have e1 := eq_sup_inf_complementary_projections T ω hT hε hu hu' S hS hSubAdmissible hSo
  have e2 := eq_sup_inf_complementary_projections T ω hT hε hu hu' S' hS' hSPrimeCondition hSPrimeLePow
  have a1 : (S ⊓ u κ) ⊔ (S ⊓ u' κ) = (S ⊓ u κ) ⊔ ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) := by
    rw [← sup_assoc, sup_eq_left.mpr hInfLeLeft]
  have a2 : (S' ⊓ u κ) ⊔ (S ⊓ u' κ) = (S ⊓ u' κ) ⊔ ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) := by
    rw [sup_left_comm, sup_eq_left.mpr hInfLeRight]
  have c1 : T.rel ((S ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) = T.rel (S ⊓ u κ) (S' ⊓ u κ) := by
    rw [a1, MeasuredSystem2.rel_sup_left]
    refine MeasuredSystem2.rel_eq_of_inf_eq _ ?_
    rw [inf_comm, sup_inf_of_le T _ hInfLeLeft, hDisjoint6, sup_bot_eq, inf_eq_right.mpr hInfLeLeft]
  have c2 : T.rel ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) =
      T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
    rw [a2, MeasuredSystem2.rel_sup_left]
    refine MeasuredSystem2.rel_eq_of_inf_eq _ ?_
    rw [inf_comm, sup_comm, sup_inf_of_le T _ hInfLeRight, hDisjointSwap, sup_bot_eq, inf_eq_right.mpr hInfLeRight]
  calc T.rel S S' = T.rel ((S ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) := by
        rw [← e1, ← e2]
    _ = _ := T.rel_add (sup_le_sup_left hInfLeRight _) (sup_le_sup_right hInfLeLeft _)
    _ = _ := by rw [c1, c2]

theorem rel_eq_add_inf_idempotent {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u)
    (hu' : IsIdempotentFamily2 T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSubAdmissible : IsScalarInvariant T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (hSPrimeCondition : IsScalarInvariant T ω S') (hSPrimeLePow : S' ≤ T.o.pow (κ × D)) :
    T.rel S S' = T.rel (S ⊓ u κ) (S' ⊓ u κ) + T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
  have hI : S ⊓ S' ∈ T.C (κ × D) := (T.C _).inf_mem hS hS'
  have hIs : IsScalarInvariant T ω (S ⊓ S') := fun a =>
    (SubmoduleModel.Sub.map_inf_le2 _ S S').trans (inf_le_inf (hSubAdmissible a) (hSPrimeCondition a))
  have hRelInf : T.rel S S' = T.rel S (S ⊓ S') := MeasuredSystem2.rel_eq_of_inf_eq _ (by rw [← inf_assoc, inf_idem])
  have r1 : ∀ v : T.Sub (κ × D), T.rel (S ⊓ v) (S' ⊓ v) = T.rel (S ⊓ v) ((S ⊓ S') ⊓ v) := fun v =>
    MeasuredSystem2.rel_eq_of_inf_eq _ (by rw [inf_assoc S S' v, ← inf_assoc (S ⊓ v) S, inf_right_comm S v S, inf_idem])
  rw [hRelInf, r1 (u κ), r1 (u' κ)]
  exact rel_eq_add_inf_idempotent_of_le T ω hT hε hu hu' S (S ⊓ S') hS hSubAdmissible hSo hI hIs (inf_le_left.trans hSo) inf_le_left

end ZeroEstimates.Field
