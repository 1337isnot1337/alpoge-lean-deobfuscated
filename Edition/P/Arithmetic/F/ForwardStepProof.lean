/- Reading edition
Proves the forward step reducing a subspace dimension and divisor degree by one, using
germ uniqueness and properties of nodes on both factors.
-/

import P.Arithmetic.F.ForwardStepValuationFacts

namespace ArithmeticCore.ValuedFunctionFields.Pair

open Module ForwardStepProof

theorem degree_reduction_of_germ_uniqueness : DegreeReductionOfGermUniqueness := by
  intro hL hS k F F' _ _ _ _ _ _ _ X X' g U hUSpan hdim E E' hE hEPrime
  classical
  have hM := hL.existence3
  have hA := hL.dualSpan
  have hC := hL.valZero
  have hV := hL.valMul
  obtain ⟨n, p, hp, hp1, hp2⟩ := hS k F F' X X' g U hUSpan hdim
  have : Module.Finite k U := Module.finite_of_finrank_pos (by omega)
  have := hL.liftExt k F
  have := hL.liftExt k F'
  have hfin : ((E.support : Set (Place5 k F)) ∪ {P | P.order3 p.1 ≠ 0}).Finite :=
    (Finset.finite_toSet _).union (hL.finiteSupport2 k F p.1 hp1)
  obtain ⟨x, hx⟩ := hfin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, ne_eq,
    Set.mem_ofPred_eq, not_or, not_not] at hx
  obtain ⟨hxMem, hpx⟩ := hx
  have hUpperTail : ∀ u ∈ U, x.OrderAtLeast3 0 u.1 := fun u hu => by
    simpa [hxMem] using (hL.spaceMono k F E u.1).mp (hE (Submodule.mem_map_of_mem hu)) x
  let μ : U →ₗ[k] k :=
    { toFun := fun u => x.val (u : F × F').1
      map_add' := fun u v => by
        simp only [Submodule.coe_add, Prod.fst_add]
        exact x.val_add16 hM hA hC hV (hUpperTail u u.2) (hUpperTail v v.2)
      map_smul' := fun c u => by
        simp only [Submodule.coe_smul, Prod.smul_fst, RingHom.id_apply, smul_eq_mul]
        exact val_smul_of_regular hL x (hUpperTail u u.2) c }
  have hValNeZero : x.val p.1 ≠ 0 := val_ne_zero_of_order_zero2 hL x hp1 hpx
  have key : ∀ (y : Place5 k F') (w : F') (a b : k), (∀ u ∈ U, y.OrderAtLeast3 0 (u.2 * w)) →
      (∀ u ∈ U, a * y.val (u.2 * w) = b * x.val u.1) → b = 0 := by
    intro y w a b hw hab
    have h := (pow_preserves_val_relation hL U x y w a b (fun u hu => ⟨hUpperTail u hu, hw u hu⟩) hab n p hp).2.2
    rw [hp2, zero_mul, val_zero2 hL, mul_zero] at h
    exact pow_eq_zero_iff'.mp ((mul_eq_zero.mp h.symm).resolve_right hValNeZero) |>.1
  have hExistsNonzero : ∃ u0 : U, μ u0 ≠ 0 := by
    by_contra hno
    push Not at hno
    have basePlace : Place5 k F' := Classical.arbitrary _
    have h := key basePlace 0 0 1 (fun u _ => by rw [mul_zero]; exact basePlace.upperTail_zero2 0)
      (fun u hu => by rw [zero_mul, one_mul]; exact (hno ⟨u, hu⟩).symm)
    exact one_ne_zero h
  obtain ⟨u0, hu0⟩ := hExistsNonzero
  have hsurj : Function.Surjective μ := fun c =>
    ⟨(c / μ u0) • u0, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hu0]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker μ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrank
  have hKerFinrank : finrank k ((LinearMap.ker μ).map U.subtype) = finrank k (LinearMap.ker μ) :=
    ((LinearMap.ker μ).equivMapOfInjective U.subtype U.injective_subtype).finrank_eq.symm
  have hmem : ∀ v ∈ (LinearMap.ker μ).map U.subtype, v ∈ U ∧ x.val v.1 = 0 := by
    intro v hWitness
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hWitness
    exact ⟨u.2, LinearMap.mem_ker.mp hu⟩
  have hKerMem : ∀ v (hWitness : v ∈ U), μ ⟨v, hWitness⟩ = 0 → v ∈ (LinearMap.ker μ).map U.subtype :=
    fun v hWitness h0 => Submodule.mem_map.mpr ⟨⟨v, hWitness⟩, LinearMap.mem_ker.mpr h0, rfl⟩
  have hd : Divisor2.indexWeight (Finsupp.single x (1 : ℤ) : Divisor2 k F) = 1 := by
    unfold Divisor2.indexWeight
    exact Finsupp.sum_single_index rfl
  refine ⟨(LinearMap.ker μ).map U.subtype, Submodule.map_subtype_le _ _, E - Finsupp.single x 1,
    by omega, by rw [Divisor2.degree_sub, hd]; ring, ?_, ?_⟩
  · intro f hf
    obtain ⟨v, hWitness, rfl⟩ := Submodule.mem_map.mp hf
    obtain ⟨hvU, hvMem21⟩ := hmem v hWitness
    rw [hL.spaceMono k F]
    intro P
    by_cases hP : P = x
    · rw [hP]
      simpa [hxMem] using upperTail_one_of_val_eq_zero hL x (hUpperTail v hvU) hvMem21
    · have h1 := (hL.spaceMono k F E v.1).mp (hE (Submodule.mem_map_of_mem hvU)) P
      simpa [Finsupp.single_apply, hP, Ne.symm hP] using h1
  · refine ⟨le_trans (Submodule.map_mono (Submodule.map_subtype_le _ _)) hEPrime.1, fun y => ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨v0, hvMem21, hRootAux3, hvZeroSpec⟩ := hEPrime.2 y
    obtain ⟨preVec, hPreimageMem, rfl⟩ := Submodule.mem_map.mp hvMem21
    simp only [LinearMap.snd_apply] at hRootAux3 hvZeroSpec
    have hUnifNeZero := y.uniformizer_ne_zero4 hL.valNeZero
    set z : F' := y.uniformizer5 ^ (E' y) with hz
    have hzNeZero : z ≠ 0 := zpow_ne_zero _ hUnifNeZero
    have hzVal : y.order3 z = E' y := by
      rw [hz, y.order_zpow2 hM hUnifNeZero, y.order_uniformizer hL.valNeZero, mul_one]
    have hUpperTailZ : ∀ u ∈ U, y.OrderAtLeast3 0 (u.2 * z) := fun u hu => by
      have h1 := (hL.spaceMono k F' E' u.2).mp (hEPrime.1 (Submodule.mem_map_of_mem hu)) y
      simpa using y.bounded_mul67 hM h1 (Or.inr hzVal.ge)
    let lam : U →ₗ[k] k :=
      { toFun := fun u => y.val ((u : F × F').2 * z)
        map_add' := fun u v => by
          simp only [Submodule.coe_add, Prod.snd_add, add_mul]
          exact y.val_add16 hM hA hC hV (hUpperTailZ u u.2) (hUpperTailZ v v.2)
        map_smul' := fun c u => by
          simp only [Submodule.coe_smul, Prod.smul_snd, smul_mul_assoc, RingHom.id_apply,
            smul_eq_mul]
          exact val_smul_of_regular hL y (hUpperTailZ u u.2) c }
    have hLamKer : ∀ u : U, (u : F × F') ∈ (LinearMap.ker μ).map U.subtype → lam u = 0 := by
      intro u hu
      change y.val ((u : F × F').2 * z) = 0
      by_cases h0 : (u : F × F').2 = 0
      · rw [h0, zero_mul, val_zero2 hL]
      · apply val_eq_zero_of_upperTail_one hL
        have hNoApp := hno _ (Submodule.mem_map_of_mem hu) h0
        have hUpperTailU := (hL.spaceMono k F' E' (u : F × F').2).mp
          (hEPrime.1 (Submodule.mem_map_of_mem u.2)) y
        rw [y.upperTail_iff_of_ne_zero h0] at hUpperTailU
        simp only [LinearMap.snd_apply] at hNoApp
        refine Or.inr ?_
        rw [hM k F' y _ _ h0 hzNeZero, hzVal]
        omega
    have hValMulNeZero : y.val (preVec.2 * z) ≠ 0 := by
      apply val_ne_zero_of_order_zero2 hL y (mul_ne_zero hRootAux3 hzNeZero)
      rw [hM k F' y _ _ hRootAux3 hzNeZero, hzVal, hvZeroSpec]
      ring
    have hab : ∀ u ∈ U, μ u0 * y.val (u.2 * z) = lam u0 * x.val u.1 := by
      intro u hu
      have h1 : μ (μ u0 • ⟨u, hu⟩ - μ ⟨u, hu⟩ • u0) = 0 := by
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
      have h2 := hLamKer _ (hKerMem _ (Submodule.coe_mem (μ u0 • ⟨u, hu⟩ - μ ⟨u, hu⟩ • u0)) h1)
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at h2
      have e1 : lam ⟨u, hu⟩ = y.val (u.2 * z) := rfl
      have e2 : μ ⟨u, hu⟩ = x.val u.1 := rfl
      rw [e1, e2] at h2
      rw [h2, mul_comm]
    have hb := key y z (μ u0) (lam u0) hUpperTailZ hab
    have h3 := hab preVec hPreimageMem
    rw [hb, zero_mul] at h3
    exact hValMulNeZero ((mul_eq_zero.mp h3).resolve_left hu0)

end ArithmeticCore.ValuedFunctionFields.Pair
