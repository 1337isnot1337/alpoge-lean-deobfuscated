/- Reading edition
Collects lemmas on ultraproduct quotient maps, coefficient expansions of bivariate
polynomials and algebraicity, then constructs a limit function field over an algebraic
extension of the coefficient field.
-/

import P.SurfaceInequalities.U.UltraproductTransferInterface

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers.ModelDescent

open ValuedFunctionFields IntermediateField Filter

open scoped Classical

theorem finiteDimensional_over_transcendental_coord {K L : Type} [Field K] [Field L] [Algebra K L] (w : Fin 2 → L)
    (hw : adjoin K (Set.range w) = ⊤) {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0)
    (hPEval4 : MvPolynomial.aeval w P = 0) (j j' : Fin 2) (hj : Transcendental K (w j)) (hNonzero : j' ≠ j) :
    FiniteDimensional K⟮w j⟯ L := by
  have hNotAlgIndep : ¬ AlgebraicIndependent K w := fun h => hP (h.eq_zero_of_aeval_eq_zero P hPEval4)
  have halg : IsAlgebraic K⟮w j⟯ (w j') := by
    by_contra hStepError
    apply hNotAlgIndep
    have h1 : AlgebraicIndepOn K w {j} := (algebraicIndependent_singleton_iff ⟨j, rfl⟩).mpr hj
    have h2 := (AlgebraicIndepOn.insert_iff (x := w) (s := {j}) (i := j') (by simpa using hNonzero)).mpr
      ⟨h1, by rw [Set.image_singleton, ← transcendental_adjoin_iff]; exact hStepError⟩
    have huniv : (insert j' {j} : Set (Fin 2)) = Set.univ := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      fin_cases j <;> fin_cases j' <;> fin_cases x <;> simp_all
    rw [huniv] at h2
    exact AlgebraicIndepOn.univ.mp h2
  have hfin := adjoin.finiteDimensional halg.isIntegral
  have htop : adjoin K⟮w j⟯ {w j'} = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := K), adjoin_adjoin_left, ← hw]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩
      fin_cases j <;> fin_cases j' <;> fin_cases y <;> simp_all
  rw [htop] at hfin
  exact (IntermediateField.topEquiv (F := K⟮w j⟯) (E := L)).toLinearEquiv.finiteDimensional

theorem eventuallyRingHom_comp {I : Type} {U : Filter I} {A A' : Type} {B : I → Type} [Field A] [Field A']
    [∀ i, Field (B i)] {φ : ∀ i, A → B i} (h : EventuallyRingHom2 U φ) (g : A' →+* A) :
    EventuallyRingHom2 U fun i a => φ i (g a) :=
  ⟨fun a b => by simpa only [map_add] using h.add (g a) (g b),
    fun a b => by simpa only [map_mul] using h.mul (g a) (g b), by simpa only [map_one] using h.one⟩

section Ultra

variable {I : Type} {U : Ultrafilter I} {B : I → Type} [∀ i, Field (B i)] {A : Type} [Field A]
  {π : (∀ i, B i) →+* A}

theorem eq_iff_eventually_eq (hπ : ∀ a, π a = 0 ↔ ∀ᶠ i in U, a i = 0) (f g : ∀ i, B i) :
    π f = π g ↔ ∀ᶠ i in U, f i = g i := by
  rw [← sub_eq_zero, ← map_sub, hπ]
  simp only [Pi.sub_apply, sub_eq_zero]

theorem eventually_surj_inv_apply_eq (hs : Function.Surjective π) (hπ : ∀ a, π a = 0 ↔ ∀ᶠ i in U, a i = 0)
    (f : ∀ i, B i) : ∀ᶠ i in U, Function.surjInv hs (π f) i = f i :=
  (eq_iff_eventually_eq hπ _ _).mp (Function.surjInv_eq hs _)

theorem eventuallyRingHom_surjInv (hs : Function.Surjective π) (hπ : ∀ a, π a = 0 ↔ ∀ᶠ i in U, a i = 0) :
    EventuallyRingHom2 (U : Filter I) fun i (a : A) => Function.surjInv hs a i :=
  ⟨fun a b => (eq_iff_eventually_eq hπ (Function.surjInv hs (a + b)) (Function.surjInv hs a + Function.surjInv hs b)).mp
      (by rw [map_add, Function.surjInv_eq hs, Function.surjInv_eq hs, Function.surjInv_eq hs]),
    fun a b => (eq_iff_eventually_eq hπ (Function.surjInv hs (a * b)) (Function.surjInv hs a * Function.surjInv hs b)).mp
      (by rw [map_mul, Function.surjInv_eq hs, Function.surjInv_eq hs, Function.surjInv_eq hs]),
    (eq_iff_eventually_eq hπ (Function.surjInv hs 1) 1).mp (by simp [Function.surjInv_eq hs])⟩

end Ultra

theorem aeval_eq_sum_coeff {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (w : Fin 2 → S)
    (p : MvPolynomial (Fin 2) R) (s : Finset (Fin 2 →₀ ℕ)) (hs : p.support ⊆ s) :
    MvPolynomial.aeval w p = ∑ m ∈ s, algebraMap R S (p.coeff m) * (w 0 ^ m 0 * w 1 ^ m 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Finset.sum_subset hs]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  · intro m _ hm
    rw [MvPolynomial.notMem_support_iff.mp hm, MvPolynomial.monomial_zero, map_zero]

theorem is_algebraic_adjoin_of_eval_eq_zero {K₀ L' : Type} [Field K₀] [CharZero K₀] [Field L'] {κ : Type} (a₀ : κ → K₀)
    (g : L' →+* K₀) (hg : ∀ l, g l ∈ adjoin ℚ (Set.range a₀))
    (halg : ∀ x : K₀, ∃ p : Polynomial L', p ≠ 0 ∧ p.eval₂ g x = 0) :
    Algebra.IsAlgebraic (adjoin ℚ (Set.range a₀)) K₀ := by
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp, hpx⟩ := halg x
  let f : L' →+* adjoin ℚ (Set.range a₀) := g.codRestrict _ hg
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff f.injective).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap (adjoin ℚ (Set.range a₀)) K₀).comp f = g := RingHom.ext fun _ => rfl
  rw [this]
  exact hpx



end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers.ModelDescent

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers

open ValuedFunctionFields IntermediateField Filter ModelDescent

open scoped Classical

theorem exists_descent_step : ExistsDescentStep := by
  intro _ hP I U k F _ _ _ _ z G n κ _ a hG ha
  obtain ⟨K, _, quotMap, hQuotProp, hQuotAux, hQuotCond, hQuotExtra⟩ := hP I U (fun _ => k)
  have : IsAlgClosed K := hQuotCond fun i => IsCurveFunctionField.isAlgClosed2 (k := k) (F := F i)
  have : CharZero K := hQuotExtra fun i => IsCurveFunctionField.charZero3 (k := k) (F := F i)
  obtain ⟨Mf, _, quotMapF, hFs, hQuotFAux, -, -⟩ := hP I U F
  let ψ : (I → k) →+* Mf :=
    quotMapF.comp (RingHom.pi fun i => (algebraMap k (F i)).comp (Pi.evalRingHom (fun _ => k) i))
  have hKerLe : RingHom.ker quotMap ≤ RingHom.ker ψ := by
    intro f hf
    rw [RingHom.mem_ker, hQuotAux] at hf
    rw [RingHom.mem_ker, RingHom.comp_apply, hQuotFAux]
    filter_upwards [hf] with i hi
    show algebraMap k (F i) (f i) = 0
    rw [hi, map_zero]
  let ι' : K →+* Mf := quotMap.liftOfSurjective hQuotProp ⟨ψ, hKerLe⟩
  have hι' : ∀ f : I → k, ι' (quotMap f) = quotMapF fun i => algebraMap k (F i) (f i) := fun f =>
    quotMap.liftOfSurjective_comp_apply hQuotProp ⟨ψ, hKerLe⟩ f
  set sk := Function.surjInv hQuotProp with hsk
  set sF := Function.surjInv hFs with hsF
  let aImg : κ → K := fun t => quotMap (a t)
  let L : IntermediateField ℚ K := adjoin ℚ (Set.range aImg)
  let k₀ := AlgebraicClosure L
  have : Module.IsTorsionFree L K := DivisionSemiring.to_moduleIsTorsionFree
  let ι : k₀ →ₐ[L] K := IsAlgClosed.lift
  let : Algebra k₀ Mf := (ι'.comp ι.toRingHom).toAlgebra
  let zImg : Fin 2 → Mf := fun j => quotMapF fun i => z i j
  let E : IntermediateField k₀ Mf := adjoin k₀ (Set.range zImg)
  let z₀ : Fin 2 → E := fun j => ⟨zImg j, subset_adjoin _ _ ⟨j, rfl⟩⟩
  let a₀ : κ → k₀ := fun t => algebraMap L k₀ ⟨aImg t, subset_adjoin _ _ ⟨t, rfl⟩⟩
  let φ : I → k₀ → k := fun i c => sk (ι c) i
  let Φ : ∀ i, E → F i := fun i f => sF (f : Mf) i
  have hIotaEq : ∀ t, ι (a₀ t) = aImg t := fun t => ι.commutes _
  have hcoe : ∀ c : k₀, ((algebraMap k₀ E c : E) : Mf) = ι' (ι c) := fun c => rfl
  have hIotaComp : ∀ c : k₀, ι' (ι c) = quotMapF fun i => algebraMap k (F i) (sk (ι c) i) := fun c => by
    conv_lhs => rw [← Function.surjInv_eq hQuotProp (ι c)]
    exact hι' _
  have hEventuallyPhi : ∀ᶠ i in (U : Filter I), ∀ j, Φ i (z₀ j) = z i j :=
    eventually_all.mpr fun j => eventually_surj_inv_apply_eq hFs hQuotFAux fun i => z i j
  have hEventuallyA : ∀ᶠ i in (U : Filter I), ∀ t, φ i (a₀ t) = a t i :=
    eventually_all.mpr fun t => by
      simp only [φ, hIotaEq]
      exact eventually_surj_inv_apply_eq hQuotProp hQuotAux (a t)
  have htop : adjoin k₀ (Set.range z₀) = ⊤ := by
    apply map_injective E.val
    have hz : E.val '' Set.range z₀ = Set.range zImg := by
      rw [← Set.range_comp]
      rfl
    rw [adjoin_map, hz]
    ext x
    rw [IntermediateField.mem_map]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, mem_top, rfl⟩
    · rintro ⟨y, -, rfl⟩
      exact y.2
  let box : Finset (Fin 2 →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => n)
  have hMemBoxIff : ∀ m, m ∈ box ↔ m 0 ≤ n ∧ m 1 ≤ n := fun m => by
    simp [box, Finset.mem_Iic, Finsupp.le_def, Fin.forall_fin_two]
  let tm : ∀ m, m ∈ box → κ := fun m hm => Classical.choose (ha m ((hMemBoxIff m).1 hm).1 ((hMemBoxIff m).1 hm).2)
  have htm : ∀ m hm i, (G i).coeff m = a (tm m hm) i := fun m hm =>
    Classical.choose_spec (ha m ((hMemBoxIff m).1 hm).1 ((hMemBoxIff m).1 hm).2)
  let G₀ : MvPolynomial (Fin 2) k₀ := ∑ m ∈ box.attach, MvPolynomial.monomial m.1 (a₀ (tm m.1 m.2))
  have hsupp : ∀ i, (G i).support ⊆ box := fun i m hm => by
    have h1 := MvPolynomial.le_totalDegree hm
    have h2 := (hG i).2.2.2
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
    exact (hMemBoxIff m).2 ⟨by omega, by omega⟩
  have hAevalGEqSum : (fun i => MvPolynomial.aeval (z i) (G i)) = ∑ m ∈ box.attach,
      ((fun i => algebraMap k (F i) (a (tm m.1 m.2) i)) *
        ((fun i => z i 0) ^ m.1 0 * (fun i => z i 1) ^ m.1 1)) := by
    funext i
    rw [Finset.sum_apply, aeval_eq_sum_coeff (z i) (G i) box (hsupp i), ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [htm m.1 m.2 i]
    rfl
  have hEvalLimit : MvPolynomial.aeval zImg G₀ = quotMapF fun i => MvPolynomial.aeval (z i) (G i) := by
    rw [hAevalGEqSum, map_sum]
    simp only [map_sum, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    refine Finset.sum_congr rfl fun m _ => ?_
    show ι' (ι (a₀ _)) * _ = _
    rw [map_mul, map_mul, map_pow, map_pow, hIotaEq, ← hι']
  have hAevalGZero : MvPolynomial.aeval z₀ G₀ = 0 := by
    have h1 : E.val (MvPolynomial.aeval z₀ G₀) = 0 := by
      rw [MvPolynomial.comp_aeval_apply]
      change MvPolynomial.aeval zImg G₀ = 0
      rw [hEvalLimit]
      have : (fun i => MvPolynomial.aeval (z i) (G i)) = 0 := funext fun i => (hG i).2.2.1
      rw [this, map_zero]
    exact E.val.toRingHom.injective (h1.trans (map_zero _).symm)
  have hGZeroCoeff : ∀ m (hm : m ∈ box), G₀.coeff m = a₀ (tm m hm) := fun m hm => by
    simp only [G₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right_iff.mpr fun h => absurd (Subtype.ext h) hb
    · intro h
      exact absurd (Finset.mem_attach _ _) h
  have hGZeroNeZero : G₀ ≠ 0 := by
    have hex : ∀ᶠ i in (U : Filter I), ∃ m ∈ (box : Set (Fin 2 →₀ ℕ)), (G i).coeff m ≠ 0 :=
      .of_forall fun i => by
        obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp (hG i).2.1
        exact ⟨m, hsupp i (MvPolynomial.mem_support_iff.mpr hm), hm⟩
    obtain ⟨m, hmb, hm⟩ := (Ultrafilter.eventually_exists_mem_iff box.finite_toSet).mp hex
    have hmBox : m ∈ box := hmb
    have hNonzero : aImg (tm m hmBox) ≠ 0 := by
      intro h0
      rw [hQuotAux] at h0
      obtain ⟨i, h1, h2⟩ := (hm.and h0).exists
      exact h1 (by rw [htm m hmBox i]; exact h2)
    intro h0
    have hc := hGZeroCoeff m hmBox
    rw [h0] at hc
    apply hNonzero
    rw [← hIotaEq, ← hc]
    simp
  have hExistsTransc : ∃ j, Transcendental k₀ (z₀ j) := by
    by_contra hno
    simp only [not_exists] at hno
    have hc : ∀ j, ∃ c : k₀, algebraMap k₀ E c = z₀ j := fun j => by
      have halg : IsAlgebraic k₀ (z₀ j) := not_not.mp (hno j)
      have : Algebra.IsAlgebraic k₀ k₀⟮z₀ j⟯ := isAlgebraic_adjoin_simple halg.isIntegral
      have hbot := eq_bot_of_isAlgClosed_of_isAlgebraic k₀⟮z₀ j⟯
      have hmem : z₀ j ∈ (⊥ : IntermediateField k₀ E) := hbot ▸ mem_adjoin_simple_self k₀ (z₀ j)
      exact mem_bot.mp hmem
    choose c hc using hc
    have hEventuallyZ : ∀ᶠ i in (U : Filter I), ∀ j, z i j = algebraMap k (F i) (sk (ι (c j)) i) :=
      eventually_all.mpr fun j => by
        have h1 : zImg j = quotMapF fun i => algebraMap k (F i) (sk (ι (c j)) i) := by
          rw [← hIotaComp, ← hcoe, hc j]
        exact (eq_iff_eventually_eq hQuotFAux _ _).mp h1
    obtain ⟨i, hi⟩ := hEventuallyZ.exists
    obtain ⟨x, hx, -⟩ := IsCurveFunctionField.exists_transcendental5 (k := k) (F := F i)
    have hle : adjoin k (Set.range (z i)) ≤ ⊥ := by
      rw [adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      rw [hi j]
      exact IntermediateField.algebraMap_mem _ _
    have hxb : x ∈ (⊥ : IntermediateField k (F i)) := hle ((hG i).1 ▸ mem_top)
    obtain ⟨d, rfl⟩ := mem_bot.mp hxb
    exact hx (isAlgebraic_algebraMap d)
  have hEProp : IsCurveFunctionField k₀ E := by
    obtain ⟨j, hj⟩ := hExistsTransc
    refine ⟨inferInstance, inferInstance, z₀ j, hj, ?_⟩
    exact finiteDimensional_over_transcendental_coord z₀ htop hGZeroNeZero hAevalGZero j (1 - j) hj (by fin_cases j <;> decide)
  refine ⟨k₀, E, inferInstance, inferInstance, inferInstance, hEProp, inferInstance, φ, Φ, z₀, a₀,
    ⟨?_, ?_, ?_, ?_⟩, htop, hEventuallyPhi.and hEventuallyA, ?_⟩
  · exact eventuallyRingHom_comp (eventuallyRingHom_surjInv hQuotProp hQuotAux) ι.toRingHom
  · exact eventuallyRingHom_comp (eventuallyRingHom_surjInv hFs hQuotFAux) (algebraMap E Mf)
  · intro c
    show ∀ᶠ i in (U : Filter I), sF _ i = _
    rw [hcoe, hIotaComp]
    exact eventually_surj_inv_apply_eq hFs hQuotFAux _
  · refine ⟨Finset.univ.image z₀, ?_⟩
    filter_upwards [hEventuallyPhi] with i hi
    have : (fun j => Φ i (z₀ j)) = z i := funext hi
    rw [Finset.coe_image, Finset.coe_univ, Set.image_image, Set.image_univ, this]
    exact (hG i).1
  · refine is_algebraic_adjoin_of_eval_eq_zero a₀ (algebraMap L k₀) (fun l => ?_) (fun x => ?_)
    · let iotaAlg : k₀ →ₐ[ℚ] K := ι.toRingHom.toRatAlgHom
      have hAdjoinMapEqL : (adjoin ℚ (Set.range a₀)).map iotaAlg = L := by
        have hf : ⇑iotaAlg ∘ a₀ = aImg := funext hIotaEq
        rw [adjoin_map, ← Set.range_comp, hf]
      have hl : (l : K) ∈ (adjoin ℚ (Set.range a₀)).map iotaAlg := by
        rw [hAdjoinMapEqL]
        exact l.2
      rw [IntermediateField.mem_map] at hl
      obtain ⟨y, hy, hyMapEq⟩ := hl
      have : algebraMap L k₀ l = y := ι.toRingHom.injective (by
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ι.commutes]
        exact hyMapEq.symm)
      rw [this]
      exact hy
    · obtain ⟨p, hp, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := L) x
      exact ⟨p, hp, by rwa [Polynomial.aeval_def] at hpx⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers
