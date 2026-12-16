/- Reading edition
Proves that being of general type is surjection-stable and that denominators can be
cleared from ideal membership, then combines these with base-change facts so that general
type at specializations descends to the generic fiber.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.T.TangentDimensionAndTranscendenceBases

set_option autoImplicit false

open MvPolynomial IntermediateField

namespace ProjectiveVarieties2.B

theorem AlgebraicPoints3.generalType_of_surjective (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) {k A B : Type} [Field k] [CharZero k] [Field A] [Field B] [Algebra k A] [Algebra k B] (e : A →ₐ[k] B)
    (s : Function.Surjective e) (f : UniformBounds2.FinitelyGeneratedExtension k A) (g : GT.GeneralType2 k A) : GT.GeneralType2 k B :=
  have := fg_top_iff.1 f
  sub k k B A e g (fg_top_iff.2 (.of_surjective e s))
    ⟨fun b => isAlgebraic_algebraMap (⟨b, subset_adjoin k _ (s b)⟩ : adjoin k (Set.range e))⟩

theorem AlgebraicPoints3.aeval_inv_smul_eq_zero_iff (ge : GeneratorLaws) (hIntegrality5 : NullstellensatzSaturation) {N c d : ℕ} {k R J : Type} [Field k] [IsAlgClosed k] [Field R] [Algebra k R] [Fintype J]
    {G : J → Poly2 N k} (hG : ∀ j, (G j).IsHomogeneous d) (hGBound13 : IsLocalCompleteIntersection c G) {x : Fin N → R} (g : IsGenericPoint4 G x) {l : Fin N}
    (n : x l ≠ 0) (P : Poly2 N k) : aeval ((x l)⁻¹ • x) P = 0 ↔ ∀ z, z l = 1 → (∀ j, eval z (G j) = 0) → eval z P = 0 := by
  obtain ⟨m, F, h, hF, rfl⟩ := TangentDimension.exists_homogeneous_mod_dehomogenize l P
  have e : aeval ((x l)⁻¹ • x) (F + (X l - 1) * h) = (x l)⁻¹ ^ m * aeval x F := by
    rw [aeval_def x, ← TangentDimension.eval_smul_of_isHomogeneous24 _ _ _ hF, ← aeval_def]
    simp [n]
  have on := fun z => ((ge N k J G).1 k (RingHom.id k) z).1
  rw [e, mul_eq_zero_iff_left (pow_ne_zero m (inv_ne_zero n))]
  refine ⟨fun q z hTraceOrth hTopGram => ?_, fun q => ?_⟩
  · obtain ⟨e, he⟩ := (g.2 F m hF).2 q l
    simpa [hTraceOrth] using ((on z).2 ⟨Function.ne_iff.2 ⟨l, hTraceOrth.trans_ne one_ne_zero⟩, hTopGram⟩).2 _ he
  · have := (g.2 _ _ ((isHomogeneous_X k l).mul hF)).1 (hIntegrality5 N c k J G hGBound13 (X l * F) k (RingHom.id k) fun z p => by
      rw [eval₂_mul, eval₂_X]
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun z0 => ?_)
      have t := q ((z l)⁻¹ • z) (inv_mul_cancel₀ z0) fun j =>
        (TangentDimension.eval_smul_of_isHomogeneous24 (RingHom.id k) _ z (hG j)).trans (mul_eq_zero_of_right _ (((on z).1 p).2 j))
      have t' : eval₂ (RingHom.id k) ((z l)⁻¹ • z) F = 0 := by simpa [z0] using t
      rwa [TangentDimension.eval_smul_of_isHomogeneous24 _ _ _ hF, mul_eq_zero_iff_left (pow_ne_zero m (inv_ne_zero z0))] at t')
    rwa [map_mul, aeval_X, mul_eq_zero_iff_left n] at this

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem AlgebraicPoints3.den {σ A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] (I : Ideal (MvPolynomial σ A))
    (f : MvPolynomial σ A) (h : map (algebraMap A K) f ∈ I.map (map (algebraMap A K))) : ∃ v : A, v ≠ 0 ∧ C v * f ∈ I := by
  obtain ⟨_, ⟨v, m, rfl⟩, q⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors A).map (C (σ := σ)))
    (MvPolynomial σ K) I f).1 h
  exact ⟨v, nonZeroDivisors.ne_zero m, q⟩

open AlgebraicPoints3

theorem general_type_descends_of_inputs : ImportedFoundations → GenericPointBaseChange → FractionFieldGenericPoint → GeneralTypeDescendsFromSpecialization := fun o hSecond gi N n d K J ι _ _ _ _ y G top hG => by
  let f : MvPolynomial ι ℚ →+* K := (aeval y : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom
  let A := MvPolynomial ι ℚ ⧸ RingHom.ker f
  let mk : MvPolynomial ι ℚ →+* A := Ideal.Quotient.mk _
  let _ : Algebra A K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap A K (mk P) = aeval y P := RingHom.kerLift_mk f
  have pr := RingHom.ker_isPrime f
  have : CharZero A := RingHom.charZero (RingHom.kerLift f)
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  have : IsFractionRing A K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (mem_adjoin_range_iff ℚ y z).1 (top.ge trivial)
    exact ⟨mk p, mk q, by rw [am, am, e]⟩
  have fb : ∀ (F : Type) [Field F] [CharZero F] (φ : A →+* F) (y' : ι → F), (∀ P, φ (mk P) = aeval y' P) → quarterMin φ (quarterMin mk G) = eval2 G y' :=
    fun F _ _ φ y' h => funext fun j => (map_map mk φ (G j)).trans (congrArg (fun t => map t (G j)) (RingHom.ext h))
  suffices h : ∃ u : A, u ≠ 0 ∧ ∀ (F : Type) [Field F] [CharZero F] (φ : A →+* F) (y' : ι → F), (∀ P, φ (mk P) = aeval y' P) → φ u ≠ 0 →
      IsGeneralTypeSystem n d (eval2 G y') → IsGeneralTypeSystem n d (eval2 G y) by
    obtain ⟨u, u0, h⟩ := h
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
    exact ⟨u, fun e => u0 (Ideal.Quotient.eq_zero_iff_mem.2 e), fun F _ _ y' r q =>
      h F (Ideal.Quotient.lift _ (aeval y' : MvPolynomial ι ℚ →ₐ[ℚ] F).toRingHom r) y' (fun _ => rfl) q⟩
  obtain ⟨u, u0, hu⟩ := gi N n d A K J (quarterMin mk G) fun j => (hG j).map mk
  rw [fb K _ y am] at hu
  by_cases c : IsSmoothCanonical n d 0 0 (eval2 G y) ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x : Fin N → R), IsGeneratingGenericPoint (eval2 G y) x ∧
    Algebra.trdeg K R = n ∧ UniformBounds2.FinitenessOverClosure K R
  swap
  · exact ⟨u, u0, fun F _ _ φ y' h q g => (c (hu F φ q inferInstance (fb F φ y' h ▸ g))).elim⟩
  obtain ⟨fa, R, _, _, x, hx, tr, ge⟩ := c
  choose s s0 g hg using fun l => o.generic_constancy_of_general_type ι (Fin N) (insert (X (.inr l) - 1) (Set.range fun j =>
    eval₂ (rename Sum.inl : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial (ι ⊕ Fin N) ℚ).toRingHom (fun i => X (.inr i)) (G j))) _ pr
  have up : ∀ (F : Type) [Field F] [CharZero F] (φ : A →+* F) (y' : ι → F), (∀ P, φ (mk P) = aeval y' P) → IsSmoothCanonical n d 0 0 (eval2 G y') →
      ∀ (R' : Type) [Field R'] [Algebra F R'] (x' : Fin N → R') l, φ (mk (s l)) ≠ 0 → IsGeneratingGenericPoint (eval2 G y') x' → UniformBounds2.FinitenessOverClosure F R' → x' l ≠ 0 →
        (GT.GeneralType2 F R' ↔ g l) := fun F _ _ φ y' h fa' R' _ _ x' l q hFin6 ge' n' => by
    let Ω := AlgebraicClosure F
    obtain ⟨⟨L, _, _, j, li⟩, t⟩ := (hSecond N d F R' J _ x' fa'.1 hFin6).2.2.2 Ω (algebraMap F Ω)
    obtain ⟨t1, -, t2⟩ := t L j ge' li
    have hGenericAux := ((o.gen N F J (eval2 G y')).2.2.2 Ω (algebraMap F Ω)).2.2.2 n d 0 0 fa'
    have n'' : (j ∘ x') l ≠ 0 := (map_ne_zero j).2 n'
    have ev : ∀ P : MvPolynomial ι ℚ, aeval (algebraMap F Ω ∘ y') P = algebraMap F Ω (aeval y' P) := aeval_algebraMap_apply Ω y'
    have hAdjoinTop : adjoin Ω (Set.range (((j ∘ x') l)⁻¹ • (j ∘ x'))) = ⊤ := top_unique (t1.2.ge.trans (adjoin_le_iff.2 (by
      rintro _ ⟨a, b, rfl⟩
      rw [← mul_div_mul_left _ _ (inv_ne_zero n'')]
      exact div_mem (subset_adjoin Ω _ ⟨a, rfl⟩) (subset_adjoin Ω _ ⟨b, rfl⟩))))
    have e := hg l Ω (algebraMap F Ω ∘ y') (fun P m => by rw [ev, ← h, Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero, map_zero])
      (by rwa [ev, ← h, map_ne_zero]) L (((j ∘ x') l)⁻¹ • (j ∘ x')) fun P => (aeval_inv_smul_eq_zero_iff o.gen o.radical hGenericAux.1 hGenericAux.2.1 t1.1 n'' P).trans
        (forall_congr' fun z => by
          rw [Set.forall_mem_insert, Set.forall_mem_range, and_imp]
          refine imp_congr (by simp [sub_eq_zero]) (imp_congr_left (forall_congr' fun i => Eq.congr_left ?_))
          change eval z (map _ (map _ (G i))) = _
          induction G i using MvPolynomial.induction_on with
          | C a =>
            rw [map_C, map_C, eval_C, eval₂_C]
            exact (ev a).symm.trans (aeval_rename Sum.inl (Sum.elim (algebraMap F Ω ∘ y') z) a).symm
          | add p q a b => simp only [map_add, eval₂_add, a, b]
          | mul_X p i a => simp only [map_mul, eval₂_mul, a, map_X, eval_X, eval₂_X, aeval_X, Sum.elim_inr])
    have fg := (hSecond N d Ω L J _ _ hGenericAux.1 t1).2.1
    have fg' := fg_top_iff.1 fg
    rw [hAdjoinTop] at e
    exact t2.symm.trans (Iff.trans ⟨generalType_of_surjective o.sub topEquiv.symm.toAlgHom topEquiv.symm.surjective fg, generalType_of_surjective o.sub topEquiv.toAlgHom
      topEquiv.surjective (fg_top_iff.2 (.of_surjective topEquiv.symm.toAlgHom topEquiv.symm.surjective))⟩ e)
  have sp : ∀ l, ∃ (v : A) (e : ℕ), v ≠ 0 ∧ (x l = 0 → C v * (X l ^ e * X l) ∈ gen (quarterMin mk G)) := fun l => by
    by_cases z : x l = 0
    · obtain ⟨e, he⟩ := (hx.1.2 _ _ (isHomogeneous_X K l)).2 ((aeval_X x l).trans z) l
      rw [← fb K _ y am, ((o.gen N A J (quarterMin mk G)).2.2.2 K _).1] at he
      obtain ⟨v, v0, q⟩ := den (K := K) (gen (quarterMin mk G)) (X l ^ e * X l) (by rwa [map_mul, map_pow, map_X])
      exact ⟨v, e, v0, fun _ => q⟩
    · exact ⟨1, 0, one_ne_zero, fun q => (z q).elim⟩
  choose v e v0 hWitness using sp
  have s1 : ∀ l, mk (s l) ≠ 0 := fun l q => s0 l (Ideal.Quotient.eq_zero_iff_mem.1 q)
  refine ⟨∏ l, mk (s l) * v l, Finset.prod_ne_zero_iff.2 fun l _ => mul_ne_zero (s1 l) (v0 l),
    fun F _ _ φ y' h q ⟨fa', R', _, _, x', hFin6, _, ge', gt⟩ => ⟨fa, R, _, _, x, hx, tr, ge, ?_⟩⟩
  obtain ⟨l, n'⟩ := Function.ne_iff.1 hFin6.1.1
  rw [map_prod] at q
  have q' := Finset.prod_ne_zero_iff.1 q l (Finset.mem_univ l)
  rw [map_mul] at q'
  refine (up K _ y am fa R x l ((map_ne_zero_iff _ (IsFractionRing.injective A K)).2 (s1 l)) hx ge fun z => ?_).2
    ((up F φ y' h fa' R' x' l (left_ne_zero_of_mul q') hFin6 ge' n').1 gt)
  have m := Ideal.mem_map_of_mem (map φ) (hWitness l z)
  rw [← ((o.gen N A J (quarterMin mk G)).2.2.2 F φ).1, fb F φ y' h] at m
  have := (hSecond N d F R' J _ x' fa'.1 hFin6).1.1.2 _ m
  simp only [map_mul, map_C, map_pow, map_X, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X] at this
  exact mul_ne_zero ((map_ne_zero _).2 (right_ne_zero_of_mul q')) (mul_ne_zero (pow_ne_zero _ n') n') this

end ProjectiveVarieties2.B
