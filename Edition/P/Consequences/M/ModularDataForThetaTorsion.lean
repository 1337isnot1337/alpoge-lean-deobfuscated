/- Reading edition
Combines Galois compatibility of modular values, Eisenstein forms, theta transformations,
complex uniformization and the torsion product identity to derive an intermediate theta
assertion.
-/

module
public import P.Consequences.T.ThetaTorsionGaloisRealizationInputs
public import P.Consequences.T.ThetaRealizationFromModularTransformations

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane Matrix CongruenceSubgroup
open ThetaRealizationOfModularData ThetaRealizationOfModularData.Torsion2
open scoped MatrixGroups ModularForm Classical

theorem theta_torsion_data_of_modular_inputs : thetaRealizationOfModularInputs := by
  intro hMain hTorsionCard hTheta hUniformization hTorsionProd F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hκ hρ hM
  have hμ : μ ≠ 0 := hM.1
  have hp3 : 3 ≤ p := by omega
  have hkEven : Even k := by
    rcases hT.2.2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
  have h2 : ∀ a : Fin 2 → ZMod p, a + a = 0 → a = 0 := by
    have hTwoNeZero : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by norm_num) h'
      omega
    intro a ha
    funext i
    have : (2 : ZMod p) * a i = 0 := by rw [two_mul]; exact congrFun ha i
    exact (mul_eq_zero.1 this).resolve_left hTwoNeZero
  obtain ⟨hOrdThree, hg3, hc3⟩ := hTorsionCard p 3 le_rfl
  obtain ⟨hOrdFive, hgLeIterate, hcPow⟩ := hTorsionCard p 5 (by norm_num)
  choose modularFamily hTheta16 hIntAux3 using fun x => ThetaModularForms.theta_lift_is_modular_form hTheta p n s k κ ρ hp hT hκ hρ x
  have hSlashMem : ∀ x (γ : SL(2, ℤ)), (modularFamily x : ℍ → ℂ) ∣[(k : ℤ)] γ ∈
      Submodule.span ℂ (Set.range fun y => (modularFamily y : ℍ → ℂ)) := by
    intro x γ
    rw [theta_eta_slash_eq_sum hTheta n s k κ ρ hp hT hκ hρ modularFamily hTheta16 x γ]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  set c4Image := ι (algebraMap F (AlgebraicClosure F) W.c₄)
  set c6Image := ι (algebraMap F (AlgebraicClosure F) W.c₆)
  have hf : ∀ x, μ ^ k * modularFamily x τ ∈ Set.range ι := by
    intro x
    refine AutomorphismExtension.mem_range_of_finite_aut_orbit ι _ (Set.range fun g : SL(2, ZMod p) =>
      tensorAction ρ g (fun y => μ ^ k * modularFamily y τ) x) (Set.finite_range _) fun σ hσ => ?_
    obtain ⟨t, ht, hζ⟩ := exists_galois_apply_stdAddChar_eq (p := p) σ
    obtain ⟨γ, -, -, hγ⟩ := galois_eisenstein_theta_values hMain k hOrdThree hg3 hc3 hOrdFive hgLeIterate hcPow modularFamily hSlashMem hIntAux3 σ t ht hζ c4Image c6Image τ μ hM
      (hσ _) (hσ _)
    exact ⟨_, (scaled_theta_slash_eq_tensor_action hTheta n s k κ ρ hp hT hκ hρ modularFamily hTheta16 x γ τ μ).symm.trans (hγ x).symm⟩
  choose f hCompQuotient using hf
  have hz : ZMod.stdAddChar (1 : ZMod p) ∈ Set.range ι := by
    refine AutomorphismExtension.mem_range_of_finite_aut_orbit ι _ (Set.range fun t : ZMod p => ZMod.stdAddChar t)
      (Set.finite_range _) fun σ _ => ?_
    obtain ⟨t, -, hζ⟩ := exists_galois_apply_stdAddChar_eq (p := p) σ
    exact ⟨t, hζ.symm⟩
  obtain ⟨ζ, hZeta⟩ := hz
  let _ : Algebra F ℂ := (ι.comp (algebraMap F (AlgebraicClosure F))).toAlgebra
  let iotaAlg : AlgebraicClosure F →ₐ[F] ℂ := { ι with commutes' := fun _ => rfl }
  set L := ScaledPeriods.scaledPeriodPair τ μ hμ with hLDef
  have hL : IsCompatiblePeriodPair (W.baseChange ℂ) L := by
    constructor
    · rw [ScaledPeriods.scaled_period_g2_eq]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      change _ = c4Image / 12
      rw [hM.2.1]
    · rw [ScaledPeriods.scaled_period_g3_eq]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
      change _ = c6Image / 216
      rw [hM.2.2]
  obtain ⟨φ, hPhiProp, hKer, hx⟩ := hUniformization (W.baseChange ℂ) L hL
  set ψ := torsionPointHom (p := p) τ μ hμ φ hKer
  have hTorsion := torsion_point_hom_injective (p := p) τ μ hμ φ hKer
  obtain ⟨e', heSpec, -⟩ := hTorsionProd F W p hΔ hp3
  set pointMap := WeierstrassCurve.Affine.Point.map (W' := W) iotaAlg
  have hPointMapInj : Function.Injective pointMap := WeierstrassCurve.Affine.Point.map_injective iotaAlg
  have hrange : ∀ b, ∃ a, ψ a = pointMap (e' b) := fun b => AddMonoidHom.mem_range.1
    (mem_range_torsion_point_hom τ μ hμ φ hPhiProp hKer _ (by
      rw [← map_nsmul, ← map_nsmul]
      have : p • b = 0 := by
        funext i
        simp [nsmul_eq_mul]
      rw [this, map_zero, map_zero]))
  choose M hMapEq74 using hrange
  have hMAdd : ∀ b c, M (b + c) = M b + M c := fun b c =>
    hTorsion (by rw [map_add, hMapEq74, hMapEq74, hMapEq74, map_add, map_add])
  have hMInj : Function.Injective M := fun b c h => heSpec.1 (hPointMapInj (by rw [← hMapEq74, ← hMapEq74, h]))
  let mHom : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' M hMAdd
  have hMb : Function.Bijective mHom := ⟨hMInj, Finite.injective_iff_surjective.1 hMInj⟩
  let mEquiv := AddEquiv.ofBijective mHom hMb
  let e : (Fin 2 → ZMod p) →+ GeometricPoints W := e'.comp mEquiv.symm.toAddMonoidHom
  have hPointMapE : ∀ a, pointMap (e a) = ψ a := by
    intro a
    change pointMap (e' (mEquiv.symm a)) = ψ a
    rw [← hMapEq74]
    congr 1
    exact mEquiv.apply_symm_apply a
  have he : IsTorsionBasis W p e := by
    refine ⟨heSpec.1.comp mEquiv.symm.injective, fun T hT => ?_⟩
    obtain ⟨b, rfl⟩ := heSpec.2 T hT
    exact ⟨mEquiv b, by change e' (mEquiv.symm (mEquiv b)) = e' b; rw [mEquiv.symm_apply_apply]⟩
  have hPsiNeZero : ∀ a : Fin 2 → ZMod p, a ≠ 0 → ψ a ≠ 0 := fun a ha h => ha (hTorsion (h.trans (map_zero ψ).symm))
  have hNotLattice : ∀ a : Fin 2 → ZMod p, a ≠ 0 → torsionPoint τ μ a ∉ L.lattice := fun a ha h =>
    ha ((torsion_point_mem_lattice_iff_zero τ μ hμ a).1 h)
  have hd : ∀ a : Fin 2 → ZMod p, a ≠ 0 → L.derivWeierstrassP (torsionPoint τ μ a) ≠ 0 := by
    intro a ha h0
    have hTorsionEq := two_mul_mem_lattice_of_deriv_zero _ L hL φ hKer hx _ (hNotLattice a ha) h0
    apply ha (h2 a (hTorsion _))
    rw [map_add, map_zero]
    change φ (torsionPoint τ μ a) + φ (torsionPoint τ μ a) = 0
    rw [← map_add, ← two_mul, hKer]
    exact hTorsionEq
  have hXRep : ∀ a : Fin 2 → ZMod p, a ≠ 0 → (ψ a).xRep 0 =
      L.weierstrassP (torsionPoint τ μ a) - (W.baseChange ℂ).b₂ / 12 := fun a ha => hx _ (hNotLattice a ha)
  have hLatticeUniq : ∀ L' : PeriodPair, L'.ω₁ = 2 * π / μ * τ → L'.ω₂ = 2 * π / μ → ∀ a, a ≠ 0 →
      ι ((e a).xRep 0) =
        L'.weierstrassP (torsionPeriodRepresentative L' p a) - ι (algebraMap F (AlgebraicClosure F) W.b₂) / 12 := by
    intro L' h1 h2 a ha
    have hLEq : L' = L := by
      obtain ⟨omegaOne, omegaTwo, hi⟩ := L'
      simp only at h1 h2
      subst h1 h2
      rw [hLDef, ScaledPeriods.scaledPeriodPair, PeriodPair.mk.injEq]
      constructor <;> ring
    have heaNeZero : e a ≠ 0 := fun h => ha (he.1 (h.trans (map_zero e).symm))
    have h3 := map_point_xRep_eq iotaAlg (e a) heaNeZero
    have h4 : torsionPeriodRepresentative L p a = torsionPoint τ μ a := by
      rw [torsionPeriodRepresentative, torsionPoint, hLDef, ScaledPeriods.scaledPeriodPair]
      ring
    rw [hLEq, h4]
    change iotaAlg ((e a).xRep 0) = _
    rw [← h3, hPointMapE, hXRep a ha]
    congr 2
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
    rfl
  refine ⟨e, f, ζ, he, fun x => by rw [hCompQuotient, hTheta16], hZeta, fun σ => ?_, hLatticeUniq⟩
  obtain ⟨σ', hσ'⟩ := AutomorphismExtension.extend_algebraic_closure_aut ι σ
  have hfix : ∀ r : F, σ' (ι (algebraMap F _ r)) = ι (algebraMap F _ r) := fun r => by
    rw [hσ', σ.commutes]
  obtain ⟨t, ht, hSigmaT⟩ := exists_galois_apply_stdAddChar_eq (p := p) σ'
  obtain ⟨γ, h3, h5, hθ⟩ := galois_eisenstein_theta_values hMain k hOrdThree hg3 hc3 hOrdFive hgLeIterate hcPow modularFamily hSlashMem hIntAux3 σ' t ht hSigmaT c4Image c6Image τ μ
    hM (hfix _) (hfix _)
  set G := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ with hG
  let A : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    AddMonoidHom.mk' (fun a => scaleSecond2 t a ᵥ* G.1) fun a b => by rw [scaleSecond_add, Matrix.add_vecMul]
  have hAInj : Function.Injective A := fun a b h =>
    (scaleSecondEquiv t ht).injective (vec_mul_sl_injective G h)
  let σA : ℂ →ₐ[F] ℂ := { σ'.toRingHom with commutes' := fun r => hfix r }
  have hcomm : ∀ P, pointMap (galoisAction W σ P) = WeierstrassCurve.Affine.Point.map (W' := W) σA (pointMap P) := by
    intro P
    have hc : iotaAlg.comp (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) = σA.comp iotaAlg := by
      ext y
      exact (hσ' y).symm
    simp only [galoisAction, pointMap, WeierstrassCurve.Affine.Point.map_map, hc]
  have hGaloisAct : ∀ a, (WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ a = ψ.comp A a ∨
      (WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ a = -ψ.comp A a := by
    intro a
    by_cases ha : a = 0
    · left
      subst ha
      simp
    have hAa : A a ≠ 0 := fun h => ha (hAInj (h.trans (map_zero A).symm))
    apply eq_or_eq_neg_of_xRep_eq
    · exact fun h => hPsiNeZero a ha (WeierstrassCurve.Affine.Point.map_injective σA (h.trans (map_zero _).symm))
    · exact hPsiNeZero _ hAa
    change (WeierstrassCurve.Affine.Point.map (W' := W) σA (ψ a)).xRep 0 = (ψ (A a)).xRep 0
    rw [map_point_xRep_eq σA _ (hPsiNeZero a ha), hXRep a ha, hXRep _ hAa]
    obtain ⟨r1, -⟩ := weierstrassP_torsion_relation τ μ hμ hOrdThree hg3 hOrdFive hgLeIterate a (hNotLattice a ha) (hd a ha)
    obtain ⟨r2, hr2Spec⟩ := weierstrassP_torsion_relation τ μ hμ hOrdThree hg3 hOrdFive hgLeIterate (A a) (hNotLattice _ hAa) (hd _ hAa)
    have hnA : scaleSecond2 t (-a) ᵥ* G.1 = -A a := by
      rw [scaleSecond_neg, Matrix.neg_vecMul]
      rfl
    have hSigmaG3 : σ' (μ ^ 3 * hOrdThree (-a) τ) = μ ^ 3 * hOrdThree (-A a) τ := by rw [h3, hnA]
    have hSigmaG5 : σ' (μ ^ 5 * hOrdFive (-a) τ) = μ ^ 5 * hOrdFive (-A a) τ := by rw [h5, hnA]
    have key : σ' (L.weierstrassP (torsionPoint τ μ a)) = L.weierstrassP (torsionPoint τ μ (A a)) := by
      have := congrArg σ' r1
      rw [map_mul, hSigmaG3, map_mul, map_neg, map_pow, map_natCast, hSigmaG5] at this
      exact mul_right_cancel₀ hr2Spec (this.trans r2.symm)
    change σ' (L.weierstrassP (torsionPoint τ μ a) - (W.baseChange ℂ).b₂ / 12) =
      L.weierstrassP (torsionPoint τ μ (A a)) - (W.baseChange ℂ).b₂ / 12
    rw [map_sub, map_div₀, key, map_ofNat]
    congr 2
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
    exact hfix _
  have hSigmaZeta : σ ζ = ζ ^ t.val := ι.injective (by
    rw [← hσ', hZeta, hSigmaT, map_pow, hZeta, stdAddChar_eq_pow_val])
  have hfEq : (fun y => ι (f y)) = fun y => μ ^ k * modularFamily y τ := funext hCompQuotient
  rcases uniform_sign_of_pointwise_sign ((WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ) (ψ.comp A) (hTorsion.comp hAInj) h2
      hGaloisAct with hpos | hneg
  · refine ⟨t, G, hSigmaZeta, fun a => hPointMapInj ?_, fun x => ?_⟩
    · rw [hcomm, hPointMapE, hPointMapE]
      exact hpos a
    · rw [← hσ', hCompQuotient, hθ x, hfEq, scaled_theta_slash_eq_tensor_action hTheta n s k κ ρ hp hT hκ hρ modularFamily hTheta16 x γ τ μ]
  · have hMapNeg : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-γ) = -G := by
      ext i j
      simp [hG]
    refine ⟨t, -G, hSigmaZeta, fun a => hPointMapInj ?_, fun x => ?_⟩
    · rw [hcomm, hPointMapE, hPointMapE]
      refine (hneg a).trans ?_
      change -ψ (A a) = ψ (scaleSecond2 t a ᵥ* (-G).1)
      rw [← map_neg]
      congr 1
      change -(scaleSecond2 t a ᵥ* G.1) = scaleSecond2 t a ᵥ* (-G).1
      rw [SpecialLinearGroup.coe_neg, Matrix.vecMul_neg]
    · rw [← hσ', hCompQuotient, hθ x, ← slash_neg_eq_of_even _ k hkEven γ, hfEq,
        scaled_theta_slash_eq_tensor_action hTheta n s k κ ρ hp hT hκ hρ modularFamily hTheta16 x (-γ) τ μ, hMapNeg]

end ArithmeticResults
