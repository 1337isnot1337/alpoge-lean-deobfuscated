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
  intro hGaloisCompat hTorsionCard hTheta18 hUniformization4 hTorsionProd F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hκ hρ hM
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
  obtain ⟨hComp10, hg3, hc3⟩ := hTorsionCard p 3 le_rfl
  obtain ⟨hSizeBound9, hgLeIterate3, hcPow⟩ := hTorsionCard p 5 (by norm_num)
  choose modularFamily hTheta16 hIntAux3 using fun x => ThetaModularForms.theta_lift_is_modular_form hTheta18 p n s k κ ρ hp hT hκ hρ x
  have hSlashMem : ∀ x (γ : SL(2, ℤ)), (modularFamily x : ℍ → ℂ) ∣[(k : ℤ)] γ ∈
      Submodule.span ℂ (Set.range fun y => (modularFamily y : ℍ → ℂ)) := by
    intro x γ
    rw [theta_eta_slash_eq_sum hTheta18 n s k κ ρ hp hT hκ hρ modularFamily hTheta16 x γ]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  set slotLabels := ι (algebraMap F (AlgebraicClosure F) W.c₄)
  set hPowerLower2 := ι (algebraMap F (AlgebraicClosure F) W.c₆)
  have hf : ∀ x, μ ^ k * modularFamily x τ ∈ Set.range ι := by
    intro x
    refine TensorValuationExtension.mem_range_of_finite_aut_orbit ι _ (Set.range fun g : SL(2, ZMod p) =>
      tensorAction ρ g (fun y => μ ^ k * modularFamily y τ) x) (Set.finite_range _) fun σ hσ => ?_
    obtain ⟨t, ht, hζ⟩ := exists_galois_apply_stdAddChar_eq (p := p) σ
    obtain ⟨γ, -, -, hγ⟩ := galois_eisenstein_theta_values hGaloisCompat k hComp10 hg3 hc3 hSizeBound9 hgLeIterate3 hcPow modularFamily hSlashMem hIntAux3 σ t ht hζ slotLabels hPowerLower2 τ μ hM
      (hσ _) (hσ _)
    exact ⟨_, (scaled_theta_slash_eq_tensor_action hTheta18 n s k κ ρ hp hT hκ hρ modularFamily hTheta16 x γ τ μ).symm.trans (hγ x).symm⟩
  choose f hCompQuotient using hf
  have hz : ZMod.stdAddChar (1 : ZMod p) ∈ Set.range ι := by
    refine TensorValuationExtension.mem_range_of_finite_aut_orbit ι _ (Set.range fun t : ZMod p => ZMod.stdAddChar t)
      (Set.finite_range _) fun σ _ => ?_
    obtain ⟨t, -, hζ⟩ := exists_galois_apply_stdAddChar_eq (p := p) σ
    exact ⟨t, hζ.symm⟩
  obtain ⟨ζ, hZeta13⟩ := hz
  let _ : Algebra F ℂ := (ι.comp (algebraMap F (AlgebraicClosure F))).toAlgebra
  let iota_mem : AlgebraicClosure F →ₐ[F] ℂ := { ι with commutes' := fun _ => rfl }
  set L := ScaledPeriods.scaledPeriodPair τ μ hμ with hLDef
  have hL : IsCompatiblePeriodPair (W.baseChange ℂ) L := by
    constructor
    · rw [ScaledPeriods.scaled_period_g2_eq]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      change _ = slotLabels / 12
      rw [hM.2.1]
    · rw [ScaledPeriods.scaled_period_g3_eq]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
      change _ = hPowerLower2 / 216
      rw [hM.2.2]
  obtain ⟨φ, hPhiSpec, hKer, hx⟩ := hUniformization4 (W.baseChange ℂ) L hL
  set ψ := torsionPointHom (p := p) τ μ hμ φ hKer
  have hPsiInv := torsion_point_hom_injective (p := p) τ μ hμ φ hKer
  obtain ⟨e', heBound2, -⟩ := hTorsionProd F W p hΔ hp3
  set pointMap4 := WeierstrassCurve.Affine.Point.map (W' := W) iota_mem
  have hMapInj4 : Function.Injective pointMap4 := WeierstrassCurve.Affine.Point.map_injective iota_mem
  have hrange : ∀ b, ∃ a, ψ a = pointMap4 (e' b) := fun b => AddMonoidHom.mem_range.1
    (mem_range_torsion_point_hom τ μ hμ φ hPhiSpec hKer _ (by
      rw [← map_nsmul, ← map_nsmul]
      have : p • b = 0 := by
        funext i
        simp [nsmul_eq_mul]
      rw [this, map_zero, map_zero]))
  choose M hMatrixEq2 using hrange
  have hMAdd : ∀ b c, M (b + c) = M b + M c := fun b c =>
    hPsiInv (by rw [map_add, hMatrixEq2, hMatrixEq2, hMatrixEq2, map_add, map_add])
  have hScale29 : Function.Injective M := fun b c h => heBound2.1 (hMapInj4 (by rw [← hMatrixEq2, ← hMatrixEq2, h]))
  let matrixMap : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' M hMAdd
  have hMb : Function.Bijective matrixMap := ⟨hScale29, Finite.injective_iff_surjective.1 hScale29⟩
  let mapEquiv2 := AddEquiv.ofBijective matrixMap hMb
  let e : (Fin 2 → ZMod p) →+ GeometricPoints W := e'.comp mapEquiv2.symm.toAddMonoidHom
  have hMapEquiv : ∀ a, pointMap4 (e a) = ψ a := by
    intro a
    change pointMap4 (e' (mapEquiv2.symm a)) = ψ a
    rw [← hMatrixEq2]
    congr 1
    exact mapEquiv2.apply_symm_apply a
  have he : IsTorsionBasis W p e := by
    refine ⟨heBound2.1.comp mapEquiv2.symm.injective, fun T hT => ?_⟩
    obtain ⟨b, rfl⟩ := heBound2.2 T hT
    exact ⟨mapEquiv2 b, by change e' (mapEquiv2.symm (mapEquiv2 b)) = e' b; rw [mapEquiv2.symm_apply_apply]⟩
  have hPsiNonneg : ∀ a : Fin 2 → ZMod p, a ≠ 0 → ψ a ≠ 0 := fun a ha h => ha (hPsiInv (h.trans (map_zero ψ).symm))
  have hLevel : ∀ a : Fin 2 → ZMod p, a ≠ 0 → torsionPoint τ μ a ∉ L.lattice := fun a ha h =>
    ha ((torsion_point_mem_lattice_iff_zero τ μ hμ a).1 h)
  have hd : ∀ a : Fin 2 → ZMod p, a ≠ 0 → L.derivWeierstrassP (torsionPoint τ μ a) ≠ 0 := by
    intro a ha h0
    have hzAux7 := two_mul_mem_lattice_of_deriv_zero _ L hL φ hKer hx _ (hLevel a ha) h0
    apply ha (h2 a (hPsiInv _))
    rw [map_add, map_zero]
    change φ (torsionPoint τ μ a) + φ (torsionPoint τ μ a) = 0
    rw [← map_add, ← two_mul, hKer]
    exact hzAux7
  have hPsiEq2 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → (ψ a).xRep 0 =
      L.weierstrassP (torsionPoint τ μ a) - (W.baseChange ℂ).b₂ / 12 := fun a ha => hx _ (hLevel a ha)
  have hAnalyticAt4 : ∀ L' : PeriodPair, L'.ω₁ = 2 * π / μ * τ → L'.ω₂ = 2 * π / μ → ∀ a, a ≠ 0 →
      ι ((e a).xRep 0) =
        L'.weierstrassP (torsionPeriodRepresentative L' p a) - ι (algebraMap F (AlgebraicClosure F) W.b₂) / 12 := by
    intro L' h1 h2 a ha
    have hPairNondeg : L' = L := by
      obtain ⟨hWidthBound, two_mul_dist_le_of_geodesics, hi⟩ := L'
      simp only at h1 h2
      subst h1 h2
      rw [hLDef, ScaledPeriods.scaledPeriodPair, PeriodPair.mk.injEq]
      constructor <;> ring
    have heProp : e a ≠ 0 := fun h => ha (he.1 (h.trans (map_zero e).symm))
    have h3 := map_point_xRep_eq iota_mem (e a) heProp
    have h4 : torsionPeriodRepresentative L p a = torsionPoint τ μ a := by
      rw [torsionPeriodRepresentative, torsionPoint, hLDef, ScaledPeriods.scaledPeriodPair]
      ring
    rw [hPairNondeg, h4]
    change iota_mem ((e a).xRep 0) = _
    rw [← h3, hMapEquiv, hPsiEq2 a ha]
    congr 2
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
    rfl
  refine ⟨e, f, ζ, he, fun x => by rw [hCompQuotient, hTheta16], hZeta13, fun σ => ?_, hAnalyticAt4⟩
  obtain ⟨σ', hσ'⟩ := TensorValuationExtension.extend_algebraic_closure_aut ι σ
  have hfix : ∀ r : F, σ' (ι (algebraMap F _ r)) = ι (algebraMap F _ r) := fun r => by
    rw [hσ', σ.commutes]
  obtain ⟨t, ht, hZetaTAux⟩ := exists_galois_apply_stdAddChar_eq (p := p) σ'
  obtain ⟨γ, h3, h5, hθ⟩ := galois_eisenstein_theta_values hGaloisCompat k hComp10 hg3 hc3 hSizeBound9 hgLeIterate3 hcPow modularFamily hSlashMem hIntAux3 σ' t ht hZetaTAux slotLabels hPowerLower2 τ μ
    hM (hfix _) (hfix _)
  set G := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ with hG
  let A : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    AddMonoidHom.mk' (fun a => scaleSecond2 t a ᵥ* G.1) fun a b => by rw [scaleSecond_add, Matrix.add_vecMul]
  have hCoeffAux4 : Function.Injective A := fun a b h =>
    (scaleSecondEquiv t ht).injective (vec_mul_sl_injective G h)
  let σA : ℂ →ₐ[F] ℂ := { σ'.toRingHom with commutes' := fun r => hfix r }
  have hcomm : ∀ P, pointMap4 (galoisAction W σ P) = WeierstrassCurve.Affine.Point.map (W' := W) σA (pointMap4 P) := by
    intro P
    have hc : iota_mem.comp (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) = σA.comp iota_mem := by
      ext y
      exact (hσ' y).symm
    simp only [galoisAction, pointMap4, WeierstrassCurve.Affine.Point.map_map, hc]
  have hSign : ∀ a, (WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ a = ψ.comp A a ∨
      (WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ a = -ψ.comp A a := by
    intro a
    by_cases ha : a = 0
    · left
      subst ha
      simp
    have hAa : A a ≠ 0 := fun h => ha (hCoeffAux4 (h.trans (map_zero A).symm))
    apply eq_or_eq_neg_of_xRep_eq
    · exact fun h => hPsiNonneg a ha (WeierstrassCurve.Affine.Point.map_injective σA (h.trans (map_zero _).symm))
    · exact hPsiNonneg _ hAa
    change (WeierstrassCurve.Affine.Point.map (W' := W) σA (ψ a)).xRep 0 = (ψ (A a)).xRep 0
    rw [map_point_xRep_eq σA _ (hPsiNonneg a ha), hPsiEq2 a ha, hPsiEq2 _ hAa]
    obtain ⟨r1, -⟩ := weierstrassP_torsion_relation τ μ hμ hComp10 hg3 hSizeBound9 hgLeIterate3 a (hLevel a ha) (hd a ha)
    obtain ⟨r2, hFirstBound4⟩ := weierstrassP_torsion_relation τ μ hμ hComp10 hg3 hSizeBound9 hgLeIterate3 (A a) (hLevel _ hAa) (hd _ hAa)
    have hnA : scaleSecond2 t (-a) ᵥ* G.1 = -A a := by
      rw [scaleSecond_neg, Matrix.neg_vecMul]
      rfl
    have e3 : σ' (μ ^ 3 * hComp10 (-a) τ) = μ ^ 3 * hComp10 (-A a) τ := by rw [h3, hnA]
    have hRelBound : σ' (μ ^ 5 * hSizeBound9 (-a) τ) = μ ^ 5 * hSizeBound9 (-A a) τ := by rw [h5, hnA]
    have key : σ' (L.weierstrassP (torsionPoint τ μ a)) = L.weierstrassP (torsionPoint τ μ (A a)) := by
      have := congrArg σ' r1
      rw [map_mul, e3, map_mul, map_neg, map_pow, map_natCast, hRelBound] at this
      exact mul_right_cancel₀ hFirstBound4 (this.trans r2.symm)
    change σ' (L.weierstrassP (torsionPoint τ μ a) - (W.baseChange ℂ).b₂ / 12) =
      L.weierstrassP (torsionPoint τ μ (A a)) - (W.baseChange ℂ).b₂ / 12
    rw [map_sub, map_div₀, key, map_ofNat]
    congr 2
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
    exact hfix _
  have hSigmaZeta2 : σ ζ = ζ ^ t.val := ι.injective (by
    rw [← hσ', hZeta13, hZetaTAux, map_pow, hZeta13, stdAddChar_eq_pow_val])
  have hFun : (fun y => ι (f y)) = fun y => μ ^ k * modularFamily y τ := funext hCompQuotient
  rcases uniform_sign_of_pointwise_sign ((WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ) (ψ.comp A) (hPsiInv.comp hCoeffAux4) h2
      hSign with hpos | hneg
  · refine ⟨t, G, hSigmaZeta2, fun a => hMapInj4 ?_, fun x => ?_⟩
    · rw [hcomm, hMapEquiv, hMapEquiv]
      exact hpos a
    · rw [← hσ', hCompQuotient, hθ x, hFun, scaled_theta_slash_eq_tensor_action hTheta18 n s k κ ρ hp hT hκ hρ modularFamily hTheta16 x γ τ μ]
  · have hMapNeg : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-γ) = -G := by
      ext i j
      simp [hG]
    refine ⟨t, -G, hSigmaZeta2, fun a => hMapInj4 ?_, fun x => ?_⟩
    · rw [hcomm, hMapEquiv, hMapEquiv]
      refine (hneg a).trans ?_
      change -ψ (A a) = ψ (scaleSecond2 t a ᵥ* (-G).1)
      rw [← map_neg]
      congr 1
      change -(scaleSecond2 t a ᵥ* G.1) = scaleSecond2 t a ᵥ* (-G).1
      rw [SpecialLinearGroup.coe_neg, Matrix.vecMul_neg]
    · rw [← hσ', hCompQuotient, hθ x, ← slash_neg_eq_of_even _ k hkEven γ, hFun,
        scaled_theta_slash_eq_tensor_action hTheta18 n s k κ ρ hp hT hκ hρ modularFamily hTheta16 x (-γ) τ μ, hMapNeg]

end ArithmeticResults
