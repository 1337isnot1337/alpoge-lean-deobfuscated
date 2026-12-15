/- Reading edition
Expresses alternating maps and top differential wedges through basis determinants and uses
these identities to derive the unit weight criterion.
-/

module
public import P.Arithmetic.I.IdealSheafHeightTransferStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.Complete2.IdealSheafHeightBounds.DeriveUnitWeightCriterion

open AlgebraicGeometry Module ArithmeticCore.V.SchemeSetting2 Variety2

theorem alternating_map_eq_det_smul_basis {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Fintype ι] [DecidableEq ι] (e : Module.Basis ι R M)
    (f : M [⋀^ι]→ₗ[R] N) (v : ι → M) : f v = e.det v • f e := by
  have hf : f = e.det.smulRight (f e) := by
    refine Module.Basis.ext_alternating e fun i h => ?_
    let σ : Equiv.Perm ι := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change f (e ∘ σ) = e.det.smulRight (f e) (e ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self]
  conv_lhs => rw [hf]
  rfl

variable {k : Type} [Field k] {V : Variety2 k}

theorem wedge_eq_jacobian_smul_wedge (hrank : Module.rank V.K Ω[V.K⁄k] = V.dim) (d : Fin V.dim → Derivation k V.K V.K)
    (y : Fin V.dim → V.K) (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (u : Fin V.dim → V.K) :
    wedge2 u = jacobianDet4 d u • wedge2 y := by
  have hli : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (y l) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (d i).liftKaehlerDifferential hg
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, hd] using this
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat hrank
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp [finrank_eq_of_rank_eq hrank])
  have hb : ⇑b = fun l => KaehlerDifferential.D k V.K (y l) := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hDecomp2 : ∀ w l, b.repr w l = (d l).liftKaehlerDifferential w := by
    intro w l
    have : b.coord l = (d l).liftKaehlerDifferential := by
      refine b.ext fun i => ?_
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, congrFun hb i, Derivation.liftKaehlerDifferential_comp_D,
        hd, Finsupp.single_apply]
    exact congrArg (fun φ : Ω[V.K⁄k] →ₗ[V.K] V.K => φ w) this
  unfold wedge2
  rw [alternating_map_eq_det_smul_basis b, hb, Module.Basis.det_apply, jacobianDet4, ← Matrix.det_transpose]
  congr 2
  ext i j
  simp [Module.Basis.toMatrix_apply, hDecomp2, Derivation.liftKaehlerDifferential_comp_D]

end ArithmeticCore.Complete2.IdealSheafHeightBounds.DeriveUnitWeightCriterion

namespace ArithmeticCore.Complete2.IdealSheafHeightBounds

open AlgebraicGeometry Module IsLocalRing CategoryTheory ArithmeticCore.V.SchemeSetting2 Variety2 DeriveUnitWeightCriterion

theorem derive_unit_weight_criterion : DeriveUnitWeightCriterion := by
  intro hDiv hClassFormBounds hEBound4 hLinearSolution hGroundFamily k _ _ V Y hY
  obtain ⟨D, hEstimate, hnc, -⟩ := hDiv k V Y hY
  obtain ⟨K, ω, hω⟩ := (hClassFormBounds k V).2
  have hNeBot3 : Y ≠ ⊥ := by
    rintro rfl
    obtain ⟨x⟩ := (inferInstance : Nonempty V.X)
    obtain ⟨-, U, hx, -⟩ := hY x
    have h := hEstimate U 0 x hx (by simp [Scheme.IdealSheafData.ideal_bot])
    simp [IsUnitAt2] at h
  refine ⟨hNeBot3, fun htop => hNeBot3 (le_bot_iff.mp (htop ▸ le_top)), ?_⟩
  intro x O hO hreg _ η hη j hj
  obtain ⟨-, U₀, hx₀, n, p, J, -, hU₀⟩ := hY x
  obtain ⟨W, hxW, hW⟩ := K.locally x
  obtain ⟨r, hRhoLeTheta, hxr⟩ := U₀.2.exists_basicOpen_le (V := W) ⟨x, hxW⟩ hx₀
  set U := V.X.affineBasicOpen r
  have hxU : x ∈ U.1 := hxr
  have hUle : U ≤ U₀ := V.X.affineBasicOpen_le r
  set a : Γ(V.X, U.1) := (V.X.presheaf.map (homOfLE hUle).op).hom (∏ i ∈ J, p i)
  have hGramZero : Y.ideal U = Ideal.span {a} := by
    rw [← Y.map_ideal hUle, hU₀, Ideal.map_span, Set.image_singleton]
  set h : V.K := algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU a)
  have hGerm3 : ∀ y (hy : y ∈ U.1), algebraMap _ V.K (V.X.presheaf.germ U.1 y hy a) = h := by
    intro y hy
    have : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
    simp [h]
  have hDEstimate : D.IsEquationOn2 U h := fun y hy => hGerm3 y hy ▸ hEstimate U a y hy hGramZero
  have hLocal28 : K.IsEquationOn2 U (K.eqn x) := fun y hy => hW y (hRhoLeTheta hy)
  have hκ : K.eqn x ≠ 0 := fun h0 => (hLocal28 x hxU).1 (by simp [h0])
  obtain ⟨s, t, ht⟩ := hEBound4 k V U ⟨x, hxU⟩
  have hcont : ContainsCoords O t := by
    refine ⟨fun q => ?_, fun l => hreg _ ((ht (t l)).2 (Algebra.subset_adjoin ⟨l, rfl⟩) x hxU)⟩
    rw [← map_ratCast (algebraMap k V.K)]
    exact hO.1 _
  obtain ⟨I, d, u, hd, ⟨c, hCAux8, hc⟩, -, hVal2⟩ :=
    hGroundFamily k V U s t K D ω (K.eqn x) h O ⟨x, hxU⟩ ht hω hLocal28 hnc hDEstimate hcont
  have hA : h * jacobianDet4 d u / ∏ i, u i ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hVal2
    exact absurd hVal2 (by simp)
  have hInv13 : (h * jacobianDet4 d u / ∏ i, u i)⁻¹ ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ hVal2
  obtain ⟨⟨hhNonneg2, hJNonneg⟩, hu0⟩ : (h ≠ 0 ∧ jacobianDet4 d u ≠ 0) ∧ ∏ i, u i ≠ 0 := by
    simpa only [ne_eq, div_eq_zero_iff, mul_eq_zero, not_or] using hA
  have hwe := wedge_eq_jacobian_smul_wedge (hLinearSolution k V) d (t ∘ I) hd
  obtain ⟨T, b, z, -, -, hEtaEq6⟩ := id hη
  set F := ∑ e, b e * jacobianDet4 d (z e)
  have hEtaAux12 : η = F • wedge2 (t ∘ I) := by
    rw [hEtaEq6, show F = ∑ e, b e * jacobianDet4 d (z e) from rfl, Finset.sum_smul]
    exact Finset.sum_congr rfl fun e _ => by rw [hwe (z e), smul_smul]
  have hOmega : ω = (K.eqn x * c) • wedge2 (t ∘ I) := by
    rw [mul_smul, ← hc, smul_inv_smul₀ hκ]
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hω.1 (by simp [hOmega])
  have hEtaSmul : η = (F / (K.eqn x * c)) • ω := by
    rw [hOmega, smul_smul, div_mul_cancel₀ _ (mul_ne_zero hκ hc0), hEtaAux12]
  have hRegAux2 : F / (K.eqn x * c) * K.eqn x ∈ O := hreg _ ((hω.2 x _).1 (hEtaSmul ▸ hη))
  have hjMem : j ∈ O := by
    obtain ⟨U', hx', a', -, rfl⟩ := hj
    exact hreg _ ⟨_, rfl⟩
  refine ⟨u, F * (∏ i, u i) / jacobianDet4 d u, h, ⟨U, hxU, a, hGramZero ▸ Ideal.mem_span_singleton_self a, rfl⟩, hhNonneg2, ?_, ?_⟩
  · rw [hwe u, smul_smul, hEtaAux12]
    congr 1
    field_simp
  · have key : (j * (F * (∏ i, u i) / jacobianDet4 d u)) ^ (1 : ℚ≥0).den / h ^ (1 : ℚ≥0).num =
        j * (F / (K.eqn x * c) * K.eqn x) * c * (h * jacobianDet4 d u / ∏ i, u i)⁻¹ := by
      simp only [NNRat.den_one, NNRat.num_one, pow_one]
      field_simp
    rw [key]
    exact mul_mem (mul_mem (mul_mem hjMem hRegAux2) hCAux8) hInv13

end ArithmeticCore.Complete2.IdealSheafHeightBounds
