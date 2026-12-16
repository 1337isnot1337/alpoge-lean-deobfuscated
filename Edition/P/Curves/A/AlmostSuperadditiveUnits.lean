/- Reading edition
Shows local unit functions are closed under division and uses local charts of the nodal
family to establish the almost superadditive property.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



theorem isUnitAt_div {X : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {z : X} {a b : X.functionField} (ha : IsUnitAt2 z a) (hb : IsUnitAt2 z b) :
    IsUnitAt2 z (a / b) := by
  refine ⟨div_ne_zero ha.1 hb.1, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact mul_mem ha.2.1 hb.2.2
  · rw [inv_div, div_eq_mul_inv]
    exact mul_mem hb.2.1 ha.2.2

theorem almost_superadditive_step : AlmostSuperadditiveStep := by
  intro hG hU Φ y
  obtain ⟨U, e, hyU, ⟨V, hle, g, hGramZero, hGSpec, δ, -, -, hδ⟩, hu⟩ := Φ.chart2 y
  have hUnitAt : IsUnitAt2 y (e / Φ.c y) := hu y hyU
  have hCNe : Φ.c y ≠ 0 := fun h => hUnitAt.1 (by rw [h, div_zero])
  have he : e ≠ 0 := fun h => hUnitAt.1 (by rw [h, zero_div])
  have hO : IsOpen ((U : Set Φ.X) ∩ {z | IsUnitAt2 z (e / Φ.c y)}) :=
    U.isOpen.inter ((hU Φ.X).1 (e / Φ.c y)).2.1
  have hyMem : y ∈ (U : Set Φ.X) ∩ {z | IsUnitAt2 z (e / Φ.c y)} := ⟨hyU, hUnitAt⟩
  have key : ∀ z ∈ (U : Set Φ.X) ∩ {z | IsUnitAt2 z (e / Φ.c y)},
      IsUnitAt2 z (Φ.c y / Φ.c z) := by
    rintro z ⟨hzU, hz⟩
    have hUnitZ : IsUnitAt2 z (e / Φ.c z) := hu z hzU
    have hcz : Φ.c z ≠ 0 := fun h => hUnitZ.1 (by rw [h, div_zero])
    have hq : Φ.c y / Φ.c z = e / Φ.c z / (e / Φ.c y) := by
      field_simp
    rw [hq]
    exact isUnitAt_div hUnitZ hz
  refine ⟨hCNe, Filter.mem_of_superset (hO.mem_nhds hyMem) key,
    fun z hz => key z (hz.mem_open hO hyMem), ?_⟩
  intro f hf
  obtain ⟨-, -, hS⟩ := hG.sections' ℚ Φ.X (CategoryTheory.CategoryStruct.comp Φ.π Φ.b) U g
  obtain ⟨s, ⟨hsMem, S, hsS⟩, hs0, hsSpec, ⟨hsLocal, A, hA⟩⟩ := (hS hGramZero).1 y hyU f hf
  have hA' : (Φ.X.presheaf.germ U _ g A : Φ.K) = s * f := hA
  have hGermS : (Φ.X.presheaf.germ U _ g S : Φ.K) = s := hsS
  have hGermDeltaA : (Φ.X.presheaf.germ U _ g (δ A) : Φ.K) ∈ localRing2 y :=
    ((hU Φ.X).2.2 U g (δ A) y hyU).1
  have hGermDeltaS : (Φ.X.presheaf.germ U _ g (δ S) : Φ.K) ∈ localRing2 y :=
    ((hU Φ.X).2.2 U g (δ S) y hyU).1
  have hDA := hδ A
  have hDS := hδ S
  rw [hA'] at hDA
  rw [hGermS] at hDS
  refine ⟨s⁻¹ * ((Φ.X.presheaf.germ U _ g (δ A) : Φ.K) -
    f * Φ.X.presheaf.germ U _ g (δ S)) * (e / Φ.c y),
    mul_mem (mul_mem hsSpec (sub_mem hGermDeltaA (mul_mem hf hGermDeltaS))) hUnitAt.2.1, ?_⟩
  have hl := (KaehlerDifferential.D (Base Φ.π) Φ.K).leibniz s f
  rw [hDA, hDS] at hl
  unfold NodalFamily2.HasDifferentialCoefficient
  rw [mul_assoc _ (e / Φ.c y), div_mul_cancel₀ _ hCNe]
  calc KaehlerDifferential.D (Base Φ.π) Φ.K f
      = s⁻¹ • (s • KaehlerDifferential.D (Base Φ.π) Φ.K f) :=
        (inv_smul_smul₀ hs0 _).symm
    _ = s⁻¹ • ((Φ.X.presheaf.germ U _ g (δ A) : Φ.K) • e • Φ.θ -
          f • (Φ.X.presheaf.germ U _ g (δ S) : Φ.K) • e • Φ.θ) := by
        rw [hl, add_sub_cancel_right]
    _ = _ := by
        simp only [smul_smul, ← sub_smul]
        congr 1
        ring

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
