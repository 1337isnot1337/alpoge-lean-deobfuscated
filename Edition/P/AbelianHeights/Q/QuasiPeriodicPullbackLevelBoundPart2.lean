/- Reading edition
Introduces an exponential-twisted affine pullback operator on functions, proves
multiplicativity and invertibility, and uses it to assemble a level bound from reduction
and product estimates.
-/

module
public import P.AbelianHeights.T.ThetaLevelThresholdInterfacesPart2
public import P.AbelianHeights.T.ThetaProductSurjectivityStatements

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private def quasiPeriodicPullback (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ)
    (k : ℕ) : ((Fin g → ℂ) → ℂ) →ₗ[ℂ] ((Fin g → ℂ) → ℂ) where
  toFun f z := exp (k * q z) * f (A *ᵥ z + ε)
  map_add' f h := by
    funext z
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma quasiPeriodicPullback_mul (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ)
    (q : (Fin g → ℂ) → ℂ) (a b : ℕ) (f h : (Fin g → ℂ) → ℂ) :
    quasiPeriodicPullback A ε q (a + b) (f * h) = quasiPeriodicPullback A ε q a f * quasiPeriodicPullback A ε q b h := by
  funext z
  simp only [quasiPeriodicPullback, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Nat.cast_add, add_mul,
    Complex.exp_add]
  ring

private lemma quasiPeriodicPullback_inverse (A : Matrix (Fin g) (Fin g) ℂ) (hA : IsUnit A.det)
    (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ) (k : ℕ) (F : (Fin g → ℂ) → ℂ) :
    quasiPeriodicPullback A ε q k
      (fun w => exp (-(k * q (A⁻¹ *ᵥ (w - ε)))) * F (A⁻¹ *ᵥ (w - ε))) = F := by
  funext z
  have hz : A⁻¹ *ᵥ (A *ᵥ z + ε - ε) = z := by
    rw [add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]
  simp only [quasiPeriodicPullback, LinearMap.coe_mk, AddHom.coe_mk, hz, ← mul_assoc,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem level_bound_assembly : FaltingsHeightBounds.UniformProductSpanFromSiegel := by
  intro c₀ L hMatrixInput hReduced hProductBound hAuxInput g
  obtain ⟨hc, hReductionBound⟩ := hReduced g
  have hN := hProductBound g _ hc
  beta_reduce
  generalize L g (c₀ g) = N₀ at hN ⊢
  generalize c₀ g = c at hc hReductionBound hN
  intro a b ha hb τ hτ F hF
  have ha0 : 0 < a := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right ha)
  have hBPos : 0 < b := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hb)
  obtain ⟨γ, hγ, hGammaSpec⟩ := hReductionBound τ hτ
  have hActionProp : sourceSiegel (symplecticAction2 γ τ) := (hMatrixInput g γ hγ τ hτ).2.1
  obtain ⟨A, ε, q, hA, hT⟩ := hAuxInput g γ hγ τ hτ
  set T := quasiPeriodicPullback A ε q
  set F' : (Fin g → ℂ) → ℂ :=
    fun w => exp (-(((a + b : ℕ) : ℂ) * q (A⁻¹ *ᵥ (w - ε)))) * F (A⁻¹ *ᵥ (w - ε))
  have hTEq : T (a + b) F' = F := quasiPeriodicPullback_inverse A hA ε q (a + b) F
  have hF' : isThetaFunctionOfLevel (a + b) (symplecticAction2 γ τ) F' := by
    refine (hT (a + b) (Nat.add_pos_left ha0 b) F').2 ?_
    have : (fun z => exp (((a + b : ℕ) : ℂ) * q z) * F' (A *ᵥ z + ε)) = T (a + b) F' := rfl
    rw [this, hTEq]
    exact hF
  have hmem : F' ∈ productSpan2 a b (symplecticAction2 γ τ) :=
    hN a b (le_of_max_le_left ha) (le_of_max_le_left hb) _ hActionProp hGammaSpec F' hF'
  have hle : productSpan2 a b (symplecticAction2 γ τ) ≤
      (productSpan2 a b τ).comap (T (a + b)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, h, hf, hh, rfl⟩
    refine Submodule.subset_span ⟨T a f, T b h, (hT a ha0 f).1 hf, (hT b hBPos h).1 hh, ?_⟩
    exact quasiPeriodicPullback_mul A ε q a b f h
  have := hle hmem
  rwa [Submodule.mem_comap, hTEq] at this

end ArithmeticCore.AbelianHeights2
