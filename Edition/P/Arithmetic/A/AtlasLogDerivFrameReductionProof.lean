/- Reading edition
Proves the atlas log derivative frame reduction using growth facts such as linear lower
bounds and monotonicity of iterates of a growth function.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements
public import P.Arithmetic.T.TopDifferentialJacobianCoefficient
public import P.Arithmetic.D.DualDerivationChangeOfBasisSize
public import P.Arithmetic.I.IteratedDerivationSizeBound

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open ArithmeticCore.V.Vojta ArithmeticCore.Complete2.AtlasLogDerivFrameReduction Variety2

section Bounds
variable {G : ℕ → ℕ}

private theorem lt_growth_function_apply (hG : Good G) (b : ℕ) : b < G b := by
  have := (Nat.le_self_pow (by omega : b + 2 ≠ 0) (b + 2)).trans (hG.2 b)
  omega

private theorem add_le_iterate_growth (hG : Good G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := lt_growth_function_apply hG (G^[i] b)
    omega

private theorem iterate_growth_function_mono (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans ((Nat.le_add_right _ _).trans (add_le_iterate_growth hG m b')))

end Bounds

private theorem alg_of_size_mono {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R}
    (hx : AlgOfSize2 g y x) (h : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem atlas_log_deriv_frame_reduction_holds : AtlasLogDerivFrameReduction := by
  intro hDF hCastEq hFE G G' hIndexJ hL g k _ _ V q s 𝒜 shiftDerivation K D φ κ h i hsize hDerivative hU hK hκ hD hh O hO
  have hG : Good G := hIndexJ.1
  obtain ⟨I, d, u, hd, ⟨c, hCAux8, hc⟩, hu, hWitness⟩ :=
    hDF k V (𝒜.U i) s (𝒜.t i) K D (φ • wedge2 𝒜.τ) κ h O hU (𝒜.embedCoordVars i) hK hκ hD hh.1 hO
  let y : Fin V.dim → V.K := 𝒜.t i ∘ I
  let d' : Fin V.dim → Derivation ℚ V.K V.K := fun l => (d l).restrictScalars ℚ
  have hd' : ∀ a l, d' l (y a) = if a = l then 1 else 0 := hd
  have hEvalEq6 : κ⁻¹ * φ = c * jacobianDet4 (fun j => shiftDerivation j) y :=
    scalar_eq_mul_jacobian_of_wedge_eq hFE (hCastEq k V) shiftDerivation hDerivative hc
  have hKappaPos : κ ≠ 0 := by
    obtain ⟨x, hx⟩ := hU
    exact (div_ne_zero_iff.1 (hκ x hx).1).1
  have hPhiNonneg : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have hCoeffBound3 : c * jacobianDet4 (fun j => shiftDerivation j) y ≠ 0 := hEvalEq6 ▸ mul_ne_zero (inv_ne_zero hKappaPos) hPhiNonneg
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hCoeffBound3
  have hJNonneg : jacobianDet4 (fun j => shiftDerivation j) y ≠ 0 := right_ne_zero_of_mul hCoeffBound3
  have hcEq6 : κ / φ * jacobianDet4 (fun j => shiftDerivation j) y = c⁻¹ := by
    have hφ : φ = κ * (c * jacobianDet4 (fun j => shiftDerivation j) y) := by
      rw [← hEvalEq6, ← mul_assoc, mul_inv_cancel₀ hKappaPos, one_mul]
    rw [hφ]
    field_simp
  have hvc : 1 ≤ O.valuation c⁻¹ := by
    have h1 : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 hCAux8
    calc (1 : _) = O.valuation c⁻¹ * O.valuation c := by
          rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_right' h1
  have hjBound2 : jacobianDet4 d' u = jacobianDet4 (fun j => shiftDerivation j) u * (Matrix.of fun j l => d' l (𝒜.τ j)).det :=
    jacobian_change_of_derivations hDerivative d' u
  have hjm : jacobianDet4 (fun j => shiftDerivation j) y * (Matrix.of fun j l => d' l (𝒜.τ j)).det = 1 :=
    jacobian_mul_transition_det_eq_one hDerivative d' hd'
  have hJac : jacobianDet4 d' u = jacobianDet4 d u := rfl
  rw [hJac] at hjBound2
  have key : κ / φ * h * (Matrix.of fun a j => shiftDerivation j (u a) / u a).det =
      (h * jacobianDet4 d u / ∏ a, u a) * c⁻¹ := by
    rw [log_jacobian_eq_jacobian_div_prod, ← hcEq6]
    linear_combination (-(κ / φ * h * jacobianDet4 (fun j => shiftDerivation j) u / ∏ a, u a)) * hjm +
      (-(h / (∏ a, u a) * (κ / φ * jacobianDet4 (fun j => shiftDerivation j) y))) * hjBound2
  have hdim : V.dim ≤ g := by
    have hinj : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    have := hsize.1
    omega
  have hJump : G^[G^[99] g] g ≤ G' g := by simpa only [Function.iterate_one, jump2] using hIndexJ.2 g
  have hIterate2 : g + 6 ≤ G^[99] g := (by omega : g + 6 ≤ g + 99).trans (add_le_iterate_growth hG 99 g)
  have hle : ∀ m, m ≤ g + 6 → G^[m] g ≤ G' g := fun m hm =>
    (iterate_growth_function_mono hG (hm.trans hIterate2) le_rfl).trans hJump
  refine ⟨u, fun a => ?_, ?_⟩
  · rcases hu a with ⟨l, hl⟩ | ⟨L, hlen, hl⟩
    · rw [hl]
      exact alg_of_size_mono (hsize.2 i l) ((add_le_iterate_growth hG 0 g).trans (hle 0 (by omega)))
    · rw [hl]
      have hDual : ∀ l j, AlgOfSize2 (G^[6] g) 𝒜.τ (d' l (𝒜.τ j)) :=
        dual_deriv_coord_alg_of_size hG hL 𝒜.independent hdim hDerivative (fun a => hsize.2 i (I a)) d' hd'
      have hAtomCount2 := iter_deriv_alg_of_size hG hL 𝒜.independent
        (hdim.trans ((Nat.le_add_right _ _).trans (add_le_iterate_growth hG 6 g))) d' hDual
        (alg_of_size_mono hh.2 ((Nat.le_add_right _ _).trans (add_le_iterate_growth hG 6 g))) L
      rw [← Function.iterate_add_apply] at hAtomCount2
      exact alg_of_size_mono hAtomCount2 (hle _ (by omega))
  · rw [key, map_mul]
    exact one_le_mul hWitness hvc

end ArithmeticCore.Complete2
