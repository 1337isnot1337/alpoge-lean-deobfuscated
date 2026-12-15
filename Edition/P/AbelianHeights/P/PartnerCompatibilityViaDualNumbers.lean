/- Reading edition
Shows partner compatibility is preserved by ring maps, sums and nonzero scalars, and uses
dual number evaluation to identify tangent vectors with derivative data, concluding that
tangent vectors are compatible.
-/

module
public import P.AbelianHeights.B.BoxEstimatesFromTangentSymmetry

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.BoxEstimatesHold
open MvPolynomial ArithmeticCore.V.Vojta Matrix TrivSqZeroExt

section Laws
variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialData 𝒞 g) {S S' : Type} [CommRing S] [CommRing S']

theorem aeval_comp_ring_hom10 {σ : Type} (h : S →+* S') (x : σ → S) (P : MvPolynomial σ ℤ) :
    aeval (h ∘ x) P = h (aeval x P) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem partner_orientation_map (h : S →+* S') (x v : 𝒞.θ ⊕ 𝒞.η → S) (a e e') :
    𝓗.relationPairing (h ∘ x) a (h ∘ v) e e' = h (𝓗.relationPairing x a v e e') := by
  simp [ConePolynomialData.relationPairing, aeval_comp_ring_hom10, map_sum]

theorem uniform_coord_index_map (h : S →+* S') (x : 𝒞.θ ⊕ 𝒞.η → S) (E₀ e j) :
    𝓗.coordinate8 (h ∘ x) E₀ e j = h (𝓗.coordinate8 x E₀ e j) := aeval_comp_ring_hom10 h x _

theorem relation_pairing_sum_mul {ι : Type} (s : Finset ι) (x : 𝒞.θ ⊕ 𝒞.η → S) (c : ι → S) (w : ι → 𝒞.θ ⊕ 𝒞.η → S)
    (a e e') : 𝓗.relationPairing x a (fun l => ∑ i ∈ s, c i * w i l) e e' = ∑ i ∈ s, c i * 𝓗.relationPairing x a (w i) e e' := by
  simp only [ConePolynomialData.relationPairing, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem partner_smul_linear (x v : 𝒞.θ ⊕ 𝒞.η → S) (r : S) (a e e') :
    𝓗.relationPairing x a (fun l => r * v l) e e' = r * 𝓗.relationPairing x a v e e' := by
  simp only [ConePolynomialData.relationPairing, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem partnerCompatible_map (h : S →+* S') {x v : 𝒞.θ ⊕ 𝒞.η → S} (H : 𝓗.PartnerCompatible x v) :
    𝓗.PartnerCompatible (h ∘ x) (h ∘ v) := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  refine ⟨by rw [partner_orientation_map, partner_orientation_map, h₁], fun b => ?_, fun E₀ => ?_⟩
  · simp only [partner_orientation_map, Function.comp_apply]
    simpa only [map_mul, map_pow] using congrArg h (h₂ b)
  · simp only [partner_orientation_map, uniform_coord_index_map, aeval_comp_ring_hom10]
    simpa only [map_mul, map_sum] using congrArg h (h₃ E₀)

theorem partnerCompatible_of_injective (h : S →+* S') (hh : Function.Injective h) {x v : 𝒞.θ ⊕ 𝒞.η → S}
    (H : 𝓗.PartnerCompatible (h ∘ x) (h ∘ v)) : 𝓗.PartnerCompatible x v := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  refine ⟨hh (by rwa [partner_orientation_map, partner_orientation_map] at h₁), fun b => hh ?_, fun E₀ => hh ?_⟩
  · rw [map_mul, map_mul, map_pow, map_pow]
    simpa only [partner_orientation_map, Function.comp_apply] using h₂ b
  · rw [map_mul, map_sum]
    simp only [map_mul]
    simpa only [partner_orientation_map, uniform_coord_index_map, aeval_comp_ring_hom10] using h₃ E₀

theorem partnerCompatible_sum {ι : Type} (s : Finset ι) {x : 𝒞.θ ⊕ 𝒞.η → S} (c : ι → S) (w : ι → 𝒞.θ ⊕ 𝒞.η → S)
    (H : ∀ i ∈ s, 𝓗.PartnerCompatible x (w i)) : 𝓗.PartnerCompatible x fun l => ∑ i ∈ s, c i * w i l := by
  intro a e e'
  simp only [relation_pairing_sum_mul]
  refine ⟨Finset.sum_congr rfl fun i hi => by rw [(H i hi a e e').1], fun b => ?_, fun E₀ => ?_⟩
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by linear_combination c i * (H i hi a e e').2.1 b
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := (H i hi a e e').2.2 E₀
    calc aeval x (𝓗.D E₀) * (c i * 𝓗.relationPairing x a (w i) e e')
        = c i * (aeval x (𝓗.D E₀) * 𝓗.relationPairing x a (w i) e e') := by ring
      _ = ∑ j, c i * (𝓗.coordinate8 x E₀ e j * 𝓗.relationPairing x a (w i) (E₀ j) e') := by rw [h, Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl fun j _ => by ring

theorem partnerCompatible_of_smul {F : Type} [Field F] {x v : 𝒞.θ ⊕ 𝒞.η → F} {r : F} (hr : r ≠ 0)
    (H : 𝓗.PartnerCompatible x fun l => r * v l) : 𝓗.PartnerCompatible x v := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  simp only [partner_smul_linear] at h₁ h₂ h₃
  refine ⟨mul_left_cancel₀ hr h₁, fun b => mul_left_cancel₀ hr ?_, fun E₀ => mul_left_cancel₀ hr ?_⟩
  · linear_combination h₂ b
  · rw [Finset.mul_sum]
    have hs : ∑ j, r * (𝓗.coordinate8 x E₀ e j * 𝓗.relationPairing x a v (E₀ j) e') =
        ∑ j, 𝓗.coordinate8 x E₀ e j * (r * 𝓗.relationPairing x a v (E₀ j) e') :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]
    linear_combination h₃ E₀

end Laws

section Dual
variable {σ S B L : Type} [CommRing S] [CommRing B] [CommRing L]

def dualNumberEval (x v : σ → S) : MvPolynomial σ ℤ →+* TrivSqZeroExt S S :=
  (aeval fun l => inl (x l) + inr (v l) : MvPolynomial σ ℤ →ₐ[ℤ] TrivSqZeroExt S S).toRingHom

theorem dualNumberEval_fst (x v : σ → S) (P : MvPolynomial σ ℤ) : (dualNumberEval x v P).fst = aeval x P := by
  have h : (fstHom ℤ S S).comp (aeval fun l => inl (x l) + inr (v l)) = aeval x :=
    MvPolynomial.algHom_ext fun l => by simp
  exact DFunLike.congr_fun h P

theorem dualNumberEval_snd [Fintype σ] [DecidableEq σ] (x v : σ → S) (P : MvPolynomial σ ℤ) :
    (dualNumberEval x v P).snd = ∑ l, v l * aeval x (pderiv l P) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [dualNumberEval]
  | add p q hp hq => simp only [map_add, snd_add, hp, hq, Finset.sum_add_distrib, mul_add]
  | mul_X p l hp =>
    have h₁ : (dualNumberEval x v (X l)).fst = x l := by simp [dualNumberEval]
    have h₂ : (dualNumberEval x v (X l)).snd = v l := by simp [dualNumberEval]
    rw [map_mul, snd_mul, hp, h₁, h₂, dualNumberEval_fst]
    have hs : ∀ m, v m * aeval x (pderiv m (p * X l)) =
        v m * aeval x (pderiv m p) * x l + if m = l then v l * aeval x p else 0 := by
      intro m
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : m = l
      · subst h
        simp
        ring
      · simp [Pi.single_apply, Ne.symm h, h]
        ring
    simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul,
      smul_eq_mul, op_smul_eq_mul]
    ring

def derivationToTrivSqZeroExt2 {R : Type} [CommRing R] [Algebra R L] (h : B →+* L) (d : Derivation R L L) :
    B →+* TrivSqZeroExt L L where
  toFun b := inl (h b) + inr (d (h b))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, smul_eq_mul, op_smul_eq_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp

theorem jacobian_coords_snd_identity {ι : Type} [Fintype ι] [DecidableEq ι] [inst : Algebra ℤ B] {f : ι → B} {W : B}
    (Frame2 : SlotRelation.JacobianCoordinates ℤ f W) (ψ : B →+* TrivSqZeroExt L L) (b : B) :
    (ψ W).fst * (ψ b).snd = ∑ i, (ψ (Frame2.part i b)).fst * (ψ (f i)).snd := by
  obtain rfl : inst = Ring.toIntAlgebra B := Subsingleton.elim _ _
  letI : Algebra B L := ((fstHom ℤ L L).toRingHom.comp ψ).toAlgebra
  let δ : B →+ L := { toFun := fun b => (ψ b).snd, map_zero' := by simp, map_add' := fun a b => by simp }
  let D : Derivation ℤ B L := Derivation.mk' δ.toIntLinearMap fun a b => by
    simp [δ, snd_mul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, op_smul_eq_mul]
    ring
  have key := congrArg D.liftKaehlerDifferential (Frame2.expand b)
  simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, Algebra.smul_def,
    RingHom.algebraMap_toAlgebra] at key
  simpa [D, δ] using key

end Dual

theorem tangent_vectors_compatible : GenericTangentSpecialization := by
  intro g M s T R U _ _ _ hU hgen F _ _ x hx v hv
  obtain ⟨α, hα⟩ := hx.2
  obtain ⟨n, b, hn, hΔ⟩ := (hU α).2
  have hDeltaNe : aeval x (T.cone.Δ α) ≠ 0 := by
    rw [hΔ, map_nsmul, nsmul_eq_mul]
    refine mul_ne_zero ?_ hα.ne_zero
    exact_mod_cast (Nat.pos_of_dvd_of_pos hn (pow_pos (Nat.factorial_pos s) b)).ne'
  obtain ⟨k, f, E, hkSpec, -, q, hq⟩ := T.hDeltaDivisors α
  have hChNe : aeval x (T.ch k) ≠ 0 := fun h => hDeltaNe (by rw [hq]; simp [h])
  have hWx : aeval x (T.cone.W f) ≠ 0 := fun h => hDeltaNe (by rw [hq]; simp [h])
  set u : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ := C (T.N₀ : ℤ) * T.ch k with hu
  have huNe : aeval x u ≠ 0 := by
    have hC : aeval x (C (T.N₀ : ℤ) : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) = (T.N₀ : F) := by simp
    rw [hu, map_mul, hC]
    exact mul_ne_zero (by exact_mod_cast T.hNPos17.ne') hChNe
  let ι := algebraMap T.cone.CoordinateRing3 (T.cone.LocalizedCoordinateRing3 u)
  let Frame2 : SlotRelation.JacobianCoordinates ℤ (fun s => ι (T.cone.coordinateClass (X (.inl (T.thetaEquiv.symm (T.frameEquiv f s))))))
      (ι (T.cone.coordinateClass (T.cone.W f))) := T.polynomialJacobianCoords T.N₀ dvd_rfl k f hkSpec
  have hI : ∀ G ∈ T.cone.I, dualNumberEval x v G = 0 := fun G hG => by
    ext
    · rw [dualNumberEval_fst, hx.1 G hG]
      rfl
    · rw [dualNumberEval_snd]
      exact hv G hG
  let quotLift : T.cone.CoordinateRing3 →+* TrivSqZeroExt F F := Ideal.Quotient.lift T.cone.I (dualNumberEval x v) hI
  have hUnitImage : IsUnit (quotLift (T.cone.coordinateClass u)) := by
    rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    simpa [quotLift, dualNumberEval_fst] using huNe
  let ψ : T.cone.LocalizedCoordinateRing3 u →+* TrivSqZeroExt F F := IsLocalization.Away.lift (T.cone.coordinateClass u) hUnitImage
  have hψ : ∀ P, ψ (ι (T.cone.coordinateClass P)) = dualNumberEval x v P := fun P => by
    simp [ψ, quotLift, ι, IsLocalization.Away.lift_eq]
  let φ : T.cone.LocalizedCoordinateRing3 u →+* F := (fstHom ℤ F F).toRingHom.comp ψ
  have hφ : ∀ P, φ (ι (T.cone.coordinateClass P)) = aeval x P := fun P => by
    simp [φ, hψ, dualNumberEval_fst]
  have hRhoIdeal : ∀ G ∈ T.cone.I, T.ρ G = 0 := fun G hG => by
    rw [← RingHom.mem_ker, T.hRhoDef4]
    exact hG
  let ρ₀ : T.cone.CoordinateRing3 →+* FunctionField3 g := Ideal.Quotient.lift T.cone.I T.ρ hRhoIdeal
  have hInjective : Function.Injective ρ₀ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, ← T.hRhoDef4]
    exact ha
  have hUnitRho : IsUnit (ρ₀ (T.cone.coordinateClass u)) := by
    rw [isUnit_iff_ne_zero]
    intro h
    have hmem : u ∈ T.cone.I := (Ideal.Quotient.eq_zero_iff_mem).mp (hInjective (h.trans (map_zero ρ₀).symm))
    have hch : T.ρ (T.ch k) ≠ 0 := fun h' => T.hChNonzero k (by rw [← T.hRhoDef4]; exact h')
    have hN : (T.N₀ : FunctionField3 g) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ (FunctionField3 g))]
      exact (map_ne_zero _).mpr (by exact_mod_cast T.hNPos17.ne')
    have hMemImage := hRhoIdeal u hmem
    rw [hu, map_mul, show T.ρ (C (T.N₀ : ℤ)) = (T.N₀ : FunctionField3 g) by simp] at hMemImage
    exact mul_ne_zero hN hch hMemImage
  let ρ₁ : T.cone.LocalizedCoordinateRing3 u →+* FunctionField3 g := IsLocalization.Away.lift (T.cone.coordinateClass u) hUnitRho
  have hRhoComp : ∀ P, ρ₁ (ι (T.cone.coordinateClass P)) = T.ρ P := fun P => by
    simp [ρ₁, ρ₀, ι, IsLocalization.Away.lift_eq]
  have hLiftEq12 : ∀ a, ρ₁ (ι a) = ρ₀ a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hinj : Function.Injective ρ₁ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S := T.cone.LocalizedCoordinateRing3 u) (Submonoid.powers (T.cone.coordinateClass u)) y
    dsimp only at hy ⊢
    have h := congrArg ρ₁ (IsLocalization.mk'_spec (T.cone.LocalizedCoordinateRing3 u) a s)
    rw [map_mul, hy, zero_mul, hLiftEq12, eq_comm, ← map_zero ρ₀] at h
    rw [hInjective h, IsLocalization.mk'_zero]
  let leftIndex2 : ExtendedSymmetricIndex g → T.cone.θ ⊕ T.cone.η := fun i => .inl (T.thetaEquiv.symm (T.frameEquiv f i))
  let wt : ExtendedSymmetricIndex g → T.cone.θ ⊕ T.cone.η → FunctionField3 g := fun i l => ρ₁ (Frame2.part i (ι (T.cone.coordinateClass (X l))))
  let chartEval : ExtendedSymmetricIndex g → T.cone.θ ⊕ T.cone.η → FunctionField3 g := fun t l => coordinateDerivation2 g t (T.ρ (X l))
  let chartMatrix : Matrix (ExtendedSymmetricIndex g) (ExtendedSymmetricIndex g) (FunctionField3 g) := Matrix.of fun i t => chartEval t (leftIndex2 i)
  have hgexp : ∀ t l, T.ρ (T.cone.W f) * chartEval t l = ∑ i, wt i l * chartMatrix i t := by
    intro t l
    have h := jacobian_coords_snd_identity Frame2 (derivationToTrivSqZeroExt2 ρ₁ (coordinateDerivation2 g t)) (ι (T.cone.coordinateClass (X l)))
    simp only [derivationToTrivSqZeroExt2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, fst_add, snd_add, fst_inl, fst_inr,
      snd_inl, snd_inr, add_zero, zero_add, hRhoComp] at h
    exact h
  have hDetNe : chartMatrix.det ≠ 0 := by
    intro h0
    have hSumZero : ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.jacobianDet6 (fun s => thetaGenerator M (T.frameEquiv f s)) = 0 := by
      apply IsFractionRing.injective (SiegelChartAlgebra g) (FunctionField3 g)
      rw [map_zero, ← h0, ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.jacobianDet6, RingHom.map_det]
      congr 1
      ext i t
      simp [chartMatrix, chartEval, leftIndex2, coordinateDerivation2, T.hRhoX2, ArithmeticCore.HeightUnderFieldExtension.Derivation.extend_to_fraction_field_algebra_map]
    apply hkSpec
    rw [← T.hRhoDef4, RingHom.mem_ker, T.hWEvaluation, frameJacobianForm, normalizedJacobian, hSumZero]
    simp
  have hwt : ∀ i, wt i = fun l => ∑ t, (T.ρ (T.cone.W f) * chartMatrix⁻¹ t i) * chartEval t l := by
    intro i
    funext l
    have hinv : chartMatrix * chartMatrix⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDetNe)
    calc wt i l = ∑ j, wt j l * (chartMatrix * chartMatrix⁻¹) j i := by simp [hinv, Matrix.one_apply]
      _ = ∑ t, (∑ j, wt j l * chartMatrix j t) * chartMatrix⁻¹ t i := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := Finset.sum_congr rfl fun t _ => by rw [← hgexp t l]; ring
  have hB : ∀ i, (thetaConeData T R U).PartnerCompatible (fun l => ι (T.cone.coordinateClass (X l)))
      fun l => Frame2.part i (ι (T.cone.coordinateClass (X l))) := by
    intro i
    refine partnerCompatible_of_injective _ ρ₁ hinj ?_
    have e₁ : (ρ₁ ∘ fun l => ι (T.cone.coordinateClass (X l))) = fun l => T.ρ (X l) := funext fun l => hRhoComp _
    have e₂ : (ρ₁ ∘ fun l => Frame2.part i (ι (T.cone.coordinateClass (X l)))) = wt i := rfl
    rw [e₁, e₂, hwt i]
    exact partnerCompatible_sum _ _ _ _ fun t _ => hgen t
  have hx' : (φ ∘ fun l => ι (T.cone.coordinateClass (X l))) = x := funext fun l => by simp [hφ]
  have hFunEq : (fun l => aeval x (T.cone.W f) * v l) =
      fun l => ∑ i, v (leftIndex2 i) * φ (Frame2.part i (ι (T.cone.coordinateClass (X l)))) := by
    funext l
    have h := jacobian_coords_snd_identity Frame2 ψ (ι (T.cone.coordinateClass (X l)))
    have h₂ : ∀ l, (dualNumberEval x v (X l)).snd = v l := fun l => by simp [dualNumberEval]
    simp only [hψ, dualNumberEval_fst, h₂] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine partnerCompatible_of_smul _ hWx ?_
  rw [hFunEq]
  refine partnerCompatible_sum _ _ _ _ fun i _ => ?_
  have := partnerCompatible_map _ φ (hB i)
  rwa [hx'] at this

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.BoxEstimatesHold
