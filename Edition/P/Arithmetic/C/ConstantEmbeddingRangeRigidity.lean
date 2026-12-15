/- Reading edition
Shows that any two base extensions of a curve function field into an algebraically closed
field have equal ranges on constants. Derivations killing one embedded copy must kill the
other, using transcendence bases.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.curve2.ConstantEmbeddingRange

open ArithmeticCore.ValuedFunctionFields ArithmeticCore.ValuedFunctionFields.curve2 Module IntermediateField
open scoped Classical

theorem exists_regular_lift_of_base_extension (hA : ScalarExtensionBasics) (hC : FlatnessPairingTransport) {Ω F Ω' F' : Type} [Field Ω] [Field F] [Algebra Ω F]
    [IsCurveFunctionField Ω F] [Field Ω'] [Field F'] [Algebra Ω' F'] [IsAlgClosed Ω'] (ι : Ω →+* Ω')
    (j : F →+* F') (h : IsFunctionFieldBaseChange ι j) (d : Derivation ℤ Ω' Ω') (hd : ∀ c, d (ι c) = 0) :
    ∃ a : Derivation ℤ F' F', ExtendsDerivation d a ∧ ∀ P : Place5 Ω' F', P.OrderAtLeast3 0 (a P.uniformizer5) := by
  have h0 : ExtendsDerivation (0 : Derivation ℤ Ω Ω) (0 : Derivation ℤ F F) := fun c => by simp
  obtain ⟨a, ha, haj⟩ := (hA Ω F Ω' F' ι j h).2.2.2.2.2.2.2 0 0 d h0 (fun c => by simp [hd])
  exact ⟨a, ha, ((hC Ω F Ω' F' ι j h 0 0 d a h0 ha (fun f => by simp [haj])).1).1
    fun P => Or.inl (by simp)⟩

def preimageOfDerivationConstants {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ Ω] [Algebra ℂ Ω'] (e : Ω →ₐ[ℂ] Ω')
    (δ : Derivation ℤ Ω' Ω') (hc : ∀ c : ℂ, δ (algebraMap ℂ Ω' c) = 0) :
    IntermediateField ℂ Ω where
  carrier := {μ | δ (e μ) = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul, Derivation.leibniz] at *
    simp [ha, hb]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    simp [ha, hb]
  algebraMap_mem' c := by simp [hc]
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq, map_inv₀, Derivation.leibniz_inv] at *
    simp [ha]

theorem derivation_kills_of_kills_basis (hD : ChartDerivationReduction) {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ Ω]
    [Algebra ℂ Ω'] (e : Ω →ₐ[ℂ] Ω') {s : Set Ω} (ht : IsTranscendenceBasis ℂ ((↑) : s → Ω))
    (δ : Derivation ℤ Ω' Ω') (hc : ∀ c : ℂ, δ (algebraMap ℂ Ω' c) = 0)
    (hs : ∀ l : s, δ (e l) = 0) (μ : Ω) : δ (e μ) = 0 := by
  have hle : adjoin ℂ (Set.range ((↑) : s → Ω)) ≤ preimageOfDerivationConstants e δ hc :=
    adjoin_le_iff.mpr (by rintro _ ⟨l, rfl⟩; exact hs l)
  set L := adjoin ℂ (Set.range ((↑) : s → Ω))
  let _ : Algebra L Ω' := (e.toRingHom.comp (algebraMap L Ω)).toAlgebra
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have hμ : IsAlgebraic L μ := ht.isAlgebraic_field.isAlgebraic μ
  let f : Ω →ₐ[L] Ω' := { e.toRingHom with commutes' := fun _ => rfl }
  exact ((hD L Ω').2 (e μ)).mp (hμ.algHom f) δ (fun c => hle c.2)

theorem row_independence_map {ι κ K K' : Type} [Fintype ι] [Fintype κ] [Field K] [Field K'] (σ : K →+* K')
    (A : Matrix ι κ K) (hA : ∀ c : ι → K, (∀ m, ∑ k, c k * A k m = 0) → c = 0) (c' : ι → K')
    (hc : ∀ m, ∑ k, c' k * σ (A k m) = 0) : c' = 0 := by
  have hinj : LinearMap.ker (Matrix.toLin' A.transpose) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc0
    apply hA c
    intro m
    have := congrFun hc0 m
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  obtain ⟨g, hg⟩ := (Matrix.toLin' A.transpose).exists_leftInverse_of_injective hinj
  have hB : LinearMap.toMatrix' g * A.transpose = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A.transpose, ← LinearMap.toMatrix'_comp, hg,
      LinearMap.toMatrix'_id]
  have hz : (A.transpose.map σ).mulVec c' = 0 := by
    funext m
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hc m
  calc c' = ((LinearMap.toMatrix' g * A.transpose).map σ).mulVec c' := by
        rw [hB, Matrix.map_one _ σ.map_zero σ.map_one, Matrix.one_mulVec]
    _ = 0 := by
        rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]

theorem derivation_kills_other_embedding (hL : FunctionFieldInputs) (hP : DerivationLiftProperty) (hD : ChartDerivationReduction) (hE : ScalarExtensionPackage)
    {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (n : ℕ)
    (hTrdeg9 : Algebra.trdeg ℂ Ω = n) (hDerivZero12 : ∀ d : Derivation ℤ Ω Ω, VanishesOnComplex d → Flat F d → d = 0)
    {Ω' F' : Type} [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F') (hi : IsFunctionFieldBaseChange i.toRingHom j)
    (he : IsFunctionFieldBaseChange e.toRingHom j') (d' : Derivation ℤ Ω' Ω') (hd' : ∀ c, d' (i c) = 0)
    (μ : Ω) : d' (e μ) = 0 := by
  have : CharZero Ω := IsCurveFunctionField.charZero3 (k := Ω) (F := F)
  obtain ⟨hA, hB, hC, -⟩ := hE
  obtain ⟨x, hx, -⟩ := IsCurveFunctionField.exists_transcendental5 (k := Ω) (F := F)
  obtain ⟨hLift, hLiftSpec⟩ := hL.valMul2 Ω F x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  let X : Frame Ω F := ⟨x, hLift, hLiftSpec⟩
  have hA' := hA Ω F Ω' F' e.toRingHom j' he
  have : IsCurveFunctionField Ω' F' := hA'.1
  obtain ⟨X', hAddEq4, -, hOffEq⟩ := hB Ω F Ω' F' e.toRingHom j' he X
  obtain ⟨hlift, θ, hThetaDef, hThetaSpec, -⟩ := hP Ω F X
  obtain ⟨-, θ', hThetaMem9, hThetaSpec8, -⟩ := hP Ω' F' X'
  obtain ⟨s, ht⟩ := exists_isTranscendenceBasis ℂ Ω
  have : Finite s := by
    rw [← Cardinal.lt_aleph0_iff_finite, ht.cardinalMk_eq_trdeg, hTrdeg9]
    exact Cardinal.natCast_lt_aleph0
  have : Fintype s := Fintype.ofFinite s
  have hDerivExists : ∀ k : s, ∃ p : Derivation ℤ Ω Ω, (∀ c : ℂ, p (algebraMap ℂ Ω c) = 0) ∧
      ∀ l : s, p l = if l = k then 1 else 0 := fun k => by
    obtain ⟨p, hp0, hp1⟩ := ((hD ℂ Ω).1 s (↑) ht 0 fun l => if l = k then 1 else 0).exists
    exact ⟨p, fun c => by simpa using hp0 c, hp1⟩
  choose p hp0 hp1 using hDerivExists
  choose a ha using fun k => (hlift (p k) 0).exists
  have hLiftDeriv : ∀ k, ∃ p' : Derivation ℤ Ω' Ω', ∀ c, p' (e c) = e (p k c) := fun k => by
    let _ : Algebra Ω Ω' := e.toRingHom.toAlgebra
    obtain ⟨κ, y, hy⟩ := exists_isTranscendenceBasis' Ω Ω'
    obtain ⟨q, hq, -⟩ := ((hD Ω Ω').1 κ y hy ((Algebra.linearMap Ω Ω').compDer (p k)) 0).exists
    exact ⟨q, fun c => hq c⟩
  choose p' hp' using hLiftDeriv
  choose b hb hbj using fun k => hA'.2.2.2.2.2.2.2 (p k) (a k) (p' k) (ha k).1 (hp' k)
  have hEvalCompat : ∀ k, ∀ q ∈ X.R 2 0, derivationResidueSum X' (b k) (j' q) = e (derivationResidueSum X (a k) q) := fun k q hq =>
    (hC Ω F Ω' F' e.toRingHom j' he (p k) (a k) (p' k) (b k) (ha k).1 (hb k) (hbj k)).2 X X'
      hAddEq4 q hq
  have hmem : ∀ q ∈ X.R 2 0, j' q ∈ X'.R 2 0 := fun q hq => by
    rw [hOffEq]; exact Submodule.subset_span ⟨q, hq, rfl⟩
  have hci : ∀ z : ℂ, d' (algebraMap ℂ Ω' z) = 0 := fun z => by
    rw [← i.commutes z]; exact hd' _
  have hcp : ∀ k (z : ℂ), p' k (algebraMap ℂ Ω' z) = 0 := fun k z => by
    rw [← e.commutes z, hp', hp0, map_zero]
  set c : s → Ω' := fun k => d' (e k)
  have hsum : ∀ w, (∑ k, c k • p' k) w = ∑ k, c k * p' k w := fun w => by
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum]
    simp [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply]
  have hDiffVanish : ∀ ν, (d' - ∑ k, c k • p' k) (e ν) = 0 := by
    refine derivation_kills_of_kills_basis hD e ht _ (fun z => ?_) (fun l => ?_)
    · simp [hsum, hci, hcp]
    · simp only [Derivation.coe_sub, Pi.sub_apply, hsum, hp', hp1]
      simp [c]
  have hThetaZero : θ' d' = 0 := (hThetaSpec8 d').mpr (exists_regular_lift_of_base_extension hA hC i.toRingHom j hi d' hd')
  have hThetaDiff : θ' (d' - ∑ k, c k • p' k) = 0 :=
    (hThetaSpec8 _).mpr (exists_regular_lift_of_base_extension hA hC e.toRingHom j' he _ hDiffVanish)
  have hThetaSum : θ' (∑ k, c k • p' k) = 0 := by
    have := congrArg₂ (· - ·) hThetaZero hThetaDiff
    simpa [map_sub] using this
  have : FiniteDimensional Ω (X.R 2 0) := hL.finiteDim Ω F _
  let basis := Module.finBasis Ω (X.R 2 0)
  let M : Matrix s (Fin (finrank Ω (X.R 2 0))) Ω := fun k m => θ (p k) (basis m)
  have hM : ∀ v : s → Ω, (∀ m, ∑ k, v k * M k m = 0) → v = 0 := fun v hv => by
    have hz : θ (∑ k, v k • p k) = 0 := by
      refine basis.ext fun m => ?_
      simpa [M, map_sum, LinearMap.sum_apply] using hv m
    have hSumProp : VanishesOnComplex (∑ k, v k • p k) := fun z => by
      rw [← Derivation.coeFnAddMonoidHom_apply, map_sum]
      simp [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, hp0]
    have h0 := hDerivZero12 _ hSumProp ((hThetaSpec _).mp hz)
    funext l
    have := congrArg (fun D : Derivation ℤ Ω Ω => D l) h0
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum] at this
    simpa [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, hp1] using this
  have hc0 : c = 0 := by
    refine row_independence_map e.toRingHom M hM c fun m => ?_
    have := congrArg (fun L : X'.R 2 0 →ₗ[Ω'] Ω' => L ⟨j' (basis m), hmem _ (basis m).2⟩) hThetaSum
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hThetaMem9 _ _ (hb k), hEvalCompat k _ (basis m).2, hThetaDef _ _ (ha k).1]
    rfl
  exact derivation_kills_of_kills_basis hD e ht d' hci (fun l => congrFun hc0 l) μ

theorem range_embedding_subset (hL : FunctionFieldInputs) (hP : DerivationLiftProperty) (hD : ChartDerivationReduction) (hE : ScalarExtensionPackage)
    {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (n : ℕ)
    (hTrdeg9 : Algebra.trdeg ℂ Ω = n) (hDerivZero12 : ∀ d : Derivation ℤ Ω Ω, VanishesOnComplex d → Flat F d → d = 0)
    {Ω' F' : Type} [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F') (hi : IsFunctionFieldBaseChange i.toRingHom j)
    (he : IsFunctionFieldBaseChange e.toRingHom j') : Set.range e ⊆ Set.range i := by
  rintro _ ⟨μ, rfl⟩
  have : CharZero Ω := IsCurveFunctionField.charZero3 (k := Ω) (F := F)
  have : IsAlgClosed Ω := IsCurveFunctionField.isAlgClosed2 (k := Ω) (F := F)
  let _ : Algebra Ω Ω' := i.toRingHom.toAlgebra
  have halg : IsAlgebraic Ω (e μ) := ((hD Ω Ω').2 (e μ)).mpr fun d hd =>
    derivation_kills_other_embedding hL hP hD hE n hTrdeg9 hDerivZero12 i e j j' hi he d hd μ
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one Ω (e μ)
    (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible halg.isIntegral))
  exact ⟨c, hc⟩

end ArithmeticCore.ValuedFunctionFields.curve2.ConstantEmbeddingRange

namespace ArithmeticCore.ValuedFunctionFields.curve2

open ConstantEmbeddingRange in
theorem embedding_ranges_eq : RigidConstantsUniqueStep := by
  intro hL hP hD hE _ Ω F _ _ _ _ _ _ hTrdeg9 hDerivZero12 Ω' F' _ _ _ _ _ i e j j' hi he
  exact Set.Subset.antisymm (range_embedding_subset hL hP hD hE _ hTrdeg9 hDerivZero12 e i j' j he hi)
    (range_embedding_subset hL hP hD hE _ hTrdeg9 hDerivZero12 i e j j' hi he)

end ArithmeticCore.ValuedFunctionFields.curve2
