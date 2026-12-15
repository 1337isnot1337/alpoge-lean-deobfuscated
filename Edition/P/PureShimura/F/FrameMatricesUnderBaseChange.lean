/- Reading edition
Shows adjoint representations, grading matrices, polynomial substitutions and normalizing
frame conditions are stable under ring homomorphisms and left multiplication, then
assembles a bounded frame result from smoothness hypotheses.
-/

import Mathlib
import P.PureShimura.D.DifferentialChartsAndFrameLifting

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2
open Matrix MvPolynomial
open normProduct (GradedPairingData)

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : GradedPairingData} {n N : ℕ}

theorem ad_map_comp3 (P : isChartPlace A s.N n) (φ : A →+* B) (ψ : B →+* B') (x : Vec2 s.N B) :
    (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := by
  ext i j; simp [isChartPlace.ad, continuous_ad, Matrix.sum_apply, map_sum]

theorem ad_map7 (L : LieLattice2 N) (ψ : B →+* B') (x : Vec2 N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem gradingMatrix_map (ψ : B →+* B') : (intervalGrading s B).map ψ = intervalGrading s B' := by
  ext i j; by_cases h : i = j <;> simp [intervalGrading, diagonal_apply, h]

theorem map_mulVec3 (g : SquareMatrix N B) (x : Vec2 N B) (ψ : B →+* B') : ψ ∘ (g *ᵥ x) = g.map ψ *ᵥ (ψ ∘ x) := by
  funext i; simp [mulVec, dotProduct, map_sum]

theorem ad_mulVec_sum (L : LieLattice2 N) (g : SquareMatrix N B) (x : Vec2 N B) :
    ad L B (g *ᵥ x) = ∑ i, x i • ad L B (fun a => g a i) := by
  simp only [ad, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem isNormalizingFrame_map {P : isChartPlace A s.N n} {φ : A →+* B} {g : SquareMatrix s.N B} (h : IsCompatibleGauge P φ g) (ψ : B →+* B') :
    IsCompatibleGauge P (ψ.comp φ) (g.map ψ) := by
  obtain ⟨hu, hl, hd⟩ := h
  refine ⟨hu.map (RingHom.mapMatrix ψ), ?_, ?_⟩
  · have key : ∀ i, g.map ψ * (P.c i).map (ψ.comp φ) = ad s.L B' (fun a => g.map ψ a i) * g.map ψ := by
      intro i
      have e := congrArg (fun M => M.map ψ) (hl (Pi.single i 1))
      simp only [Matrix.map_mul, ad_map7] at e
      have h1 : P.ad φ (Pi.single i 1) = (P.c i).map φ := by
        simp [isChartPlace.ad, continuous_ad, Pi.single_apply]
      have h2 : (ψ ∘ (g *ᵥ Pi.single i 1)) = fun a => g.map ψ a i := by
        funext a; simp [mulVec_single]
      rw [h1, h2, Matrix.map_map] at e
      exact e
    intro x
    calc g.map ψ * P.ad (ψ.comp φ) x = ∑ i, x i • (g.map ψ * (P.c i).map (ψ.comp φ)) := by
          simp [isChartPlace.ad, continuous_ad, Matrix.mul_sum, Matrix.mul_smul]
      _ = ∑ i, x i • (ad s.L B' (fun a => g.map ψ a i) * g.map ψ) := by simp only [key]
      _ = ad s.L B' (g.map ψ *ᵥ x) * g.map ψ := by
          rw [ad_mulVec_sum, Finset.sum_mul]; simp [Matrix.smul_mul]
  · have e := congrArg (fun M => M.map ψ) hd
    simp only [Matrix.map_mul, ad_map_comp3, gradingMatrix_map] at e
    simpa [Function.comp_def] using e

theorem substPoly_map (g : SquareMatrix N B) (Q : MvPolynomial (Fin N) ℤ) (ψ : B →+* B') :
    MvPolynomial.map ψ (hbStep (Int.castRingHom B) g Q) = hbStep (Int.castRingHom B') (g.map ψ) Q := by
  unfold hbStep
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp [mulVec, dotProduct, map_sum]

theorem equivariantFrame_map {P : isChartPlace A s.N n} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {φ : A →+* B} {g : SquareMatrix s.N B}
    (h : EquivariantBasisChanges P 𝒬 φ g) (ψ : B →+* B') : EquivariantBasisChanges P 𝒬 (ψ.comp φ) (g.map ψ) := by
  refine ⟨isNormalizingFrame_map h.1 ψ, fun Q hQ => ?_⟩
  rw [← substPoly_map, h.2 Q hQ, MvPolynomial.map_map]

theorem substPoly_mul2 (a b : SquareMatrix N B) (Q : MvPolynomial (Fin N) ℤ) :
    hbStep (Int.castRingHom B) (a * b) Q = eval₂Hom C (b.map C *ᵥ X) (hbStep (Int.castRingHom B) a Q) := by
  unfold hbStep
  rw [MvPolynomial.eval₂_comp_left (eval₂Hom C (b.map C *ᵥ X))]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply, Function.comp_apply, map_sum, map_mul,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, mulVec,
      dotProduct, Matrix.map_apply, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

theorem substPoly_one2 (Q : MvPolynomial (Fin N) ℤ) :
    hbStep (Int.castRingHom B) (1 : SquareMatrix N B) Q = MvPolynomial.map (Int.castRingHom B) Q := by
  unfold hbStep
  rw [Matrix.map_one _ (map_zero C) (map_one C), one_mulVec]
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval₂_C, MvPolynomial.map_C, RingHom.coe_comp, Function.comp_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem substPoly_eq_eval (g : SquareMatrix N B) (Q : MvPolynomial (Fin N) ℤ) :
    hbStep (Int.castRingHom B) g Q = eval₂Hom C (g.map C *ᵥ X) (MvPolynomial.map (Int.castRingHom B) Q) := by
  unfold hbStep
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]

theorem frame_quotient_centralizes {P : isChartPlace A s.N n} {φ : A →+* B} {g g' : SquareMatrix s.N B} (hg : IsCompatibleGauge P φ g) (hg' : IsCompatibleGauge P φ g') :
    IsUnit (g * g'⁻¹) ∧ (∀ y, g * g'⁻¹ * ad s.L B y = ad s.L B ((g * g'⁻¹) *ᵥ y) * (g * g'⁻¹)) ∧
      g * g'⁻¹ * intervalGrading s B = intervalGrading s B * (g * g'⁻¹) := by
  have hd' : IsUnit g'.det := (isUnit_iff_isUnit_det _).mp hg'.1
  have e1 : g'⁻¹ * g' = 1 := nonsing_inv_mul _ hd'
  have e2 : g' * g'⁻¹ = 1 := mul_nonsing_inv _ hd'
  refine ⟨hg.1.mul (isUnit_nonsing_inv_iff.2 hg'.1), fun y => ?_, ?_⟩
  · set v := g'⁻¹ *ᵥ y with hWitness
    have hy : y = g' *ᵥ v := by rw [hWitness, mulVec_mulVec, e2, one_mulVec]
    have k' : ad s.L B y = g' * P.ad φ v * g'⁻¹ := by
      rw [hg'.2.1 v, ← hy, Matrix.mul_assoc, e2, Matrix.mul_one]
    rw [k', ← mulVec_mulVec, ← hWitness]
    calc g * g'⁻¹ * (g' * P.ad φ v * g'⁻¹) = (g * P.ad φ v) * g'⁻¹ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
      _ = ad s.L B (g *ᵥ v) * (g * g'⁻¹) := by rw [hg.2.1 v, Matrix.mul_assoc]
  · have k' : intervalGrading s B = g' * P.ad φ (φ ∘ P.h) * g'⁻¹ := by
      rw [hg'.2.2, Matrix.mul_assoc, e2, Matrix.mul_one]
    calc g * g'⁻¹ * intervalGrading s B = g * g'⁻¹ * (g' * P.ad φ (φ ∘ P.h) * g'⁻¹) := by rw [← k']
      _ = (g * P.ad φ (φ ∘ P.h)) * g'⁻¹ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
      _ = intervalGrading s B * (g * g'⁻¹) := by rw [hg.2.2, Matrix.mul_assoc]

theorem normalizingFrame_mul_left {P : isChartPlace A s.N n} {φ : A →+* B} {g h : SquareMatrix s.N B} (hg : IsCompatibleGauge P φ g)
    (hh : IsUnit h ∧ (∀ y, h * ad s.L B y = ad s.L B (h *ᵥ y) * h) ∧ h * intervalGrading s B = intervalGrading s B * h) :
    IsCompatibleGauge P φ (h * g) := by
  refine ⟨hh.1.mul hg.1, fun x => ?_, ?_⟩
  · rw [Matrix.mul_assoc, hg.2.1 x, ← Matrix.mul_assoc, hh.2.1, mulVec_mulVec, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hg.2.2, ← Matrix.mul_assoc, hh.2.2, Matrix.mul_assoc]

theorem fin3_cast_injective {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (a b : Fin 3) (h : ((a : ℕ) : k) = ((b : ℕ) : k)) :
    (a : ℕ) = b := by
  have h1 : (1 : k) ≠ 0 := one_ne_zero
  have h12 : (1 : k) ≠ 2 := fun e => h1 (by linear_combination -e)
  fin_cases a <;> fin_cases b <;> simp at h ⊢
  all_goals first
    | exact h1 h.symm
    | exact h1 h
    | exact h2 h.symm
    | exact h2 h
    | exact h12 h
    | exact h12 h.symm

theorem commutes_grading_iff {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (u : SquareMatrix s.N k) :
    u * intervalGrading s k = intervalGrading s k * u ↔ ∀ i j, u i j ≠ 0 → (s.w i : ℕ) = (s.w j : ℕ) := by
  constructor
  · intro hc i j hij
    have e := congrFun (congrFun hc i) j
    simp only [intervalGrading, mul_diagonal, diagonal_mul] at e
    have : ((s.w i : ℕ) : k) = ((s.w j : ℕ) : k) := by
      have e' : u i j * (((s.w j : ℕ) : k) - ((s.w i : ℕ) : k)) = 0 := by linear_combination e
      rcases mul_eq_zero.mp e' with h | h
      · exact absurd h hij
      · linear_combination -h
    exact fin3_cast_injective h2 _ _ this
  · intro hc
    ext i j
    simp only [intervalGrading, mul_diagonal, diagonal_mul]
    by_cases hij : u i j = 0
    · simp [hij]
    · rw [hc i j hij]; ring

end

theorem boundedFrame_from_smoothness_holds : boundedFrameMatrixFromSmoothness := by
  intro exists_local_bound hAuxBound exists_etale s l H μ 𝒬 A _ _ _ _ P sh ok hC
  obtain ⟨N₁, R, _, ι, g₀, hN₁, hRSpec, hKSpec9, hk⟩ := hAuxBound s l H μ 𝒬 A P sh ok hC
  obtain ⟨hL, hDerivative, hw⟩ := sh.standard_statement
  obtain ⟨⟨invariantBound, hI⟩, -, -⟩ := sh.inv
  obtain ⟨localBound, -, hLocalBound⟩ := exists_local_bound s.N l H hDerivative
  refine ⟨N₁ * 2 * invariantBound.factorial * localBound.factorial, by positivity, ?_⟩
  intro p e hp hPrimeNotDvd he k _ _ _ x hx
  have hDivisorCastNeZero : ∀ m : ℕ, m ∣ N₁ * 2 * invariantBound.factorial * localBound.factorial → (m : k) ≠ 0 := by
    intro m hm h0
    rw [CharP.cast_eq_zero_iff k p] at h0
    exact hPrimeNotDvd (h0.trans hm)
  have hNOneNe : (N₁ : k) ≠ 0 := hDivisorCastNeZero _ ⟨2 * invariantBound.factorial * localBound.factorial, by ring⟩
  have h2 : (2 : k) ≠ 0 := by exact_mod_cast hDivisorCastNeZero 2 ⟨N₁ * invariantBound.factorial * localBound.factorial, by ring⟩
  have hInvariantFactorialNeZero : (invariantBound.factorial : k) ≠ 0 := hDivisorCastNeZero _ ⟨N₁ * 2 * localBound.factorial, by ring⟩
  have hLocalFactorialNeZero : (localBound.factorial : k) ≠ 0 := hDivisorCastNeZero _ ⟨N₁ * 2 * invariantBound.factorial, by ring⟩
  have hBoundedC : FiniteGrowthAlgebra.withinBounds invariantBound (⊤ : Subring k) := ⟨(invariantBound.factorial : k)⁻¹, trivial, inv_mul_cancel₀ hInvariantFactorialNeZero⟩
  have hBoundedM : FiniteGrowthAlgebra.withinBounds localBound (⊤ : Subring k) := ⟨(localBound.factorial : k)⁻¹, trivial, inv_mul_cancel₀ hLocalFactorialNeZero⟩
  obtain ⟨hex, huniq⟩ := hk k x hNOneNe
  obtain ⟨g, hg⟩ := hex inferInstance
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : ExpChar k p := ExpChar.prime hp
  set frobeniusMap : k →+* k := iterateFrobenius k p e with hFrobDef
  have hFrobeniusApply : ∀ a, frobeniusMap a = a ^ p ^ e := fun a => by simp [frobeniusMap, iterateFrobenius_def]
  have hFrobeniusFixX : frobeniusMap.comp x = x := RingHom.ext fun a => by rw [RingHom.comp_apply, hFrobeniusApply, hx]
  have hMappedG : EquivariantBasisChanges P 𝒬 x (g.map frobeniusMap) := by
    have := equivariantFrame_map hg frobeniusMap
    rwa [hFrobeniusFixX] at this
  obtain ⟨groupWitness, hGroupWitness, huG⟩ := frame_quotient_centralizes hg.1 hMappedG.1
  have hMappedDetUnit : IsUnit (g.map frobeniusMap).det := (isUnit_iff_isUnit_det _).mp hMappedG.1.1
  have hQuotientFixesPolys : ∀ Q ∈ 𝒬, hbStep (Int.castRingHom k) (g * (g.map frobeniusMap)⁻¹) Q = MvPolynomial.map (Int.castRingHom k) Q := by
    intro Q hQ
    rw [substPoly_mul2, hg.2 Q hQ, ← hMappedG.2 Q hQ, ← substPoly_mul2, mul_nonsing_inv _ hMappedDetUnit, substPoly_one2]
  have hQuotientInvariant := hI k hBoundedC (g * (g.map frobeniusMap)⁻¹)
  have hQuotientMemGroup : g * (g.map frobeniusMap)⁻¹ ∈ FiniteGrowthAlgebra.G H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) ⊤ := by
    rw [hQuotientInvariant.2 μ]
    refine ⟨hQuotientInvariant.1.2 ⟨⟨groupWitness, by rw [← hL]; exact hGroupWitness⟩, hQuotientFixesPolys⟩, fun i j hij => ?_⟩
    have e1 := (commutes_grading_iff h2 _).1 huG i j hij
    have hi := hw i
    have hj := hw j
    rw [e1] at hi
    linarith
  have hmax : IsLocalRing.maximalIdeal k = ⊥ := IsLocalRing.maximalIdeal_eq_bot
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal k) k := by rw [hmax]; infer_instance
  haveI : IsAlgClosed (IsLocalRing.ResidueField k) := IsAlgClosed.of_ringEquiv k _
    (RingEquiv.ofBijective (IsLocalRing.residue k) ⟨(IsLocalRing.residue k).injective, Ideal.Quotient.mk_surjective⟩)
  have hq : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow he.ne' p)
  obtain ⟨t, hTMemGroup, ht⟩ := hLocalBound (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) k frobeniusMap (p ^ e) 1 hq hBoundedM (fun a => by simp [hFrobeniusApply])
    ⟨isUnit_one, fun y => by simp⟩ (fun i j hij => by
      rw [Matrix.one_apply] at hij
      split_ifs at hij with hij'
      · subst hij'; exact Iff.rfl
      · exact absurd rfl hij) _ hQuotientMemGroup
  have hTInvariant := hI k hBoundedC t
  obtain ⟨hTGroupCondition, hTAdditionalCondition⟩ := (hTInvariant.2 μ).1 hTMemGroup
  obtain ⟨⟨htU, htA⟩, hTStructure⟩ := hTInvariant.1.1 hTGroupCondition
  have hGradingComm : t * intervalGrading s k = intervalGrading s k * t := (commutes_grading_iff h2 t).2 fun i j hij => by
    have e1 := hTAdditionalCondition i j hij
    have hi := hw i
    have hj := hw j
    have e2 : ((s.w i : ℕ) : ℤ) = ((s.w j : ℕ) : ℤ) := by rw [hi, hj, e1]
    exact_mod_cast e2
  have hg' : EquivariantBasisChanges P 𝒬 x (t * g) := by
    refine ⟨normalizingFrame_mul_left hg.1 ⟨htU, by rw [hL]; exact htA, hGradingComm⟩, fun Q hQ => ?_⟩
    rw [substPoly_mul2, hTStructure Q hQ, ← substPoly_eq_eval, hg.2 Q hQ]
  have hfix : (t * g).map frobeniusMap = t * g := by
    rw [Matrix.map_mul]
    have e1 : t.map frobeniusMap = t * (g * (g.map frobeniusMap)⁻¹) := by simpa using ht.symm
    rw [e1, Matrix.mul_assoc t, Matrix.mul_assoc g, nonsing_inv_mul _ hMappedDetUnit, Matrix.mul_one]
  obtain ⟨y, ⟨hy1, hy2⟩, hYUnique⟩ := huniq (t * g) hg'
  have hFrobeniusFixY : frobeniusMap.comp y = y := hYUnique _ ⟨by rw [RingHom.comp_assoc, hy1, hFrobeniusFixX], by
    rw [RingHom.coe_comp, ← Matrix.map_map, hy2, hfix]⟩
  have hYPowEq : ∀ r, y r ^ p ^ e = y r := fun r => by
    have e1 := congrArg (fun f : R →+* k => f r) hFrobeniusFixY
    simpa [hFrobeniusApply] using e1
  obtain ⟨R', _, ψ, y', het, hy', hPsiSpec9⟩ := exists_etale A R k ι y p e hp he hRSpec hYPowEq
  exact ⟨R', inferInstance, ψ.comp ι, g₀.map ψ, y', het, equivariantFrame_map hKSpec9 ψ,
    by rw [← RingHom.comp_assoc, hy', hy1], hPsiSpec9⟩

end PureShimura2.matrixSubring2
