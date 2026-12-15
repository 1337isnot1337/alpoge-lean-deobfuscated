/- Reading edition
For each open of a lifted cone datum, produces algebraically independent elements and a
surjective integer polynomial presentation of the localized chart with kernel equal to the
relation ideal and bounded size.
-/

module
public import P.AbelianHeights.Z.ZilberPinkPipelineStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence ArithmeticCore.AbelianHeights2 Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

private theorem bounded_mono187 {σ : Type} {b b' : ℕ} (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : Bounded2 b P) :
    Bounded2 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem bounded_X_of_one_le2 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (l : σ) : Bounded2 b (X l : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X l).le.trans hb, ?_⟩
  simp [support_X, Nat.one_le_two_pow]

private theorem bounded_one9 {σ : Type} (b : ℕ) : Bounded2 b (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, support_C]
  simp [Nat.one_le_two_pow]

private theorem bounded_C_mul {σ : Type} {b b' : ℕ} (N : ℕ) {P : MvPolynomial σ ℤ} (hP : Bounded2 b P)
    (hb : b ≤ b') (hN : N * 2 ^ b ≤ 2 ^ b') : Bounded2 b' (C (N : ℤ) * P) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hP.1.trans hb), ?_⟩
  calc ∑ a ∈ (C (N : ℤ) * P).support, ((C (N : ℤ) * P).coeff a).natAbs
      = ∑ a ∈ P.support, ((C (N : ℤ) * P).coeff a).natAbs := by
        refine Finset.sum_subset (fun a ha => ?_) (fun a _ ha => ?_)
        · rw [mem_support_iff, coeff_C_mul] at ha
          rw [mem_support_iff]
          exact right_ne_zero_of_mul ha
        · rw [notMem_support_iff.1 ha, Int.natAbs_zero]
    _ = N * ∑ a ∈ P.support, (P.coeff a).natAbs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [coeff_C_mul, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ N * 2 ^ b := Nat.mul_le_mul_left _ hP.2
    _ ≤ 2 ^ b' := hN

private theorem alg_of_size_mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} {b b' : ℕ} (h : b ≤ b')
    (hx : AlgOfSize2 b y x) : AlgOfSize2 b' y x := by
  obtain ⟨H, hH, hHSpec, hHFin⟩ := hx
  exact ⟨H, hH, bounded_mono187 h hHSpec, hHFin⟩

private theorem factorial_le_two_pow_sq2 (n : ℕ) : n ! ≤ 2 ^ n ^ 2 :=
  calc n ! ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    _ = 2 ^ n ^ 2 := by rw [← pow_mul, sq]

private theorem algebraMap_coordinate_eq_aeval (T : ThetaConeRealization g M) (P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass P) = aeval (fun l => indeterminateValues2 T (.inl l)) P := by
  rw [T.coordinateClass_algebraMap_eq]
  refine DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (fractionToFiberField g).comp T.ρ)
    (g := (aeval (fun l => indeterminateValues2 T (.inl l)) : MvPolynomial _ ℤ →ₐ[ℤ] ThetaFiberFractionField g).toRingHom)
    (fun n => ?_) (fun l => ?_)) P
  · simp
  · show fractionToFiberField g (T.ρ (X l)) = aeval (fun l => indeterminateValues2 T (.inl l)) (X l)
    rw [aeval_X]
    rfl

theorem exists_independent_chart_presentation {G : ℕ → ℕ} (hG : Good G) (hT : IsAdmissibleGrowth G) {s : ℕ} (T : ThetaConeRealization g M)
    (hs : BoundedConeDatum T s) {N : ℕ} (hN : 0 < N) (hDvd31 : N ∣ (G s)!)
    {F : ScaledDerivationSetup T.cone.CoordinateRing3 (ThetaFiberFractionField g) g} (hF : T.ThetaFramePresentation N F)
    (hCoordTheta : ∀ a, ∃ c, F.coord a = fiberTheta M c) (hcard : card F.Source2 ≤ s) (i : F.Open)
    (c : F.Source2) :
    ∃ (τ : Type) (_ : Fintype τ) (y : τ → ThetaFiberFractionField g) (hy : AlgebraicIndependent ℚ y) (ι : Type) (_ : Fintype ι)
      (w : ι → ThetaFiberFractionField g) (π : MvPolynomial ι ℤ →+* chart2 (adjoinInverse (ThetaFiberFractionField g) (F.den i)) F.coord c),
      (IndependentParameterField.mk (ThetaFiberFractionField g) τ y hy).StructuralData (G (2 * G s ^ 2)) w ∧ Function.Surjective π ∧
      RingHom.ker π = differenceChartEquations w ∧
      ∀ a, ∃ l, (π (X l) : ThetaFiberFractionField g) = F.coord a / F.coord c ∧ w l ≠ 0 := by
  classical
  obtain ⟨τ, _, y, hy, hτ, hTauSpec, hsize⟩ := hs.sized
  have hTPart := hT.1.1.2.1
  have hsG : s < G s := (Nat.lt_pow_self (by omega : 1 < s + 2)).trans_le (hG.2 s) |>.trans_le' (by omega)
  have hGSq : G s ≤ G s ^ 2 := Nat.le_self_pow two_ne_zero _
  have hSLe : s ≤ 2 * G s ^ 2 := by omega
  have hb1 : 1 ≤ 2 * G s ^ 2 := by omega
  have hbG : 2 * G s ^ 2 ≤ G (2 * G s ^ 2) :=
    ((Nat.lt_pow_self (by omega : 1 < 2 * G s ^ 2 + 2)).trans_le (hG.2 _)).le.trans' (by omega)
  have hN' : N * 2 ^ s ≤ 2 ^ (2 * G s ^ 2) :=
    calc N * 2 ^ s ≤ 2 ^ G s ^ 2 * 2 ^ s :=
          Nat.mul_le_mul_right _ ((Nat.le_of_dvd (Nat.factorial_pos _) hDvd31).trans (factorial_le_two_pow_sq2 _))
      _ = 2 ^ (G s ^ 2 + s) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * G s ^ 2) := Nat.pow_le_pow_right two_pos (by omega)
  let E : IndependentParameterField := IndependentParameterField.mk (ThetaFiberFractionField g) τ y hy
  let u : T.cone.θ ⊕ T.cone.η → ThetaFiberFractionField g := fun l => indeterminateValues2 T (.inl l)
  let A := adjoinInverse (ThetaFiberFractionField g) (F.den i)
  let w : (T.cone.θ ⊕ T.cone.η) ⊕ Option F.Source2 → ThetaFiberFractionField g :=
    Sum.elim u fun o => o.elim (algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (F.den i))⁻¹
      fun a => F.coord a / F.coord c
  have hu : ∀ l, AlgOfSize2 (2 * G s ^ 2) y (u l) := fun l => alg_of_size_mono hSLe (hsize (.inl l))
  have hfc : ∀ a, AlgOfSize2 (2 * G s ^ 2) y (fiberTheta M a) := fun a =>
    alg_of_size_mono hSLe (hsize (.inr a))
  have hden : algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (F.den i) ≠ 0 :=
    (map_ne_zero_iff _ T.coordinate_subalgebra_map_injective).2 (hF.den_eq i ▸ T.scaledCharacter_ne_zero hN _)
  have hDenInvSize : AlgOfSize2 (G (2 * G s ^ 2)) y (algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (F.den i))⁻¹ := by
    refine (hTPart E (2 * G s ^ 2) _).1 u _ hu ?_
    refine ⟨1, C (N : ℤ) * T.ch (hF.denEquiv i), bounded_one9 _,
      bounded_C_mul N (hs.forms2.2.2.1 _) hSLe hN', ?_, ?_⟩
    · rw [← algebraMap_coordinate_eq_aeval, ← ThetaConeRealization.exists_shift_large_norm_denominator, ← hF.den_eq]
      exact hden
    · rw [← algebraMap_coordinate_eq_aeval, ← ThetaConeRealization.exists_shift_large_norm_denominator, ← hF.den_eq, map_one]
      exact mul_inv_cancel₀ hden
  have hCoordRatio : ∀ a, AlgOfSize2 (G (2 * G s ^ 2)) y (F.coord a / F.coord c) := fun a => by
    obtain ⟨ca, hca⟩ := hCoordTheta a
    obtain ⟨cc, hcc⟩ := hCoordTheta c
    refine (hTPart E (2 * G s ^ 2) _).1 (fiberTheta M) _ hfc ?_
    refine ⟨X ca, X cc, bounded_X_of_one_le2 hb1 _, bounded_X_of_one_le2 hb1 _, ?_, ?_⟩
    · rw [aeval_X, ← hcc]
      exact F.genericCoord_ne_zero c
    · rw [aeval_X, aeval_X, ← hca, ← hcc]
      exact mul_div_cancel₀ _ (F.genericCoord_ne_zero c)
  have hR : ∀ r : T.cone.CoordinateRing3, algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) r ∈ chart2 A F.coord c := fun r =>
    (chart2 A F.coord c).algebraMap_mem (algebraMap T.cone.CoordinateRing3 A r)
  have hinv : (algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (F.den i))⁻¹ ∈ chart2 A F.coord c :=
    (chart2 A F.coord c).algebraMap_mem (⟨_, Algebra.subset_adjoin rfl⟩ : A)
  have hw : ∀ l, w l ∈ chart2 A F.coord c := by
    rintro (l | _ | a)
    · exact hR (T.cone.coordinateClass (X l))
    · exact hinv
    · exact Algebra.subset_adjoin ⟨a, rfl⟩
  have hmem : ∀ p : MvPolynomial _ ℤ, aeval w p ∈ chart2 A F.coord c := fun p => by
    induction p using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p l hp => simpa using mul_mem hp (hw l)
  have hMapMem : ∀ r : T.cone.CoordinateRing3, algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) r ∈
      (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] ThetaFiberFractionField g).range := fun r => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (AlgHom.mem_range _).2 ⟨rename Sum.inl P, by rw [aeval_rename]; exact (algebraMap_coordinate_eq_aeval T P).symm⟩
  have hA : ∀ x : A, (x : ThetaFiberFractionField g) ∈ (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] ThetaFiberFractionField g).range := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      exact (AlgHom.mem_range _).2 ⟨X (.inr none), by rw [aeval_X]; exact hx.symm⟩
    | algebraMap r => exact hMapMem r
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  have hsurj : ∀ x ∈ chart2 A F.coord c, x ∈ (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] ThetaFiberFractionField g).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact (AlgHom.mem_range _).2 ⟨X (.inr (some a)), by rw [aeval_X]; rfl⟩
    | algebraMap a => exact hA a
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  refine ⟨τ, inferInstance, y, hy, _, inferInstance, w,
    (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] ThetaFiberFractionField g).toRingHom.codRestrict (chart2 A F.coord c) hmem,
    ⟨hτ.trans (hsG.le.trans (hG.1 hSLe)), ?_, ?_⟩, ?_, ?_, fun a => ⟨.inr (some a), ?_, ?_⟩⟩
  · have hCardLe : card (T.cone.θ ⊕ T.cone.η) ≤ s := by
      refine le_trans ?_ hTauSpec
      rw [card_sum (α := T.cone.θ ⊕ T.cone.η)]
      exact Nat.le_add_right _ _
    rw [card_sum, card_option]
    omega
  · rintro (l | _ | a)
    · exact alg_of_size_mono (hsG.le.trans (hG.1 hSLe)) (hsize (.inl l))
    · exact hDenInvSize
    · exact hCoordRatio a
  · rintro ⟨x, hx⟩
    obtain ⟨p, hp⟩ := hsurj x hx
    exact ⟨p, Subtype.ext hp⟩
  · ext p
    rw [RingHom.mem_ker, RingHom.mem_ker, ← Subtype.coe_inj]
    rfl
  · show aeval w (X _) = _
    rw [aeval_X]
    rfl
  · exact div_ne_zero (F.genericCoord_ne_zero a) (F.genericCoord_ne_zero c)

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
