/- Reading edition
Builds integer polynomials on a combined coordinate type for a pivot minor, its kernel
entries and cleared minor determinants, and defines the extended point obtained by
adjoining their numerator over denominator ratios.
-/

module
public import P.AbelianHeights.P.PivotMinorMapAndMonotonicity
public import P.Vojta.P.PlaceSpecializationRelation

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ConeHeightReduction

open MvPolynomial Matrix ArithmeticCore.V.Vojta

abbrev Base (𝒞 : Cone) (τ : Type) : Type := (𝒞.θ ⊕ 𝒞.η) ⊕ (τ × (𝒞.θ ⊕ 𝒞.η))

def combineCoordinates {𝒞 : Cone} {τ S : Type} (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) : Base 𝒞 τ → S :=
  Sum.elim x fun q => v q.1 q.2

variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialData 𝒞 g) {τ : Type} [DecidableEq τ]

def partnerEntry (a : 𝒞.θ) (t : τ) (e e' : 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  ∑ c, rename Sum.inl (𝓗.R a e e' c) * X (.inr (t, .inl c))

theorem aeval_partnerEntry {S : Type} [CommRing S] (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) (a : 𝒞.θ)
    (t : τ) (e e' : 𝓗.E) : aeval (combineCoordinates x v) (partnerEntry 𝓗 a t e e') = 𝓗.relationPairing x a (v t) e e' := by
  simp [partnerEntry, ConePolynomialData.relationPairing, combineCoordinates, aeval_rename]

variable (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
  (T : τ → 𝒞.θ) (minPoly2 : 𝒞.θ → MvPolynomial (Option τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)

def baseRowEntry (j : Fin g) (q : τ × 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ := partnerEntry 𝓗 a₀ q.1 (E₀ j) q.2

def updatedMinor (e : 𝓗.E) (j : Fin g) : MvPolynomial (Base 𝒞 τ) ℤ := rename Sum.inl (𝓗.D (Function.update E₀ j e))

def pivotMinorDet : MvPolynomial (Base 𝒞 τ) ℤ := (pivotMinor (baseRowEntry 𝓗 a₀ E₀) col σ).det

def augmentedDeterminant (I : Fin k → 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  (Matrix.of fun a b => Sum.elim (kernelRowEntry (baseRowEntry 𝓗 a₀ E₀) col σ) (fun i => updatedMinor 𝓗 E₀ (I i)) a
    (σ b)).det

abbrev BoxIndex (𝓗 : ConePolynomialData 𝒞 g) (k : ℕ) : Type :=
  (Fin (g - k) × Fin g) ⊕ (Fin k → 𝓗.E) ⊕ ((Fin g → 𝓗.E) × 𝒞.Φ) ⊕ 𝒞.θ ⊕ Unit

def clearedNumerators : BoxIndex 𝓗 k → MvPolynomial (Base 𝒞 τ) ℤ
  | .inl (i, j) => kernelRowEntry (baseRowEntry 𝓗 a₀ E₀) col σ i j
  | .inr (.inl I) => rename Sum.inl (𝓗.D E₀) * augmentedDeterminant 𝓗 a₀ E₀ col σ I
  | .inr (.inr (.inl q)) => rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))
  | .inr (.inr (.inr _)) => 1

def commonDenominators : BoxIndex 𝓗 k → MvPolynomial (Base 𝒞 τ) ℤ
  | .inl _ => pivotMinorDet 𝓗 a₀ E₀ col σ
  | .inr (.inl _) => pivotMinorDet 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr (.inl c))) => rename (fun o : Option τ => .inl (.inl (o.elim c T))) (pderiv none (minPoly2 c))
  | .inr (.inr (.inr (.inr _))) => rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)

def extendedPoint5 {K : Type} [Field K] (w₀ : Base 𝒞 τ → K) : Base 𝒞 τ ⊕ BoxIndex 𝓗 k → K :=
  Sum.elim w₀ fun j =>
    aeval w₀ (clearedNumerators 𝓗 a₀ E₀ col σ j) / aeval w₀ (commonDenominators 𝓗 a₀ E₀ col σ T minPoly2 α f j)

theorem aeval_kernelRowEntry {K : Type} [CommRing K] (w₀ : Base 𝒞 τ → K) (i : Fin (g - k)) (j : Fin g) :
    aeval w₀ (kernelRowEntry (baseRowEntry 𝓗 a₀ E₀) col σ i j) =
      kernelRowEntry (fun j q => aeval w₀ (baseRowEntry 𝓗 a₀ E₀ j q)) col σ i j := by
  simpa using map_kernelRowEntry (aeval w₀ : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom (baseRowEntry 𝓗 a₀ E₀)
    col σ i j

theorem aeval_pivotMinorDet {K : Type} [CommRing K] (w₀ : Base 𝒞 τ → K) :
    aeval w₀ (pivotMinorDet 𝓗 a₀ E₀ col σ) = (pivotMinor (fun j q => aeval w₀ (baseRowEntry 𝓗 a₀ E₀ j q)) col σ).det := by
  rw [pivotMinorDet]
  simpa using map_det_pivotMinor (aeval w₀ : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom (baseRowEntry 𝓗 a₀ E₀)
    col σ

def derivedSpecialization (E : IndependentParameterField) [DecidableEq E.τ] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (shiftDerivation : E.τ → Derivation ℚ E.K E.K)
    (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → E.τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
    (T : E.τ → 𝒞.θ) (minPoly2 : 𝒞.θ → MvPolynomial (Option E.τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)
    (hopen : 𝓗.InOpenLocus w) (hBaseOne2 : w (.inl a₀) = 1) (hCoordEq28 : ∀ t, w (.inl (T t)) = E.y t)
    (hDual : ∀ t t', shiftDerivation t (E.y t') = if t = t' then 1 else 0) (hP : aeval w (𝓗.D E₀) ≠ 0)
    (hμ : aeval (combineCoordinates w fun t l => shiftDerivation t (w l)) (pivotMinorDet 𝓗 a₀ E₀ col σ) ≠ 0)
    (hKernelEq : ∀ i q, ∑ j, aeval (combineCoordinates w fun t l => shiftDerivation t (w l)) (kernelRowEntry (baseRowEntry 𝓗 a₀ E₀) col σ i j) *
      aeval (combineCoordinates w fun t l => shiftDerivation t (w l)) (baseRowEntry 𝓗 a₀ E₀ j q) = 0)
    (hunit : aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀) ≠ 0)
    (hPc : ∀ c, aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (minPoly2 c) = 0 ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none (minPoly2 c)) ≠ 0) :
    TangentSpecialization2 𝓗 σ (extendedPoint5 𝓗 a₀ E₀ col σ T minPoly2 α f (combineCoordinates w fun t l => shiftDerivation t (w l))) E.τ where
  point l := .inl (.inl l)
  free := T
  tangent t l := .inl (.inr (t, l))
  frame := E₀
  ν i j := .inr (.inl (i, j))
  u I := .inr (.inr (.inl I))
  target q := .inr (.inr (.inr (.inl q)))
  relations G hG := hopen.1 G hG
  units := by
    show ∃ α f, IsClosureUnit _ (aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀))
    refine ⟨α, f, hunit, Subring.subset_closure ⟨.inr (.inr (.inr (.inr (.inr ())))), ?_⟩⟩
    show aeval (combineCoordinates w fun s l => shiftDerivation s (w l)) 1 / aeval (combineCoordinates w fun s l => shiftDerivation s (w l)) (rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)) = _
    rw [map_one, aeval_rename, one_div]
    rfl
  isTangent t := by
    show ∀ G ∈ 𝒞.I, ∑ l, shiftDerivation t (w l) * aeval w (pderiv l G) = 0
    intro G hG
    have h := ArithmeticCore.V.CenteredGaussianCombinations.Frames2.derivation_aeval_eq_sum_pderiv6 (shiftDerivation t) w G
    rw [hopen.1 G hG, map_zero] at h
    rw [h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  simple c := by
    refine ⟨minPoly2 c, ?_⟩
    intro z
    have hz : z = fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
      funext o
      cases o with
      | none => rfl
      | some t => exact hCoordEq28 t
    rw [hz]
    refine ⟨(hPc c).1, ⟨(hPc c).2, Subring.subset_closure ⟨.inr (.inr (.inr (.inr (.inl c)))), ?_⟩⟩, fun t => ?_⟩
    · show aeval (combineCoordinates w fun s l => shiftDerivation s (w l)) 1 / aeval (combineCoordinates w fun s l => shiftDerivation s (w l)) (rename (fun o : Option E.τ => .inl (.inl (o.elim c T))) (pderiv none (minPoly2 c))) = _
      have hF : ((combineCoordinates w fun s l => shiftDerivation s (w l)) ∘ fun o : Option E.τ => (.inl (.inl (o.elim c T)) : Base 𝒞 E.τ)) =
          fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
        funext o
        cases o with
        | none => rfl
        | some t => exact hCoordEq28 t
      rw [map_one, aeval_rename, one_div, hF]
    · show aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none (minPoly2 c)) * shiftDerivation t (w (.inl c)) +
        aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv (some t) (minPoly2 c)) = 0
      have h := ArithmeticCore.V.CenteredGaussianCombinations.Frames2.derivation_aeval_eq_sum_pderiv6 (shiftDerivation t) (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (minPoly2 c)
      rw [(hPc c).1, map_zero, Fintype.sum_option] at h
      simp only [Option.elim_none, Option.elim_some, hDual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true] at h
      exact h.symm
  kernel := by
    refine ⟨a₀, hBaseOne2, fun i t e => ?_⟩
    show ∑ j, aeval (combineCoordinates w fun s l => shiftDerivation s (w l)) (kernelRowEntry (baseRowEntry 𝓗 a₀ E₀) col σ i j) / aeval (combineCoordinates w fun s l => shiftDerivation s (w l)) (pivotMinorDet 𝓗 a₀ E₀ col σ) *
      𝓗.relationPairing w a₀ (fun l => shiftDerivation t (w l)) (E₀ j) e = 0
    have hEvalShift : ∀ j, 𝓗.relationPairing w a₀ (fun l => shiftDerivation t (w l)) (E₀ j) e = aeval (combineCoordinates w fun s l => shiftDerivation s (w l)) (baseRowEntry 𝓗 a₀ E₀ j (t, e)) :=
      fun j => (aeval_partnerEntry 𝓗 w (fun s l => shiftDerivation s (w l)) a₀ t (E₀ j) e).symm
    simp only [hEvalShift, div_mul_eq_mul_div, ← Finset.sum_div, hKernelEq, zero_div]
  split i i' := by
    show aeval (combineCoordinates w fun s l => shiftDerivation s (w l)) (kernelRowEntry (baseRowEntry 𝓗 a₀ E₀) col σ i (σ (.inl i'))) /
      aeval (combineCoordinates w fun s l => shiftDerivation s (w l)) (pivotMinorDet 𝓗 a₀ E₀ col σ) = if i = i' then 1 else 0
    simp only [kernelRowEntry, Equiv.symm_apply_apply, Sum.elim_inl]
    split_ifs with h
    · exact div_self (by simpa [pivotMinorDet] using hμ)
    · simp
  u_eq I := by
    show aeval w (𝓗.D E₀) ^ k * (aeval (combineCoordinates w fun s l => shiftDerivation s (w l)) (rename Sum.inl (𝓗.D E₀) * augmentedDeterminant 𝓗 a₀ E₀ col σ I) /
      aeval (combineCoordinates w fun s l => shiftDerivation s (w l)) (pivotMinorDet 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k)) =
      aeval w (𝓗.D E₀) * (Matrix.of fun a b => Sum.elim (fun i j => aeval (combineCoordinates w fun s l => shiftDerivation s (w l))
        (kernelRowEntry (baseRowEntry 𝓗 a₀ E₀) col σ i j) / aeval (combineCoordinates w fun s l => shiftDerivation s (w l)) (pivotMinorDet 𝓗 a₀ E₀ col σ))
        (fun i j => 𝓗.coordinate8 w E₀ (I i) j) a (σ b)).det
    have hEvalRename : aeval (combineCoordinates w fun s l => shiftDerivation s (w l)) (rename Sum.inl (𝓗.D E₀)) = aeval w (𝓗.D E₀) := by
      rw [aeval_rename]
      rfl
    have hN : aeval (combineCoordinates w fun s l => shiftDerivation s (w l)) (augmentedDeterminant 𝓗 a₀ E₀ col σ I) = (Matrix.of fun a b => Sum.elim
        (fun i j => aeval (combineCoordinates w fun s l => shiftDerivation s (w l)) (kernelRowEntry (baseRowEntry 𝓗 a₀ E₀) col σ i j))
        (fun i j => 𝓗.coordinate8 w E₀ (I i) j) a (σ b)).det := by
      have h := RingHom.map_det (aeval (combineCoordinates w fun s l => shiftDerivation s (w l)) : MvPolynomial (Base 𝒞 E.τ) ℤ →ₐ[ℤ] E.K).toRingHom
        (Matrix.of fun a b => Sum.elim (kernelRowEntry (baseRowEntry 𝓗 a₀ E₀) col σ)
          (fun i => updatedMinor 𝓗 E₀ (I i)) a (σ b))
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
      rw [augmentedDeterminant, h]
      congr 1
      ext a b
      rcases a with i | i
      · simp [RingHom.mapMatrix_apply]
      · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Sum.elim_inr, updatedMinor,
          ConePolynomialData.coordinate8, RingHom.coe_coe, aeval_rename]
        rfl
    rw [map_mul, map_mul, map_pow, map_pow, hEvalRename, hN, ← det_scaled_rows_mul_pow σ _ _ hμ]
    field_simp
  target_eq q := by
    show aeval (combineCoordinates w fun s l => shiftDerivation s (w l)) (rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))) / aeval (combineCoordinates w fun s l => shiftDerivation s (w l)) 1 = _
    rw [map_one, div_one, aeval_rename]
    rfl

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ConeHeightReduction
