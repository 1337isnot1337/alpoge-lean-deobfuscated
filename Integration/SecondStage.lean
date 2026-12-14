import P.M46214
import P.M42316
import P.M67784

/-!
# The polynomial that survives the second stage

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M34862.

Let h be the homogeneous certificate of degree δ ≤ κ. For either linear form
ℓ = Y or ℓ = X + Y, the binary form (Y(X + Y))^(2κ + 1) can be written as
h q₁ + ℓ^(3κ + 2) q₂. Both terms have degree 4κ + 2. The first term uses
membership from stage one, the second uses the generator for ℓ. Lifting the
two identities gives the two nontrivial membership tests at stage two.
-/

noncomputable section
namespace RationalAbcReading.Original

open MvPolynomial

open w357961.w560388.w846893 renaming
  v129527 → WittCoordinatePolynomial,
  w271546 → weightAtMost,
  w294710 → mul_mem_weightAtMost,
  w199037 → frobeniusLift,
  w952297 → homogeneous_lift_exactWeight,
  w606670 → mem_weightAtMost_iff,
  w946431 → indexWeight_mono

open w357961.w560388.w846893.w360855 renaming
  w333856 → relax_weight_bound,
  w123060 → exactWeight_implies_upper_bound,
  w840648 → constant_indexWeight,
  w088942 → decompose_with_Y,
  w542028 → decompose_with_X_add_Y

open w357961.w080701 renaming
  w702044 → ResidueClosure

open w439130 renaming
  w783971 → relationSpace

open w439130.w564828 renaming
  w937576 → PointIndex,
  v489398 → tripleForm,
  v485645 → stageFactor,
  v495401 → stageExponent,
  w391297 → minimumSize,
  w392405 → includeBinaryCoordinates,
  w601466 → wittRelations,
  w174628 → stageSpace,
  w257367 → SecondStageReduction

-- Project 11 · P.M34862 · lines 11–30
section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

-- Multiplying by another polynomial adds its weight to the right-hand allowance.
private theorem mul_mem_product_weightAtMost {S : Submodule K (WittCoordinatePolynomial K dep)} {γ γ' : ℝ} {x y : WittCoordinatePolynomial K dep}
    (hx : x ∈ S * weightAtMost p dep K 1 γ) (hy : y ∈ weightAtMost p dep K 1 γ') :
    x * y ∈ S * weightAtMost p dep K 1 (γ + γ') := by
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x₁ x₂ h₁ h₂ => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul ha (mul_mem_weightAtMost hb hy)
  · rw [add_mul]
    exact add_mem h₁ h₂

private theorem weightAtMost_mono {γ γ' : ℝ} (h : γ ≤ γ') : weightAtMost p dep K 1 γ ≤ weightAtMost p dep K 1 γ' :=
  fun _ hx => relax_weight_bound (fun _ => le_rfl) h hx

private theorem submodule_product_mono {M N P Q : Submodule K (WittCoordinatePolynomial K dep)} (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

end Lemmas

-- Project 11 · P.M34862 · lines 32–108
theorem second_stage_membership : SecondStageReduction := by
  intro hInclude hFirstStage p _ r m D N κ k τ hCertificate hm hTwiceDegree hSize hPrimeLarge hτ
  have hSizeLower : r + 4 * κ + 2 ≤ k := by
    have h1 : r + 2 ≤ (r + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold minimumSize at hSize
    omega
  -- The lower bound on k ensures that the prime exceeds r and κ.
  obtain ⟨h, δ, hNonzero, hHomogeneous, hδ, hCertificateMem⟩ := hCertificate p (by omega) (by omega)
  have hDepth : ∀ l : PointIndex r, 1 ≤ (fun _ : PointIndex r => m + 1) l := fun _ => Nat.le_add_left 1 m
  set T : WittCoordinatePolynomial (ResidueClosure p) (fun _ : PointIndex r => m + 1) :=
    frobeniusLift p _ (ResidueClosure p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) with hTargetDef
  -- First bound the ordinary weight using homogeneity of the quadratic factor.
  have hTargetDegree : T ∈ weightAtMost p _ (ResidueClosure p) 1 ((2 * (2 * κ + 1) : ℕ) : ℝ) := by
    have hQuadratic : (X (.inl 1) * (X (.inl 0) + X (.inl 1)) : MvPolynomial (PointIndex r)
        (ResidueClosure p)).IsHomogeneous 2 :=
      (isHomogeneous_X _ _).mul ((isHomogeneous_X _ _).add (isHomogeneous_X _ _))
    exact exactWeight_implies_upper_bound (homogeneous_lift_exactWeight (p := p) (K := ResidueClosure p) hDepth (hQuadratic.pow (2 * κ + 1)))
  have hTargetSize : T ∈ weightAtMost p _ (ResidueClosure p) 1 k :=
    relax_weight_bound (fun _ => le_rfl) (by exact_mod_cast
                                                    (by omega : 2 * (2 * κ + 1) ≤ k)) hTargetDegree
  -- Each point weight is at most 1/4, reducing the bound from 4κ + 2 to (2κ + 1)/2.
  have hTargetWeight : T ∈ weightAtMost p _ (ResidueClosure p) τ ((2 * κ + 1) / 2) := by
    refine mem_weightAtMost_iff.2 fun a ha => ?_
    have h1 := indexWeight_mono (p := p) (ω' := fun _ => (1 / 4 : ℝ)) (fun l => (hτ l).2) a
    rw [constant_indexWeight] at h1
    have h2 := mem_weightAtMost_iff.1 hTargetDegree a ha
    push_cast at h2
    linarith
  -- The same lifting argument works for both linear forms.
  have liftDecomposition : ∀ (ℓ : MvPolynomial (Fin 2) (ResidueClosure p)) (q₁ q₂ : MvPolynomial (Fin 2) (ResidueClosure p)),
      ℓ.IsHomogeneous 1 → q₁.IsHomogeneous (2 * (2 * κ + 1) - δ) → q₂.IsHomogeneous
          (2 * (2 * κ + 1) - (3 * κ + 2)) →
      (X 1 * (X 0 + X 1)) ^ (2 * κ + 1) = h * q₁ + ℓ ^ (3 * κ + 2) * q₂ →
      ∀ V, V = frobeniusLift p _ (ResidueClosure p) (rename Sum.inl ℓ) ^ (3 * κ + 2) →
      T ∈ (Submodule.span (ResidueClosure p) {V} ⊔ relationSpace p (ResidueClosure p) (m + 1) k (wittRelations p (ResidueClosure p) r m) ⊔
        stageSpace p (ResidueClosure p) r m D N κ k τ 1) * weightAtMost p _ (ResidueClosure p) 1 k := by
    intro ℓ q₁ q₂ hℓ hq₁ hq₂ e V hV
    have hLiftedIdentity : T = includeBinaryCoordinates p (ResidueClosure p) r m (frobeniusLift p _ (ResidueClosure p) h) * frobeniusLift p _ (ResidueClosure p) (rename Sum.inl q₁) +
        V * frobeniusLift p _ (ResidueClosure p) (rename Sum.inl q₂) := by
      have e' := congrArg (fun f => frobeniusLift p (fun _ : PointIndex r => m + 1) (ResidueClosure p) (rename Sum.inl f)) e
      rw [hV, (hInclude p (ResidueClosure p) r m).2, hTargetDef]
      simp only [map_add, map_mul, map_pow, rename_X] at e' ⊢
      linear_combination e'
    -- Include the certificate in the full set of coordinates, then use stage one.
    have hLiftedCertificate : includeBinaryCoordinates p (ResidueClosure p) r m (frobeniusLift p _ (ResidueClosure p) h) ∈
        stageSpace p (ResidueClosure p) r m D N κ k τ 1 * weightAtMost p _ (ResidueClosure p) 1 (δ : ℝ) := by
      have := Submodule.mem_map_of_mem (f := (includeBinaryCoordinates p (ResidueClosure p) r m).toLinearMap) hCertificateMem
      rw [Submodule.map_mul] at this
      refine submodule_product_mono ?_ ?_ this
      · rintro _ ⟨P, hP, rfl⟩
        exact hFirstStage p (ResidueClosure p) r m D N κ k τ hm hTwiceDegree hSize hτ P hP
      · rintro _ ⟨P, hP, rfl⟩
        exact (hInclude p (ResidueClosure p) r m).1 1 δ P hP
    -- The first cofactor has exactly the remaining degree allowance.
    have hFirstCofactor : frobeniusLift p _ (ResidueClosure p) (rename Sum.inl q₁) ∈ weightAtMost p _ (ResidueClosure p) 1
        ((2 * (2 * κ + 1) - δ : ℕ) : ℝ) :=
      exactWeight_implies_upper_bound (homogeneous_lift_exactWeight hDepth (hq₁.rename_isHomogeneous))
    have hSecondCofactor : frobeniusLift p _ (ResidueClosure p) (rename Sum.inl q₂) ∈ weightAtMost p _ (ResidueClosure p) 1 k :=
      relax_weight_bound (fun _ => le_rfl) (by exact_mod_cast
                                                      (by omega : 2 * (2 * κ + 1) -
                                                            (3 * κ + 2) ≤ k))
        (exactWeight_implies_upper_bound (homogeneous_lift_exactWeight hDepth (hq₂.rename_isHomogeneous)))
    rw [hLiftedIdentity]
    refine add_mem ?_ ?_
    · refine submodule_product_mono le_sup_right (weightAtMost_mono ?_) (mul_mem_product_weightAtMost hLiftedCertificate hFirstCofactor)
      have : δ + (2 * (2 * κ + 1) - δ) ≤ k := by omega
      exact_mod_cast this.trans' (by omega)
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self V))) hSecondCofactor
  -- Check both weight bounds and every factor in the defining intersection.
  refine Submodule.mem_sup_right ?_
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hTargetSize, hTargetWeight⟩, Submodule.mem_iInf _ |>.2 fun f => ?_⟩
  rcases f with x | i
  -- The inactive indices have generator 1.
  · simpa [stageExponent] using Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self (1 : WittCoordinatePolynomial (ResidueClosure p) fun _ : PointIndex r => m + 1)))) hTargetSize
  -- For the two active indices use the two binary decompositions from P.M42316.
  · have hCertificateDegree : δ ≤ 2 * κ + 1 := by omega
    have hDegreeSum : δ + (3 * κ + 2) ≤ 2  * (2 * κ + 1) := by omega
    fin_cases i
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   decompose_with_Y hNonzero hHomogeneous hCertificateDegree hDegreeSum
      exact liftDecomposition (X 1) q₁ q₂ (isHomogeneous_X _ _) hq₁ hq₂ e _ (by simp [stageFactor, stageExponent, tripleForm])
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   decompose_with_X_add_Y hNonzero hHomogeneous hCertificateDegree hDegreeSum
      exact liftDecomposition (X 0 + X 1) q₁ q₂ ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)) hq₁ hq₂ e _
        (by simp [stageFactor, stageExponent, tripleForm])

end RationalAbcReading.Original
