/- Reading edition
Defines a trace contraction of matrix families against the adjoint action, shows it
commutes with ring maps, and recovers a matrix from rational Killing-dual coefficients,
feeding a final assembly.
-/

import P.PureShimura.E.EventualCongruenceSequenceQuotient
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.KillingDualReconstruction
open Matrix Complex Filter Topology PureShimura2.L ProjectionAlgebra ProjectionLimits
variable {D : Datum2} {n : Fin D.n → ℕ} (C : ∀ i, Fin (n i) → SquareMatrix D.n ℤ) {R S : Type} [CommRing R] [CommRing S]

def termValue (Θ : ∀ i, Fin (n i) → SquareMatrix D.n R) : SquareMatrix D.n R :=
  of fun k i => ∑ j, ∑ l, (C i j k l : R) * (ad D.L R (Pi.single l 1) * Θ i j).trace
theorem traceContraction_map (f : R →+* S) (Θ) : f.mapMatrix (termValue C Θ) = termValue C fun i j => f.mapMatrix (Θ i j) := Matrix.ext fun k i => by
  simp only [termValue, RingHom.mapMatrix_apply, map_apply, of_apply, map_sum, map_mul, map_intCast]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => congrArg _ ((AddMonoidHom.map_trace f _).trans ?_)
  rw [← comp_single_one2 f, ← ad_map_ringHom]
  exact congrArg trace (map_mul f.mapMatrix _ _)
theorem traceContraction_recovers [Algebra ℚ R] {c : ∀ i, Fin (n i) → ℚ} {N T : ℕ} (hPos13 : 0 < N) (hC : ∀ i j, queryKey ℚ (C i j) = (N * c i j) • (killingMatrix2 D.L ℚ)⁻¹)
    {Θ : ∀ i, Fin (n i) → SquareMatrix D.n R} {v : SquareMatrix D.n R} (h : ∀ i, ∑ j, c i j • (N * T) • Θ i j = ad D.L R (v *ᵥ Pi.single i 1)) :
    T • termValue C Θ = v := by
  have k : ratMatrixMap R (killingMatrix2 D.L ℚ)⁻¹ * killingMatrix2 D.L R = 1 := by
    rw [show killingMatrix2 D.L R = ratMatrixMap R (killingMatrix2 D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ R) _).symm, ← map_mul,
      nonsing_inv_mul _ (killing_det_ne_zero D.mem).isUnit, map_one]
  rw [← one_mul v, ← k, mul_assoc]
  ext a i
  rw [mul_apply, Matrix.smul_apply, termValue, of_apply, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := killing_eq_trace_ad_mul (L := D.L) (Pi.single l 1) (v *ᵥ Pi.single i 1)
  rw [single_one_dotProduct, mulVec_mulVec, mulVec_single_one, ← h] at this
  rw [show (killingMatrix2 D.L R * v) l i = _ from this, Finset.mul_sum, trace_sum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_intCast (algebraMap ℚ R), show ((C i j a l : ℤ) : ℚ) = _ from congrFun₂ (hC i j) a l, mul_smul_comm, mul_smul_comm,
    trace_smul, trace_smul, Matrix.smul_apply, smul_eq_mul, map_mul, map_mul, map_natCast, Algebra.smul_def (c i j), nsmul_eq_mul,
    nsmul_eq_mul, show ratMatrixMap R (killingMatrix2 D.L ℚ)⁻¹ a l = algebraMap ℚ R ((killingMatrix2 D.L ℚ)⁻¹ a l) from rfl]
  push_cast; ring
theorem ringHom_intCast_comp (f : R →+* S) (a : Vec2 D.n ℤ) : f ∘ Int.castRingHom R ∘ a = Int.castRingHom S ∘ a := funext fun _ => map_intCast f _

theorem main_assembly6 (overflow_le_bucket_capacity : F.SpecialLieStructure) (rowSchedule : RationalProjection2.spanCondition) (hIdempotentExists : AlgebraicIdempotentExists) (flip_conjugate_holds : CompactProjectionLaws) (el : SpecialPointStructure2) (fx : CommutationCriterion) (slotDegree : LiftingStatement3) (minLie : F.MinimalLieDomainProperties) (frameworkInput : F.SpecialPointCountabilityAndDensity) : extendLie := by
  intro D e he
  obtain ⟨V, t, s, sp⟩ := rowSchedule D 3 three_pos dvd_rfl
  obtain ⟨π, h, hRest⟩ := blockProjectionMatrix overflow_le_bucket_capacity hIdempotentExists flip_conjugate_holds he t s
  choose n c g hg using fun i => Submodule.mem_span_set'.1 (sp _ (hRest (Pi.single i 1)))
  choose γ gammaMatrix embed12 using fun i j => (g i j).2
  obtain ⟨⟨b, hBMem⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : (Σ i, Fin (n i)) × Fin D.n × Fin D.n => c p.1.1 p.1.2 * (killingMatrix2 D.L ℚ)⁻¹ p.2.1 p.2.2
  choose z hz using hb
  have hPos13 : 0 < b.natAbs * b.natAbs := mul_self_pos.2 (Int.natAbs_ne_zero.2 (nonZeroDivisors.ne_zero hBMem))
  obtain ⟨C, hC⟩ : ∃ C : ∀ i, Fin (n i) → SquareMatrix D.n ℤ, ∀ i j, queryKey ℚ (C i j) = ((b.natAbs * b.natAbs : ℕ) * c i j) • (killingMatrix2 D.L ℚ)⁻¹ :=
    ⟨fun i j => of fun k l => b * z (⟨i, j⟩, k, l), fun i j => Matrix.ext fun k l => by
      have : ((z (⟨i, j⟩, k, l) : ℤ) : ℚ) = b • (c i j * (killingMatrix2 D.L ℚ)⁻¹ k l) := hz _
      show ((b * z _ : ℤ) : ℚ) = _ * _
      rw [Int.cast_mul, this, ← Int.cast_natCast, Int.natAbs_mul_self, zsmul_eq_mul]; push_cast; ring⟩
  generalize b.natAbs * b.natAbs = N₀ at hPos13 hC
  refine ⟨N₀, hPos13, fun M ν M0 hMRel T H => ?_⟩
  have hProdPos := mul_pos hPos13 M0
  have hThreeDvd : 3 ∣ N₀ * M := dvd_mul_of_dvd_right hMRel _
  have gi : ∀ {A B : SquareMatrix D.n ℤ}, queryKey ℚ A = queryKey ℚ B → A = B := fun k => Matrix.map_injective Int.cast_injective k
  choose! B _ hB using fun N hPos13 ModularTransformationAxioms γ m => (T.int N hPos13 ModularTransformationAxioms γ m).1
  have hCongrLift : ∀ N N', 0 < N' → 3 ∣ N → N ∣ N' → ∀ γ ∈ D.level2 3, ∀ β : IntGL D.n, ν N (castMap2 γ) = castMap2 β → sameValueAt N (B N' γ).1 β.1 :=
    fun N N' a a3 d γ m β k => by
      obtain ⟨δ, d1, d2⟩ := (T.mem N _ ((el D).2.2.1 γ m)).2 N' a a3 d
      rw [hB N' a (a3.trans d) γ m, k] at d2
      rw [sameValueAt_iff_reduce_eq, gi (d2.trans (map_mul (queryKey ℚ) _ _).symm), map_mul, congr_one_of_mem_congruence d1, one_mul]
  have hDiffDiv : ∀ N, 0 < N → ∀ γ ∈ D.level2 3, ∃ t : SquareMatrix D.n ℤ, (B (N₀ * M * N) γ).1 - γ.1 = (N₀ * M) • t := fun N a γ m => by
    obtain ⟨β, hBetaMem, hBetaEq⟩ := H γ m
    have := sameValueAt_iff_reduce_eq.1 (hCongrLift _ _ (mul_pos hProdPos a) hThreeDvd (dvd_mul_right _ N) γ m _ hBetaEq)
    rw [Units.val_mul, map_mul, congr_one_of_mem_congruence hBetaMem, one_mul, ← sameValueAt_iff_reduce_eq] at this
    choose t ht using this
    exact ⟨of t, Matrix.ext fun i j => (ht i j).trans (nsmul_eq_mul _ _).symm⟩
  choose! τ hτ using hDiffDiv
  obtain ⟨u, hu⟩ : ∃ u : ℕ → SquareMatrix D.n ℤ, ∀ N, u N = 1 + M • termValue C fun i j => τ N (γ i j) := ⟨_, fun _ => rfl⟩
  have co : ∀ N N', 0 < N' → N ∣ N' → sameValueAt N (u N) (u N') := fun N N' a d => by
    have a' := Nat.pos_of_dvd_of_pos d a
    rw [sameValueAt_iff_reduce_eq, hu, hu, map_add, map_add, map_nsmul, map_nsmul, traceContraction_map, traceContraction_map]
    congr 3
    funext i j
    refine (sameValueAt_iff_reduce_eq.1 fun k l => ?_).symm
    have := hCongrLift _ _ (mul_pos hProdPos a) (hThreeDvd.mul_right N) (mul_dvd_mul_left _ d) _ (gammaMatrix i j) _
      (hB _ (mul_pos hProdPos a') (hThreeDvd.mul_right N) _ (gammaMatrix i j)) k l
    rw [← sub_sub_sub_cancel_right _ _ (γ i j).1, hτ N a' _ (gammaMatrix i j), hτ N' a _ (gammaMatrix i j), ← smul_sub, Matrix.smul_apply,
      nsmul_eq_mul, Nat.cast_mul _ N] at this
    exact Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.2 hProdPos.ne') this
  have hDvdFactorial : ∀ N, 0 < N → ∀ᶠ m : ℕ in atTop, N ∣ m.factorial := fun N a => (eventually_ge_atTop N).mono fun m => Nat.dvd_factorial a
  obtain ⟨w, hWidthBound, hDistBound, hWeightsSpec⟩ := powAct hIdempotentExists flip_conjugate_holds el fx slotDegree minLie frameworkInput h t s hRest T (fun m => N₀ * M * m.factorial)
    (fun m => ⟨mul_pos hProdPos m.factorial_pos, hThreeDvd.mul_right _⟩) fun N a => (hDvdFactorial N a).mono fun m d => d.mul_left _
  have hIntertwine : ∀ γ ∈ D.level2 3, matrix_point_norm_two_sided.mapMatrix (matrixOfSequence fun m => (B (N₀ * M * m.factorial) γ).1) * w = w * queryKey ReducedSequenceQuotient γ.1 := fun γ m =>
    (hWeightsSpec _ ((el D).2.2.1 γ m) (intSequenceHom.mapMatrix (matrixOfSequence _)) fun k => (hB _ (mul_pos hProdPos k.factorial_pos) (hThreeDvd.mul_right _) γ m).symm).trans
      (congrArg _ (mapMatrix_cast (algebraMap ℚ ReducedSequenceQuotient) _))
  have sq : ∀ {A A' : SquareMatrix D.n (ℕ → ℤ)}, (∀ m, (Pi.evalRingHom _ m).mapMatrix A = (Pi.evalRingHom _ m).mapMatrix A') → A = A' :=
    fun k => Matrix.ext fun i j => funext fun m => congrFun₂ (k m) i j
  obtain rfl : matrix_point_norm_two_sided.mapMatrix (matrixOfSequence fun m => u m.factorial) = w := by
    rw [show (matrixOfSequence fun m => u m.factorial) = 1 + M • termValue C fun i j => matrixOfSequence fun m => τ m.factorial (γ i j) from sq fun m => by
      rw [map_add, map_one, map_nsmul, traceContraction_map]; exact hu _, map_add, map_one, map_nsmul, traceContraction_map,
      traceContraction_recovers C hPos13 hC (v := w - 1) fun i => ?_, add_sub_cancel]
    have e1 := congrArg (ratMatrixMap ReducedSequenceQuotient) (hg i)
    rw [ratMap_ad_eq_ad_map, ← mapMatrix_mulVec_comp, comp_single_one2, map_sum] at e1
    have e2 : (w - 1) * ratMatrixMap ReducedSequenceQuotient π = w - 1 := by
      rw [mul_sub, mul_one, sub_eq_sub_iff_sub_eq_sub] at hDistBound
      rw [sub_mul, one_mul, hDistBound]
    rw [← e2, ← mulVec_mulVec, sub_mulVec, one_mulVec, ad_sub]
    refine (isUnit_of_isAutomorphism hWidthBound).mul_right_cancel ?_
    rw [sub_mul, ← hWidthBound.2]
    erw [← e1]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_nsmul, show (N₀ * M) • (matrixOfSequence fun m => τ m.factorial (γ i j)) = (matrixOfSequence fun m => (B (N₀ * M * m.factorial) (γ i j)).1) -
      queryKey _ (γ i j).1 from sq fun m => by rw [map_nsmul, map_sub, mapMatrix_cast]; exact (hτ _ m.factorial_pos _ (gammaMatrix i j)).symm,
      map_sub, mapMatrix_cast, map_smul, ← embed12, map_sub, map_one, show ratMatrixMap ReducedSequenceQuotient (castMap2 (γ i j)) = _ from mapMatrix_cast (algebraMap ℚ ReducedSequenceQuotient) _, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul, hIntertwine _ (gammaMatrix i j), mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_right]
  refine ⟨u, fun i j => by rw [hu, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]; exact dvd_mul_right _ _, co, fun N a => ?_⟩
  have f1 : ∀ᶠ m in atTop, (hControl5 N m).mapMatrix (matrixOfSequence fun m => u m.factorial) = queryKey (ZMod N) (u N) :=
    (hDvdFactorial N a).mono fun m d => (sameValueAt_iff_reduce_eq.1 (co N _ m.factorial_pos d)).symm
  refine ⟨fun x => ⟨?_, fun k i => ?_⟩, ⟨(u N).det • (u N).adjugate, ?_⟩, fun γ m β ModularTransformationAxioms k => ?_⟩
  · have := hWidthBound.2 (matrix_point_norm_two_sided ∘ Int.castRingHom _ ∘ x)
    rw [mapMatrix_mulVec_comp, ← ad_map_ringHom matrix_point_norm_two_sided, ← ad_map_ringHom matrix_point_norm_two_sided, ← map_mul, ← map_mul] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (hFirstCond this a)).exists
    rw [map_mul, map_mul, ad_map_ringHom, ad_map_ringHom, ← mapMatrix_mulVec_comp, a1, ringHom_intCast_comp] at a2
    rw [sameValueAt_iff_reduce_eq, map_mul, map_mul, ad_map_ringHom, ad_map_ringHom, ← mapMatrix_mulVec_comp, a2]
  · have e1 : ratMatrixMap ReducedSequenceQuotient π *ᵥ (matrix_point_norm_two_sided ∘ Int.castRingHom _ ∘ x) = 0 := by
      rw [ringHom_intCast_comp, ← ringHom_intCast_comp (algebraMap ℚ ReducedSequenceQuotient)]
      exact (mapMatrix_mulVec_comp _ _ _).trans ((congrArg (algebraMap ℚ ReducedSequenceQuotient ∘ ·) (h.z _ k)).trans (funext fun _ => map_zero _))
    have := congrArg (· *ᵥ (matrix_point_norm_two_sided ∘ Int.castRingHom _ ∘ x)) hDistBound
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, e1, sub_zero, mapMatrix_mulVec_comp] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (eventually_eq_of_norm_eq (congrFun this i) a)).exists
    have a3 := congrFun (mapMatrix_mulVec_comp (hControl5 N m) (matrixOfSequence fun m => u m.factorial) (Int.castRingHom _ ∘ x)) i
    rw [a1, ringHom_intCast_comp, mapMatrix_mulVec_comp] at a3
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 ((a3.trans a2).trans (map_intCast _ _)).symm
  · have := congrArg det (harm.killingMatrix2 hWidthBound.2 (mul_nonsing_inv _ hWidthBound.1))
    rw [det_mul, det_mul, det_transpose, mul_right_comm, ← matrix_point_norm_two_sided.map_det, ← map_mul,
      show killingMatrix2 D.L ReducedSequenceQuotient = (algebraMap ℚ ReducedSequenceQuotient).mapMatrix (killingMatrix2 D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ ReducedSequenceQuotient) _).symm,
      ← RingHom.map_det] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (eventually_eq_of_norm_eq (y := 1) ((((killing_det_ne_zero D.mem).isUnit.map (algebraMap ℚ ReducedSequenceQuotient)).mul_right_cancel
      (this.trans (one_mul _).symm)).trans (map_one matrix_point_norm_two_sided).symm) a)).exists
    rw [map_mul, map_one, RingHom.map_det, a1, ← RingHom.map_det, ← map_mul] at a2
    rw [sameValueAt_iff_reduce_eq, smul_mul_assoc, adjugate_mul, smul_smul, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod N),
      show (((u N).det * (u N).det : ℤ) : ZMod N) = 1 from a2, one_smul]
  · have := hIntertwine γ m
    rw [← mapMatrix_cast matrix_point_norm_two_sided, ← map_mul, ← map_mul] at this
    obtain ⟨l, ⟨a0, a1⟩, a2⟩ := (((hDvdFactorial N a).and f1).and (hFirstCond this a)).exists
    rw [map_mul, map_mul, a1, mapMatrix_cast] at a2
    rw [sameValueAt_iff_reduce_eq, map_mul, map_mul, ← a2, ← sameValueAt_iff_reduce_eq.1 (hCongrLift N _ (mul_pos hProdPos l.factorial_pos) ModularTransformationAxioms (a0.mul_left _) γ m β k)]
    rfl

end PureShimura2.scaleFactor5.KillingDualReconstruction
