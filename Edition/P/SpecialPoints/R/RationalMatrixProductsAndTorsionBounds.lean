/- Reading edition
Bounds products of lists of rational matrices and combines coordinate, torsion and
integral scaling estimates to obtain a uniform conclusion for the scheme.
-/

import P.SpecialPoints.E.EffectiveOrbitVanishingBound
import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.SpecialPoints.M.MatrixWordSpanningWithDenominators
import P.PureShimura.C.CayleyChartsOnPeriodDomain
import P.PureShimura.G.GoodPrimeEventualityAndCongruenceDegrees
import P.PureShimura.E.EigenvalueValuationsOfConjugators

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M.OrbitVanishing
open PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius Matrix PureShimuraBounds2.K PureShimuraBounds2.AlgebraicHeight PureShimura2.hwLe.natSmulCancels
open normProduct (IsBoundedIsogeny DiagonalTorsion queryKey translateWitt)
open scoped Classical

theorem reducedFourVertexData_prod {s : Sc} {n b i : ℕ} (w : List (SquareMatrix n ℚ)) (h : ∀ α ∈ w, ReducedFourVertexData b α) [K.levelPowerOperator s n i] [K.levelPowerOperator s b i] [K.levelPowerOperator s w.length i] : ReducedFourVertexData (s.affineLineGrading (i + 7)) w.prod := by
  let A : SquareMatrix n ℚ → SquareMatrix n ℤ := fun α => if ReducedFourVertexData b α then of fun x y => ((b.factorial : ℚ) * α x y).num else 0
  have a : ∀ α, ReducedFourVertexData b α → queryKey (A α) = (b.factorial : ℚ) • α := fun α u => Matrix.ext fun x y => by
    simp only [A, if_pos u]
    exact Rat.coe_int_num_of_den_eq_one (factorial_mul_den_eq_one (u x y))
  have c := W.abs_matrix_list_prod_entry_le (A := A) (H := b.factorial * (b + 1)) (fun α x y => by
    by_cases u : ReducedFourVertexData b α
    · have e : (A α x y : ℚ) = b.factorial * α x y := congrFun (congrFun (a α u) x) y
      have := (everyAtom.algebraic_height_properties b _ (rat_cast_complex (u x y))).1
      rw [Complex.norm_ratCast] at this
      have : |α x y| ≤ b + 1 := by exact_mod_cast this
      have : |(A α x y : ℚ)| ≤ b.factorial * (b + 1) := by rw [e, abs_mul, Nat.abs_cast]; gcongr
      exact_mod_cast this
    · simp only [A, if_neg u]
      exact abs_zero.trans_le (by positivity)) w
  have e : ∀ w : List (SquareMatrix n ℚ), (∀ α ∈ w, ReducedFourVertexData b α) → queryKey (w.map A).prod = ((b.factorial ^ w.length : ℕ) : ℚ) • w.prod := fun w h => by
    induction w with
    | nil => simpa using castMatrix_one3
    | cons α w k =>
      rw [List.map_cons, List.prod_cons, List.prod_cons, intMatrixToRat_mul, a α (h α List.mem_cons_self), k fun β u => h β (List.mem_cons_of_mem _ u),
        smul_mul_smul_comm, List.length_cons, pow_succ', Nat.cast_mul]
  intro x y
  have q : w.prod x y = ((w.map A).prod x y : ℚ) * (((b.factorial ^ w.length : ℕ) : ℤ) : ℚ)⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ (by positivity)).2 ((mul_comm _ _).trans (congrFun (congrFun (e w h) x) y).symm)
  have t := K.P.eq_zero_of_zsmul_eq_zero (k := 2) (s.exists_model_with_given_periods (i + 6))
  rw [q]
  refine alg_bound_mono (bounded_mul6 (of_int_cast_abs_le ((c x y).trans ?_) (by omega)) (bounded_inv (of_int_cast_abs_le ?_ (by omega))) t) (s.intStep _ 4)
  · exact_mod_cast K.le_affineLineGrading_of_le s ((n * (b.factorial * (b + 1)) + 1) ^ w.length) (i + 6)
  · exact (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (K.le_affineLineGrading_of_le s _ (i + 6)))

theorem combine_coordinate_and_torsion_bounds (hCombined3 : LinearGroup.IntegralScalingHeightBound) (progression2 : Lattice3.BoundedWeightEigenbasis) (down2 : HolomorphicOrbitIdentity) {F : ℕ → ℕ} {S : Scheme2} (G : MonotoneWithAckermannLowerBound F) (ch : OrbitVanishingBound F) (hEqOn : DomainModelTransitionAndLift F S) (fieldInput2 : UnramifiedAndSplitPrimeBound F) (tor : ConditionalRationalTorsionBound F)
    (hTorsion10 : RepSubgroupConjAndIndex F) (exists_theta_specialSet : PrimeSimilitudeHeightBound F) (gatherAt : AdaptedPolynomialBasis F) : CentralizerOrbitVanishing (hxPolar F) S := by
  intro D M T o m R z 𝔱 ρ hRho
  obtain ⟨sd, -, lv, ms, -⟩ := z.sz
  have B := sd.1
  have := G.selectCoordinateBlock B
  have nR : D.n ≤ R := sd.2.1.1
  obtain ⟨x, hXMem, xs⟩ := (hEqOn R T D D o 1 M m z).2 _ (progression2 D _ 𝔱 hRho.1.1).1 sd.2.2
  rw [rational_action_one] at hXMem
  refine ⟨x, hXMem, HasBoundedAlgCoords.up xs (G.hMax2 1), fun d hD f fx dg h => ?_⟩
  obtain ⟨r, w, hr, -, hWitnessCondition, t, u⟩ := UnramifiedAndSplitPrimeBound.ex fieldInput2 (splitData_and (tor D _ 𝔱 M R (upperThreshold.exists_model_with_given_periods hRho sd) lv.1 lv.2.2) (splitData_of_large_primes (hTorsion10 D 𝔱 ρ M R sd hRho lv))) (F R)
  choose δ t using fun σ => t _ (keyEstimate.X.gateVarIndex_middle ρ σ)
  replace u : ∀ σ, δ σ ∈ ρ.H w.V r M σ := fun σ => by
    simpa using (u σ).2 w.lt 1 1 1 (δ σ) (Nat.coprime_one_left r) (admissible_one2 one_pos) (mul_one 1) (.one_left _) (by simpa using t σ)
  have level2 : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D.level2 M, o.mat g = queryKey γ.1 := fun g => by simpa using z.is.level2 g
  have hMatInvMul : ∀ g, o.mat g⁻¹ * o.mat g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  let E := {g | Commute (o.mat g) (queryKey ρ.ω) ∧ ReducedFourVertexData (F (F (F (F R)))) (o.mat g) ∧ ReducedFourVertexData (F (F (F (F R)))) (o.mat g⁻¹)}
  have e1 : ∀ g, Commute (o.mat g) (queryKey ρ.ω) → ReducedFourVertexData (F (F (F R))) (o.mat g) → g ∈ E := fun g c q =>
    ⟨c, matrix_bounded_mono q, G.bounded_inverse_entries q (hMatInvMul g) ((Fintype.card_fin _).trans_le (by omega))⟩
  have e2 : ∀ γ ∈ D.level2 M, CellAssignment (F R) γ → ∀ g, o.mat g = queryKey γ.1 → g ∈ E ∩ m.Γ := fun γ a c g e => ⟨e1 g (e ▸ (intMatrixToRat_mul ..).symm.trans
    ((congrArg queryKey (commute_of_mem_principalCongruence hCombined3 lv.2.1 a ρ.lieCenter.2.1)).trans (intMatrixToRat_mul ..))) (e ▸ matrix_bounded_mono fun i j => of_int_cast_abs_le (c i j).1 (by omega)), (level2 g).2 ⟨γ, a, e⟩⟩
  have l : m.Γ ≤ .closure (E ∩ m.Γ) := fun g a => by
    obtain ⟨γ, a, e⟩ := (level2 g).1 a
    obtain ⟨g', a', e'⟩ : ∃ g' ∈ Subgroup.closure (E ∩ m.Γ), o.mat g' = queryKey γ.1 := by
      have := ((gatherAt D R sd).2.2 M lv.1 lv.2.2).1 a
      clear a e
      induction this using Subgroup.closure_induction with
      | mem γ a => exact ((o.inj.2 _).2 ⟨1, ModPFrobenius.P.congruence_mem_degree_one a.1⟩).imp fun g e => ⟨Subgroup.subset_closure (e2 γ a.1 a.2 g e), e⟩
      | one => exact ⟨1, one_mem _, (map_one _).trans castMatrix_one3.symm⟩
      | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun c q => ⟨_, mul_mem p.1 q.1, by rw [map_mul, p.2, q.2, ← intMatrixToRat_mul]; rfl⟩
      | inv γ _ p => exact p.elim fun a p => ⟨_, inv_mem p.1, left_inv_eq_right_inv (p.2 ▸ hMatInvMul a) (by rw [← intMatrixToRat_mul, γ.mul_inv, castMatrix_one3])⟩
    exact o.inj.1 (e'.trans e.symm) ▸ a'
  have z' := Support2.up z (R' := F (F (F (F R))))
  have k := ch T m (F (F (F (F (F R))))) (FrobeniusNorm.up ms.1) E x (HasBoundedAlgCoords.embed2 xs) (e2 1 (one_mem _) (fun i j => by
      simp only [inv_one, Units.val_one, one_apply, and_self]; split_ifs <;> simp; omega) 1 ((map_one _).trans castMatrix_one3.symm)).1
    (fun g a => ⟨⟨(Commute.units_inv_left (u := o.mat.toHomUnits g) a.1 :), a.2.2, (inv_inv g).symm ▸ a.2.1⟩,
      (hEqOn _ T D D o 1 M m z').1 D 1 M m g _ z' a.2.1 (by simp)⟩) l d (by omega) f fx dg fun w a c => h _ (by
      have : K.levelPowerOperator (scaleOfGrowthBound G B) D.n 6 := ⟨nR.trans ((scaleOfGrowthBound G B).up (i := 0))⟩
      have : K.levelPowerOperator (scaleOfGrowthBound G B) (F (F (F (F R)))) 6 := ⟨(scaleOfGrowthBound G B).up (i := 4)⟩
      have : K.levelPowerOperator (scaleOfGrowthBound G B) (w.map o.mat).length 6 := ⟨(List.length_map _).trans_le a⟩
      rw [map_list_prod]
      exact matrix_bounded_mono (reducedFourVertexData_prod (s := scaleOfGrowthBound G B) _ (List.forall_mem_map.2 fun g e => (c g e).2.1)) (G.hMax2 13)) (by
      rw [map_list_prod]
      exact Commute.list_prod_left _ _ (List.forall_mem_map.2 fun g e => (c g e).1))
  have v : ∀ y, T.ev y f = 0 ↔ T.ev (o.sec (o.pr y)) f = 0 := fun y => by
    obtain ⟨s, e⟩ := CayleyParametrization.exists_scalar_eq_section o y
    conv_lhs => rw [e, CayleyParametrization.degree4 dg, mul_eq_zero, or_iff_right (pow_ne_zero _ s.ne_zero)]
  refine eq_zero_of_ev fun y => (v y).2 (down2 D 𝔱 ρ M r w δ _ hRho.1 lv.1 lv.2.1 hr t (CayleyParametrization.holomorphic_eval_of_homogeneous o dg) (fun τ a γ c => ?_) _ (CayleyParametrization.projection_mem_domain o y))
  obtain ⟨g, a', rfl⟩ : ∃ g ∈ Subgroup.closure E, o.mat g = τ := by
    induction a using Submonoid.closure_induction with
    | mem _ a =>
      obtain ⟨σ, rfl⟩ := a
      obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨r, (u σ).1⟩
      refine ⟨g, Subgroup.subset_closure (e1 g ?_ ?_), e⟩ <;> rw [e]
      exacts [(u σ).2.2.1, exists_theta_specialSet D _ 𝔱 (F (F R)) r w M _ _ (AdmissibleData3.up (upperThreshold.exists_model_with_given_periods hRho sd)) hr hWitnessCondition (u σ).1 (t σ)]
    | one => exact ⟨1, one_mem _, map_one _⟩
    | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun c q => ⟨_, mul_mem p.1 q.1, by rw [map_mul, p.2, q.2]⟩
  obtain ⟨g', e⟩ := (o.inj.2 _).2 ⟨1, ModPFrobenius.P.congruence_mem_degree_one c⟩
  have := (v _).1 (k _ (mul_mem a' (Subgroup.closure_mono Set.inter_subset_left (l ((level2 g').2 ⟨γ, c, e⟩)))))
  rwa [mul_smul, o.eqv, o.eqv, hXMem, e, translateWitt_eq_arithmeticAction] at this

end PureShimuraBounds2.M.OrbitVanishing
