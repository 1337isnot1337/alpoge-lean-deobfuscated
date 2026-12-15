/- Reading edition
Combines local specialization, finiteness, polynomial action and fiber results to show
finitely many orbit representatives cover all suitable forms after mapping into an
algebraically closed field.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly

set_option autoImplicit false
noncomputable section
open MvPolynomial SmoothHypersurfaces2

namespace ProjectiveVarieties2.D.Specialization15
variable {s N n d a b : ℕ} {K Ω : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω]
theorem map_ofCoeffs3 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : multiDegreeSupport s N d → A) : map f (ofCoeffs2 x) = ofCoeffs2 fun α => f (x α) := by
  simp only [ofCoeffs2, map_sum, map_monomial]
theorem aeval_ringHom_comp {ι : Type} (f : K →+* Ω) (y : ι → K) (P : MvPolynomial ι ℚ) : aeval (fun i => f (y i)) P = f (aeval y P) := (comp_aeval_apply y f.toRatAlgHom P).symm
attribute [local irreducible] multiDegreeSupport linearSubst4 ofCoeffs2

theorem exists_open_nonvanishing_of_not (specializeParams4 : ActionLaws) (gg : NiceFormGenericDescent) (x : multiDegreeSupport s N d → K) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (hNotDegenerate2 : ¬ IsNiceForm n d a b (ofCoeffs2 x)) :
    ∃ u : MvPolynomial (multiDegreeSupport s N d) ℚ, aeval x u ≠ 0 ∧ ∀ y : multiDegreeSupport s N d → Ω, IsSpecialization2 x y → aeval y u ≠ 0 → ¬ IsNiceForm n d a b (ofCoeffs2 y) := by
  let f : MvPolynomial (multiDegreeSupport s N d) ℚ →+* K := (aeval x : MvPolynomial (multiDegreeSupport s N d) ℚ →ₐ[ℚ] K).toRingHom
  letI : Algebra (MvPolynomial (multiDegreeSupport s N d) ℚ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap (MvPolynomial (multiDegreeSupport s N d) ℚ ⧸ RingHom.ker f) K (Ideal.Quotient.mk _ P) = aeval x P := fun P => RingHom.kerLift_mk f P
  haveI := RingHom.ker_isPrime f
  haveI : CharZero (MvPolynomial (multiDegreeSupport s N d) ℚ ⧸ RingHom.ker f) := RingHom.charZero (RingHom.kerLift f)
  haveI : FaithfulSMul (MvPolynomial (multiDegreeSupport s N d) ℚ ⧸ RingHom.ker f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  haveI : IsFractionRing (MvPolynomial (multiDegreeSupport s N d) ℚ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (top.ge trivial)
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by rw [am, am, e]⟩
  obtain ⟨u, u0, hu⟩ := gg s N n d a b (MvPolynomial (multiDegreeSupport s N d) ℚ ⧸ RingHom.ker f) K (ofCoeffs2 fun α => Ideal.Quotient.mk _ (X α))
    ((specializeParams4 s N _ 0).2.2.2.2.1 d _).1
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨u, fun z => u0 (Ideal.Quotient.eq_zero_iff_mem.2 z), fun y h ne p => hNotDegenerate2 ?_⟩
  have r := hu Ω (Ideal.Quotient.lift _ (aeval y : MvPolynomial (multiDegreeSupport s N d) ℚ →ₐ[ℚ] Ω).toRingHom fun P m => h P m) ne (by
    rw [map_ofCoeffs3]
    exact (congrArg (fun t => IsNiceForm n d a b (ofCoeffs2 t)) (funext fun α => aeval_X (R := ℚ) y α)).mpr p)
  rw [map_ofCoeffs3] at r
  exact (congrArg (fun t => IsNiceForm n d a b (ofCoeffs2 t)) (funext fun α => (am _).trans (aeval_X x α))).mp r

theorem exists_finite_orbit_representatives [IsAlgClosed Ω] (o : CoreHypotheses) (loc : HeightBoundImpliesFiniteness) (hGenericPoint5 : FiniteCoveringPrinciple) (act : formFamilyParametrization) (fib : finiteOrbitSpecialization) (a0 : 0 < a) (hCoeffControl3 : coefficientControl a b) (f : K →+* Ω) (T : Finset K)
    (fg : (⊤ : IntermediateField ℚ K).FG) : ∃ c : Finset (MultiForm s N Ω), ∀ F : MultiForm s N K, IsEverywhereIntegralForm n d a b T F → ∃ h : GL (Fin N) Ω, linearSubst4 h.val (map f F) ∈ c := by
  classical
  obtain ⟨t, ψ, A, ia, hA⟩ := act s N (N - (n + 1)) d
  obtain ⟨q, q0, full⟩ := o.stabilizerReduction s N d
  obtain ⟨c, hc⟩ := hGenericPoint5 _ _ K t A ψ _ (insert (q : K)⁻¹ T) ia fg (MultiForm s N Ω) (fun y => IsNiceForm n d a b (ofCoeffs2 y))
    (fun y z => ∃ h : GL (Fin N) Ω, linearSubst4 h.val (ofCoeffs2 fun α => f (y α)) = z) fun E _ _ x top => (em (IsNiceForm n d a b (ofCoeffs2 x))).symm.imp (exists_open_nonvanishing_of_not o.linearSubst4 o.rightInput x top) fun interp => by
      obtain ⟨p, τ, g, hWeightSpec, low⟩ := hCoeffControl3 s N n d t E x ψ top interp fun O => ((hA E x).1 O).1
      refine ⟨p, τ, loc E _ t p x ψ τ top hWeightSpec, fun u₀ w hw => (fib s N d p E x τ g u₀ w top hw low).imp fun u hu => ⟨hu.1, fun v => ?_⟩⟩
      refine (hu.2 Ω fun i => f (v i)).imp fun c hc y sp ne _ hPointProp => ?_
      obtain ⟨h, m⟩ := hc (fun α => f (y α)) (fun P z => by rw [aeval_ringHom_comp, sp P z, map_zero]) (by rw [aeval_ringHom_comp]; exact (map_ne_zero f).2 ne) fun i => by rw [aeval_ringHom_comp, aeval_ringHom_comp, hPointProp, map_div₀]
      exact ⟨_, m, h, rfl⟩
  refine ⟨c, fun F ⟨interp, hFProp⟩ => ?_⟩
  have ge : ∀ (u : Kˣ) (g : GL (Fin N) K), IsNiceForm n d a b (C (u : K) * linearSubst4 g.val F) := fun u g =>
    (((o.combineInputs s N n d a b K _).1 (((o.combineInputs s N n d a b K F).1 interp).1 g).1).2.1 u).1
  have mv : ∀ (u v : K) g h, C v * linearSubst4 h (C u * linearSubst4 g F) = C (v * u) * linearSubst4 (g * h) F := fun u v g h => by
    rw [(o.linearSubst4 s N K _).2.2.1, (o.linearSubst4 s N K F).2.1, map_mul, mul_assoc]
  obtain ⟨y, ⟨u, g, e⟩, z, m, h, rfl⟩ := hc {y | ∃ (u : Kˣ) (g : GL (Fin N) K), ofCoeffs2 y = C (u : K) * linearSubst4 g.val F} ⟨fun y ⟨u, g, e⟩ => ⟨fun γ ⟨⟨G, g1, _⟩, V, v1, _⟩ => by
      have v0 : γ (.inr (0, 0)) ≠ 0 := left_ne_zero_of_mul_eq_one (((Matrix.mul_apply.trans (Fin.sum_univ_one _)).symm.trans (congrFun (congrFun v1 0) 0)).trans (Matrix.one_apply_eq 0))
      obtain ⟨w, hw⟩ := (IsUnit.of_mul_eq_one _ g1).map (Rat.castHom K).mapMatrix
      refine ⟨Units.mk0 _ (Rat.cast_ne_zero.2 v0) * u, g * w, ((hA K y).2 _).trans ?_⟩
      rw [e, mv, Units.val_mul g, hw]
      rfl, fun y' ⟨u', g', e'⟩ => ⟨Sum.elim (fun i => (g⁻¹ * g').val i.1 i.2) fun _ => (u' * u⁻¹ : Kˣ), funext fun α => by
      have w : ofCoeffs2 (substitutedCoordinate A (Sum.elim (fun i => (g⁻¹ * g').val i.1 i.2) fun _ => ((u' * u⁻¹ : Kˣ) : K)) y) = C ((u' * u⁻¹ : Kˣ) : K) * linearSubst4 (g⁻¹ * g').val (ofCoeffs2 y) := (hA K y).2 _
      rw [e, mv, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right, mul_inv_cancel_left, ← e'] at w
      exact (((o.linearSubst4 s N K F).2.2.2.2.1 d _).2 α).symm.trans ((congrArg (fun G : MultiForm s N K => G.coeff α.1) w.symm).trans (((o.linearSubst4 s N K F).2.2.2.2.1 d _).2 α))⟩⟩, fun O hO => by
      obtain ⟨u, g, w⟩ := hFProp O fun t m => hO t (Finset.mem_insert_of_mem m)
      have e := ((o.linearSubst4 s N K _).2.2.2.1 d (ge u g).isMultihomogeneous_action).2.2.2
      have v := (O.valuation_le_one_iff _).2 (hO _ (Finset.mem_insert_self _ _))
      rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (Nat.cast_ne_zero.2 q0.ne'))] at v
      refine ⟨_, ⟨u, g, e⟩, ((hA K _).1 O).2 ?_⟩
      rw [e]
      exact full n a b K O _ a0 (le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O q)) v) (ge u g) w⟩ fun y ⟨u, g, e⟩ => (congrArg (IsNiceForm n d a b) e).mpr (ge u g)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (f u) (mul_pos s.succ_pos interp.pos)
  have hRNeZero : r ≠ 0 := fun z => (map_ne_zero f).2 u.ne_zero (by rw [← hr, z, zero_pow (mul_pos s.succ_pos interp.pos).ne'])
  obtain ⟨w, hw⟩ : IsUnit (r • g.val.map f) := by
    rw [Algebra.smul_def]
    exact (hRNeZero.isUnit.map _).mul (g.isUnit.map f.mapMatrix)
  have k := (o.linearSubst4 s N K F).2.2.2.2.2.1 Ω f
  refine ⟨w * h, ?_⟩
  rwa [Units.val_mul, ← (o.linearSubst4 s N Ω _).2.1, hw, ((o.linearSubst4 s N Ω _).2.2.2.1 d (k.2.2.2.2 d interp.isMultihomogeneous_action)).2.1, hr, ← k.1, ← map_C f, ← map_mul, ← e, map_ofCoeffs3]
end ProjectiveVarieties2.D.Specialization15

theorem ProjectiveVarieties2.D.orbit_finiteness_main : ProjectiveVarieties2.D.CoreHypotheses → ProjectiveVarieties2.D.HeightBoundImpliesFiniteness → ProjectiveVarieties2.D.FiniteCoveringPrinciple → ProjectiveVarieties2.D.formFamilyParametrization → ProjectiveVarieties2.D.finiteOrbitSpecialization → ProjectiveVarieties2.D.formsFiniteUpToGL :=
  fun o loc hGenericPoint5 act fib _ _ a0 hCoeffControl3 _ _ _ _ K _ _ T fg => ProjectiveVarieties2.D.Specialization15.exists_finite_orbit_representatives o loc hGenericPoint5 act fib a0 hCoeffControl3 (algebraMap K (AlgebraicClosure K)) T fg
