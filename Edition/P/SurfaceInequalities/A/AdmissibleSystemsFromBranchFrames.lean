/- Reading edition
Establishes symmetry of local rings under the branch involution, valuations of generators
and weighted parameters, and uses them to build admissible section systems from frame
data.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

namespace AdmissibleExtensionBuild

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem valuation_le_on_span {W : Type} [AddCommGroup W] [Module F W] {V : ValuationSubring F} (φ : W →ₗ[F] F)
    (c : V.ValueGroup) {T : Set W} (hT : ∀ g ∈ T, V.valuation (φ g) ≤ c) {g : W}
    (hg : g ∈ Submodule.span V T) : V.valuation (φ g) ≤ c := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (V.valuation.map_add _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    have : a • x = (a : F) • x := rfl
    rw [this, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one a)).trans hx

omit [Algebra L Ω] in
theorem local_ring_swap_eq {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (β : S.ComponentPlace) : M.CoordPolynomial (S.other4 β) = M.CoordPolynomial β := by
  ext a
  simp only [GaussianRayAgreement.CoordPolynomial, GaussianRayAgreement.Over, S.mapEq]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem mem_int_image_iff {S : NodalConfiguration L} {β : S.ComponentPlace} : β ∈ S.nodeSupport2 ↔ S.other4 β ≠ β := by
  simp [NodalConfiguration.nodeSupport2]

theorem swap_mem_branches_iff {S : NodalConfiguration L} {β : S.ComponentPlace} : S.other4 β ∈ S.nodeSupport2 ↔ β ∈ S.nodeSupport2 := by
  rw [mem_int_image_iff, mem_int_image_iff, S.mapEq, ne_comm]

theorem valuation_algebraMap_eq_one3 {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {c : Ω} (hc : c ≠ 0) :
    V.valuation (algebraMap Ω F c) = 1 := by
  have h0 : algebraMap Ω F c ≠ 0 := by simpa using hc
  refine le_antisymm ((V.valuation_le_one_iff _).2 (hV c)) ?_
  rw [← map_one V.valuation, valuation_le_iff_div_mem5 V h0, one_div, ← map_inv₀]
  exact hV _

theorem exists_branch_dominated [IsCurveFunctionField Ω F] (k : GaloisBasis) (projectiveIndex : ProjectiveLineToolkit) {t : Ω} (hB : FunctionFieldBase L t) {X : Frame Ω F} {b : NormalizedPlace L t}
    {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} (pre : IsPreModel b.1 M) (V : ValuationSubring F) (hV : ∀ a, algebraMap Ω F a ∈ V) :
    ∃ β, (∀ a ∈ M.CoordPolynomial β, a ∈ V) ∧ (V = ⊤ ∨ ∃ y : Place5 Ω F, y.R = V ∧ M.sp y = β) := by
  rcases eq_top_or_place_of_const_mem (Ω := Ω) hV with rfl | ⟨y, rfl⟩
  · obtain ⟨y⟩ := @Infinite.nonempty _ (k.saturated_of_lift_base.liftExt Ω F)
    exact ⟨M.sp y, fun a _ => ValuationSubring.mem_top a, .inl rfl⟩
  · exact ⟨M.sp y, fun a ha => (((projectiveIndex.rings L Ω F t hB X b S M pre).1 y).2.2.2 _ (.inl rfl) a ha).2,
      .inr ⟨y, rfl, rfl⟩⟩

theorem valuation_generator_eq_gen_pow [IsCurveFunctionField Ω F] (k : GaloisBasis) (projectiveIndex : ProjectiveLineToolkit) {t : Ω} (hB : FunctionFieldBase L t) {X : Frame Ω F} {b : NormalizedPlace L t}
    {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} (pre : IsPreModel b.1 M) {n : ℕ} {G : S.ComponentPlace → F} (hG : CompatibleLocalGenerators M G)
    (poleDivisor : negativeWeightDivisor M G = n • X.K) {V : ValuationSubring F} {β : S.ComponentPlace}
    (hc : V = ⊤ ∨ ∃ y : Place5 Ω F, y.R = V ∧ M.sp y = β) :
    V.valuation (G β) = V.valuation ((M.gen X β)⁻¹ ^ n) := by
  obtain ⟨hK, hGenProp, -⟩ := (projectiveIndex.invertible2 L Ω F t hB X b S M pre).1
  have hg0 : M.gen X β ≠ 0 := by simpa using hK.ne β
  have hGenInvPowNe : (M.gen X β)⁻¹ ^ n ≠ 0 := pow_ne_zero _ (inv_ne_zero hg0)
  rcases hc with rfl | ⟨y, rfl, rfl⟩
  · exact le_antisymm ((valuation_le_iff_div_mem5 _ hGenInvPowNe).2 (ValuationSubring.mem_top _)) ((valuation_le_iff_div_mem5 _ (hG.ne _)).2 (ValuationSubring.mem_top _))
  · have hValMulInt := ((projectiveIndex.mul L Ω F t hB X b S M pre).2 _ hK).1 (n : ℤ)
    have h1 := (projectiveIndex.one L Ω F t hB X b S M pre G hG).1 y (M.sp y) (.inl rfl)
    have h2 := (projectiveIndex.one L Ω F t hB X b S M pre _ hValMulInt.1).1 y (M.sp y) (.inl rfl)
    rw [poleDivisor] at h1
    rw [hValMulInt.2.1, hGenProp] at h2
    have e : y.order3 (G (M.sp y)) = y.order3 ((M.gen X (M.sp y))⁻¹ ^ n) := by
      simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul] at h1 h2
      linarith
    exact le_antisymm ((place_valuation_le_iff_order k.saturated_of_lift_base y hGenInvPowNe).2 (.inr e.ge)) ((place_valuation_le_iff_order k.saturated_of_lift_base y (hG.ne _)).2 (.inr e.le))

theorem weighted_param_mem {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} {P : Finset S.ComponentPlace}
    (hP : FreeSplitConfiguration X b M P) {V : ValuationSubring F} {β : S.ComponentPlace} (hO : ∀ a ∈ M.CoordPolynomial β, a ∈ V) (β' : S.ComponentPlace)
    (hβ' : β' = β ∨ β' = S.other4 β) : selectedParameter M P β' ∈ V := by
  unfold selectedParameter
  split_ifs
  · apply hO
    rcases hβ' with rfl | rfl
    · exact (hP.model.par _).1
    · rw [← local_ring_swap_eq]; exact (hP.model.par _).1
  · exact V.one_mem

theorem valuation_weighted_param_eq_one {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} {P : Finset S.ComponentPlace}
    (hP : FreeSplitConfiguration X b M P) {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {β : S.ComponentPlace}
    (hO : ∀ a ∈ M.CoordPolynomial β, a ∈ V) : V.valuation (selectedParameter M P β) = 1 := by
  unfold selectedParameter
  split_ifs with h
  · have hn : β ∈ S.nodeSupport2 := by
      rcases h with h | h
      · exact hP.sub h
      · exact swap_mem_branches_iff.1 (hP.sub h)
    obtain ⟨c, hc, -, e⟩ := (hP.model.par β).2.2 hn
    have h1 : V.valuation (M.par β) ≤ 1 := (V.valuation_le_one_iff _).2 (hO _ (hP.model.par β).1)
    have h2 : V.valuation (M.par (S.other4 β)) ≤ 1 :=
      (V.valuation_le_one_iff _).2 (hO _ (by rw [← local_ring_swap_eq]; exact (hP.model.par _).1))
    refine le_antisymm h1 ?_
    calc (1 : V.ValueGroup) = V.valuation (M.par β * M.par (S.other4 β)) := by rw [e, valuation_algebraMap_eq_one3 hV hc]
      _ ≤ V.valuation (M.par β) := by rw [map_mul]; exact mul_le_of_le_one_right' h2
  · exact map_one _

theorem valuation_gen_swap_eq [IsCurveFunctionField Ω F] (k : GaloisBasis) {t : Ω} (hB : FunctionFieldBase L t) {X : Frame Ω F} {b : NormalizedPlace L t} {S : NodalConfiguration L}
    {M : GaussianRayAgreement Ω F S} (pre : IsPreModel b.1 M) (V : ValuationSubring F) (β : S.ComponentPlace) :
    V.valuation (M.gen X (S.other4 β)) = V.valuation (M.gen X β) := by
  by_cases hn : β ∈ S.nodeSupport2
  · rw [(k.model.jetData L Ω F t hB X b S M pre β hn).1, Valuation.map_neg]
  · rw [mem_int_image_iff, not_not] at hn
    rw [hn]

theorem twisted_coord_mul_sub_mem [IsCurveFunctionField Ω F] (k : GaloisBasis) (projectiveIndex : ProjectiveLineToolkit) {t : Ω} (hB : FunctionFieldBase L t) {E : Ext Ω F ρ r} {b : NormalizedPlace L t}
    {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} {P : Finset S.ComponentPlace} (hP : FreeSplitConfiguration E.X b.1 M P) {io : S.ComponentPlace → Fin ρ}
    {f : Fin ρ → F} {lam : S.ComponentPlace → Fin ρ → F} (hF : CompatibleLocalApproximations E M P io f lam) {V : ValuationSubring F} {β : S.ComponentPlace}
    (hc : V = ⊤ ∨ ∃ y : Place5 Ω F, y.R = V ∧ M.sp y = β) (β' : S.ComponentPlace) (hβ' : β' = β ∨ β' = S.other4 β)
    (j : Fin ρ) : selectedParameter M P β' / M.gen E.X β' * (lam β' j - E.localCorrection2 V j) ∈ V := by
  rcases hc with rfl | ⟨y, rfl, rfl⟩
  · exact ValuationSubring.mem_top _
  · have hO : M.Over y β' := by
      rcases hβ' with rfl | rfl
      · exact .inl rfl
      · exact .inr (S.mapEq _).symm
    have h1 : (E.localCorrection2 y.R j - lam β' j) / M.gen E.X β' ∈ y.R := (k.saturated_of_lift_base.hMemIff Ω F y _).2 (hF.reg β' y hO j)
    have h2 : selectedParameter M P β' ∈ y.R := by
      unfold selectedParameter
      split_ifs
      · exact (((projectiveIndex.rings L Ω F t hB E.X b S M hP.model.pre).1 y).2.2.2 β' hO _ (hP.model.par β').1).2
      · exact y.R.one_mem
    have e : selectedParameter M P β' / M.gen E.X β' * (lam β' j - E.localCorrection2 y.R j) =
        selectedParameter M P β' * -((E.localCorrection2 y.R j - lam β' j) / M.gen E.X β') := by ring
    rw [e]
    exact mul_mem h2 (neg_mem h1)

theorem isAdmissibleExtension_of_frames [IsCurveFunctionField Ω F] (k : GaloisBasis) (projectiveIndex : ProjectiveLineToolkit) (divisorBalance : DerivationDivisorBalance) {t : Ω} (hB : FunctionFieldBase L t) (hg : 2 ≤ genus2 Ω F)
    {E : Ext Ω F ρ r} (hcan : IsDerivationDivisor L t E.X E.l E.k) {b : NormalizedPlace L t} {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S}
    {P : Finset S.ComponentPlace} (hP : FreeSplitConfiguration E.X b.1 M P) {io : S.ComponentPlace → Fin ρ} {f : Fin ρ → F} {lam : S.ComponentPlace → Fin ρ → F}
    {n : ℕ} {G : S.ComponentPlace → F} {τ : Ω} {d : Finset (GeneratorDatum Ω F ρ)} (hF : CompatibleLocalApproximations E M P io f lam)
    (hG : CanonicalGeneratorDegreeBounds E.X M n G) (hExprBound : LocalGeneratorSystem E.X M P τ lam G d) : PreservesConstantsAndValuation E n d := by
  have pre := hP.model.pre
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, -⟩ : ∃ i ∈ d, i.e = 0 := by
      have : (0 : Fin ρ → Ω) ∈ (hNegS d : Set (Fin ρ → Ω)) := by rw [hExprBound.normalizedCoords.2]; exact Set.mem_insert _ _
      simpa [hNegS] using this
    exact ⟨i, hi, by rw [hExprBound.normalizedCoords.1 i hi]; exact one_ne_zero⟩
  · rw [eq_top_iff, hExprBound.normalizedCoords.2, ← (Pi.basisFun Ω (Fin ρ)).span_eq]
    refine Submodule.span_mono (Set.range_subset_iff.2 fun j => Set.mem_insert_of_mem _ ⟨j, ?_⟩)
    simp
  obtain ⟨β, hO, hc⟩ := exists_branch_dominated (X := E.X) k projectiveIndex hB pre V hV
  have hSizeEq : supScalarValuation d V = V.valuation (G β) := hExprBound.size β V hO
  have hSpecBound := divisorBalance L Ω F t hB hg E.X E.l E.k hcan b S M P hP β V hO
  rw [max_eq_left ((V.valuation_le_one_iff _).2 (hV t)), one_pow] at hSpecBound
  have hl : E.l.sup V.valuation = V.valuation (M.gen E.X β)⁻¹ ^ 3 := by
    rw [map_inv₀, inv_pow]
    exact eq_inv_of_mul_eq_one_left hSpecBound
  have hValPowEq : V.valuation (G β) = V.valuation (M.gen E.X β)⁻¹ ^ n := by
    rw [← map_pow]; exact valuation_generator_eq_gen_pow k projectiveIndex hB pre hG.coneGenerators hG.poleDivisor hc
  have hSpanG := hExprBound.span β V hO
  have hGenMemSpan : ∀ i ∈ d, i.g ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {branchGenerator E.X M P lam β, branchGenerator E.X M P lam (S.other4 β)})) := fun i hi => by
    rw [← hSpanG]
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  have hx1 := valuation_weighted_param_eq_one hP hV hO
  have hxo : V.valuation (selectedParameter M P (S.other4 β)) ≤ 1 := (V.valuation_le_one_iff _).2 (weighted_param_mem hP hO _ (.inr rfl))
  have hLocalBound := valuation_gen_swap_eq (X := E.X) k hB pre V β
  have hsg : supSecondValuation d V = V.valuation (G β) * V.valuation (M.gen E.X β)⁻¹ := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      refine valuation_le_on_span (LinearMap.snd F _ F) _ ?_ (hGenMemSpan i hi)
      rintro _ ⟨g, hg', rfl⟩
      rcases hg' with ⟨j, rfl⟩ | hg'
      · simp
      · rcases hg' with rfl | rfl
        · simp [branchGenerator, hx1]
        · simp only [branchGenerator, LinearMap.snd_apply, Prod.smul_snd, smul_eq_mul, mul_one, map_mul, map_div₀, map_inv₀]
          rw [hLocalBound, div_eq_mul_inv]
          exact mul_le_mul' le_rfl (mul_le_of_le_one_left' hxo)
    · have hu : G β • branchGenerator E.X M P lam β ∈ unitSubmodule (auxiliaryImage d) V := by
        rw [hSpanG]; exact Submodule.subset_span ⟨_, Or.inr (Set.mem_insert _ _), rfl⟩
      have := valuation_le_on_span (LinearMap.snd F _ F) (supSecondValuation d V) ?_ hu
      · simpa [branchGenerator, hx1] using this
      · intro g hg
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
        exact Finset.le_sup (f := fun i => V.valuation i.g.2) hi
  refine ⟨?_, ?_, ?_⟩
  · rw [hSizeEq, hValPowEq, hl, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · rw [hsg, hValPowEq, hl, ← pow_succ, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · intro i hi j
    rw [hSizeEq]
    let φ : SubFamily F ρ →ₗ[F] F := (LinearMap.proj (R := F) (φ := fun _ : Fin ρ => F) j).comp (LinearMap.fst F _ F) - E.localCorrection2 V j • LinearMap.snd F _ F
    have hφ : ∀ g : SubFamily F ρ, φ g = g.1 j - g.2 * E.localCorrection2 V j := fun g => by simp [φ, mul_comm]
    rw [← hφ]
    refine valuation_le_on_span φ _ ?_ (hGenMemSpan i hi)
    rintro _ ⟨g, hg', rfl⟩
    rw [hφ]
    rcases hg' with ⟨j', rfl⟩ | hg'
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_zero, zero_mul, sub_zero, map_mul]
      refine mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 ?_)
      rw [Pi.single_apply]
      split_ifs
      · exact V.one_mem
      · exact V.zero_mem
    · have key : ∀ β', (β' = β ∨ β' = S.other4 β) → V.valuation ((G β • branchGenerator E.X M P lam β').1 j -
          (G β • branchGenerator E.X M P lam β').2 * E.localCorrection2 V j) ≤ V.valuation (G β) := fun β' hβ' => by
        have e : (G β • branchGenerator E.X M P lam β').1 j - (G β • branchGenerator E.X M P lam β').2 * E.localCorrection2 V j =
            G β * (selectedParameter M P β' / M.gen E.X β' * (lam β' j - E.localCorrection2 V j)) := by
          simp only [branchGenerator, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
          ring
        rw [e, map_mul]
        exact mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (twisted_coord_mul_sub_mem k projectiveIndex hB hP hF hc β' hβ' j))
      rcases hg' with rfl | rfl
      · exact key _ (.inl rfl)
      · exact key _ (.inr rfl)

end AdmissibleExtensionBuild

theorem admissible_extension_holds : AdmissibleExtensionStep := by
  intro k projectiveIndex divisorBalance L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hL hExprBound
  exact AdmissibleExtensionBuild.isAdmissibleExtension_of_frames k projectiveIndex divisorBalance hB hg hE.can hP hF hG hExprBound

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
