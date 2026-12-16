/- Reading edition
Shows the low-rank ring property survives automorphic images, congruence translates and
joins with base rings, then combines these steps into a witness subring containing
translated data.
-/

import P.PureShimura.E.EtaleLevelFixedSubrings

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.pointAtSix
open Matrix MvPolynomial NumberField PureShimura2.normProduct CompatibleTransport
open Subring (inclusion closure)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {y y' : Vec2 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : SquareMatrix D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → SquareMatrix D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : Place2 p} {H : Transfer4.WeightedLieData s.N l}
variable (A : W.FieldOfDefinition H N)
include A
theorem boundedHomInputs_iff_etale (etale_coordinate_ring_properties : EtaleCoordinateProperties) {R : Type} [CommRing R] (φ : W.S j →+* R) : IsEtaleCoordinates (φ ∘ (W.P j).t) ↔ φ.Etale :=
  ((etale_coordinate_ring_properties _ _ _ (A.intervalProjection2 j).1).2.2.2.1 R φ).1
theorem exists_groupAction_of_mem {γ : IntGL D.n} (m : γ ∈ D.level2 3) : ∃ y y' u, C.GaloisCompatibleData (.refl ℂ) y y' u ∧ W.GroupAction2 (.refl ℂ) u (W.π (queryKey γ.1)).toRingEquiv := by
  obtain ⟨y, k, -⟩ := A.den ∅
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) (galoisLink_refl_of_congruence (inv_mem m) k)
  refine ⟨_, _, _, galoisLink_refl_of_congruence (inv_mem m) k, ?_⟩
  rwa [show (W.π (queryKey γ.1)).toRingEquiv = Ψ from RingEquiv.ext fun a => A.ext fun x z e => by
    obtain ⟨M, L, h⟩ := A.grading_rep a
    have := (t.lv M L a).2 h _ _ _ z (galoisLink_refl_of_congruence (inv_mem m) (arithmeticAction_mem_of_terms m e.1)) sameValueAt_refl ((A.hasValue_action_iff m e.1).1 e)
    rwa [← arithmeticAction_mul_apply, inv_mul_cancel, arithmeticAction_one_apply] at this]
theorem etale_inclusion_of_coordinates (etale_coordinate_ring_properties : EtaleCoordinateProperties) (shiftDerivation : existsWeightZeroQuotient) (k : IsBoundedIsogeny D D d α) (h : smallCols W j j' α S) (r : W.AdmissibleSubring V M j S) : (inclusion h.1).Etale := by
  have hValid := (boundedHomInputs_iff_etale A etale_coordinate_ring_properties _).2 r.intervalProjection2
  obtain ⟨⟨e, du⟩, q⟩ := shiftDerivation _ _ _ hValid
  have hd : ∀ b (a : S), W.d j b a = e b a := fun b a => by
    have := (q e du).2 W.F S.subtype ((W.d j b).toLinearMap.toAddMonoidHom.comp S.subtype.toAddMonoidHom)
      (fun x y => ((W.d j b).leibniz x.1 y.1).trans (by rw [smul_eq_mul, smul_eq_mul, mul_comm y.1]; rfl)) a
    refine this.trans ((Finset.sum_congr rfl fun c _ => ?_).trans (Finset.sum_ite_eq_of_mem _ b (fun c => (e c a).1) (Finset.mem_univ b)))
    rw [show ((W.d j b).toLinearMap.toAddMonoidHom.comp S.subtype.toAddMonoidHom) ((inclusion r.le ∘ (W.P j).t) c) = _ from
      ((A.intervalProjection2 j).2.2.2.1 b _).symm, ((A.intervalProjection2 j).2.1.dt b c).1]
    split_ifs <;> simp
  let φ : W.S j' →+* S := ((W.π α : W.F →+* W.F).comp (W.S j').subtype).codRestrict S fun a => h.1 ⟨a, a.2, rfl⟩
  obtain ⟨ρ, hρ⟩ := exists_right_inverse2 (A.intervalProjection2 j').2.1 (A.intervalProjection2 j').2.2.1.1
  have m := (A.hk j j' d α k).1
  let ci : SquareMatrix s.N S := of fun a b => ⟨_, (h.2 a b).1⟩
  have J : (of fun b i => e i (φ ((W.P j').t b))) * ((W.P j).l.map (inclusion r.le) * (ci * ρ.map φ : Matrix _ _ S) : Matrix _ _ S) = 1 :=
    Matrix.map_injective S.subtype_injective (by
      dsimp only
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, Matrix.map_one _ (map_zero _) (map_one _)]
      refine (congrArg₂ _ ((congrArg₂ _ (Matrix.ext fun b i => (hd i _).symm) rfl).trans m.jac.symm) rfl).trans ?_
      rw [Matrix.mul_assoc]
      refine (congrArg₂ _ rfl (mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 m.lie.1))).trans ?_
      exact Matrix.map_mul.symm.trans (by rw [hρ, Matrix.map_one _ (map_zero _) (map_one _)]))
  exact etale_inclusion_of_map_le (φ := φ) (fun _ => rfl) _ ((boundedHomInputs_iff_etale A etale_coordinate_ring_properties φ).1 (((etale_coordinate_ring_properties _ _ _ hValid).2.2.2.2 inferInstance).2 e _ du
    ((isUnit_transpose _).1 (.of_mul_eq_one _ J))))
theorem translate_base_noetherian_etale (etale_coordinate_ring_properties : EtaleCoordinateProperties) (r : W.AdmissibleSubring V M' j' S') : ∃ e : W.pS α (W.S j') ≤ W.pS α S', IsNoetherianRing (W.pS α (W.S j')) ∧
    IsIntegrallyClosed (W.pS α (W.S j')) ∧ (inclusion e).Etale :=
  have q := etale_coordinate_ring_properties _ _ _ (A.intervalProjection2 j').1
  have := q.1
  have := (q.2.2.2.2 inferInstance).1
  ⟨Set.image_mono r.le, isNoetherianRing_of_ringEquiv _ (subringEquivMap (W.S j') _), .of_equiv (subringEquivMap (W.S j') _),
    etale_inclusion_of_map_le (φ := (subringEquivMap S' _).toRingHom.comp (inclusion r.le)) (fun _ => rfl) _ (etale_comp4 r.intervalProjection2 (.of_bijective (subringEquivMap S' _).bijective))⟩
variable (P : W.GoodPrimeData N v)
include P
theorem lowRank_map_automorphism (r : W.AdmissibleSubring v.V M j S) (h : IsProductDecomp v.V σ) (k : C.GaloisCompatibleData σ y y' u) (t : W.GroupAction2 σ u Ψ) : W.AdmissibleSubring v.V M j (S.map Ψ.toRingHom) := by
  have fx : ∀ a ∈ W.S j, Ψ a = a := S_le_eqLocus A (fixes_field_of_valuation_fixed A P h) t
  have le : W.S j ≤ S.map Ψ.toRingHom := fun a m => ⟨a, r.le m, fx a m⟩
  have cs : constantLift W.F v.V.toSubring = (constantLift W.F v.V.toSubring).map Ψ.toRingHom :=
    le_antisymm (fun a m => ⟨_, (automorphism_preserves_constants t h a m).2, Ψ.apply_symm_apply a⟩) (by rintro _ ⟨a, m, rfl⟩; exact (automorphism_preserves_constants t h a m).1)
  obtain ⟨L, SL, g, hbMem12, hbNeZero4, gi, hNormSmul⟩ := r.exists_finite_valuation_conditions
  have lv := fun a => (t.lv M L a).1
  have fs : ∀ τ : ℂ ≃+* ℂ, W.subringFilter (S.map Ψ.toRingHom) τ → W.subringFilter S ((σ.trans τ).trans σ.symm) := fun τ f c m =>
    σ.symm_apply_eq.2 (f (mapAlgebraic σ c) ⟨_, m, t.cs c _ rfl⟩)
  have hMapLe : S.map Ψ.toRingHom ≤ W.logT M := by rintro _ ⟨a, m, rfl⟩; exact (lv a).2 (SL m)
  refine ⟨le, ?_, fun b m => ?_, ⟨L, hMapLe, Ψ g, (lv g).2 hbMem12, (map_ne_zero Ψ).2 hbNeZero4, ?_, ?_⟩, fun τ => ⟨fun f => ?_, fun f => ?_⟩⟩
  · rw [show inclusion le = (subringEquivMap S Ψ.toRingHom).toRingHom.comp (inclusion r.le) from RingHom.ext fun a => Subtype.ext (fx a a.2).symm]
    exact etale_comp4 r.intervalProjection2 (.of_bijective (subringEquivMap S _).bijective)
  · rw [cs, ← Subring.map_sup]
    exact ⟨Ψ.symm b, r.full ⟨(lv _).1 ((Ψ.apply_symm_apply b).symm ▸ m.1), restrictedStabilizer Ψ.symm.toRingHom (fun a n => (automorphism_preserves_constants t h a n).2)
      (fun i l => Ψ.symm_apply_eq.2 (t.fx i l).symm) m.2⟩, Ψ.apply_symm_apply b⟩
  · rw [cs, ← Subring.map_sup, ← map_inv₀]
    exact map_mem_intClosure Ψ.toRingHom (fun a m => le_intClosure ⟨a, m, rfl⟩) gi
  · rintro _ ⟨a, m, rfl⟩
    obtain ⟨n, e⟩ := hNormSmul a m
    exact ⟨n, by simpa using restrictedStabilizer Ψ.toRingHom (fun a n => (automorphism_preserves_constants t h a n).1) t.fx e⟩
  · obtain ⟨x, x', w, k1_2, c1⟩ := (r.preserves_pairing_of_additivity _).1 (fs τ f)
    obtain ⟨x₁, u₁, k2, c2⟩ := exists_galoisLink_congruent k L.1 L.2 (C.wf _ _ _ _ k1_2).1
    obtain ⟨x₂, secondSeq, hLower8, finiteness_branch_of_auxiliary_results⟩ := exists_galoisLink_congruent k L.1 L.2 (C.wf _ _ _ _ k1_2).2.1
    obtain ⟨u', hPowEq19, -, slotLabels⟩ := exists_inverse_mod k2 L.1
    have := C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ hPowEq19 k1_2) hLower8
    rw [show (σ.symm.trans ((σ.trans τ).trans σ.symm)).trans σ = τ from RingEquiv.ext fun x => by simp] at this
    exact ⟨_, _, _, this, sameValueAt_trans (sameValueAt_mul (sameValueAt_trans finiteness_branch_of_auxiliary_results (sameValueAt_symm c2)) (sameValueAt_mul c1 sameValueAt_refl)) (by rwa [one_mul])⟩
  · rintro _ ⟨a, m, rfl⟩
    have hPairing := (r.preserves_pairing_of_additivity _).2 (f.imp (fs τ) fun e => galoisFixes_trans (galoisFixes_trans h e) (galoisFixes_symm h)) a m
    refine consistent_self A (fixes_field_of_frame_or_valuation A P le f) L ((lv a).2 (SL m)) (mem_fixedSubring_iff.2 fun Θ z z' w k1_2 c1 t1 => ?_)
    obtain ⟨b, e⟩ := (Ψ.trans Θ).surjective (Ψ a)
    have bL : Ψ b ∈ W.logT M := (t1.lv M L _).1.1 (e.symm ▸ (lv a).2 (SL m) : (Ψ.trans Θ) b ∈ _)
    refine (congrArg (Ψ.trans Θ) (A.ext' ∅ fun x z z' _ e1 e2 => ?_)).trans e
    obtain ⟨x₁, u₁, k2, c2⟩ := exists_galoisLink_congruent k L.1 L.2 e1.1
    obtain ⟨x₂, w₁, hLower8, finiteness_branch_of_auxiliary_results⟩ := exists_galoisLink_congruent k1_2 L.1 L.2 (C.wf _ _ _ _ k2).2.1
    obtain ⟨u', hPowEq19, slotLabels, -⟩ := exists_inverse_mod k L.1
    obtain ⟨x₃, secondSeq, hMulLe, hMulAux⟩ := exists_galoisLink_congruent hPowEq19 L.1 L.2 (C.wf _ _ _ _ hLower8).2.1
    obtain ⟨u₃, hUStep, hUAux, -⟩ := exists_inverse_mod hMulLe L.1
    have f1 := (t1.lv M L _).2 bL _ _ _ _ hLower8 finiteness_branch_of_auxiliary_results ((t.lv M L b).2 ((lv b).1 bL) _ _ _ _ k2 c2 e2)
    have f2 := (t.lv M L a).2 (SL m) _ _ _ _ hUStep (sameValue_of_mul_inverse hUAux (sameValueAt_trans (sameValueAt_mul hMulAux sameValueAt_refl) slotLabels)) (hPairing _ _ _ _
      (C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ k2 hLower8) hMulLe) (sameValueAt_trans (sameValueAt_mul hMulAux (sameValueAt_mul (sameValueAt_trans finiteness_branch_of_auxiliary_results c1) c2)) (by rwa [one_mul])) e1)
    rw [← e] at f2
    simpa using f2.model_hom_ext_of_projection f1
theorem lowRank_translate_congruence (r : W.AdmissibleSubring v.V M j S) {γ : IntGL D.n} (m : γ ∈ D.level2 3) : W.AdmissibleSubring v.V M j (W.pS (queryKey γ.1) S) :=
  let ⟨_, _, _, k, t⟩ := exists_groupAction_of_mem A m; lowRank_map_automorphism A P r (fun _ _ => Iff.rfl) k t
theorem lowRank_sup_base (r : W.AdmissibleSubring v.V M j S) (j') : W.AdmissibleSubring v.V M j (S ⊔ W.S j') := A.sup_baseChart_eq_away r.le j' ▸ lowRank_localization A P r _ (A.generator_action_ne_zero absoluteHeight_self (A.exists_ev_ne_zero j))
theorem lowRank_sup_translate (etale_coordinate_ring_properties : EtaleCoordinateProperties) (shiftDerivation : existsWeightZeroQuotient) (glue : ModularApproximation) (sigma_equivariant : transferAcrossDomain) (k : IsBoundedIsogeny D D d α) (h : smallCols W j j' α S) (r : W.AdmissibleSubring v.V M j S)
    (e : M' * d ^ 2 ∣ M) (r' : W.AdmissibleSubring v.V M' j' S') : W.AdmissibleSubring v.V M j (S ⊔ W.pS α S') := by
  obtain ⟨le, n1, hMaxEq, sampleDegrees⟩ := translate_base_noetherian_etale (α := α) A etale_coordinate_ring_properties r'
  obtain ⟨L, SL, g, hbMem12, hbNeZero4, gi, hNormSmul⟩ := r'.exists_finite_valuation_conditions
  have lv : ∀ {a}, a ∈ W.logT M' → W.π α a ∈ W.logT M := fun m => invariantSubring_mono_of_dvd e (A.action_mem_invariantSubring k m)
  have hPiMono : ∀ {T U : Subring W.F} {a}, W.pS α T ≤ U → a ∈ W.normalization4 (T ⊔ constantLift W.F v.V.toSubring) → W.π α a ∈ W.normalization4 (U ⊔ constantLift W.F v.V.toSubring) :=
    fun {T U _} q => map_mem_intClosure (W.π α : W.F →+* W.F) (sup_le (α := Subring W.F) (c := (W.normalization4 _).comap _)
      (fun a m => le_intClosure (le_sup_left (a := U) (q ⟨a, m, rfl⟩)))
      (lift_le2 fun c m => Subring.mem_comap.2 (le_intClosure (le_sup_right (a := U) (((W.π α).commutes c).symm ▸ algebraMap_mem5 m : W.π α _ ∈ _)))))
  have hPowMem : ∀ a ∈ S', ∃ n, W.π α g ^ (n + 1) * W.π α a ∈ W.normalization4 (S ⊔ constantLift W.F v.V.toSubring) := fun a m =>
    (hNormSmul a m).imp fun n f => by rw [← map_pow, ← map_mul]; exact hPiMono h.1 (intClosure_mono A.chartSubring_le_sup f)
  have g1 := (map_ne_zero (W.π α)).2 hbNeZero4
  refine lowRank_of_etale_extension A P r le_sup_left (glue _ _ _ _ h.1 le n1 hMaxEq (etale_inclusion_of_coordinates A etale_coordinate_ring_properties shiftDerivation k h r) sampleDegrees).1 (polynomialAction_of_inv_adjoin r.exists_finite_valuation_conditions le_sup_left
    (sup_le r.exists_finite_valuation_conditions.2.1 (by rintro _ ⟨a, m, rfl⟩; exact lv (SL m))) (lv hbMem12) g1 ?_ (map_inv₀ (W.π α) g ▸ hPiMono le_sup_right gi)
    fun U q i => sup_le ((le_sup_left.trans le_intClosure).trans q) ?_) fun σ f q => sup_le q ?_
  · obtain ⟨n, f⟩ := hPowMem 1 (one_mem _)
    rw [map_one, mul_one] at f
    exact mem_intClosure_iff.2 (.of_pow n.succ_pos (mem_intClosure_iff.1 f))
  · rintro _ ⟨a, m, rfl⟩
    obtain ⟨n, f⟩ := hPowMem a m
    have := mul_mem (pow_mem i (n + 1)) (q f)
    rwa [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ g1)] at this
  · rintro _ ⟨a, m, rfl⟩
    refine mem_fixedSubring_of_duplication A r.exists_finite_valuation_conditions.1 (lv (SL m)) fun y y' u z k1_2 c ev => ?_
    obtain ⟨u', k2, -, c'⟩ := exists_translate sigma_equivariant k k1_2 e L r.exists_finite_valuation_conditions.1.1 c
    exact (A.pull d α k y' (C.wf _ _ _ _ k1_2).2.1 a _).2 ((r'.preserves_pairing_of_additivity σ).2 (f.imp_left fun f c n => f c (le_sup_right (a := S)
      ⟨_, n, (W.π α).commutes c⟩)) a m _ _ _ _ k2 c' ((A.pull d α k y ev.1 a z).1 ev))
theorem exists_lowRank_translate_witness [Fact p.Prime] (sigma_equivariant : transferAcrossDomain) (reg : GramDeterminantAndGenerationBounds) (commute_conj_iff : galoisConjugationCompatibility) (level2 : uniformGeneralTypeBound) (k : IsBoundedIsogeny D D d α) (c : M.Coprime p) (e : 3 * d ^ 2 ∣ M) :
    ∃ S, W.AdmissibleSubring v.V M j S ∧ smallCols W j j' α S ∧ S ≤ W.normalization4 (W.S j ⊔ W.pS α (W.S j') ⊔ constantLift W.F v.V.toSubring) := by
  classical
  have L : IsPositiveMultipleOfThree M := ⟨Nat.pos_of_ne_zero fun z => P.pr.1.one_lt.ne' (by simpa [z] using c), (dvd_mul_right _ _).trans e⟩
  have hi := P.iso d (c.coprime_dvd_left (((dvd_pow_self d two_ne_zero).mul_left 3).trans e))
  obtain ⟨hBoundedDef, hScalarsFormula, hAdNeg, -, fourCoordTensor⟩ := ((reg D C s K W l H N A j j').2.2 d α k).2 _ hi
  have w : ∀ σ, IsProductDecomp v.V σ → (∀ l, W.ζ α l / W.ζ 1 (W.i j) ∈ EtaleCoordinates3 W M σ) ∧ ∀ a b, W.c j j' α a b ∈ EtaleCoordinates3 W M σ := fun σ h =>
    ⟨fun l => mem_fixedSubring_iff.2 fun Ψ y y' u k1_2 c1 t => let ⟨_, k2, c2, _⟩ := exists_translate sigma_equivariant k k1_2 e exists_denom L.1 c1; t.hk d α α _ _ _ k k k2 c2 _ l,
    fun a b => mem_fixedSubring_of_duplication A L (invariantSubring_mono_of_dvd e (hBoundedDef a b).2.1) fun y y' u z k1_2 c1 => let ⟨_, k2, c2, _⟩ := exists_translate sigma_equivariant k k1_2 e exists_denom L.1 c1
      (commute_conj_iff D C s K W l H N A j j' σ d α α y y' u _ (fixes_field_of_valuation_fixed A P h) k k1_2 k2 c2).2.1 a b z⟩
  have un := (isUnit_iff_isUnit_det _).1 (A.hk j j' d α k).1.lie.1
  let x : Bool × Fin s.N × Fin s.N → W.F := fun t => (bif t.1 then (W.c j j' α)⁻¹ else W.c j j' α) t.2.1 t.2.2
  have hxMem : ∀ σ, IsProductDecomp v.V σ → ∀ t, x t ∈ EtaleCoordinates3 W M σ := by
    rintro σ h ⟨_ | _, a, b⟩
    · exact (w σ h).2 a b
    refine mem_fixedSubring_iff.2 fun Ψ y y' u k1_2 c1 t => ?_
    have f : Ψ.toRingHom.mapMatrix (W.c j j' α) = W.c j j' α := Matrix.ext fun a b => mem_fixedSubring_iff.1 ((w σ h).2 a b) Ψ y y' u k1_2 c1 t
    have := congrArg Ψ.toRingHom.mapMatrix (nonsing_inv_mul _ un)
    rw [map_mul, map_one, f] at this
    exact (congrFun (congrFun (inv_eq_left_inv this) a) b).symm
  choose n hn using fun t => fourCoordTensor (x t) (by rcases t with ⟨_ | _, a, b⟩; exacts [(hBoundedDef a b).2, (hBoundedDef a b).1])
  have hSupLe : W.S j ⊔ W.B v.V.toSubring M (W.i j) ≤ W.logT M := sup_le (A.baseChart_le_invariantSubring L.2) inf_le_left
  have hSupMono : W.S j ⊔ W.B v.V.toSubring (3 * d ^ 2) (W.i j) ≤ W.S j ⊔ W.B v.V.toSubring M (W.i j) :=
    sup_le_sup_left (inf_le_inf_right _ (invariantSubring_mono_of_dvd e)) _
  obtain ⟨S, r, le, E⟩ := level2 D C s K W l H N A p v P M j (Finset.univ.image (Sum.elim (fun l => W.ζ α l / W.ζ 1 (W.i j))
    fun t => W.h (W.i j) j' α ^ (n t + 1) * x t)) L c (by
      simp only [Finset.mem_image]
      rintro _ ⟨l | t, -, rfl⟩
      · have := hSupMono (le_sup_right (a := W.S j) ⟨A.zeta_ratio_mem_invariant k _ l, hi.2 α k _ l⟩)
        exact ⟨this, fun σ h => consistent_self A (fixes_field_of_valuation_fixed A P h) L (hSupLe this) ((w σ h).1 l)⟩
      · exact ⟨hSupMono (hn t), fun σ h => consistent_self A (fixes_field_of_valuation_fixed A P h) L (hSupLe (hSupMono (hn t))) (mul_mem (pow_mem (eval_mem_of_coeffs_mem (fun a => mem_fixedSubring_iff.2
          fun _ _ _ _ _ _ t => automorphism_fixes_integer_image A (fixes_field_of_valuation_fixed A P h) t a) (w σ h).1 _) _) (hxMem σ h t))⟩)
  have E' := fun t => E _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  have m : W.h (W.i j) j' α ∈ S := eval_mem_of_coeffs_mem (fun a => r.le (A.integer_mem_baseChart a)) (fun l => E' (.inl l)) _
  exact ⟨_, lowRank_localization A P r m hScalarsFormula, ⟨A.pullSubring_le_of_inverses k (A.exists_ev_ne_zero j) (fun a => le_awaySubring m (r.le (A.integer_mem_baseChart a))) (le_awaySubring m (r.le (A.S_le_iff.1 le_rfl).2.1))
    (fun l => le_awaySubring m (E' (.inl l))) (inv_mem_awaySubring m), fun a b => ⟨⟨_, E' (.inr (true, a, b))⟩, _, E' (.inr (false, a, b))⟩⟩,
    awaySubring_le m hScalarsFormula (le.trans (sup_le ((le_sup_left.trans le_sup_left).trans le_intClosure)
      (inf_le_right.trans (intClosure_mono (A.chartSubring_le_sup.trans (sup_le_sup_right le_sup_left _)))))) hAdNeg.2⟩
omit A P in
theorem assemble_translate_framework (etale_coordinate_ring_properties : EtaleCoordinateProperties) (shiftDerivation : existsWeightZeroQuotient) (glue : ModularApproximation) (sigma_equivariant : transferAcrossDomain) (reg : GramDeterminantAndGenerationBounds) (commute_conj_iff : galoisConjugationCompatibility) (level2 : uniformGeneralTypeBound) : lowRankChartStability :=
  fun _ _ _ _ _ _ _ _ A _ _ _ P _ => ⟨lowRank_base A P, fun _ _ r => ⟨lowRank_sup_base A P r, fun _ => lowRank_translate_congruence A P r, fun _ _ _ _ _ => lowRank_map_automorphism A P r⟩,
    fun _ _ _ _ k c => ⟨exists_lowRank_translate_witness A P sigma_equivariant reg commute_conj_iff level2 k c, fun _ h r => ⟨etale_inclusion_of_coordinates A etale_coordinate_ring_properties shiftDerivation k h r, fun _ _ => lowRank_sup_translate A P etale_coordinate_ring_properties shiftDerivation glue sigma_equivariant k h r⟩⟩⟩
end PureShimura2.extendLie.pointAtSix
