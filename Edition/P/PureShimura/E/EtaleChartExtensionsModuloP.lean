/- Reading edition
Produces chart algebras extending étale maps from base charts, finds étale subrings after
reducing modulo p, and assembles inputs into the algebraic integer Galois statement.
-/

import P.PureShimura.C.ChartAlgebraLiftingProperties

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.ArithmeticComputability
open Matrix MvPolynomial NumberField PureShimura2.normProduct CompatibleTransport IsLocalRing
open Subring (inclusion)
open matrixSubring2 (EquivariantBasisChanges natSmulCancels)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {l N : ℕ} {H : Transfer4.WeightedLieData s.N l} {p : ℕ} [hp : Fact p.Prime] {v : Place2 p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.GaussianFiltrationData v M R} {δ' : W.GaussianFiltrationData v M' R'} {a : GaussianRayAgreement v C s M} {b : GaussianRayAgreement v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : Vec2 D.n ℝ} {α : SquareMatrix D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
  (A : W.FieldOfDefinition H N) (P : W.GoodPrimeData N v)
include A P

theorem exists_chartAlgebra_extension_of_not_dvd (etale_coordinate_ring_properties : EtaleCoordinateProperties) (torsion_bound_of_projection_inputs : UniversalLiftExists) (valuation_point_comparison_holds : chartDataProperties) (residue_agreement_statement_of_inputs : chartAlgebraExistence) (exists_congruence_elt_of_activity : chartMorphismUniqueness) (h : Has2 a δ ι) (r : a.R) (n : ¬ (p : a.R) ∣ r) :
    ∃ a' ∈ W.chartAlgebraFamily v M, ∃ η, paddedTensor a a' r η := by
  obtain ⟨r₀, e⟩ := h.cp.2.2.1 r
  have inducedMap := groundRelation_localizationAway etale_coordinate_ring_properties δ.inducedMap (a := r₀) fun u => n (by simpa using e.add (coordWeight ι u))
  set baseHom3 := algebraMap R (Localization.Away r₀) with e₀
  obtain ⟨x, y, t, -⟩ := (valuation_point_comparison_holds _ _ _ _ W _ H _ A p v P M R δ).2.2.2 _ baseHom3 inducedMap 1 fun u =>
    ((Ideal.Quotient.isDomain_iff_prime _).1 inducedMap.2.2).ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 u))
  obtain ⟨a', ι', h'⟩ := mk A P torsion_bound_of_projection_inputs residue_agreement_statement_of_inputs (push δ baseHom3 inducedMap x t)
  obtain ⟨η, e', -⟩ := lift torsion_bound_of_projection_inputs h a'.torsion_bound_of_projection_inputs (ι'.comp baseHom3)
  have c : ∀ q, η (ι q) = ι' (baseHom3 q) := RingHom.congr_fun e'
  have d := c r₀ ▸ dvd_map_sub η e
  refine ⟨a', mem_hom_iff_intertwines h', η, mutuallyComparable_of_hom A P exists_congruence_elt_of_activity h' h (baseHom3 := baseHom3) ⟨rfl, rfl, fun _ => rfl⟩ (fun _ _ t => t) e',
    isUnit_of_dvd_sub a'.torsion_bound_of_projection_inputs ((IsLocalization.Away.algebraMap_isUnit r₀).map ι') d, fun q => ?_, fun q u => ?_, fun x y E u => ?_, fun T _ f k u => ?_⟩
  · obtain ⟨q₁, e₁⟩ := h'.cp.2.2.1 q
    obtain ⟨k, q₀, e₂⟩ := IsLocalization.Away.surj r₀ q₁
    refine ⟨ι q₀, k, ?_⟩
    convert ((d.trans (sub_dvd_pow_sub_pow _ _ k)).mul_right q).add (e₁.mul_left (ι' (baseHom3 r₀) ^ k)) using 1
    rw [c, e₀, ← e₂, map_mul, map_pow]; ring
  · obtain ⟨q₀, e₁⟩ := h.cp.2.2.1 q
    simpa using e₁.add (coordWeight ι (((etale_coordinate_ring_properties _ R _ δ.inducedMap.1).2.2.2.1 _ baseHom3).2 p (localizationAway_etale r₀) δ.inducedMap inducedMap q₀ (h'.cp.2.2.2 _
      (by simpa [c] using u.sub (dvd_map_sub η e₁)))))
  · have := (h.on _ _ _).1 u
    rw [RingHom.comp_assoc, e'] at this
    exact (h'.on _ _ _).2 this
  · have u₀ : IsUnit ((f.comp ι) r₀) := isUnit_of_dvd_sub k u (dvd_sub_comm.1 (dvd_map_sub f e))
    obtain ⟨f', e₁, hLiftSpec⟩ := lift torsion_bound_of_projection_inputs h' k (IsLocalization.Away.lift r₀ u₀)
    refine ⟨f', huSpec3 torsion_bound_of_projection_inputs h k ?_, fun g u => hLiftSpec g (IsLocalization.ringHom_ext (Submonoid.powers r₀) ?_)⟩
    · rw [RingHom.comp_assoc, e', ← RingHom.comp_assoc, e₁, IsLocalization.Away.lift_comp]
    · rw [IsLocalization.Away.lift_comp, RingHom.comp_assoc, ← e', ← RingHom.comp_assoc, u]
theorem exists_chart_of_etale_lift (torsion_bound_of_projection_inputs : UniversalLiftExists) (assemble_translate_framework : lowRankChartStability) (new : exists_canonical_frobenius_evaluation) (residue_agreement_statement_of_inputs : chartAlgebraExistence) {φ : W.S j →+* R} {g} (intervalProjection2 : φ.Etale) (is : EquivariantBasisChanges (W.P j) W.𝒬 φ g) {x : R →+* v.V}
    (t : W.CoordinateFamily y (flattenMatrix v (x.comp φ))) : ∃ a ∈ W.chartAlgebraFamily v 3, ∃ (ψ : R →+* a.R) (x' : a.R →+* v.V), x'.comp ψ = x ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - ψ r₀) ∧
      (∀ ξ y E, a.On2 ξ y E ↔ W.CoordinateFamily y ((flattenMatrix v (ξ.comp ψ)).comp φ) ∧ E = g.map (flattenMatrix v (ξ.comp ψ)) * W.E j y) ∧
      ∀ b, a.t b = ψ (φ ((W.P j).t b)) ∧ natSmulCancels (W.P j) (ψ.comp φ) (g.map ψ) (a.d b) (a.A b) := by
  obtain ⟨Q, _, δ, η, x', rfl, hSpec2, eg, c, rfl, t', k⟩ := (new _ _ _ _ W _ H _ A p v P).2.1 3 j _ (assemble_translate_framework _ _ _ _ W _ H _ A p v P j).1 _ y R φ g x
    (wittAdditionPullback P (Nat.coprime_one_left p)).2 t intervalProjection2 is rfl
  have c' : ∀ r : δ.S, δ.lam r = η (φ ⟨r, hSpec2.le r.2⟩) := fun r => (c ⟨r, _⟩).symm
  obtain ⟨a, ι, h⟩ := mk A P torsion_bound_of_projection_inputs residue_agreement_statement_of_inputs δ
  obtain ⟨z, rfl, -⟩ := on torsion_bound_of_projection_inputs P h t'
  refine ⟨a, mem_hom_iff_intertwines h, ι.comp η, z, rfl, fun r => ?_, fun ξ y E => (h.on ξ y E).trans (and_congr ⟨fun t r => ?_, fun t r => ?_⟩ (by rw [eg]; rfl)),
    fun b => ?_⟩
  · obtain ⟨q, e⟩ := h.cp.2.2.1 r
    obtain ⟨_, m, e'⟩ := k q
    obtain ⟨r₀, rfl⟩ := (sup_le le_rfl fun _ ⟨r, e⟩ => ⟨_, (c' r).symm.trans e⟩ : η.range ⊔ δ.lam.range ≤ η.range) m
    exact ⟨r₀, by simpa using e.add (dvd_map_sub ι e')⟩
  · exact (congrArg (fun z => W.consistentBlockSum y r (ξ (ι z) : ℂ)) (c r)).mpr (t ⟨r.1, _⟩)
  · exact (congrArg (fun z => W.consistentBlockSum y r (ξ (ι z) : ℂ)) (c' r)).mpr (t ⟨r.1, _⟩)
  · have := h.t b
    rwa [← show η.comp φ = δ.φ from RingHom.ext c, eg] at this
theorem etaOfScale (sat : ChartAdmissibilityStatement) (h : Has2 a δ ι) {f} (co : ThetaRatioCoordinates a i f) : ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale := by
  obtain ⟨s1, -, hSat, -⟩ := sat _ _ _ _ W _ H _ A p v P M R δ a ι h
  obtain ⟨F, intervalProjection2, hFSpec⟩ := a.intervalProjection2
  set π := Ideal.Quotient.mk (Ideal.span {(p : a.R)})
  let ψ := π.comp (ι.comp δ.φ)
  let f₀ : _ → W.S δ.j := fun l => ⟨_, A.ratio_mem_baseChart l⟩
  let κ := W.κ.codRestrict (W.S δ.j) A.integer_mem_baseChart
  have r : ∀ l, π (f l) * ψ (f₀ i) = ψ (f₀ l) := fun l => (map_mul π _ _).symm.trans (congrArg π ((hSat f₀ fun _ => rfl).2 i f co l))
  have hPsiEqOne := (r (W.i δ.j)).trans ((congrArg ψ (Subtype.ext (div_self (A.exists_ev_ne_zero _)))).trans (map_one ψ))
  have m : ∀ l, π (f l) ∈ Subring.closure (Set.range fun j => π (f j)) := fun l => Subring.subset_closure ⟨l, rfl⟩
  have hmAt := m (W.i δ.j)
  generalize π (f (W.i δ.j)) = w at hPsiEqOne hmAt
  have fl : ∀ l, π (f l) = w * ψ (f₀ l) := fun l => by rw [← r l]; linear_combination (-π (f l)) * hPsiEqOne
  have exists_int_congr_residue : ∀ b (T : Subring _), ψ (κ b) ∈ T := fun b T => by
    obtain ⟨z, u⟩ := exists_int_congr_residue A P b
    have : (p : a.R) ∣ ι (δ.φ (κ b)) - z := by_contra fun n => by
      obtain ⟨x, y, E, t, k⟩ := s1 _ n
      rw [map_sub, map_intCast] at k
      exact natCast_mem_maximalIdeal v (isUnit_of_dvd_unit (u y _ ((heightBound_of h t).upper_companion δ.hModLoc.le (κ b))) k)
    exact ((Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 this)).trans (map_intCast π z)).symm ▸ intCast_mem T z
  obtain ⟨e, sc⟩ := A.eval_smul_homogeneous6 δ.j
  let h₀ : W.S δ.j := ⟨_, A.generator_mem_baseChart δ.j⟩
  have mU : w ^ e * ψ h₀ ∈ Subring.closure (Set.range fun j => π (f j)) := by
    rw [show h₀ = eval₂ κ f₀ (W.U δ.j) from Subtype.ext (eval₂_comp_left (W.S δ.j).subtype κ f₀ _).symm, eval₂_comp_left, ← sc]
    exact eval₂_mem (fun _ _ => exists_int_congr_residue _ _) fun l => (fl l ▸ m l :)
  obtain ⟨-, n', h'⟩ := (A.S_le_iff (j := δ.j)).1 le_rfl
  have n1 : (N : a.R ⧸ _) * ψ ⟨_, n'⟩ = 1 := by
    rw [← map_natCast ψ, ← map_mul, ← map_one ψ]; exact congrArg ψ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))
  have h1 : ψ h₀ * ψ ⟨_, h'⟩ = 1 := by rw [← map_mul, ← map_one ψ]; exact congrArg ψ (Subtype.ext (mul_inv_cancel₀ (A.gen _).2.1))
  have e1 : N * w * (w ^ e * ψ h₀) * ψ (⟨_, n'⟩ * f₀ i ^ (e + 1) * ⟨_, h'⟩) = 1 := by
    have := congrArg (· ^ (e + 1)) hPsiEqOne
    simp only [map_mul, map_pow, one_pow] at this ⊢
    exact Eq.trans (by ring) ((congrArg₂ (· * ·) (congrArg₂ (· * ·) n1 h1) this).trans (by simp))
  refine ⟨Units.mkOfMulEqOne _ _ e1, mul_mem (mul_mem (natCast_mem _ _) hmAt) mU, ?_⟩
  have le := Subring.closure_mono (Set.subset_insert (Units.mkOfMulEqOne _ _ e1)⁻¹.1 (Set.range fun j => π (f j)))
  have hOfMulEq : ∀ c c' b, c * c' = N * w * (w ^ e * ψ h₀) → c' ∈ Subring.closure (Set.range fun j => π (f j)) → c * b = 1 →
      b ∈ Subring.closure (insert (Units.mkOfMulEqOne _ _ e1)⁻¹.1 (Set.range fun j => π (f j))) := fun c c' b u k o => by
    convert mul_mem (le k) (Subring.subset_closure (Set.mem_insert _ _)) using 1
    rw [← u, mul_assoc] at e1
    exact left_inv_eq_right_inv ((mul_comm _ _).trans o) e1
  refine generated_subring_etale (i := map (Int.castRingHom (ZMod p))) (ψ := ψ) (map_surjective _ ZMod.intCast_surjective) (ringHom_ext' (RingHom.ext_int _ _) fun b => ?_)
    (A.intervalProjection2 δ.j).1 intervalProjection2 hPsiEqOne (le hmAt) (fun q => Subring.mem_comap.1 (mem_of_closure_generators A _ (fun b => Subring.mem_comap.2 (exists_int_congr_residue b _)) (fun l => ?_) (fun c _ b o u => ?_) q)) fun T u u' => Subring.closure_le.2
      (Set.insert_subset (u' _) (Set.range_subset_iff.2 fun l => (fl l).symm ▸ mul_mem u (u' _)))
  · simp only [RingHom.comp_apply, map_X, hFSpec, eval₂Hom_X', (h.t b).1, ψ]
  · exact Subring.mem_comap.2 (r l ▸ mul_mem (le (m l)) (hOfMulEq w (N * _) _ (by ring) (mul_mem (natCast_mem _ _) mU) hPsiEqOne) :)
  · have o := (map_mul ψ _ _).symm.trans ((congrArg ψ o).trans (map_one ψ))
    rcases u with rfl | rfl
    · exact hOfMulEq _ (w * _) _ (by rw [map_natCast]; ring) (mul_mem hmAt mU) o
    · exact hOfMulEq (ψ h₀) (N * w ^ (e + 1)) _ (by ring) (mul_mem (natCast_mem _ _) (pow_mem hmAt _)) o
omit A P

theorem finiteness_statement_holds (conn : matrixSubring2.FrameChartExistence) (shiftDerivation : existsWeightZeroQuotient) (etale_coordinate_ring_properties : EtaleCoordinateProperties) (torsion_bound_of_projection_inputs : UniversalLiftExists) (hElim2 : HenselianLifting) (assemble_translate_framework : lowRankChartStability) (valuation_point_comparison_holds : chartDataProperties) (new : exists_canonical_frobenius_evaluation) (residue_agreement_statement_of_inputs : chartAlgebraExistence) (exists_congruence_elt_of_activity : chartMorphismUniqueness)
    (sat : ChartAdmissibilityStatement) : hTwoLeC := by
  intro D C s K W l H N A p hp v P 𝒢 ok
  refine ⟨?_, fun g m x y E t => ?_, fun e i y e0 c k => ?_, ?_⟩
  · rintro M a ⟨R, _, δ, ι, h⟩
    exact exists_chartAlgebra_extension_of_not_dvd A P etale_coordinate_ring_properties torsion_bound_of_projection_inputs valuation_point_comparison_holds residue_agreement_statement_of_inputs exists_congruence_elt_of_activity h
  · obtain ⟨j, φ, g₀, h⟩ := ok.2.1 g m
    obtain ⟨a, u, ψ, x', e, k, o, c⟩ := exists_chart_of_etale_lift A P torsion_bound_of_projection_inputs assemble_translate_framework new residue_agreement_statement_of_inputs h.intervalProjection2.1 h.intervalProjection2.2 (x := x) ((h.on _ _ _).1 t).1
    have intervalProjection2 : ∀ b, ψ (g.t b) = a.t b := fun b => by rw [(c b).1, (h.t b).1]
    refine ⟨a, u, ψ, x', e, fun b => ⟨intervalProjection2 b, congrFun (((conn s _ _ (W.P j) (ψ.comp φ) (A.intervalProjection2 j).2.1 (uniformResidues_map (A.intervalProjection2 j).2.2.1 (ψ.comp φ)) _
      (matrixSubring2.isNormalizingFrame_map h.intervalProjection2.2.1 ψ)).1 _ (c b).2.1).unique (compatibility_map_comp (h.t b).2 ψ fun r => ?_) (c b).2)⟩, k, fun ξ y E => (o ξ y E).trans (h.on _ _ _).symm⟩
    have z : IsEtaleCoordinates g.t := (funext fun b => (h.t b).1 : g.t = φ ∘ _) ▸ ((etale_coordinate_ring_properties _ _ _ (A.intervalProjection2 j).1).2.2.2.1 _ φ).1.2 h.intervalProjection2.1
    have := ((shiftDerivation _ _ _ z).2 g.d g.dt).2 _ ψ ((a.d b).toLinearMap.toAddMonoidHom.comp ψ.toAddMonoidHom) (fun r r' => by
      simp [mul_comm]) r
    simpa [intervalProjection2, a.dt] using this
  · haveI := residueField_isAlgClosed4 v.V
    haveI := (CharP.charP_iff_prime_eq_zero hp.out).2 (natCast_prime_eq_zero_residue v)
    obtain ⟨j, ε, t⟩ := (new _ _ _ _ W _ H _ A p v P).1 y ⟨i, c⟩
    have q : ∀ l, residue _ (⟨_, c.2.2.1 l⟩ : v.V) ^ p ^ e = residue _ ⟨_, c.2.2.1 l⟩ := fun l => by
      rw [← map_pow, ← sub_eq_zero, ← map_sub]; exact residue_eq_zero_iff10.2 (k l)
    have n := A.theta_zero_ne_zero t.mem_hom_iff_intertwines t.le
    have r : ∀ l, residue _ (ε ⟨_, A.ratio_mem_baseChart l⟩) * residue _ (⟨_, c.2.2.1 (W.i j)⟩ : v.V) = residue _ (⟨_, c.2.2.1 l⟩ : v.V) := fun l =>
      (map_mul _ _ _).symm.trans (congrArg _ (Subtype.ext ((congrArg (· * _) (hMapVal A t (c := ⟨_, A.ratio_mem_baseChart l⟩) rfl)).trans (div_mul_div_cancel₀ n))))
    obtain ⟨R, _, φ, g, z, intervalProjection2, is, hCond, hSpec⟩ := A.bounded_of_bounded_mul j p e hp.out e0 _ ((residue _).comp ε) (mem_of_closure_generators A (RingHom.eqLocus ((iterateFrobenius _ p e).comp
      ((residue _).comp ε)) ((residue _).comp ε)) (fun b => by
        obtain ⟨z, u⟩ := exists_int_congr_residue A P b
        have := (residue_eq_of_p_dvd_sub (u y _ (t ⟨_, A.integer_mem_baseChart b⟩))).trans (map_intCast _ z)
        exact (congrArg (iterateFrobenius _ p e) this).trans ((map_intCast _ z).trans this.symm)) (fun l => by
        have := q l
        rw [← r l, mul_pow, q] at this
        exact mul_right_cancel₀ (right_ne_zero_of_mul (r i ▸ residue_ne_zero_iff_valuation_eq_one2.2 (by simp [c.2.1]))) this) fun a u b o _ =>
      left_inv_eq_right_inv (a := residue _ (ε a)) ((congrArg (_ * ·) u.symm).trans (by rw [← map_mul, mul_comm, o, map_one]))
        (by rw [RingHom.comp_apply, ← map_mul, ← map_mul, o, map_one, map_one]))
    obtain ⟨x, ⟨rfl, rfl⟩, -⟩ := (hElim2 _ _ φ intervalProjection2).1 v.V ε z hCond
    obtain ⟨a, u, ψ, x', rfl, w, o, -⟩ := exists_chart_of_etale_lift A P torsion_bound_of_projection_inputs assemble_translate_framework new residue_agreement_statement_of_inputs intervalProjection2 is t
    refine ⟨a, u, x', _, (o _ _ _).2 ⟨t, rfl⟩, fun f => (residue_eq_zero_iff10 (a := x' f ^ p ^ e - x' f)).1 ?_⟩
    obtain ⟨r₀, w⟩ := w f
    rw [map_sub, map_pow, residue_eq_of_p_dvd_sub (dvd_map_sub x' w)]
    exact sub_eq_zero.2 (hSpec r₀)
  · rintro M a ⟨R, _, δ, ι, h⟩ i f
    exact etaOfScale A P sat h

end PureShimura2.extendLie.ArithmeticComputability
