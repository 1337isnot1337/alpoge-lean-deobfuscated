/- Reading edition
Develops properties of chart algebras over étale data, including unique lifts to
p-adically complete rings, point correspondences, subring comparisons with preimage
subrings, étaleness of structure maps and morphism compatibility.
-/

import P.PureShimura.R.ReductionSchemeAxiomsAssembly
import P.PureShimura.S.SubringChartsAndValueCompatibility
import P.PureShimura.A.ArithmeticComputabilityAuxiliaries

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.ArithmeticComputability
open Matrix MvPolynomial NumberField PureShimura2.normProduct CompatibleTransport IsLocalRing
open Subring (inclusion)
open matrixSubring2 (EquivariantBasisChanges natSmulCancels)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {l N : ℕ} {H : Transfer4.WeightedLieData s.N l} {p : ℕ} [hp : Fact p.Prime] {v : Place2 p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.GaussianFiltrationData v M R} {δ' : W.GaussianFiltrationData v M' R'} {a : GaussianRayAgreement v C s M} {b : GaussianRayAgreement v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : Vec2 D.n ℝ} {α : SquareMatrix D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem mem_hom_iff_intertwines (h : Has2 a δ ι) : a ∈ W.chartAlgebraFamily v M := ⟨R, _, δ, ι, h⟩
theorem heightBound_of (h : Has2 a δ ι) {x} (t : a.On2 x y E) : δ.FieldInequalityAt (x.comp ι) y := ((h.on _ _ _).1 t).1
theorem exists_on_of_bound (h : Has2 a δ ι) {x : a.R →+* v.V} (t : δ.FieldInequalityAt (x.comp ι) y) : ∃ E, a.On2 x y E := ⟨_, (h.on _ _ _).2 ⟨t, rfl⟩⟩
theorem lift (torsion_bound_of_projection_inputs : UniversalLiftExists) (h : Has2 a δ ι) {T : Type} [CommRing T] (c : fiberTranslationCentralizer p T) (f : R →+* T) : ∃! f' : a.R →+* T, f'.comp ι = f :=
  ((torsion_bound_of_projection_inputs p _ R _ hp.out δ.inducedMap).2 _ ι h.cp).2.2.2.2.1 T f c
theorem huSpec3 (torsion_bound_of_projection_inputs : UniversalLiftExists) (h : Has2 a δ ι) {T : Type} [CommRing T] (c : fiberTranslationCentralizer p T) {f f' : a.R →+* T} (e : f.comp ι = f'.comp ι) : f = f' :=
  (lift torsion_bound_of_projection_inputs h c _).unique e rfl
theorem on (torsion_bound_of_projection_inputs : UniversalLiftExists) (P : W.GoodPrimeData N v) (h : Has2 a δ ι) {x₀} (t : δ.FieldInequalityAt x₀ y) : ∃ x, x.comp ι = x₀ ∧ ∃ E, a.On2 x y E := by
  obtain ⟨x, rfl, -⟩ := lift torsion_bound_of_projection_inputs h P.pr.2.2.1 x₀
  exact ⟨x, rfl, exists_on_of_bound h t⟩
omit hp in
def push (δ : W.GaussianFiltrationData v M R) (η : R →+* R') (inducedMap : EtaleCoordsWithDomainQuotient p (η ∘ δ.φ ∘ (W.P δ.j).t)) (x : R' →+* v.V) (t : δ.FieldInequalityAt (x.comp η) y) : W.GaussianFiltrationData v M R' :=
  ⟨δ.j, δ.S, δ.hModLoc, δ.wittAdditionPullback, η.comp δ.lam, δ.g.map η, inducedMap, matrixSubring2.equivariantFrame_map δ.iso η, x, y, t⟩
omit hp in
theorem le_of_le_intClosure_chart {O} {S T : Subring W.F} (o : W.PolynomialAction O M i S) (z : W.normalization4 (W.Z O i) ≤ T) (l : S ≤ W.normalization4 T) : S ≤ T := by
  obtain ⟨-, -, k, -, hkSpec, hkTrace, op⟩ := o
  obtain ⟨n, u⟩ := op 1 (one_mem _)
  have := inv_mem_of_isIntegral (z (IsIntegral.of_pow n.succ_pos (mul_one (k ^ (n + 1)) ▸ u)))
    (intClosure_le_of_le_intClosure (sup_le l ((le_sup_left.trans (le_intClosure.trans z)).trans le_intClosure)) hkTrace)
  exact fun a m => (op a m).elim fun _ u => mem_of_pow_mul_mem_of_inv_mem hkSpec this (z u)
omit hp in
theorem le_preimageSubring_of_evalHom {S : Subring W.F} {ε : S →+* v.V} (t : W.CoordinateFamily y (flattenMatrix v ε)) : S ≤ W.pullbackSubring2 y v.V.toSubring := fun a m =>
  (mem_preimageSubring_iff t.mem_hom_iff_intertwines).2 ⟨_, (ε _).2, t ⟨a, m⟩⟩
omit hp in
theorem left_supplement_of_base (hElim2 : HenselianLifting) {𝒢} (ok : W.isFiniteChartCover N 𝒢) (ε : W.S j →+* v.V) : ∃ (R : Type) (_ : CommRing R) (φ : W.S j →+* R) (g : SquareMatrix s.N R)
    (x : R →+* v.V), φ.Etale ∧ EquivariantBasisChanges (W.P j) W.𝒬 φ g ∧ x.comp φ = ε := by
  haveI := residueField_isAlgClosed4 v.V
  obtain ⟨a, -, φ, g, z, h, e⟩ := ok.2.2 j _ ((residue v.V).comp ε)
  obtain ⟨x, u, -⟩ := (hElim2 _ _ φ h.intervalProjection2.1).1 v.V ε z e
  exact ⟨_, _, φ, g, x, h.intervalProjection2.1, h.intervalProjection2.2, u.1⟩
theorem wittAdditionPullback (P : W.GoodPrimeData N v) (c : M.Coprime p) : IsPositiveMultipleOfThree (3 * M) ∧ (3 * M).Coprime p :=
  ⟨⟨Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => hp.out.ne_one (by simpa [e] using c)), dvd_mul_right _ _⟩,
    .mul_left ((hp.out.coprime_iff_not_dvd.2 fun u => P.pr.2.1 (u.mul_right N)).symm) c⟩
variable (A : W.FieldOfDefinition H N)
include A
omit hp
theorem constantLift_le_preimage (m : y ∈ D.X) {O} : constantLift W.F O ≤ W.pullbackSubring2 y O := lift_le2 fun c u => (mem_preimageSubring_iff m).2 ⟨_, u, A.eval_apply2 m c⟩
theorem intClosure_chart_le_preimage (c : LocalAlgebraicChart v C i y) : W.normalization4 (W.Z v.V.toSubring i) ≤ W.pullbackSubring2 y v.V.toSubring := fun a m =>
  have e := consistentBlockSum_ev c.1 ⟨a, ((A.reg y c.1 i).1 c.2.1).2 (intClosure_mono (chartSubring_mono le_top) m)⟩
  (mem_preimageSubring_iff c.1).2 ⟨_, e.int (fun _ u => (mem_preimageSubring_iff c.1).1 (chartSubring_le (constantLift_le_preimage A c.1) (fun l => (mem_preimageSubring_iff c.1).2 ⟨_, c.2.2.1 l, A.hasValue_ratio_theta c.1 c.2.1 l⟩) u)) m, e⟩
theorem phi_etale (etale_coordinate_ring_properties : EtaleCoordinateProperties) (δ : W.GaussianFiltrationData v M R) : δ.φ.Etale := ((etale_coordinate_ring_properties _ _ _ (A.intervalProjection2 δ.j).1).2.2.2.1 R δ.φ).1.1 δ.inducedMap.1
theorem lam_etale (etale_coordinate_ring_properties : EtaleCoordinateProperties) (δ : W.GaussianFiltrationData v M R) : δ.lam.Etale :=
  ((etale_coordinate_ring_properties _ _ _ (((etale_coordinate_ring_properties _ _ _ (A.intervalProjection2 δ.j).1).2.2.2.1 _ _).1.2 δ.hModLoc.intervalProjection2)).2.2.2.1 R δ.lam).1.1 δ.inducedMap.1
theorem hMapVal {ε : W.S j →+* ℂ} (t : W.CoordinateFamily y ε) {l} {c : W.S j} (e : c.1 = W.f (W.i j) l) : ε c = C.θ 3 y l / C.θ 3 y (W.i j) :=
  (t c).model_hom_ext_of_projection (e ▸ A.hasValue_ratio_theta t.mem_hom_iff_intertwines (A.theta_zero_ne_zero t.mem_hom_iff_intertwines t.le) l)
theorem mem_of_closure_generators (T : Subring (W.S j)) (k : ∀ a, ⟨_, A.integer_mem_baseChart a⟩ ∈ T) (f : ∀ l, ⟨_, A.ratio_mem_baseChart l⟩ ∈ T)
    (u : ∀ a ∈ T, ∀ b, a * b = 1 → a = N ∨ a = ⟨_, A.generator_mem_baseChart j⟩ → b ∈ T) (a : W.S j) : a ∈ T := by
  have k' : ∀ a, W.κ a ∈ T.map (W.S j).subtype := fun a => ⟨_, k a, rfl⟩
  have f' : ∀ l, W.f (W.i j) l ∈ T.map (W.S j).subtype := fun l => ⟨_, f l, rfl⟩
  obtain ⟨c, m, e⟩ := eval_mem_of_coeffs_mem k' f' (W.U j)
  obtain rfl : c = ⟨_, A.generator_mem_baseChart j⟩ := Subtype.ext e
  obtain ⟨c, m, e⟩ := A.S_le_iff.2 ⟨⟨k', f'⟩, ⟨⟨_, (A.S_le_iff.1 le_rfl).2.1⟩, u N (natCast_mem _ _) _
    (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne'))) (.inl rfl), rfl⟩, ⟨_, (A.S_le_iff.1 le_rfl).2.2⟩,
    u _ m _ (Subtype.ext (mul_inv_cancel₀ (A.gen j).2.1)) (.inr rfl), rfl⟩ a.2
  exact Subtype.ext e ▸ m
variable (P : W.GoodPrimeData N v)
include P
theorem exists_int_congr_residue (c : 𝓞 K) : ∃ z : ℤ, ∀ y (w : v.V), W.consistentBlockSum y (W.κ c) w → (p : v.V) ∣ w - z := by
  by_cases m : ((c : K) : ℂ) ∈ v.V
  · obtain ⟨z, u⟩ := P.pr.2.2.2 _ (c : K).2 m
    exact ⟨z, fun y w e => ⟨⟨_, u⟩, Subtype.ext ((congrArg (· - (z : ℂ)) (e.model_hom_ext_of_projection (A.consistentBlockSum_kappa e.1 c))).trans
      (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 P.pr.1.ne_zero)).symm)⟩⟩
  · exact ⟨0, fun y w e => (m (e.model_hom_ext_of_projection (A.consistentBlockSum_kappa e.1 c) ▸ w.2)).elim⟩
include hp
theorem mk (torsion_bound_of_projection_inputs : UniversalLiftExists) (residue_agreement_statement_of_inputs : chartAlgebraExistence) (δ : W.GaussianFiltrationData v M R) : ∃ a ι, Has2 a δ ι := by
  obtain ⟨Q, _, ι, c⟩ := (torsion_bound_of_projection_inputs p _ R _ hp.out δ.inducedMap).1
  obtain ⟨a, e, h⟩ := residue_agreement_statement_of_inputs _ _ _ _ W _ H _ A p v P M R δ Q ι c
  exact ⟨a, _, h⟩
theorem exists_over_of_morphism (torsion_bound_of_projection_inputs : UniversalLiftExists) (exists_congruence_elt_of_activity : chartMorphismUniqueness) (h : Has2 a δ ι) (h' : Has2 b δ' ι') {baseHom3} (m : δ.IsTransition δ' α baseHom3) {x : a.R →+* v.V} {x' : b.R →+* v.V}
    (e : (x.comp ι).comp baseHom3 = x'.comp ι') : ∃ η c, x.comp η = x' ∧ Over a b η c α := by
  obtain ⟨⟨η, u, -⟩, k⟩ := exists_congruence_elt_of_activity _ _ _ _ W _ H _ A p v P M R δ a ι h M' R' δ' b ι' baseHom3 h'
  obtain ⟨c, o⟩ := (k η u).1 α m
  exact ⟨η, c, huSpec3 torsion_bound_of_projection_inputs h' P.pr.2.2.1 (by rw [RingHom.comp_assoc, u]; exact e), o⟩
theorem mutuallyComparable_of_hom (exists_congruence_elt_of_activity : chartMorphismUniqueness) (h : Has2 a δ ι) (h' : Has2 b δ' ι') {baseHom3} (m : δ.Condition δ' baseHom3) (k : ∀ x y, δ.FieldInequalityAt x y → δ'.FieldInequalityAt (x.comp baseHom3) y)
    {η : b.R →+* a.R} (e : η.comp ι' = ι.comp baseHom3) : RestrictsAlong a b η :=
  ((exists_congruence_elt_of_activity _ _ _ _ W _ H _ A p v P M R δ a ι h M' R' δ' b ι' baseHom3 h').2 η e).2 m k

end PureShimura2.extendLie.ArithmeticComputability
