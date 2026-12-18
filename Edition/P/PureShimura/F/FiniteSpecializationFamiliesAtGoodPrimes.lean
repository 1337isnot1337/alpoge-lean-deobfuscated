/- Reading edition
Constructs finitely many specialization data for each chart so every valued point
specializes through one of them, then assembles the corresponding global statement from
listed inputs.
-/

import P.PureShimura.R.ResidueFieldsAndPointSpecialization

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.pointAtSix
open Matrix MvPolynomial NumberField PureShimura2.normProduct CompatibleTransport
open Subring (inclusion closure)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {y y' : Vec2 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : SquareMatrix D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → SquareMatrix D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : Place2 p} {H : Transfer4.WeightedLieData s.N l}
open IsLocalRing
variable (A : W.FieldOfDefinition H N) (P : W.GoodPrimeData N v)
include A P
theorem weightedColumnBlocks [Fact p.Prime] (etale_coordinate_ring_properties : EtaleCoordinateProperties) (cmp : HolomorphicCoordinateHeightComparison) (pushout_with_derivations_exists : PushoutProperties) (hElim2 : HenselianLifting) (cast_val_of_dvd : PeriodRepresentationOfChartBounds) (level2 : uniformGeneralTypeBound) {𝒢} (G : W.isFiniteChartCover N 𝒢) (L : IsPositiveMultipleOfThree M)
    (c : M.Coprime p) (j) : ∃ (ι : Type) (_ : Finite ι) (R : ι → Type) (_ : ∀ a, CommRing (R a)) (δ : ∀ a, W.GaussianFiltrationData v M (R a)),
      (∀ a, j = (δ a).j) ∧ ∀ (ε : W.S j →+* v.V) y, W.CoordinateFamily y (flattenMatrix v ε) → ∃ a x, (δ a).FieldInequalityAt x y := by
  obtain ⟨S, r, le, -⟩ := level2 D C s K W l H N A p v P M j ∅ L c (by simp)
  obtain ⟨ι, _, Q, _, μ, q, f⟩ := etale_cover etale_coordinate_ring_properties cmp pushout_with_derivations_exists hElim2 cast_val_of_dvd (A.intervalProjection2 j).1 r.intervalProjection2 P.pr.1 v (fun _ _ φ => ∃ g, matrixSubring2.EquivariantBasisChanges (W.P j) W.𝒬 φ g)
    (fun _ _ _ _ _ η ⟨_, h⟩ => ⟨_, equivariantBasisChanges_map3 h η⟩) fun k _ _ x => let ⟨a, _, φ, g, y, h, e⟩ := G.2.2 j k x; ⟨a.R, _, φ, y, h.intervalProjection2.1, ⟨g, h.intervalProjection2.2⟩, e⟩
  choose q g q' using q
  refine ⟨{a // ∃ (x : Q a →+* v.V) (y : _), W.CoordinateFamily y ((flattenMatrix v x).comp (μ a))}, inferInstance, fun a => Q a, inferInstance,
    fun a => ⟨j, S, r, c, μ a, g a, q a, q' a, a.2⟩, fun _ => rfl, fun ε y h => ?_⟩
  have i : S ≤ W.normalization4 (W.S j ⊔ constantLift W.F v.V.toSubring) := le.trans (sup_le (le_sup_left.trans le_intClosure) (inf_le_right.trans (intClosure_mono A.chartSubring_le_sup)))
  have hSupLe : W.S j ⊔ constantLift W.F v.V.toSubring ≤ W.pullbackSubring2 y v.V.toSubring := sup_le (fun a m => (mem_preimageSubring_iff h.mem_hom_iff_intertwines).2 ⟨_, (ε ⟨a, m⟩).2, h ⟨a, m⟩⟩)
    (lift_le2 fun c m => (mem_preimageSubring_iff h.mem_hom_iff_intertwines).2 ⟨_, m, A.eval_apply2 h.mem_hom_iff_intertwines c⟩)
  obtain ⟨ε', t⟩ := exists_evalHom_to_valuation (S := S) v fun a m =>
    have e := consistentBlockSum_ev h.mem_hom_iff_intertwines ⟨a, A.intClosure_le_domain_of_baseChart h.mem_hom_iff_intertwines h.le (intClosure_mono (sup_le_sup_left (constantLift_mono le_top) _) (i m))⟩
    ⟨_, e.int (fun s n => (mem_preimageSubring_iff h.mem_hom_iff_intertwines).1 (hSupLe n)) (i m), e⟩
  obtain ⟨a, x, rfl⟩ := f ε'
  exact ⟨⟨a, x, y, t⟩, x, t⟩
omit A P in
theorem main_assembly4 (etale_coordinate_ring_properties : EtaleCoordinateProperties) (cmp : HolomorphicCoordinateHeightComparison) (pushout_with_derivations_exists : PushoutProperties) (push : LiftingStatement5) (hElim2 : HenselianLifting) (cast_val_of_dvd : PeriodRepresentationOfChartBounds) (pt : MixedArithmeticStatement) (level2 : uniformGeneralTypeBound) : exists_canonical_frobenius_evaluation := by
  refine fun D C s K W l H N A p _ v P => ⟨fun _ => exists_chart_specialization_of_local A P, fun M j S h ε y R _ φ g x c t intervalProjection2 is e => ?_, fun 𝒢 G M L c => ?_⟩
  · obtain ⟨Q, _, η, η', ζ, g1, e1, rfl, rfl, q⟩ := push _ R _ ((boundedHomInputs_iff_etale A etale_coordinate_ring_properties φ).2 intervalProjection2) p _ _ _ φ _ _ x ε P.pr.1 h.intervalProjection2 inferInstance (natCast_mem_maximalIdeal2 v)
      (fun a m => by simpa using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem m : -a ∈ maximalIdeal _)) e
    exact ⟨Q, _, ⟨j, S, h, c, η', _, e1 ▸ g1, e1 ▸ equivariantBasisChanges_map3 is η, ζ, y, t⟩, η, ζ, rfl, rfl, rfl, DFunLike.congr_fun e1, rfl, t, q⟩
  choose ι _ R _ δ e h using weightedColumnBlocks A P etale_coordinate_ring_properties cmp pushout_with_derivations_exists hElim2 cast_val_of_dvd level2 G L c
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin (Σ j, ι j)
  refine ⟨n, fun a => R _ (f.symm a).2, inferInstance, fun a => δ _ (f.symm a).2, fun y i => ?_, fun j k _ _ ξ z => ?_⟩
  · obtain ⟨j, ε, t⟩ := exists_chart_specialization_of_local A P i
    obtain ⟨a, q⟩ := h j ε y t
    exact (f.symm.surjective.exists (p := fun a => ∃ x, (δ _ a.2).FieldInequalityAt x y)).1 ⟨⟨j, a⟩, q⟩
  choose φ intervalProjection2 e1 e2 using fun a => squareInterp A etale_coordinate_ring_properties (δ j a) (e j a)
  obtain ⟨E, hE⟩ := (cast_val_of_dvd _ _ _ φ intervalProjection2).2 (((maximalIdeal v.V).comap (integersToValuation A v.V)).map (kappaRestrict A j)) fun 𝔪 m le => by
    obtain ⟨ε, y, t, rfl⟩ := reduce2 A P etale_coordinate_ring_properties hElim2 pt 𝔪 (Ideal.map_le_iff_le_comap.1 le)
    obtain ⟨a, x, q⟩ := h j ε y t
    exact ⟨a, _, RingHom.ker_isPrime ((residue v.V).comp x), by rw [RingHom.comap_ker, specialization_unique2 t (e2 a x y q), RingHom.comp_assoc]⟩
  obtain ⟨a, -, x, rfl⟩ := hE k ξ ((Ideal.map_le_iff_le_comap (K := RingHom.ker ξ)).2 fun a m =>
    z _ a rfl ((v.V.valuation_lt_one_iff _).1 m))
  exact (f.symm.surjective.exists (p := fun c => ∃ (e : j = (δ _ c.2).j) (x' : R _ c.2 →+* k),
    ∀ b, x.comp (φ a) b = x' ((δ _ c.2).φ ⟨b.1, e ▸ b.2⟩))).1 ⟨⟨j, a⟩, e j a, x, fun b => congrArg x (e1 a b)⟩
end PureShimura2.extendLie.pointAtSix
