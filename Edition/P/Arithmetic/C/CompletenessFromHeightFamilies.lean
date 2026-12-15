/- Reading edition
Proves the completeness statement for curves of genus g with m marked points from the
final hypothesis bundle, by choosing, for each generic parameter slot, a Weil height
family that realises a height bound.
-/

import P.Arithmetic.H.HypothesisBundleChainSecondHalf

noncomputable section
namespace ArithmeticCore.Pipeline
open CategoryTheory AlgebraicGeometry SmoothCurveData

namespace CompletenessProof

theorem is_unit_div {L : Type} [Field L] {C : Subring L} {x y : L} (h : IsSubringUnit C x) (h' : IsSubringUnit C y) :
    IsSubringUnit C (x / y) :=
  ⟨div_ne_zero h.1 h'.1, by rw [div_eq_mul_inv]; exact mul_mem h.2.1 h'.2.2,
    by rw [inv_div, div_eq_mul_inv]; exact mul_mem h'.2.1 h.2.2⟩

theorem stageSlot (h : HypDescent) {m : ℕ} (σ : PointedAtlas m) : ∃ Φ : WeilFamily2, ∀ (F : Type) [Field F] (P : Pair F)
    (E : Type) [Field E] [NumberField E] [Algebra F E] (τ : P.Split2 E m),
    σ.HasRelativeHeightBounds E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = localRing2 (τ.y j).centre2} →
      ∃ w, Φ.HasHeight2 Φ.s Φ.r Φ.k m P w := by
  obtain ⟨S⟩ := h.existsSystem σ.K σ.L m σ.Q σ.d 16 σ.A
  have con : GeometricallyConnected S.π := h.geometricallyConnected σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨θ, c, l, hθ, hlSpec, hc⟩ := h.existsChart2 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨Z, z, f, hz, hzNe, eqn, hf, supp⟩ := h.existsProjection σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨coeffs, n, n', s, r, hRel⟩ := h.localData17 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num) l
    (fun y => c y / f y) fun j hj b χ hχ y hy => by
      have := is_unit_div (hc j hj b χ hχ y hy) (hf j hj b χ hχ y hy)
      rwa [one_mul, div_div_div_comm, mul_div_assoc, ← map_div₀, div_div] at this
  refine ⟨⟨⟨⟨S.X.X, S.T.X, S.π, S.T.b, θ, hθ, c, hlSpec⟩, Z, z, f, eqn⟩, n, n', s, r, 16, coeffs, by norm_num, hRel⟩, ?_⟩
  rintro F _ P E _ _ _ τ ⟨φ⟩
  obtain ⟨t, i, sq, hi⟩ := h.existsSquare σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num) σ.j σ.mem E τ.C _ f φ hf
  obtain ⟨u, hu, hu'⟩ := hRel ((τ.x.1 ≫ i) (IsLocalRing.closedPoint E))
  obtain ⟨a, ha⟩ := (WeightedCopyFamily.effective_height_results.heightResults _ E _ (τ.x.1 ≫ i) s).1.2 ⟨_, hu⟩
  obtain ⟨b, hb⟩ := (WeightedCopyFamily.effective_height_results.heightResults _ E _ (τ.x.1 ≫ i) r).1.2 ⟨_, hu'⟩
  refine ⟨_, E, _, inferInstance, _, τ, t, i, a, b, sq, ?_, ha, hb, rfl⟩
  obtain ⟨-, e, he⟩ := weighted_copy_family_properties.hKernelInput E τ.C
  rw [τ.divisor]
  refine Set.ext fun p => ((supp _).trans (hi p)).trans ⟨?_, ?_⟩
  · rintro ⟨O, ⟨j, hj⟩, hO⟩
    exact ⟨j, e.injective (Subtype.ext (ValuationSubring.toSubring_injective
      ((he _).1.trans (hj.symm.trans (hO.trans (he _).1.symm)))))⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(e _).1, ⟨j, (he _).1⟩, (he _).1⟩

end CompletenessProof

theorem complete_of_descent_hypotheses (h : HypDescent) : SmoothCurveData.Complete2 := by
  intro g m hyp
  obtain ⟨N, σ, hσ⟩ := h.generic2 g m hyp
  choose Φ hΦ using fun i => CompletenessProof.stageSlot h (σ i)
  refine ⟨N, Φ, fun F _ _ P hg hm => ?_⟩
  obtain ⟨M, _, _, _, y, e, inj, H⟩ := h.descend F P m hm
  obtain ⟨i, hi⟩ := hσ M y (e.trans hg) inj
  obtain ⟨E, _, _, _, τ, hτ⟩ := H _ hi
  exact ⟨i, hΦ i F P E τ hτ⟩

end ArithmeticCore.Pipeline
