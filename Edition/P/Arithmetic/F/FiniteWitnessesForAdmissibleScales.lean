/- Reading edition
Extracts a finite subset preserving support and scale admissibility in every superset and
uses such witnesses to establish the period representation property.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V WithZero SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly Localization5
open scoped Classical

namespace FiniteScaleWitnesses
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem finite_pairs {Φ : WeilFamily2} {d : Derivation K L L} (S : DifferentialWeilData Φ d) (Δ : QuadraticRecursion K L) (g : ℕ) (x : Place2 K L)
    (y : Fin m → Place2 K L) (b : Set K) (h : Δ.SupportedIn g x y b) (h' : ScaledPowerBound S x Δ.u b) :
    ∃ s : Finset K, ↑s ⊆ b ∧ ∀ b' : Set K, ↑s ⊆ b' → Δ.SupportedIn g x y b' ∧ ScaledPowerBound S x Δ.u b' := by
  obtain ⟨i, a, hi⟩ := h'
  let t : Set K := ((Set.range fun i => x.ev (Δ.w i)) ∪
    Set.range fun p : Fin Δ.n × Fin Δ.n × Fin Δ.n => Δ.q p.1 p.2.1 p.2.2) ∪
    ((Set.range fun p : Set.Icc (2 * g) (4 * g + 1) × Fin m => (y p.2).ev (Δ.z p.1)) ∪
      Set.range fun j => x.ev (d Δ.u ^ Φ.k * S.B j / S.A i))
  have htFinite : t.Finite := ((Set.finite_range _).union (Set.finite_range _)).union
    ((Set.finite_range _).union (Set.finite_range _))
  refine ⟨htFinite.toFinset, ?_, fun b' hb => ?_⟩
  · rw [htFinite.coe_toFinset]
    rintro _ ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩ | ⟨p, rfl⟩)
    exacts [h.1 _, h.2.1 _ _ _, h.2.2 _ p.1.2 _, (hi p).2]
  · rw [htFinite.coe_toFinset] at hb
    exact ⟨⟨fun i => hb (.inl (.inl ⟨i, rfl⟩)), fun i a a' => hb (.inl (.inr ⟨(i, a, a'), rfl⟩)),
      fun k hk j => hb (.inr (.inl ⟨(⟨k, hk⟩, j), rfl⟩))⟩, i, a, fun j => ⟨(hi j).1, hb (.inr (.inr ⟨j, rfl⟩))⟩⟩

end FiniteScaleWitnesses

theorem period_representation_of_finite_data (h : WithHeightBoundAtDim) : CurveHeightHypotheses.FiniteGrowthFamilyExists := by
  intro K L _ _ _ _ _ _ Φ d S m x y ap hg low
  have ex : ∀ W : ValuationSubring K, ∃ (Δ : QuadraticRecursion K L) (s : Finset K), Set.range (Rat.cast : ℚ → K) ⊆ W →
      Δ.Good (genus2 K L) x ∧ ↑s ⊆ (W : Set K) ∧
        ∀ b' : Set K, ↑s ⊆ b' → Δ.SupportedIn (genus2 K L) x y b' ∧ ScaledPowerBound S x Δ.u b' := fun W => by
    by_cases hW : Set.range (Rat.cast : ℚ → K) ⊆ W
    · obtain ⟨Δ, good, wi, hGood⟩ := h.heightBoundAtDim2 K L W (fun q => hW ⟨q, rfl⟩) Φ d S m x y ap hg low
      obtain ⟨s, hs⟩ := FiniteScaleWitnesses.finite_pairs S Δ _ x y _ wi hGood
      exact ⟨Δ, s, fun _ => ⟨good, hs⟩⟩
    · exact ⟨⟨0, 0, 0, 0, 0⟩, ∅, fun c => (hW c).elim⟩
  choose Δ s hs using ex
  obtain ⟨T, hT, hTSpec⟩ := (h.structureValue K).2 _ s fun W hW => (hs W hW).2.1
  refine ⟨T.image Δ, fun Δ' h' => ?_, fun W hW => ?_⟩
  · obtain ⟨W, w, rfl⟩ := Finset.mem_image.1 h'
    exact (hs W (hT W w)).1
  · obtain ⟨W', w, le⟩ := hTSpec W (Set.range_subset_iff.2 hW)
    exact ⟨Δ W', Finset.mem_image_of_mem _ w, (hs W' (hT W' w)).2.2 _ le⟩

end ArithmeticCore.Pipeline.CurveHeightHypotheses
