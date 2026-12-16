/- Reading edition
Proves that when a cone input filtration preserves joins, the distance between
place-evaluated images of two adapted partition paths equals the distance between their
centered filtrations.
-/

module

public import P.ZeroEstimates.F.FrobeniusLiftIntersectionGrowth
public import P.ZeroEstimates.F.FiniteFiltrationLiftIsometry
public import P.ZeroEstimates.B.BasicStepFiltrationApproximation

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone PrimeCoordinates

theorem dist_nu_eq_dist_centered {A : ArithmeticModel} (h : FiltrationPreservesJoins A) (ℓ : Nat.Primes) {x x' : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted)
    (hx' : x'.IsFinitelyAdapted) : dist ((A.pl ℓ).nu2 (A.F x)) ((A.pl ℓ).nu2 (A.F x')) = dist (A.F x).center2 (A.F x').center2 := by
  have hex : ∀ {a b : A.M.F}, CenteredFiltrations.TakesBasicValues A a → CenteredFiltrations.TakesBasicValues A b → ∀ c c',
      (A.pl ℓ).placeImage (a.step c ⊔ b.step c') = (A.pl ℓ).placeImage (a.step c) ⊔ (A.pl ℓ).placeImage (b.step c') := by
    intro a b ha hb c c'
    have e := h ℓ _ (ha c) _ (hb c')
    simpa only [A.embeddingEq] using e
  have ha : CenteredFiltrations.TakesBasicValues A (A.F x).center2 := fun c => CenteredFiltrations.basic_valued_of_adapted2 hx _
  have hb : CenteredFiltrations.TakesBasicValues A (A.F x').center2 := fun c => CenteredFiltrations.basic_valued_of_adapted2 hx' _
  show dist ((A.pl ℓ).lubMap (A.F x).center2) ((A.pl ℓ).lubMap (A.F x').center2) = _
  have hLubMapDistLe : ∀ y z : A.M.F, dist ((A.pl ℓ).lubMap y) ((A.pl ℓ).lubMap z) ≤ dist y z := fun y z => by
    simpa using (A.pl ℓ).lipschitz_map2.dist_le_mul y z
  refine le_antisymm (hLubMapDistLe _ _) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨a', fa, pa, hAApprox⟩ := CenteredFiltrations.exists_finite_step_approx2 (A.pl ℓ).mass_eq_one ha (ε := ε / 4) (by positivity)
  obtain ⟨b', fb, pb, hBApprox⟩ := CenteredFiltrations.exists_finite_step_approx2 (A.pl ℓ).mass_eq_one hb (ε := ε / 4) (by positivity)
  have e := CenteredFiltrations.dist_lub_map_eq_of_lift_sup (A.pl ℓ) fa fb (hex pa pb)
  have l1 := hLubMapDistLe (A.F x).center2 a'
  have hCenteredBEstimate := hLubMapDistLe (A.F x').center2 b'
  have t1 := dist_triangle4 (A.F x).center2 a' b' (A.F x').center2
  have t2 := dist_triangle4 ((A.pl ℓ).lubMap a') ((A.pl ℓ).lubMap (A.F x).center2) ((A.pl ℓ).lubMap (A.F x').center2)
    ((A.pl ℓ).lubMap b')
  have c1 := dist_comm ((A.pl ℓ).lubMap a') ((A.pl ℓ).lubMap (A.F x).center2)
  have c2 := dist_comm b' (A.F x').center2
  linarith

end ZeroEstimates
