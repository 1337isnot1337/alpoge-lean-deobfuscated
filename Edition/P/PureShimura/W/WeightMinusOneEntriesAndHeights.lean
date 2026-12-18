/- Reading edition
Expresses weight minus one coordinates of a lower-triangular conjugated exponential
through matrix entries, then uses this to propagate height bounds from parametrisation
coefficients to the coefficients of the logarithmic coordinates.
-/

import P.PureShimura.E.EtaleTransferOfHeightGrowth
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.AuxiliaryHypothesis
open Matrix Filter MvPowerSeries LatticeModel LatticeModel.TriBits

theorem weight_neg_one_entry_formula {n l : ℕ} {H : Transfer4.WeightedLieData n l} {μ} {A : Type} [CommRing A] (G : TaggedIndex H μ A) {h W : Vec2 n A} (e : h = G.h) {Y : SquareMatrix n A}
    (lo : ActiveKeysBounded H μ ⊤ W) (f : isWeightTriangular H μ (Y * ex H W)) {a} (w : H.wt a ⬝ᵥ μ = -1) :
    W a = -(∑ b, Y a b * h b + ∑ b, (Y a b - (1 : SquareMatrix n A) a b) * W b) := by
  have z : ((Y * ex H W) *ᵥ G.h) a = 0 := Finset.sum_eq_zero (s := Finset.univ) (f := fun b => (Y * ex H W) a b * G.h b)
    fun b _ => by
      by_cases y : G.h b = 0
      · rw [y, mul_zero]
      · exact mul_eq_zero_of_left (f a b (by rw [w, show H.wt b = 0 from G.gradingElement_weight_zero b y]; simp)) _
  rw [← mulVec_mulVec, G.exp_mulVec_gradingElement lo, mulVec_add, ← e, Pi.add_apply] at z
  show _ = -((Y *ᵥ h) a + ((Y - 1) *ᵥ W) a)
  rw [sub_mulVec, one_mulVec, Pi.sub_apply]
  linear_combination z

theorem embedding6 : LiftCoeffHeightBound := fun D C s K N g d J _ => by
  let ι := {z : ℝ × (g.R →+* ℂ) × (g.R →+* MvPowerSeries (Fin d) ℂ) × Vec2 s.s.N (MvPowerSeries (Fin d) ℂ) // 2 ≤ z.1 ∧
    (∀ a, z.2.1 (g.o a) = (a : K)) ∧ Formula (d := d) s g z.2.1 z.2.2.1 z.2.2.2 ∧
    ∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → HasBoundedDenominator2 z.1 ((z.2.2.1 (g.f j)).coeff ν)}
  have hX : ∀ i : ι, 2 ≤ i.1.1 := fun i => i.2.1
  suffices h : Vfin (lowDegreeCoeffSubring (Fin d) (polyGrowthSubring hX) (J + 1)) fun i => i.1.2.2.2 by
    haveI := (Finsupp.finite_of_degree_le (σ := Fin d) J).to_subtype
    obtain ⟨c, hc⟩ := exists_uniform_galoisWitness_pow hX (fun z : Fin s.s.N × {ν : Fin d →₀ ℕ | ν.degree ≤ J} => co z.2.1 fun i => i.1.2.2.2 z.1)
      fun z => h _ _ (Nat.lt_succ_of_le z.2.2)
    exact ⟨c, fun X x ψ W a b e f i ν l => hc (i, ⟨ν, l⟩) ⟨(X, x, ψ, W), a, b, e, f⟩⟩
  obtain ⟨h, h1, h2⟩ := g.eta
  let Ψ : g.R →+* ι → MvPowerSeries (Fin d) ℂ := RingHom.pi fun i => i.1.2.2.1
  have a1 : Set.range g.o ∪ Set.range g.f ⊆ (lowDegreeCoeffSubring (Fin d) (polyGrowthSubring hX) (J + 1)).comap Ψ := by
    rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
    · rw [SetLike.mem_coe, Subring.mem_comap, show Ψ (g.o a) = fun _ => .C ((a : K) : ℂ) from
        funext fun i => (i.2.2.2.1.pt.2 a).trans (congrArg _ (i.2.2.1 a))]
      exact const_mem_jet_subring (const_mem_growth_subring_of_isAlgebraic hX (a.isIntegral_coe.map (algebraMap K ℂ).toIntAlgHom).isAlgebraic)
    · exact fun ν e => ⟨1, fun i => by rw [pow_one]; exact i.2.2.2.2 j ν (Nat.le_of_lt_succ e)⟩
  have a2 := mem_jet_subring_of_etale hX h2 (fun i => i.1.2.2.1) (J + 1) fun r => (Subring.closure_le (t := (lowDegreeCoeffSubring (Fin d) (polyGrowthSubring hX) (J + 1)).comap Ψ)).2 (Set.insert_subset
    (inv_mem_jet_subring_of_mul_eq_one hX (a := Ψ h) (b := Ψ h⁻¹.1) (Subring.closure_le.2 a1 h1) (by rw [← map_mul, h.mul_inv, map_one])) a1) r.2
  choose Y hConst6 hFixed51 hDeriv17 using fun i : ι => i.2.2.2.1.existsLift2
  have hCoeffZeroEq : ∀ a b, co 0 (fun i => Y i a b) = fun _ => (1 : SquareMatrix _ ℂ) a b := fun a b => funext fun i => congrFun₂ (hConst6 i) a b
  have hY : ∀ k ≤ J + 1, entrywiseIn (lowDegreeCoeffSubring (Fin d) (polyGrowthSubring hX) k) Y := fun k => by
    induction k with
    | zero => exact fun _ _ _ _ e => absurd e (Nat.not_lt_zero _)
    | succ k ih =>
      refine fun e a b => mem_jet_succ_of_pderiv_mem (fun _ => inv_mem_growth_subring hX) (hCoeffZeroEq a b ▸ entries_in_subring_one a b) fun j => ?_
      rw [show (fun i => pderiv j (Y i a b)) = _ from funext fun i => congrFun₂ (hDeriv17 i (pderiv j)) a b]
      refine entrywiseIn.mul (Vfin.ad fun c => ?_) (ih (by omega)) a b
      simp only [Finset.sum_apply]
      exact sum_mem_pointwise fun l => mul_mem (pderiv_mem_jet_subring j (jet_subring_antitone e (a2 _))) (jet_subring_antitone (by omega) (a2 _))
  let τ : ℚ →+* MvPowerSeries (Fin d) ℂ := MvPowerSeries.C.comp (algebraMap ℚ ℂ)
  have G := (tagged_index_rat s).map τ
  suffices h : ∀ k ≤ J + 1, Vfin (lowDegreeCoeffSubring (Fin d) (polyGrowthSubring hX) k) fun i => i.1.2.2.2 from h _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ _ _ e => absurd e (Nat.not_lt_zero _)
  | succ k ih =>
    intro e a
    by_cases w : s.H.wt a ⬝ᵥ s.μ = -1
    swap
    · rw [show (fun i : ι => i.1.2.2.2 a) = 0 from funext fun i => by_contra fun z => w (i.2.2.2.1.low.1 a z).1]
      exact zero_mem _
    have := neg_mem (add_mem (sum_mem_pointwise fun b => mul_mem (hY _ e a b) (const_mem_jet_subring (const_mem_growth_subring_of_isAlgebraic hX (is_algebraic_rat_cast ((tagged_index_rat s).h b)))))
      (sum_mem_pointwise fun b => mul_mem_jet_succ_of_const_zero (sub_mem (hY _ e a b) (entries_in_subring_one a b)) (by
        rw [map_sub, hCoeffZeroEq, sub_eq_zero]
        exact funext fun i => by simp [co, one_apply, apply_ite]) (ih (by omega) b)))
    rw [show (fun i : ι => i.1.2.2.2 a) = _ from funext fun i => weight_neg_one_entry_formula G ((tagged_index_rat s).comp_eq2 τ G) i.2.2.2.1.low.1 (hFixed51 i) w]
    exact this

end PureShimura2.TangentSymplecticCorrespondence.AuxiliaryHypothesis
