/- Reading edition
Shows pointwise operator realizations are closed under algebra operations and determine
operators uniquely, with local operator congruence lemmas, giving conditions under which
the model is integrable.
-/

import P.Varieties.K.KahlerChartModelDefinitions

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel
namespace OperatorRealizationLemmas
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : FormFiberModel n V} {Z : KahlerManifold n} {K : SectionHilbertModel G Z}
  {X Y : K.S →L[ℂ] K.S} {a b : Z.M → V →L[ℂ] V}

theorem mul (h : K.IntertwinesPointwise X a) (h' : K.IntertwinesPointwise Y b) : K.IntertwinesPointwise (X * Y) fun x => a x * b x := fun s x =>
  (h _ x).trans (congrArg (a x) (h' s x))
theorem sub2 (h : K.IntertwinesPointwise X a) (h' : K.IntertwinesPointwise Y b) : K.IntertwinesPointwise (X - Y) fun x => a x - b x := fun s x => by
  rw [ContinuousLinearMap.sub_apply, map_sub, Pi.sub_apply, h, h']; rfl
theorem smul (c : ℂ) (h : K.IntertwinesPointwise X a) : K.IntertwinesPointwise (c • X) fun x => c • a x := fun s x => by
  rw [ContinuousLinearMap.smul_apply, map_smul, Pi.smul_apply, h]; rfl
theorem compatible_zero3 : K.IntertwinesPointwise 0 fun _ => 0 := fun s x => by simp
theorem pow (h : K.IntertwinesPointwise X a) (m : ℕ) : K.IntertwinesPointwise (X ^ m) fun x => a x ^ m := by
  induction m with
  | zero => exact fun s x => by simp
  | succ m ih => simpa only [pow_succ] using mul ih h
theorem eq_of_compatible_action (h : K.IntertwinesPointwise X a) (h' : K.IntertwinesPointwise Y b) (e : ∀ x, a x = b x) : X = Y :=
  ContinuousLinearMap.ext fun s => K.inj (funext fun x => by rw [h, h', e])
theorem pow_finrank_eq_zero_of_isNilpotent [FiniteDimensional ℂ V] {T : V →L[ℂ] V} (h : IsNilpotent T) : T ^ Module.finrank ℂ V = 0 := by
  obtain ⟨m, hm⟩ := h
  ext v
  have h1 : ∀ k : ℕ, ((T : Module.End ℂ V) ^ k) v = (T ^ k) v := fun k => by
    rw [Module.End.pow_apply, ContinuousLinearMap.coe_pow']; rfl
  have := Module.End.ker_pow_le_ker_pow_finrank (T : Module.End ℂ V) m (show v ∈ _ by rw [LinearMap.mem_ker, h1, hm]; rfl)
  rwa [LinearMap.mem_ker, h1] at this
theorem delOp_congr_of_eventuallyEq {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.delOp f y = G.delOp f' y := by
  simp only [FormFiberModel.delOp, holomorphicPartial, h.fderiv_eq]
theorem reduce_congr_of_eventuallyEq3 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.zerothOrderOp f y = G.zerothOrderOp f' y := by
  simp only [FormFiberModel.zerothOrderOp, antiholomorphicPartial, h.fderiv_eq]
theorem diracOp_congr_of_eventuallyEq {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.fullOperator f y = G.fullOperator f' y := by
  rw [FormFiberModel.fullOperator, delOp_congr_of_eventuallyEq h, reduce_congr_of_eventuallyEq3 h]; rfl
theorem rep_sub (s s' : K.S) (c : ComplexChart n Z.M) (y : E n) : G.rep (K.ι (s - s')) c y = G.rep (K.ι s) c y - G.rep (K.ι s') c y := by
  simp only [FormFiberModel.rep, map_sub, Pi.sub_apply]

theorem hodgeAxioms_of_compatible [FiniteDimensional ℂ V] (contractionIds : ContractionIdentities) (lefschetzTriple : LefschetzTripleProperties) (hodgeSign : HodgeSignPositivity) (delBarIds : DelBarIdentities)
    (hN : K.IntertwinesPointwise K.P.N fun _ => G.N) (hh : K.IntertwinesPointwise K.P.h fun _ => G.h) (hL : K.IntertwinesPointwise K.P.L fun x => G.L (Z.g x))
    (hΛ : K.IntertwinesPointwise K.P.Λ fun x => G.Λ (Z.g x)) (hgr : HasSl2Weights K.P.n K.P.T) (hst : ∀ u v, K.P.Q (K.d u) v = -K.P.Q u (K.d v))
    (hloc : ∀ x, ∃ c : ComplexChart n Z.M, (∀ s s', G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x) → K.ι s x = K.ι s' x) ∧
      (∀ᶠ y in 𝓝 (c x), ∀ s, ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y ∧ G.rep (K.ι (K.d s)) c y = G.fullOperator (G.rep (K.ι s) c) y ∧
        G.rep (K.ι (K.P.N s)) c y = G.N (G.rep (K.ι s) c y) ∧ G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) ∧
        G.rep (K.ι (K.P.L s)) c y = G.L (chartMetric Z.g c y) (G.rep (K.ι s) c y)) ∧
      ∀ f : E n → V, ContDiffAt ℝ ∞ f (c x) →
        G.fullOperator (fun z => G.L (chartMetric Z.g c z) (f z)) (c x) = G.L (chartMetric Z.g c (c x)) (G.fullOperator f (c x))) : K.P.HodgePackageAxioms := by
  have hPos := fun x => lefschetzTriple n V G (Z.g x) (Z.pos x)
  have hBound := fun x => hodgeSign n V G (Z.g x) (Z.pos x)
  have hNN : G.IsPairingAdjoint G.N G.N := (contractionIds n V G).2.2.2.2.2.2.2.1
  refine ⟨⟨eq_of_compatible_action (sub2 (mul hL hΛ) (mul hΛ hL)) hh fun x => (hPos x).1.hBracket2,
      eq_of_compatible_action (sub2 (mul hh hL) (mul hL hh)) (smul _ hL) fun x => (hPos x).1.hL,
      eq_of_compatible_action (sub2 (mul hh hΛ) (mul hΛ hh)) (smul _ hΛ) fun x => (hPos x).1.hΛ,
      _, eq_of_compatible_action (pow hΛ _) compatible_zero3 fun x => pow_finrank_eq_zero_of_isNilpotent (hPos x).1.nil⟩,
    eq_of_compatible_action (mul hN hL) (mul hL hN) fun x => (hPos x).2.1, eq_of_compatible_action (mul hN hΛ) (mul hΛ hN) fun x => (hPos x).2.2.1, hgr,
    fun u v => ?_, fun u v => ?_, ?_, ?_, ?_, ?_, hst⟩
  · change ⟪K.P.N u, v⟫_ℂ = ⟪u, K.P.N v⟫_ℂ
    rw [K.inner, K.inner]
    refine congrArg _ (funext fun x => ?_)
    rw [hN, hN, hNN]
    exact congrArg (fun w => G.q _ w / _) (DFunLike.congr_fun (hBound x).2.2.2.2.eq _)
  · change ⟪K.P.L u, v⟫_ℂ = ⟪u, K.P.Λ v⟫_ℂ
    rw [K.inner, K.inner]
    refine congrArg _ (funext fun x => ?_)
    rw [hL, hΛ, (hPos x).2.2.2.2.1]
    exact congrArg (fun w => G.q _ w / _) (DFunLike.congr_fun (hBound x).2.2.2.1 _).symm
  all_goals
    refine LinearMap.ext fun s => K.inj (funext fun x => ?_)
    obtain ⟨c, h1, h2, h3⟩ := hloc x
    have h0 := h2.self_of_nhds
    have e1 := delBarIds n V G _ _ (h0 s).1
    refine h1 _ _ ?_
  · change G.rep (K.ι (K.d (K.d s))) c (c x) = G.rep (K.ι 0) c (c x)
    rw [(h0 _).2.1, diracOp_congr_of_eventuallyEq (h2.mono fun y hy => (hy s).2.1), e1.2.2.1]
    simp [FormFiberModel.rep]
  · change G.rep (K.ι (K.P.L (K.d s))) c (c x) = G.rep (K.ι (K.d (K.P.L s))) c (c x)
    rw [(h0 _).2.2.2.2, (h0 _).2.1, (h0 _).2.1, diracOp_congr_of_eventuallyEq (h2.mono fun y hy => (hy s).2.2.2.2), h3 _ (h0 s).1]
  · change G.rep (K.ι (K.P.h (K.d s) - K.d (K.P.h s))) c (c x) = G.rep (K.ι ((1 : ℂ) • K.d s)) c (c x)
    rw [one_smul, rep_sub, (h0 _).2.2.2.1, (h0 _).2.1, (h0 _).2.1, diracOp_congr_of_eventuallyEq (h2.mono fun y hy => (hy s).2.2.2.1)]
    exact e1.2.2.2.2.2.2.2.1
  · have hc : ∀ r, G.rep (K.ι (K.P.det_map_star_eq r)) c (c x) = G.delOp (G.rep (K.ι r) c) (c x) - G.zerothOrderOp (G.rep (K.ι r) c) (c x) := fun r => by
      change G.rep (K.ι (K.P.N (K.d r) - K.d (K.P.N r))) c (c x) = _
      rw [rep_sub, (h0 _).2.2.1, (h0 _).2.1, (h0 _).2.1, diracOp_congr_of_eventuallyEq (h2.mono fun y hy => (hy r).2.2.1)]
      exact (delBarIds n V G _ _ (h0 r).1).2.2.2.2.1
    change G.rep (K.ι (K.P.N (K.P.det_map_star_eq s) - K.P.det_map_star_eq (K.P.N s))) c (c x) = G.rep (K.ι (K.d s)) c (c x)
    have hn := h2.mono fun y hy => (hy s).2.2.1
    rw [rep_sub, (h0 _).2.2.1, hc, hc, delOp_congr_of_eventuallyEq hn, reduce_congr_of_eventuallyEq3 hn, (h0 _).2.1, map_sub, sub_sub_sub_comm, e1.2.2.2.2.2.1,
      e1.2.2.2.2.2.2.1, sub_neg_eq_add]
    rfl
end OperatorRealizationLemmas
end ProjectiveVarieties2.OperatorModel
