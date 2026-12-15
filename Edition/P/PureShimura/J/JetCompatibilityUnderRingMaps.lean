/- Reading edition
Shows jet rows commute with a compatible ring map by induction on derivative words and
that admissibility descends along an injective map when unit vectors lie in the jet span.
-/

import P.PureShimura.S.SquareZeroLieFrameLifting

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2.P
open Matrix Finset Filter Topology Complex

section
variable {N n : ℕ} {A B : Type} [CommRing A] [CommRing B] {P : isChartPlace A N n} {P' : isChartPlace B N n} {φ : A →+* B}
  {𝒬 : Finset (MvPolynomial (Fin N) ℤ)} (up : P.Upper φ 𝒬 P')
include up
theorem jets_map_eq (w : List (Fin n)) (b : Fin n) : φ ∘ P.jets w b = P'.jets w b := by
  obtain ⟨-, hLeMul3, -, -, hLast8⟩ := up
  induction w with
  | nil => exact (congrFun hLeMul3 b).symm
  | cons i w ih => exact funext fun k => (map_add φ _ _).trans (congrArg₂ _ (((hLast8 i).2.2 _).symm.trans
      (congrArg _ (congrFun ih k))) ((φ.map_vecMul _ _ k).trans (by rw [← (hLast8 i).2.1, ← isChartPlace.jets, ih]; rfl)))
theorem admissible_of_injective_and_span (inj : Function.Injective φ) (ok : P'.withinBounds)
    (hNormSmul : ∀ i, Pi.single i 1 ∈ Submodule.span A {r | ∃ w b, r = P.jets w b}) : P.withinBounds := by
  have hUpConsequence := jets_map_eq up
  obtain ⟨u1, hLeMul3, hTripleDiffZero, -, hLast8⟩ := up
  have hMapMatrixInj : Function.Injective (φ.mapMatrix (m := Fin N)) := map_injective inj
  have hMapDerivComm : ∀ i (M : SquareMatrix N A), (M.map (P.d i)).map φ = (M.map φ).map (P'.d i) := fun i M =>
    Matrix.ext fun _ _ => ((hLast8 i).2.2 _).symm
  have ac : ∀ x, (continuous_ad P.c x).map φ = continuous_ad P'.c (φ ∘ x) := fun x => by rw [structureCombination_map, funext hTripleDiffZero]
  have g := fun i => (hLast8 i).2.1.symm
  refine ⟨fun i j => ⟨inj ?_, fun a => inj ?_⟩, ⟨fun i j k => inj ?_, fun i j => hMapMatrixInj ?_⟩, ⟨hMapMatrixInj ?_, map_injective inj ?_⟩,
    fun i j => hMapMatrixInj ?_, fun i j => hMapMatrixInj ?_, fun i b => inj ?_, eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸
      sum_mem fun i _ => Submodule.smul_mem _ _ (hNormSmul i)⟩
  · rw [← (hLast8 i).2.2, ← (hLast8 j).1, (ok.dt i j).1]; split_ifs <;> simp
  · simp only [← (hLast8 _).2.2, (ok.dt i j).2]
  · simpa only [hTripleDiffZero, map_apply, map_neg] using ok.lie.1 i j k
  · refine Eq.trans ?_ (ac fun k => P.c i k j).symm
    simp only [map_sub, map_mul, RingHom.mapMatrix_apply, ← hTripleDiffZero]
    rw [ok.lie.2, hTripleDiffZero i]; rfl
  · simpa only [map_pow, RingHom.mapMatrix_apply, ac, ← u1] using ok.inducedMap.1
  · simpa only [Matrix.map_mul, Matrix.map_neg _ (map_neg φ), ac, ← u1, ← hLeMul3] using ok.inducedMap.2
  · simp only [map_sub, map_mul, map_add, RingHom.mapMatrix_apply, ac, hMapDerivComm, g, ← hTripleDiffZero, ok.shiftDerivation]
    rw [← g]; rfl
  · simp only [map_sub, map_mul, RingHom.mapMatrix_apply, hMapDerivComm, g, ok.hgIntegrable]
  · rw [φ.map_dotProduct, hUpConsequence, ← u1, ok.hsCompat]; split_ifs <;> simp
end

theorem dual_apply_sum_mul_eval : PolynomialBoundOfLogDescent := fun N n B _ P' 𝒬 ok => by
  classical
  choose m z r e using fun i : Fin N => Submodule.mem_span_set'.1 (ok.gen.ge trivial : Pi.single i 1 ∈ _)
  let S : Set B := Set.range P'.t ∪ Set.range (fun p : _ × _ × _ => P'.c p.1 p.2.1 p.2.2) ∪ Set.range P'.h ∪
    Set.range (fun p : _ × _ × _ => P'.Γ p.1 p.2.1 p.2.2) ∪ Set.range (fun p : _ × _ => P'.l p.1 p.2) ∪
    Set.range (fun p : Σ i, Fin (m i) => z p.1 p.2) ∪ 𝒬.biUnion fun Q => (P'.τ Q).coeffs
  refine ⟨(Set.toFinite S).toFinset, fun A _ φ inj hS st => ?_⟩
  have σ : ∀ a ∈ S, ∃ x, φ x = a := fun a h => hS a ((Set.Finite.mem_toFinset _).2 h)
  choose t ht using fun i => σ (P'.t i) (by simp [S])
  choose c hc using fun i j k => σ (P'.c i j k) (.inl (.inl (.inl (.inl (.inl (.inr ⟨(i, j, k), rfl⟩))))))
  choose h hh using fun i => σ (P'.h i) (by simp [S])
  choose Γ hΓ using fun i j k => σ (P'.Γ i j k) (.inl (.inl (.inl (.inr ⟨(i, j, k), rfl⟩))))
  choose l hl using fun i j => σ (P'.l i j) (.inl (.inl (.inr ⟨(i, j), rfl⟩)))
  choose y hy using fun i j => σ (z i j) (.inl (.inr ⟨⟨i, j⟩, rfl⟩))
  choose! τ hτ using fun Q (a : Q ∈ 𝒬) => (MvPolynomial.mem_range_map_iff_coeffs_subset (f := φ) (x := P'.τ Q)).2
    fun b p => σ b (.inr (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨Q, a, p⟩)))
  choose d hd using st
  let P : isChartPlace A N n := ⟨t, fun i => .mk' (AddMonoidHom.mk' (d i) fun a b => inj (by simp only [hd, map_add])).toIntLinearMap
    fun a b => inj (by simp [hd]), fun i => of (c i), h, fun i => of (Γ i), of l, τ⟩
  have up : P.Upper φ 𝒬 P' := ⟨(funext hh).symm, (Matrix.ext hl).symm, fun i => (Matrix.ext (hc i)).symm,
    fun Q a => (hτ Q a).symm, fun i => ⟨(ht i).symm, (Matrix.ext (hΓ i)).symm, fun a => (hd i a).symm⟩⟩
  refine ⟨P, admissible_of_injective_and_span up inj ok fun i => ?_, up⟩
  clear_value P
  choose w b p using fun j => (r i j).2
  refine (congrArg (· ∈ _) (funext fun k => inj ?_ : ∑ j, y i j • P.jets (w j) (b j) = Pi.single i 1)).mp
    (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩))
  have := congrFun (e i) k
  simp only [p, ← jets_map_eq up, ← hy] at this
  simpa [Pi.single_apply, apply_ite φ] using this

theorem right_base_of_compatible_forms : polynomialClosureProperties := fun E _ _ _ _ n ρ Q v a b h u => by
  obtain ⟨w, rfl⟩ : ∃ w, u = star v + (1 : ℂ) • star w := ⟨star u - v, by simp⟩
  obtain ⟨r, hrPos, s⟩ := Metric.mem_nhds_iff.1 ((Continuous.tendsto' (f := fun s : ℂ => v + s • w) (by fun_prop) 0 v
    (by simp)).eventually (h.and a.eventually_analyticAt))
  have dp : ∀ {f g : ℂ → Fin n → ℂ} {z}, DifferentiableAt ℂ f z → DifferentiableAt ℂ g z →
      DifferentiableAt ℂ (fun z => f z ⬝ᵥ g z) z := fun f g =>
    DifferentiableAt.fun_sum fun i _ => (differentiableAt_pi.1 f i).mul (differentiableAt_pi.1 g i)
  have tr : ∀ z c : ℂ, c ≠ 0 → Tendsto (fun t : ℝ => z + t * c) (𝓝[≠] 0) (𝓝[≠] z) := fun z c c0 =>
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) 0 z (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t p => by simpa [c0] using p⟩
  have k : ∀ q : ℝ, 0 + q * I ∈ Metric.ball (0 : ℂ) r → ρ v ⬝ᵥ Q (star v + (0 + q * (-2 * I)) • star w) = 0 := fun q m => by
    have := (DifferentiableOn.analyticOnNhd (f := fun z : ℂ => ρ (v + z • w) ⬝ᵥ Q (star v + (z + q * (-2 * I)) • star w))
      (fun z e => (dp ((s e).2.differentiableAt.comp z (by fun_prop)) ((b _).comp z (by fun_prop))).differentiableWithinAt)
      Metric.isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected m
      ((tr _ 1 one_ne_zero).frequently (((tr _ 1 one_ne_zero).eventually (mem_nhdsWithin_of_mem_nhds
        (Metric.isOpen_ball.mem_nhds m))).mono fun t e => Eq.trans (by
          rw [star_add, star_smul]; congr 4; simp; ring) (s e).1).frequently) (Metric.mem_ball_self hrPos)
    simpa only [zero_smul, add_zero, Pi.zero_apply] using this
  exact (DifferentiableOn.analyticOnNhd (f := fun z : ℂ => ρ v ⬝ᵥ Q (star v + z • star w))
    (fun z _ => (dp (differentiableAt_const _) ((b _).comp z (by fun_prop))).differentiableWithinAt)
    isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0)
    ((tr 0 _ (by simp)).frequently (((tr 0 I I_ne_zero).eventually (mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds 0 hrPos))).mono k).frequently) (Set.mem_univ 1)

end PureShimura2.matrixSubring2.P
