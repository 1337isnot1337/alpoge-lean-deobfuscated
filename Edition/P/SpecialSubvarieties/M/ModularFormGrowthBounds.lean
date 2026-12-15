/- Reading edition
Shows holomorphic functions are entrywise analytic on period points and bounds sums of
modular forms by an exponential of imaginary parts, with a matching normalisation identity
for a weight form.
-/

import P.SpecialSubvarieties.T.ThetaDataAxiomsAndReductions
import P.SpecialSubvarieties.H.HomogeneousPolynomialNormBounds
import P.Shimura.P.ProportionalityAndAnalyticSections
import P.Shimura.C.ComplexRepresentationsAndFrameTransport
import P.Shimura.S.SymplecticEmbeddingOfDomain
import P.SpecialPoints.R.RationalHeightArithmetic

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.IsProductDecomp
open Matrix Complex MvPolynomial PureShimura2 MixedShimura3 MixedShimura3.LocalUniformization MixedShimura3.S MixedDatum
open MixedShimura2 (co hSignSq local_rules)
open PureShimura2.EntrywiseAnalyticAt (blockMinGram)
variable {n g r : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} {e : CoordinateRankEmbedding D μ₀ r B 𝔲} {W : Set (B.P r)}

theorem entrywiseAnalyticAt_coord (a : OptimalSubvarietyInputs) (w : W ⊆ B.X r) (M : ℕ) (k) : EntrywiseAnalyticAt W fun z => co M z.1 k := fun _ _ Φ v h m =>
  (((a.b.hB1 g r).1 _ (w m.self_of_nhds).1).2.2.1 _).comp (f := fun v i j => (Φ v).1 i j)
    (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.1 h (.inl (i, j)))
theorem entrywise_analytic_of_holomorphic (y : LieAndAnalyticInputs) (w : W ⊆ B.X r) {f} (hf : B.D.IsHolomorphicAtIdentity f) : EntrywiseAnalyticAt W fun z => f z.2 := fun _ _ Φ v h m =>
  let ⟨_, p, q⟩ := ((y.holomorphic_axioms_of_frame B.D).2.1 f hf).2.1
  ((p _ ⟨_, (w m.self_of_nhds).2, rfl⟩).comp (f := fun v => B.D.co B.D.y₀ (Φ v).2)
    (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 h (.inr i))).congr (m.mono fun _ m => (q _ (w m).2).symm)
def scaleChain (T : Siegel2.CoordinateFamily (g + r)) : ℝ := ∑ p : Fin r × Fin r, |(hSignSq T p.1 p.2).im|
theorem exists_growth_bound_of_forms (a : OptimalSubvarietyInputs) (idealUnit : domainAutomorphismProperties) (fx : polynomialFrameExists) (im : linearPeriodDecomposition) (h₀ : μ₀ ∈ periodPoints2 D) {q σ} (N : BoundedCoefficients e q σ) {b δ k : ℕ} (sr : boundedWeightRepresentation e b) {Γ}
    {s : Finset (Vec2 n ℚ)} {f : Vec2 n ℚ → Frame2 D μ₀ → ℂ} (hf : ∀ χ ∈ s, HeightAtMost2 δ χ ∧ IsForm2 D μ₀ Γ k χ (f χ)) : ∃ C c : ℝ, ∀ μ ∈ hermitianDomain2 D μ₀, ∃ F,
      IsAdaptedFrame2 D μ₀ μ F ∧ ‖∑ χ ∈ s, f χ F‖ ≤ C * Real.exp (scaleChain (e.σ μ).1) ^ (8 * b * δ * b) ∧
        ‖evalMatrix2 σ (of F)‖ ^ 2 * (hDependsY (e.σ μ).1 * blockMinGram B.D (e.σ μ).2 ^ q) = c := by
  have m₀ : μ₀ ∈ hermitianDomain2 D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨_, _, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, IsAdaptedFrame2 D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! C hC using fun χ m => (hf χ m).2.bdd _ _ f1
  refine ⟨(∑ χ ∈ s, C χ) * Real.exp (scaleChain (e.σ μ₀).1) ^ (8 * b * δ * b), ‖evalMatrix2 σ (of F)‖ ^ 2 * (hDependsY (e.σ μ₀).1 * blockMinGram B.D (e.σ μ₀).2 ^ q),
    fun μ m => ?_⟩
  obtain ⟨A, t, a1, a2, a3, -, ack_iterate_bound⟩ := (hi μ m).2
  obtain ⟨witness, ack_iterate_bound⟩ := ack_iterate_bound F f1
  have c := (G D ℂ 2).smul_mem I (of_real_mem_grade a2)
  have sh := EmbeddingCompatibility.shift e a.G.f.hCoefficientNorm a.l.hML2 a.l.hMFourth idealUnit h₀ witness.1 c
  rw [add_mulVec, one_mulVec, PureShimura2.L.ad_mul_vec_antisymm, PeriodFrames.ad_period_on_grade_two e a.l.hMFourth witness.1 a.l.hML2 a.G.f.hCoefficientNorm c, neg_neg, ← a3] at sh
  obtain ⟨s1, s2, -, hShapeSpec⟩ := sh
  refine ⟨_, ack_iterate_bound, ?_, ?_⟩
  swap
  · erw [N.idx _ _ witness _ (neg_mem c), hDependsY, s1, s2]
    exact N.nm _ _ f1 _ (inv9 a1) _ witness.1 (by erw [mulVec_mulVec, mul_eq_one_comm.1 (EmbeddingCompatibility.aut_preserves_and_inverse a1).2, one_mulVec])
  have p : ∀ T : Siegel2.CoordinateFamily (g + r), 0 ≤ scaleChain T := fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have p' : ∀ (T : Siegel2.CoordinateFamily (g + r)) i j, |(hSignSq T i j).im| ≤ scaleChain T := fun T i j =>
    Finset.single_le_sum (f := fun p : Fin r × Fin r => |(hSignSq T p.1 p.2).im|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))
  have tb := sr.2.2.2 t a2 _ (add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)) fun i j => by
    have k : ∀ i j, |EmbeddingCompatibility.centralBlock2 (EmbeddingCompatibility.scalarExtensionRepresentation e ℝ t) i j| ≤ scaleChain (e.σ μ₀).1 + scaleChain (e.σ μ).1 := fun i j => by
      have u := congrArg Complex.im (congrFun₂ hShapeSpec i j)
      have v := congrFun₂ (EmbeddingCompatibility.imag_part_invariant_aut e a.G.f.hCoefficientNorm a.l.hML2 a.l.hMFourth a1 m₀) i j
      rw [map_smul, show EmbeddingCompatibility.scalarExtensionRepresentation e ℂ (permutationTags t) = _ from (EmbeddingCompatibility.lieEmbed_map e ofRealHom.toAddMonoidHom t).symm] at u
      rw [show EmbeddingCompatibility.centralBlock2 (EmbeddingCompatibility.scalarExtensionRepresentation e ℝ t) i j = (hSignSq (e.σ μ).1 i j).im - (hSignSq (e.σ μ₀).1 i j).im by
        rw [u, ← show _ = (hSignSq (e.σ μ₀).1 i j).im from v]; simp [EmbeddingCompatibility.centralBlock2, local_rules]]
      exact (abs_sub _ _).trans ((add_le_add (p' _ i j) (p' _ i j)).trans_eq (add_comm _ _))
    rw [show ∑ l, _ = EmbeddingCompatibility.scalarExtensionRepresentation e ℝ t i j by simp [EmbeddingCompatibility.scalarExtensionRepresentation, Fintype.linearCombination_apply, Matrix.sum_apply, hqMem3],
      EmbeddingCompatibility.degree4.1 ((EmbeddingCompatibility.lieEmbed_grading e t).symm.trans ((congrArg _ a2).trans (map_smul _ _ _)))]
    have := add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)
    obtain ⟨i | i | i, rfl⟩ := (MixedShimura2.e3 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (MixedShimura2.e3 g r).surjective j <;>
      simp [MixedShimura2.toSubmodule2, MixedShimura2.matrixBlock, k, this]
  rw [mul_assoc, ← mul_pow, ← Real.exp_add, ← Real.exp_nat_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ u => ?_)
  erw [(hf χ u).2.index _ (neg_mem c) _ _ witness, norm_mul, mul_comm]
  refine mul_le_mul (hC χ u _ (inv9 a1)) ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _)
    ((norm_nonneg _).trans (hC χ u _ a1))
  have S0 := add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)
  generalize scaleChain (e.σ μ₀).1 + scaleChain (e.σ μ).1 = S at tb S0
  rw [norm_mul, show ((8 * b * δ * b : ℕ) : ℝ) * S = 8 * (b * (δ * (b * S))) by push_cast; ring]
  have z : ∀ i, ‖MixedShimura3.splitting_map ℂ χ i * (-(I • permutationTags t)) i‖ ≤ δ * (b * S) := fun i => by
    rw [norm_mul]
    refine mul_le_mul ?_ (by simpa [permutationTags] using tb i) (norm_nonneg _) δ.cast_nonneg
    rw [MixedShimura3.splitting_map, norm_ratCast]
    exact_mod_cast PureShimuraBounds2.B.abs_le_of_heightAtMost ((hf χ u).1 i)
  refine mul_le_mul (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_le_four]) ((norm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => z i).trans ?_)) (norm_nonneg _) (by norm_num)
  rw [nsmul_eq_mul, Finset.card_fin]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 sr.1) (by positivity)

theorem eq_of_points (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (idealUnit : domainAutomorphismProperties) (fx : polynomialFrameExists) (im : linearPeriodDecomposition) (hProd5 : GaloisEquivThetaRatios) : HomogeneousSeparation := by
  intro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 hModelExists l1 hRoutingLower hRoutingCount sr fs sc lw sp δ F ⟨k, kl, s, f, hFSpec, f2⟩ μ₁ m₁ hMuSpec
  obtain ⟨q, σ, N⟩ := hProd5 n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨f, hf, f2⟩ : ∃ f : Vec2 n ℚ → Frame2 D μ₀ → ℂ, (∀ χ ∈ s, HeightAtMost2 δ χ ∧ IsForm2 D μ₀ Γ k χ (f χ)) ∧
      ∀ μ F', IsAdaptedFrame2 D μ₀ μ F' → (F μ = 0 ↔ ∑ χ ∈ s, f χ F' = 0) :=
    ⟨f, fun χ m => let ⟨u, v, _⟩ := hFSpec χ m; ⟨u, v.1, v.2, v.3, v.4, v.5⟩, f2⟩
  obtain ⟨l, _, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨C₀, c₀, fb⟩ := exists_growth_bound_of_forms a idealUnit fx im h₀ N sr hf
  choose! F₁ f1 hCombined3 hConstraint using fb
  have X : ∀ μ ∈ hermitianDomain2 D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * evalMatrix2 σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (MixedShimura2.inducedMap z.1, permutationTags z.2)))) ^ q * evalMatrix2 σ (of (F₁ (l (MixedShimura2.inducedMap z.1, permutationTags z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).2.wt μ F h u u0, ← Finset.sum_mul, u1, N.wt, show F₁ μ = (of F * u :) from u1]
    ring
  obtain ⟨k₁, hKOneSpec, h, h1, h2, C₁, h3⟩ := fs.tagCoordMap _ (X _ m₁).1
  obtain ⟨⟨C₂, hFsLower⟩, C₃, hScLower⟩ := And.intro fs.low sc.low
  obtain ⟨a2, hScBound, hScSpec, ht⟩ := sc.holomorphic
  have a1 := fs.law.1
  have n0 : ∀ z ∈ B.X r, co M z.1 ≠ 0 ∧ t z.2 ≠ 0 ∧ 𝒥 z.2 ≠ 0 := fun z m => ⟨fun o => (hFsLower _ m.1).not_gt (by simp [o]),
    fun o => (hScLower _ m.2).not_gt (by simp [o, a2.ne']), fun o => (hScLower _ m.2).not_gt (by simp [o])⟩
  have n1 : ∀ z ∈ B.X r, stateAt (co M) t z ≠ 0 := fun z m => norm_pos_iff.1
    ((mul_pos (norm_pos_iff.2 (n0 z m).1) (norm_pos_iff.2 (n0 z m).2.1)).trans_le (norm_mul_le_norm_tensor _ _))
  obtain ⟨c, c0⟩ := Function.ne_iff.1 (n1 _ (X _ m₁))
  replace c0 := mul_ne_zero_iff.1 c0
  have w : e.σ '' hermitianDomain2 D μ₀ ⊆ B.X r := Set.image_subset_iff.2 X
  obtain ⟨N₀, hNDef⟩ : ∃ N, N = 8 * b * δ * b * (q * (a₁ * j)) := ⟨_, rfl⟩
  obtain ⟨d₁, d1⟩ : ∃ N, N = 2 * (k * a₁ * j) + k₁ * (r * r * N₀) := ⟨_, rfl⟩
  obtain ⟨d₂, d2⟩ : ∃ N, N = a₂ * (q * (k * a₁)) := ⟨_, rfl⟩
  refine ⟨d₁ + d₂ + 1, fun z => ψ z ^ (a₁ * j) / 𝒥 z.2 ^ (q * (k * a₁)) *
    (eval (co M z.1) h ^ (r * r * N₀) * (co M z.1 c.1 ^ (d₂ + 1) * t z.2 c.2 ^ (d₁ + 1))), Nat.succ_pos _, ?_, fun ι _ Φ v u m => ?_,
    ⟨?_, C₀ ^ (q * (a₁ * j)) * C₁ ^ (r * r * N₀) * √((c₀ * C₂) ^ (k * a₁ * j) * C₃ ^ (q * (k * a₁))), ?_⟩, ?_, fun μ m o => ?_⟩
  · have b1 : ∀ {x i}, x ≤ b → GrowthBounds.Le i (δ + b) x := fun h => .pairSub (h.trans le_add_self)
    have b2 : ∀ {x i}, x ≤ δ → GrowthBounds.Le i (δ + b) x := fun h => .pairSub (h.trans le_self_add)
    have first_index_card_le_two_pow_T : ∀ {i}, GrowthBounds.Le (i + 1) (δ + b) q := ((b1 sr.2.1).add .discriminant_estimates_le_bound).of_le2 N.le.2
    rw [d1, d2, hNDef]
    exact GrowthBounds.cross_layer_cons_zero (hModelExists.mono le_add_self) (.add (.add (.add (.mul .discriminant_estimates_le_bound (.mul (.mul (b2 kl) (b1 l1)) (b1 hRoutingCount))) (.mul (b1 hKOneSpec) (.mul
      (.mul (b1 sr.2.1) (b1 sr.2.1)) (.mul (.mul (.mul (.mul .discriminant_estimates_le_bound (b1 le_rfl)) (b2 le_rfl)) (b1 le_rfl)) (.mul first_index_card_le_two_pow_T (.mul (b1 l1) (b1 hRoutingCount)))))))
        (.mul (b1 hRoutingLower) (.mul first_index_card_le_two_pow_T (.mul (b2 kl) (b1 l1))))) .discriminant_estimates_le_bound)
  · exact (((analyticAt_comp_of_mem_image fx h₀ (fun χ m => (hf χ m).2) p u m).pow _).div ((entrywise_analytic_of_holomorphic y w hScSpec ι Φ v u m).pow _)
      (pow_ne_zero _ (n0 _ (w m.self_of_nhds)).2.2)).mul (((MixedShimura2.AnalyticUniformization.P.analyticAt_eval3 (analyticAt_pi_iff.2 fun k => entrywiseAnalyticAt_coord a w M k ι Φ v u m) h).pow _).mul
        (((entrywiseAnalyticAt_coord a w M _ ι Φ v u m).pow _).mul ((entrywise_analytic_of_holomorphic y w (ht _) ι Φ v u m).pow _)))
  · rintro _ ⟨μ, m, rfl⟩ _ ⟨μ', m', rfl⟩ s₀ o
    obtain ⟨γ, u, rfl⟩ := sp μ m μ' m' ⟨s₀, fun z => n1 _ (X _ m') (by rw [o, z, zero_smul]), o⟩
    obtain ⟨u0, β, u1, δ, hDeltaSpec, hBetaDeltaRelation, u4⟩ := lw γ u
    obtain ⟨v1, v2⟩ := N.law _ _ (f1 _ m') γ β δ (fs.law.2 β u1).1 (sc.law δ hDeltaSpec).1 hBetaDeltaRelation u4 μ m rfl
    obtain ⟨s₁, e1, e2⟩ := (fs.law.2 β u1).2 _ (X μ m).1
    obtain ⟨s₂, e3, eventually_chart_bound⟩ := (sc.law δ hDeltaSpec).2 _ (X μ m).2
    have hPointSpec := (n0 _ (X _ m')).2.2
    simp only [p _ _ (f1 _ m'), p _ _ ((exists_preimage_isFrame_aut u0 m).2 (f1 _ m'))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).2.inv γ u _ _ (f1 _ m'), ← v2]
    rw [v1] at o hPointSpec ⊢
    obtain rfl : s₀ = s₁ * s₂ := smul_left_injective ℂ (n1 _ (X μ m)) (o.symm.trans (funext fun i => by
      simp only [stateAt, modularAction, e1, e3, Pi.smul_apply, smul_eq_mul]; ring))
    simp only [modularAction, e1, e3, eval_smul_of_homogeneous36 h1, Pi.smul_apply, smul_eq_mul] at hPointSpec ⊢
    rw [← mul_assoc (_ ^ (d₁ + d₂ + 1)), ← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ hPointSpec) (pow_ne_zero _ (n0 _ (X μ m)).2.2)]
    have : ∀ A S d J x x' H U V : ℂ, s₁ ^ (2 * a₁) = d ^ a₁ → s₂ ^ a₂ * x' = J ^ j * x →
        (A ^ q * (S * d * J ^ q) ^ k) ^ (a₁ * j) * ((s₁ ^ k₁ * H) ^ (r * r * N₀) * ((s₁ * U) ^ (d₂ + 1) * (s₂ * V) ^ (d₁ + 1))) * x ^ (q * (k * a₁)) =
        (s₁ * s₂) ^ (d₁ + d₂ + 1) * (A ^ q * S ^ k) ^ (a₁ * j) * (H ^ (r * r * N₀) * (U ^ (d₂ + 1) * V ^ (d₁ + 1))) * x' ^ (q * (k * a₁)) :=
      fun A S d J x x' H U V e2 eventually_chart_bound => calc
        _ = (A ^ q * S ^ k) ^ (a₁ * j) * ((s₁ ^ k₁ * H) ^ (r * r * N₀) * ((s₁ * U) ^ (d₂ + 1) * (s₂ * V) ^ (d₁ + 1))) *
          ((d ^ a₁) ^ (k * j) * (J ^ j * x) ^ (q * (k * a₁))) := by ring
        _ = _ := by rw [← e2, ← eventually_chart_bound, d1, d2]; ring
    exact this _ _ _ _ _ _ _ _ _ e2 eventually_chart_bound
  · rintro _ ⟨μ, m, rfl⟩
    have x := X μ m
    have b1 := discriminant_estimates_le_bound (x := k * a₁) (norm_nonneg _) (norm_nonneg _) (norm_ne_zero_iff.2 (n0 _ x).2.2) (hConstraint μ m) (hFsLower _ x.1) (hScLower _ x.2)
    have b2 := pow_le_pow_left₀ (norm_nonneg _) (hCombined3 μ m) (q * (a₁ * j))
    have first_index_card_le_two_pow_T := Finset.prod_le_prod₀ (s := .univ) (fun (p : Fin r × Fin r) _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) fun p _ => h3 _ x.1 p.1 p.2
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← scaleChain, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at first_index_card_le_two_pow_T
    have hNormProductLe := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (co M (e.σ μ).1) c.1) (d₂ + 1))
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (t (e.σ μ).2) c.2) (d₁ + 1)) (by positivity) (by positivity)
    have hNormPowerLe := pow_le_pow_left₀ (by positivity) (norm_mul_le_norm_tensor (co M (e.σ μ).1) (t (e.σ μ).2)) (d₁ + d₂ + 1)
    have p0 : 0 ≤ C₀ := le_of_mul_le_mul_right ((zero_mul _).trans_le ((norm_nonneg _).trans (hCombined3 μ m))) (pow_pos (Real.exp_pos _) _)
    have hNormPos := norm_pos_iff.2 (n0 _ x).1
    rw [mul_pow, ← pow_mul (Real.exp _), ← hNDef] at b2
    simp only [p _ _ (f1 μ m), norm_mul, norm_div, norm_pow]
    generalize scaleChain (e.σ μ).1 = S, eval (co M (e.σ μ).1) h = H, evalMatrix2 σ (of (F₁ μ)) = V, ∑ χ ∈ s, f χ (F₁ μ) = φ at b1 b2 first_index_card_le_two_pow_T ⊢
    replace first_index_card_le_two_pow_T := pow_le_pow_left₀ (by positivity) first_index_card_le_two_pow_T N₀
    have p1 : 0 ≤ C₁ ^ (r * r * N₀) := le_of_mul_le_mul_right ((zero_mul _).trans_le (le_of_le_of_eq (le_trans (by positivity) first_index_card_le_two_pow_T)
      (by rw [← pow_mul, mul_pow]))) (pow_pos (pow_pos hNormPos k₁) (r * r * N₀))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hNormPowerLe (by positivity))
    refine le_of_eq_of_le ?_ ((mul_le_mul (mul_le_mul ((mul_le_mul_of_nonneg_right b2 (pow_nonneg (norm_nonneg H) (r * r * N₀))).trans
      (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left first_index_card_le_two_pow_T (pow_nonneg p0 (q * (a₁ * j)))))) b1 (by positivity) ?_) hNormProductLe (by positivity) ?_).trans_eq ?_)
    · ring
    · ring
    · rw [← pow_mul, mul_pow]; positivity
    · rw [← pow_mul, mul_pow C₁]; positivity
    · rw [d1, d2]; ring
  · simp [p _ _ (f1 _ m₁), ← f2 _ _ (f1 _ m₁), hMuSpec, N.ne _ _ (f1 _ m₁), (n0 _ (X _ m₁)).2.2, h2, c0.1, c0.2]
  · simp [p _ _ (f1 _ m), (f2 _ _ (f1 _ m)).1 o, N.le.1.ne', a1.ne', hScBound.ne']
end ShimuraComponentBounds.IsProductDecomp
