/- Reading edition
Combines ultralimit, Galois, integral scaling, auxiliary height, transcendence basis,
Galois algebraicity and discriminant inputs. Arguing by contradiction, it proves the theta
ratio height bound for every system.
-/

import P.PureShimura.N.NumberFieldHeightComparison
import P.PureShimura.G.GeometricDecayInequality
import P.PureShimura.U.UltralimitThetaPoints

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.SizeAtMost2
open Matrix MvPolynomial Filter Topology PureShimura2.H
open Siegel2.F (AlgNumbers embed2)
open MixedShimura2 (IsAlgebraicUltralimit)
open MixedShimura2.Special2 (projectiveHeight logRootDiscriminant2)
open Module (finrank)

theorem sizeAtMost_main : ThetaRatioHeightAssembly := fun lim h0 dq hMulFactorialLe hEventualHeightLe plus hPrincipalCongr hPolyDerivExtends S D => by
  classical
  generalize S.C D = C
  refine by_contra fun h => ?_
  have h' : ∀ m : ℕ, ∃ (y : Vec2 D.n ℝ) (k : ComplexSubfield) (_ : NumberField k) (R : ℝ), C.Support2 k y ∧ BadPrimesBound C k y R ∧
      ¬ C.HasIntegralHeightBound k y ((finrank ℚ k + 2) ^ m * (R + 1)) :=
    fun m => by_contra fun n => h ⟨m, fun y k hRel R a b => by_contra fun c => n ⟨y, k, hRel, R, a, b, c⟩⟩
  choose y k hRel R hi hr hh using h'
  have hRNonneg : ∀ m, 0 ≤ R m := fun m => by simpa using hr m ∅ (by simp)
  have ne : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ c, C.θ 3 (y m) c ≠ 0 := .of_forall fun m =>
    Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (hi m).1)
  obtain ⟨c₁, n⟩ := Ultrafilter.eventually_exists_iff.1 ne
  obtain ⟨ξ, l⟩ := (lim _ AlgNumbers (hyperfilter ℕ) (fun m => embed2 (C.θ 3) c₁ (y m)) countable_algebraicNumbers).1
  obtain ⟨p, hp, p1, rfl⟩ := exists_point_of_ultralimit C dq (fun m => (hi m).1) n l
  obtain ⟨M, a, s, 𝒜, c₀, I, hIndexSpec, lv, p0, bas, hPlusConclusion⟩ := plus D C p hp c₁ p1
  obtain ⟨x, hxMem, hx⟩ := lift C lim hPrincipalCongr n hp p1 l hIndexSpec lv p0
  obtain ⟨c, hc⟩ := hPolyDerivExtends D C M _ 𝒜 lv
  have e1 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ k' : {k' : ComplexSubfield // NumberField k'}, (∀ j, etaOfScale C M 𝒜 c₀ (x m) j ∈ k'.1) ∧
      @logRootDiscriminant2 k'.1 k'.2 + finrank ℚ k'.1 ≤ (finrank ℚ (k m) + 2) ^ c * (R m + 1) := hx.mono fun m b =>
    let ⟨k', hKPrimeSpec, u⟩ := hc (y m) (k m) (R m) (hi m) (hr m) (x m) b.1 b.2.2 c₀
    ⟨⟨k', hKPrimeSpec⟩, u⟩
  obtain ⟨k', hk⟩ := e1.choice
  have e2 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), 1 ≤ projectiveHeight (embed2 (C.θ 3) c₁ (y m)) ∧
      (@logRootDiscriminant2 (k' m).1 (k' m).2 + finrank ℚ (k' m).1) / projectiveHeight (embed2 (C.θ 3) c₁ (y m)) ≤ (1 / 2) ^ (m - (c + 1)) := by
    filter_upwards [hk, n, Nat.hyperfilter_le_atTop (eventually_ge_atTop (c + 1))] with m b1 b2 first_index_card_le_two_pow_T
    have := hRNonneg m
    exact discriminant_estimates_le_bound (hRNonneg m) (not_le.1 fun b => hh m (exists_integral_monic_minpoly_lift h0 hMulFactorialLe (hi m) b2 (by positivity) b)) first_index_card_le_two_pow_T b1.2
  have pos : ∀ m, 0 < max 1 (projectiveHeight (embed2 (C.θ 3) c₁ (y m))) := fun m => lt_max_of_lt_left one_pos
  let T : MixedShimura2.Special2.UltraHeightData := ⟨hyperfilter ℕ, fun m => (k' m).1, fun m => (k' m).2, fun m => max 1 (projectiveHeight (embed2 (C.θ 3) c₁ (y m))), pos,
    squeeze_zero' (.of_forall fun m => div_nonneg (add_nonneg (@discriminantTerm_nonneg _ (k' m).2) (Nat.cast_nonneg _)) (pos m).le)
      (e2.mono fun m b => by rw [max_eq_right b.1]; exact b.2)
      (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).comp (tendsto_sub_atTop_nat (c + 1))).mono_left
        Nat.hyperfilter_le_atTop)⟩
  obtain ⟨w, hw⟩ : ∃ w : _ → ∀ m, (k' m).1, ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), etaOfScale C M 𝒜 c₀ (x m) = fun j => (w j m : ℂ) :=
    ⟨fun j m => if b : etaOfScale C M 𝒜 c₀ (x m) j ∈ (k' m).1 then ⟨_, b⟩ else 0, hk.mono fun m b => funext fun j => by
      simp only [dif_pos (b.1 j)]⟩
  have hEventuallyEmbedding : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (fun i => (w (.inr (0, c₁, i)) m : ℂ)) = embed2 (C.θ 3) c₁ (y m) := by
    filter_upwards [hw, hx] with m b1 b2
    exact funext fun i => (congrFun b1 _).symm.trans ((combinedCoords_inr_zero C hIndexSpec c₀ (x m) i).trans (congrFun b2.2.1 i))
  have key := hEventualHeightLe T s _ _ w _ _ _ (fun b => ⟨_, 1, rfl, ?_⟩) (ultralimit_congr hxMem hw) bas ⟨c₁, (combinedCoords_inr_zero C hIndexSpec c₀ p c₁).trans (div_self p1)⟩ hPlusConclusion
    (1 / 2) one_half_pos
  · obtain ⟨m, b1, b2, first_index_card_le_two_pow_T⟩ := (Eventually.and (f := (hyperfilter ℕ : Filter ℕ)) key (hEventuallyEmbedding.and e2)).exists
    replace b1 : projectiveHeight (fun i => (w (.inr (0, c₁, i)) m : ℂ)) ≤ 1 / 2 * max 1 (projectiveHeight (embed2 (C.θ 3) c₁ (y m))) := b1
    rw [b2, max_eq_right first_index_card_le_two_pow_T.1] at b1
    linarith [first_index_card_le_two_pow_T.1]
  refine (hEventuallyEmbedding.and n).mono fun m u => (div_le_one (pos m)).2 (le_max_of_le_right ?_)
  haveI := (k' m).2
  rw [← u.1]
  exact logHeight_div_finrank_le_projectiveHeight h0 (w := fun i => w (.inr (0, c₁, i)) m) (Subtype.ext ((congrFun u.1 c₁).trans (div_self u.2))) (I b)

end PureShimura2.Z.SizeAtMost2
