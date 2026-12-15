/- Reading edition
Shows that points of finite degree are approximated by generated saturated families of
nearly matching degree, uniformly and monotonically along finite chains, using distance
estimates for lattice meets and joins.
-/

module
public import P.Auxiliary.N.NegativeDegreeApproximation

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace ValuedLattice
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace StepIntegrability

structure Good (x : ApproximableFamily Λ M) (f : ℕ) (𝔟 : SaturatedFamily M) (ε : ℝ) : Prop where
  fin : 𝔟.HasFiniteDegree
  controlled_approx_of_same_point : dist2 x (ApproximableFamily.gen Λ f 𝔟 fin) ≤ ε
  dg : 𝔟.degree4 / Λ.Q f ≤ x.degree4.toReal + ε

theorem Good.mono {x : ApproximableFamily Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} {ε ε' : ℝ} (h : Good x f 𝔟 ε) (le : ε ≤ ε') :
    Good x f 𝔟 ε' :=
  ⟨h.fin, h.controlled_approx_of_same_point.trans le, by linarith [h.dg]⟩

theorem Good.pull {x : ApproximableFamily Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : Good x f 𝔟 ε) :
    Good x (f + 1) (𝔟.pull Λ) ε := by
  refine ⟨(𝔟.pull_degree_eq Λ).2.1.2 h.fin, by rw [ApproximableFamily.gen_succ_pull]; exact h.controlled_approx_of_same_point, le_of_eq_of_le ?_ h.dg⟩
  have hq : (0 : ℝ) < Λ.q := by exact_mod_cast Λ.q_pos
  rw [(𝔟.pull_degree_eq Λ).2.2, show ((Λ.Q (f + 1) : ℝ≥0) : ℝ) =
      Λ.q * Λ.Q f by simp [FrobeniusData.Q, pow_succ, mul_comm],
    mul_div_mul_left _ _ hq.ne']

private theorem dist_gen_le_iff {x : ApproximableFamily Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {ε : ℝ} :
    dist2 x (ApproximableFamily.gen Λ f 𝔟 h) ≤ ε ↔ ControlledApprox Λ x.1 f 𝔟 ε :=
  (ApproximableFamily.dist_le_iff_forall _ _ ε).trans ⟨fun H => ⟨h, H⟩, fun H => H.2⟩

theorem eventually_exists_growth_function {x : ApproximableFamily Λ M} (hx : x.degree4 ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ 𝔟, Good x f 𝔟 ε := by
  obtain ⟨f₀, -, 𝔟, hn, hd⟩ := ApproximableFamily.exists_approx_energy x hx hε 0
  refine eventually_atTop.2 ⟨f₀, fun f hf => ?_⟩
  induction f, hf using Nat.le_induction with
  | base => exact ⟨𝔟, hn.1, (dist_gen_le_iff hn.1).2 hn, hd⟩
  | succ f _ ih => obtain ⟨𝔠, h⟩ := ih; exact ⟨_, h.pull⟩

omit [Infinite K] in
theorem gen_const_apply (f : ℕ) (S : M.Sub Unit) (h) : (ApproximableFamily.gen Λ f (SaturatedFamily.const S) h).1 = fun _ => S :=
  funext fun _ => SaturatedFamily.eval_const2 S _

theorem is_growth_function_constant_lift (f : ℕ) (S : M.Sub Unit) {ε : ℝ} (hε : 0 ≤ ε) :
    Good (ApproximableFamily.constantLift Λ S) f (SaturatedFamily.const S) ε := by
  refine ⟨(SaturatedFamily.const_finiteDegree_and_degree_zero S).1, ?_, ?_⟩
  · rw [show ApproximableFamily.gen Λ f _ _ = ApproximableFamily.constantLift Λ S from ApproximableFamily.ext fun s => congrFun (gen_const_apply f S _) s, valDist_self]
    exact hε
  · rw [(SaturatedFamily.const_finiteDegree_and_degree_zero S).2, zero_div]
    exact add_nonneg ENNReal.toReal_nonneg hε

theorem normalized_degree_lower_bound {x : ApproximableFamily Λ M} (hx : x.degree4 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∃ η >
    0, ∀ f 𝔡 (h : 𝔡.HasFiniteDegree),
    dist2 x (ApproximableFamily.gen Λ f 𝔡 h) ≤ η → x.degree4.toReal - ε ≤ 𝔡.degree4 / Λ.Q f := by
  by_cases h0 : x.degree4.toReal - ε ≤ 0
  · exact ⟨1, one_pos, fun f 𝔡 _ _ => h0.trans (div_nonneg 𝔡.degree_nonneg (NNReal.coe_nonneg _))⟩
  have lt : ENNReal.ofReal (x.degree4.toReal - ε) < x.degree4 := by
    conv_rhs => rw [← ENNReal.ofReal_toReal hx]
    exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, by linarith⟩
  simp only [ApproximableFamily.degree4, lt_iSup_iff] at lt
  obtain ⟨η, hη, lt⟩ := lt
  refine ⟨η, hη, fun f 𝔡 h hd => ?_⟩
  have := lt.trans_le (iInf_le_of_le f (iInf_le_of_le 𝔡 (iInf_le _ ((dist_gen_le_iff h).1 hd))))
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 this).1.le

private theorem dist_inf_le_add3 {L : Type*} [Lattice L] [ValuedLattice L] (a b c d : L) : dist2 (a ⊓ b) (c ⊓ d) ≤
    dist2 a c + dist2 b d := by
  have h := valDist_inf_le b d c
  rw [inf_comm b c, inf_comm d c] at h
  exact (valDist_triangle _ (c ⊓ b) _).trans (add_le_add (valDist_inf_le a c b) h)

private theorem dist_sup_le_add3 {L : Type*} [Lattice L] [ValuedLattice L] (a b c d : L) : dist2 (a ⊔ b) (c ⊔ d) ≤
    dist2 a c + dist2 b d := by
  have h := valDist_sup_le b d c
  rw [sup_comm b c, sup_comm d c] at h
  exact (valDist_triangle _ (c ⊔ b) _).trans (add_le_add (valDist_sup_le a c b) h)

theorem reduction_baseChange {x y : ApproximableFamily Λ M} (le : y ≤ x) (hx : x.degree4 ≠ ∞) (hy : y.degree4 ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, Good x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, Good y f 𝔟 ε := by
  obtain ⟨η, hη, hx'⟩ := normalized_degree_lower_bound hx (ε := ε / 3) (by positivity)
  have h1 := min_le_left η (ε / 3)
  have h2 := min_le_right η (ε / 3)
  have hδ : 0 < min η (ε / 3) / 2 := by positivity
  refine ⟨_, hδ, (eventually_exists_growth_function hy hδ).mono fun f ⟨piece4, h₀⟩ 𝔠
      hc => ⟨piece4.inf2 𝔠, SaturatedFamily.le_iff_pointwise.2 fun e => inf_le_right,
    h₀.fin.inf2 hc.fin, ?_, ?_⟩⟩
  · have h := dist_inf_le_add3 y x (ApproximableFamily.gen Λ f piece4 h₀.fin) (ApproximableFamily.gen Λ f 𝔠 hc.fin)
    rw [inf_eq_left.2 le, ← ApproximableFamily.gen_inf f h₀.fin hc.fin] at h
    linarith [h₀.controlled_approx_of_same_point, hc.controlled_approx_of_same_point]
  have join : dist2 x (ApproximableFamily.gen Λ f (piece4.join2 𝔠) (h₀.fin.join2 hc.fin)) ≤ η := by
    have h := dist_sup_le_add3 y x (ApproximableFamily.gen Λ f piece4 h₀.fin) (ApproximableFamily.gen Λ f 𝔠 hc.fin)
    rw [sup_eq_right.2 le, ← ApproximableFamily.gen_sup f h₀.fin hc.fin] at h
    linarith [h₀.controlled_approx_of_same_point, hc.controlled_approx_of_same_point]
  have hDropEmpty := SaturatedFamily.drop h₀.fin hc.fin ∅
  rw [Finset.sum_empty, add_zero] at hDropEmpty
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.qpow_pos f
  have key : (piece4.inf2 𝔠).degree4 / Λ.Q f ≤ piece4.degree4 / Λ.Q f + 𝔠.degree4 / Λ.Q f - (piece4.join2 𝔠).degree4 / Λ.Q f := by
    rw [← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hQ.le
  linarith [hx' f _ _ join, h₀.dg, hc.dg]

private theorem exists_least_of_nonempty_chain (s : Finset (ApproximableFamily Λ M)) (chain : IsChain (· ≤ ·) (s : Set (ApproximableFamily Λ M)))
    (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ z ∈ s, m ≤ z := by
  obtain ⟨m, hm, hMinImage⟩ := s.exists_min_image ApproximableFamily.growthRate hs
  exact ⟨m, hm, fun z hz => (chain.total hm hz).elim id fun h => h.eq_or_lt.elim
      (fun e => e.symm.le)
    fun lt => absurd (ApproximableFamily.val_strictMono2 lt) (not_lt.2 (hMinImage z hz))⟩

theorem eventually_monotone_approximation (s : Finset (ApproximableFamily Λ M)) (chain : IsChain (· ≤ ·) (s : Set (ApproximableFamily Λ M)))
    (hs : ∀ x ∈ s, x.degree4 ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : ApproximableFamily Λ M → SaturatedFamily M, MonotoneOn F s ∧
        ∀ x ∈ s, Good x f (F x) ε := by
  classical
  induction s using Finset.strongInduction generalizing ε with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hNonzero
  · exact .of_forall
      fun _ => ⟨fun _ => SaturatedFamily.const ⊥, fun _ h => by simp at h, fun _ h => by simp at h⟩
  obtain ⟨y, hy, hMin3⟩ := exists_least_of_nonempty_chain s chain hNonzero
  have tsub : s.erase y ⊂ s := Finset.erase_ssubset hy
  have hChainErase : IsChain (· ≤ ·) ((s.erase y : Finset _) : Set (ApproximableFamily Λ M)) :=
    chain.mono (Finset.coe_subset.2 (Finset.erase_subset y s))
  have ht : ∀ x ∈ s.erase y, x.degree4 ≠ ∞ := fun x hx => hs x (Finset.mem_of_mem_erase hx)
  rcases (s.erase y).eq_empty_or_nonempty with hEraseEmpty | coordinate_product_ne_zero
  · refine (eventually_exists_growth_function (hs y hy) hε).mono fun f
      ⟨𝔟, hFamily14⟩ => ⟨fun _ => 𝔟, fun _ _ _ _ _ => le_rfl, fun x hx => ?_⟩
    obtain rfl : x = y := by_contra fun e => by simpa [hEraseEmpty] using Finset.mem_erase.2 ⟨e, hx⟩
    exact hFamily14
  obtain ⟨m, hm, hMinErase⟩ := exists_least_of_nonempty_chain _ hChainErase coordinate_product_ne_zero
  obtain ⟨δ, hδ, ext⟩ := reduction_baseChange (hMin3 m (Finset.mem_of_mem_erase hm)) (ht m hm) (hs y hy) hε
  refine ((ih _ tsub hChainErase ht (lt_min hε hδ)).and ext).mono fun f ⟨⟨F, Fmono, Fprop⟩, E⟩ => ?_
  obtain ⟨𝔟, hBMem2, hFamily14⟩ := E (F m) ((Fprop m hm).mono (min_le_right _ _))
  refine ⟨fun z => if z = y then 𝔟 else F z, fun a ha b hb hab => ?_, fun x hx => ?_⟩
  · by_cases ay : a = y <;> by_cases hby : b = y <;> simp only [ay, hby, ite_true, ite_false]
    · exact le_rfl
    · exact hBMem2.trans
        (Fmono hm (Finset.mem_erase.2 ⟨hby, hb⟩) (hMinErase b (Finset.mem_erase.2 ⟨hby, hb⟩)))
    · exact absurd (le_antisymm (hby ▸ hab) (hMin3 a ha)) ay
    · exact Fmono (Finset.mem_erase.2 ⟨ay, ha⟩) (Finset.mem_erase.2 ⟨hby, hb⟩) hab
  · by_cases e : x = y
    · simp only [e, ite_true]; exact hFamily14
    · simp only [e, ite_false]; exact (Fprop x (Finset.mem_erase.2 ⟨e, hx⟩)).mono (min_le_left _ _)

omit [Infinite K] in
theorem le_const_top (𝔟 : SaturatedFamily M) : 𝔟 ≤ SaturatedFamily.const ⊤ :=
  SaturatedFamily.le_iff_pointwise.2 fun e => by rw [SaturatedFamily.const_top_apply]; exact le_top
omit [Infinite K] in
theorem const_bot_le (𝔟 : SaturatedFamily M) : SaturatedFamily.const ⊥ ≤ 𝔟 :=
  SaturatedFamily.le_iff_pointwise.2 fun e => by rw [SaturatedFamily.const_bot_apply]; exact bot_le

theorem eventually_monotone_approx_with_ends (s : Finset (ApproximableFamily Λ M)) (chain : IsChain (· ≤ ·) (s : Set (ApproximableFamily Λ M)))
    (hs : ∀ x ∈ s, x.degree4 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : ApproximableFamily Λ M →
        SaturatedFamily M, MonotoneOn F s ∧
      (∀ x ∈ s, Good x f (F x) ε) ∧ F ⊤ = SaturatedFamily.const ⊤ ∧ F ⊥ = SaturatedFamily.const ⊥ := by
  classical
  have tb : (⊤ : ApproximableFamily Λ M) = ⊥ → SaturatedFamily.const (⊤ : M.Sub Unit) = SaturatedFamily.const ⊥ :=
      fun e => congrArg SaturatedFamily.const (by
    rw [← ApproximableFamily.top_apply2 (Λ := Λ) OnePoint.infty, e, ApproximableFamily.bot_apply2])
  refine (eventually_monotone_approximation s chain hs hε).mono fun f ⟨F, Fmono, Fprop⟩ =>
    ⟨fun z => if z = ⊤ then SaturatedFamily.const ⊤ else if z =
        ⊥ then SaturatedFamily.const ⊥ else F z, fun a ha b hb hab => ?_,
      fun x hx => ?_, by simp, ?_⟩
  ·
    dsimp only
    split_ifs <;> first | exact le_const_top _ | exact const_bot_le _ | exact Fmono ha hb hab |
        simp_all
  · dsimp only
    split_ifs with guardedPhi stageCost
    · rw [guardedPhi, ← ApproximableFamily.const_top]; exact is_growth_function_constant_lift f ⊤ hε.le
    · rw [stageCost, ← ApproximableFamily.const_bot]; exact is_growth_function_constant_lift f ⊥ hε.le
    · exact Fprop x hx
  · by_cases h : (⊥ : ApproximableFamily Λ M) = ⊤
    · simp only [h, ite_true]; exact tb h.symm
    · simp only [h, ite_false, ite_true]

end StepIntegrability
end LocalModels
end AuxiliaryTheory
