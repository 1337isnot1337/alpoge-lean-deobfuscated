/- Reading edition
Defines integer node appending with simp lemmas, transfers a prime-level fibre
interpolation Gram lower bound from the core model to a residue support fiber limit, and
applies it to marked model profiles.
-/

module

public import P.Zeta.P.ProfileIntegralsAndConeInterpolation
public import P.Zeta.T.TransferPrimeFibreGramLowerBound
public import P.ZeroEstimates.P.ProjectivePairProfileConeProperties
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.ZeroEstimates.F.FibreInterpolationNormBounds
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.SupportFiberLimitTransfer

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZetaTheory.IsAdmissibleZeta ZetaTheory.WeightedStepFiberCompatibility ZeroEstimates.EvaluationPoints

variable {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ]

def threeBranchMatrices {k : ℕ} (ν : Fin k → ℤ) (v₀ : ℤ) : Fin (k + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) ν v₀

@[simp] theorem appendNode_castSucc {k : ℕ} (ν : Fin k → ℤ) (v₀ : ℤ) (u : Fin k) : threeBranchMatrices ν v₀ u.castSucc = ν u := by
  simp [threeBranchMatrices]

@[simp] theorem appendNode_last {k : ℕ} (ν : Fin k → ℤ) (v₀ : ℤ) : threeBranchMatrices ν v₀ (Fin.last k) = v₀ := by
  simp [threeBranchMatrices]

open Classical in
theorem gram_supportFiberLimit_ge_of_core (w : ZeroEstimates.Setup2) (P : Nat.Primes) [Fact (P : ℕ).Prime] {k : ℕ} (ν : Fin k → ℤ) (s : ℤ)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F) (fieldElement : (w.core P).W'.M.F) {b : ℝ}
    (hwit : b ≤ pairing2 (fibreInterp (P : ℕ)
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) fieldElement)
    (z : OnePoint (algClosureZMod P) → (w.A.res P).M.F) (d : Fin k → ℝ) {δ' : ℝ}
    (hz : ∀ v, dist (z (intLiftPoints P ν v)) ((w.core P).shiftIncrement (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ d v)
    (y : (w.A.res P).M.F) (hy : dist y ((w.core P).shiftIncrement fieldElement) ≤ δ') :
    b - ((∑ v, d v) * norm2 y + δ' * ∑ v ∈ (Finset.univ.image fun v =>
        (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), norm2 (zc v)) ≤
      pairing2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P ν)) z ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) y := by
  set C : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hCEq
  set imageSet : Finset (OnePoint (algClosureZMod P)) := Finset.univ.image (intLiftPoints P ν) with hNLeK
  set r := AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (K := algClosureZMod P) with hr
  have hinj : Function.Injective r := r.injective
  have hinv : ∀ x, Function.invFun r (r x) = x := fun x => Function.leftInverse_invFun hinj x
  have hMapCast : ∀ v, r (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = intLiftPoints P ν v := fun v => by
    rw [hr, embedding_intCast]; rfl
  have hC : C.map r = imageSet := by
    rw [hCEq, hNLeK, Finset.map_eq_image, Finset.image_image]
    congr 1
  set z' : OnePoint (algClosureZMod P) → (w.A.res P).M.F := fun t => (w.core P).shiftIncrement (zc (Function.invFun r t)) with hz'
  have hs : r (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = ((s : algClosureZMod P) : OnePoint (algClosureZMod P)) := by
    rw [hr, embedding_intCast]
  have e1 : pairing2 (fibreInterp (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) fieldElement =
      pairing2 (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) ((w.core P).shiftIncrement fieldElement) := by
    rw [ZetaTheory.IsAdmissibleZeta.isPadicScaling.gram_fibre_interp_eq_lifted_gram w P C zc _ fieldElement, hC, hs]
  have hDeltaPrimeNonneg : 0 ≤ δ' := dist_nonneg.trans hy
  have hPointwiseDistLe : ∀ v, dist (z (intLiftPoints P ν v)) (z' (intLiftPoints P ν v)) ≤ d v := by
    intro v
    have : z' (intLiftPoints P ν v) = (w.core P).shiftIncrement (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
      rw [← hMapCast v]
      exact congrArg (fun x => (w.core P).shiftIncrement (zc x)) (hinv _)
    rw [this]; exact hz v
  have hlip : dist (supportFiberLimit (P : ℕ) imageSet z ((s : algClosureZMod P) : OnePoint (algClosureZMod P)))
      (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) ≤ ∑ v, d v := by
    refine (dist_supportFiberLimit_le _ _ _ _ _).trans ?_
    rw [hNLeK]
    refine (Finset.sum_image_le_of_nonneg fun t _ => dist_nonneg).trans ?_
    exact Finset.sum_le_sum fun v _ => hPointwiseDistLe v
  have hn' : norm2 (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) ≤ ∑ v ∈ C, norm2 (zc v) := by
    refine (norm_supportFiberLimit_le _ _ _ _).trans (le_of_eq ?_)
    rw [← hC, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    show norm2 ((w.core P).shiftIncrement (zc (Function.invFun r (r v)))) = norm2 (zc v)
    rw [hinv]
    exact (Core.gram_norm_pushforward (w.core P) (zc v) (zc v)).2
  have m1 := abs_inner_sub_le_norm_mul_dist y (supportFiberLimit (P : ℕ) imageSet z ((s : algClosureZMod P) : OnePoint (algClosureZMod P)))
    (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P)))
  have hFiberDistAux := abs_inner_sub_le_norm_mul_dist (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) y ((w.core P).shiftIncrement fieldElement)
  rw [inner_comm y, inner_comm y] at m1
  have a1 := neg_abs_le (pairing2 (supportFiberLimit (P : ℕ) imageSet z ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) y -
    pairing2 (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) y)
  have a2 := neg_abs_le (pairing2 (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) y -
    pairing2 (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) ((w.core P).shiftIncrement fieldElement))
  have hny := normOf_nonneg y
  have hNormYMulDistBound : norm2 y * dist (supportFiberLimit (P : ℕ) imageSet z ((s : algClosureZMod P) : OnePoint (algClosureZMod P)))
      (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) ≤ norm2 y * (∑ v, d v) :=
    mul_le_mul_of_nonneg_left hlip hny
  have hNormFiberMulDistBound : norm2 (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) * dist y ((w.core P).shiftIncrement fieldElement) ≤
      (∑ v ∈ C, norm2 (zc v)) * δ' :=
    mul_le_mul hn' hy dist_nonneg ((normOf_nonneg _).trans hn')
  rw [e1] at hwit
  nlinarith

open Classical in
theorem le_gram_support_fiber_limit (w : ZeroEstimates.Setup2) (e : PairDecomposition Pl Rest σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, IsDecreasingProfile n (st α)) (hSizeBound29 : isInterlacedProfile e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (hPGe : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : Uniform2 fun o α => E α o)
    {k : ℕ} (hk : 3 ≤ k) (ν : Fin k → ℤ) (v₀ : ℤ)
    (hinj : Function.Injective fun u : Fin (k + 1) => ((threeBranchMatrices ν v₀ u : ℤ) : ZMod (P : ℕ)))
    (s : ℤ) (hs : ∀ u : Fin (k + 1), ((s : ℤ) : ZMod (P : ℕ)) ≠ ((threeBranchMatrices ν v₀ u : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (hSigmaLeLo : (σ' : ℝ) ≤ lo)
    (x : Fin k → (w.A.res P).M.F) (x₀ y : (w.A.res P).M.F) {δ₁ δ₂ δ₃ δ : ℝ}
    (hx : ∀ u, ∃ coeffs5 : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer coeffs5 ∧
      dist (x u) ((w.core P).shiftIncrement (coneSum Finset.univ (Sum.elim
        (fun π => pairedCone (w.sys P hPGe) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => layeredDigitSum (w.sys P hPGe) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ coeffs5)) ≤ δ₁)
    (hx₀ : ∃ ev : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer ev ∧
      dist x₀ ((w.core P).shiftIncrement (coneSum Finset.univ
        (fun π => pairedCone (w.sys P hPGe) n (prefixProfile n fun _ => 1) 0 (E (e.up π)) (E (e.lo π))
          ((((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ⊞₂ ev)) ≤ δ₂)
    (hy : dist y ((w.core P).shiftIncrement (coneSum Finset.univ (Sum.elim
        (fun π => pairedCone (w.sys P hPGe) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => layeredDigitSum (w.sys P hPGe) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ δ₃)
    (z : OnePoint (algClosureZMod P) → (w.A.res P).M.F)
    (hz : ∀ u : Fin k, dist (z (intLiftPoints P (threeBranchMatrices ν v₀) u.castSucc)) (σ' • x u) ≤ δ)
    (hz₀ : dist (z (intLiftPoints P (threeBranchMatrices ν v₀) (Fin.last k))) (lo.toNNReal • x₀) ≤ δ)
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (hEventually17 : 8 * √(n : ℝ) * (σ' * ∑ u, (norm2 (x u) + δ₁) + lo * (norm2 x₀ + δ₂)) ≤ (P : ℕ)) :
    k * σ' * totalSelfEnergy n st - levelMassDrop e n st + lo * upperTotalWeight e n st - 2 * Fintype.card Pl -
        (((k + 1) * δ + k * σ' * δ₁ + lo * δ₂) * norm2 y + δ₃ * (σ' * ∑ u, (norm2 (x u) + δ₁) + lo * (norm2 x₀ + δ₂))) ≤
      pairing2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P (threeBranchMatrices ν v₀))) z ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) y := by
  classical
  have hLoNonneg : 0 ≤ lo := by linarith
  have hLoCoe : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hLoNonneg
  have hENondeg : ∀ α, Uniform2 (E α) := fun α =>
    hE.comp (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) α) fun x => ⟨fun _ => x, rfl⟩)
  have hUpNeLo : ∀ π, e.up π ≠ e.lo π := by
    intro π h
    have := e.injective h
    simp at this
  have hPairENondeg : ∀ π, Uniform2 (pair2 (E (e.up π)) (E (e.lo π))) := by
    intro π
    refine hE.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.up π)).prod
      (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.lo π))) fun x => ?_)
    refine ⟨fun α => if α = e.up π then x.1 else x.2, ?_⟩
    simp [(hUpNeLo π).symm]
  have hB1 : IsDecreasingProfile n (prefixProfile n fun _ => (1 : ℝ≥0)) := by
    refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold ZeroEstimates.Cone.prefixProfile; split_ifs <;> exact measurable_const
    · unfold ZeroEstimates.Cone.prefixProfile; split_ifs <;> simp
    · unfold ZeroEstimates.Cone.prefixProfile; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
    · unfold ZeroEstimates.Cone.prefixProfile; rw [if_neg (by omega)]
  have hZeroAdmissible : IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have hScalarPointSpec : ∀ (t : ℝ≥0) (v : OnePoint (ZMod (P : ℕ))),
      t • coneSum Finset.univ (Sum.elim
        (fun π => pairedCone (w.sys P hPGe) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => layeredDigitSum (w.sys P hPGe) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) = coneSum Finset.univ (Sum.elim
        (fun π => pairedCone (w.sys P hPGe) n (t • st (e.up π)) (t • st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => layeredDigitSum (w.sys P hPGe) n (t • st (e (Sum.inr i))) (E (e (Sum.inr i))))) := by
    intro t v
    rw [AuxiliaryTheory.PrimeCoordinates.smul_box_sum]
    congr 1
    funext j
    rcases j with π | i
    · exact (ZeroEstimates.Cone.SaturatedFiltration.shearPair_smul (w.sys P hPGe) (hst _) (hst _) t (hPairENondeg π) _).symm
    · exact (layeredDigitSum_smul (w.sys P hPGe) (hst _) t (hENondeg _)).symm
  have hLoSmulSpec : ∀ v : OnePoint (ZMod (P : ℕ)),
      lo.toNNReal • coneSum Finset.univ
        (fun π => pairedCone (w.sys P hPGe) n (prefixProfile n fun _ => (1 : ℝ≥0)) 0 (E (e.up π)) (E (e.lo π)) v) = coneSum Finset.univ
        (fun π => pairedCone (w.sys P hPGe) n (prefixProfile n fun _ => lo.toNNReal) 0 (E (e.up π)) (E (e.lo π)) v) := by
    intro v
    rw [AuxiliaryTheory.PrimeCoordinates.smul_box_sum]
    congr 1
    funext π
    have h := ZeroEstimates.Cone.SaturatedFiltration.shearPair_smul (w.sys P hPGe) hB1 hZeroAdmissible lo.toNNReal (hPairENondeg π) v
    have h1 : lo.toNNReal • (prefixProfile n fun _ => (1 : ℝ≥0)) = prefixProfile n fun _ => lo.toNNReal := by
      funext j μ
      simp only [ZeroEstimates.Cone.prefixProfile, Pi.smul_apply]
      split_ifs <;> simp
    rw [h1, _root_.smul_zero] at h
    exact h.symm
  choose coeffs5 hDeps hxu using hx
  obtain ⟨ev, hEvSpec, hxv⟩ := hx₀
  obtain ⟨g, hGSpec, hgl⟩ : ∃ g : Fin (k + 1) → (w.core P).W'.M.F,
      (∀ u : Fin k, g u.castSucc = σ' • (coneSum Finset.univ (Sum.elim
        (fun π => pairedCone (w.sys P hPGe) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => layeredDigitSum (w.sys P hPGe) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ coeffs5 u)) ∧
      g (Fin.last k) = lo.toNNReal • (coneSum Finset.univ
        (fun π => pairedCone (w.sys P hPGe) n (prefixProfile n fun _ => 1) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ ev) :=
    ⟨Fin.snoc (α := fun _ => (w.core P).W'.M.F) (fun u => σ' • (coneSum Finset.univ (Sum.elim
        (fun π => pairedCone (w.sys P hPGe) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => layeredDigitSum (w.sys P hPGe) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ coeffs5 u))
      (lo.toNNReal • (coneSum Finset.univ
        (fun π => pairedCone (w.sys P hPGe) n (prefixProfile n fun _ => 1) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ ev)), fun u => by simp, by simp⟩
  obtain ⟨zc, hZcSpec⟩ : ∃ zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F,
      ∀ u, zc (((threeBranchMatrices ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = g u := by
    refine ⟨fun t => if h : ∃ u, t = (((threeBranchMatrices ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) then g h.choose else 0, fun u => ?_⟩
    have h : ∃ u', (((threeBranchMatrices ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = (((threeBranchMatrices ν v₀ u' : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := ⟨u, rfl⟩
    have hu : h.choose = u := (hinj (OnePoint.coe_injective h.choose_spec)).symm
    simp only [dif_pos h, hu]
  have hNuCastInjective : Function.Injective fun v : Fin k => ((ν v : ℤ) : ZMod (P : ℕ)) := by
    intro a b h
    have : a.castSucc = b.castSucc := hinj (by simpa using h)
    exact Fin.castSucc_injective _ this
  have hv₀ : ∀ u, ((v₀ : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)) := by
    intro u h
    have := hinj (a₁ := Fin.last k) (a₂ := u.castSucc) (by simpa using h)
    exact (Fin.castSucc_lt_last u).ne' this
  have hSCastNeVZero : ((s : ℤ) : ZMod (P : ℕ)) ≠ ((v₀ : ℤ) : ZMod (P : ℕ)) := by simpa using hs (Fin.last k)
  have hSCastNeNu : ∀ u, ((s : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)) := fun u => by simpa using hs u.castSucc
  have hC : (Finset.univ.image fun u : Fin (k + 1) => (((threeBranchMatrices ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) =
      insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Fin.exists_fin_succ',
      appendNode_castSucc, appendNode_last, @eq_comm _ t]
    tauto
  have hExistsLiftEach : ∀ u : Fin k, ∃ witness15 : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer witness15 ∧
      zc (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = coneSum Finset.univ (Sum.elim
        (fun π => pairedCone (w.sys P hPGe) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => layeredDigitSum (w.sys P hPGe) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ witness15 := by
    intro u
    refine ⟨σ' • coeffs5 u, ?_, ?_⟩
    · obtain ⟨I, hI⟩ := hDeps u
      exact ⟨I, EquivariantPartitions.fixed_smul hI σ'⟩
    · have h1 := hZcSpec u.castSucc
      rw [appendNode_castSucc, hGSpec, MetricCone.smul_box, hScalarPointSpec] at h1
      exact h1
  have hExistsBase : ∃ e₀ : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer e₀ ∧
      zc (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = coneSum Finset.univ
        (fun π => pairedCone (w.sys P hPGe) n (prefixProfile n fun _ => lo.toNNReal) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ e₀ := by
    refine ⟨lo.toNNReal • ev, ?_, ?_⟩
    · obtain ⟨I, hI⟩ := hEvSpec
      exact ⟨I, EquivariantPartitions.fixed_smul hI lo.toNNReal⟩
    · have h1 := hZcSpec (Fin.last k)
      rw [appendNode_last, hgl, MetricCone.smul_box, hLoSmulSpec] at h1
      exact h1
  have hsum : ∑ t ∈ insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), norm2 (zc t) ≤
      σ' * ∑ u, (norm2 (x u) + δ₁) + lo * (norm2 x₀ + δ₂) := by
    rw [← hC]
    refine (Finset.sum_image_le_of_nonneg fun t _ => normOf_nonneg _).trans ?_
    simp only [hZcSpec]
    rw [Fin.sum_univ_castSucc, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun u _ => ?_) ?_
    · rw [hGSpec, MetricCone.normOf_smul]
      refine mul_le_mul_of_nonneg_left ?_ σ'.2
      have h1 := ImportedChain.norm_le_norm_add_dist ((w.core P).shiftIncrement (coneSum Finset.univ (Sum.elim
        (fun π => pairedCone (w.sys P hPGe) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => layeredDigitSum (w.sys P hPGe) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ coeffs5 u)) (x u)
      rw [((w.core P).gram_norm_pushforward _ (coeffs5 u)).2, dist_comm] at h1
      linarith [hxu u]
    · rw [hgl, MetricCone.normOf_smul, hLoCoe]
      refine mul_le_mul_of_nonneg_left ?_ hLoNonneg
      have h1 := ImportedChain.norm_le_norm_add_dist ((w.core P).shiftIncrement (coneSum Finset.univ
        (fun π => pairedCone (w.sys P hPGe) n (prefixProfile n fun _ => 1) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ ev)) x₀
      rw [((w.core P).gram_norm_pushforward _ ev).2, dist_comm] at h1
      linarith [hxv]
  have hScaledNormBound : 8 * √(n : ℝ) * norm2 (fibreInterp (P : ℕ) (insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
      zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ) := by
    refine le_trans ?_ hEventually17
    exact mul_le_mul_of_nonneg_left ((norm_fibreInterp_le_sum _ zc _).trans hsum) (by positivity)
  have key := ProfileConeInterpolation.paired_and_rest_cone_interp_estimate w e st n hst hSizeBound29 hle hsupp hlo hlh hhi hs1 P hPGe hLp E hE hk ν
    hNuCastInjective σ' hSigmaLeLo zc hExistsLiftEach v₀ hv₀ hExistsBase s hSCastNeVZero hSCastNeNu hp hScaledNormBound
  rw [← hC] at key
  obtain ⟨d, hdc, hdl⟩ : ∃ d : Fin (k + 1) → ℝ, (∀ u : Fin k, d u.castSucc = δ + σ' * δ₁) ∧
      d (Fin.last k) = δ + lo * δ₂ :=
    ⟨Fin.snoc (α := fun _ => ℝ) (fun _ => δ + σ' * δ₁) (δ + lo * δ₂), fun u => by simp, by simp⟩
  have hd : ∀ v, dist (z (intLiftPoints P (threeBranchMatrices ν v₀) v)) ((w.core P).shiftIncrement (zc (((threeBranchMatrices ν v₀ v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ d v := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [hZcSpec, hgl, Core.pushforward_smul, hdl]
      refine (dist_triangle _ (lo.toNNReal • x₀) _).trans ?_
      rw [MetricCone.dist_smul_smul, hLoCoe]
      exact add_le_add hz₀ (mul_le_mul_of_nonneg_left hxv hLoNonneg)
    | cast u =>
      rw [hZcSpec, hGSpec, Core.pushforward_smul, hdc]
      refine (dist_triangle _ (σ' • x u) _).trans ?_
      rw [MetricCone.dist_smul_smul]
      exact add_le_add (hz u) (mul_le_mul_of_nonneg_left (hxu u) σ'.2)
  have hExtendedDistBound := gram_supportFiberLimit_ge_of_core w P (threeBranchMatrices ν v₀) s zc _ key z d hd y hy
  have hSumDEq : ∑ v, d v = (k + 1) * δ + k * σ' * δ₁ + lo * δ₂ := by
    rw [Fin.sum_univ_castSucc, hdl]
    have h1 : ∑ u : Fin k, d u.castSucc = ∑ _u : Fin k, (δ + σ' * δ₁) := Finset.sum_congr rfl fun u _ => hdc u
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hSumDEq, hC] at hExtendedDistBound
  have hDeltaThreeNonneg : 0 ≤ δ₃ := dist_nonneg.trans hy
  have hm := mul_le_mul_of_nonneg_left hsum hDeltaThreeNonneg
  linarith

end ZetaTheory.IsAdmissibleZeta.SupportFiberLimitTransfer
