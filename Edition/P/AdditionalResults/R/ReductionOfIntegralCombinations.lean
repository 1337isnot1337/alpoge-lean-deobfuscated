/- Reading edition
Shows reduction maps commute with integral linear combinations, that nonzero reductions
force integral coefficients of maximal valuation one, and assembles eventual integral
corrections proportional to determinant products along an ultrafilter.
-/

import P.AdditionalResults.M.ModPSpanWitnessesAndAnalyticLifts
import P.AdditionalResults.R.ResidueReductionModPrimes
import P.AdditionalResults.Z.ZeroCharacteristicInputInstances
import P.AdditionalResults.A.AntisymmetrizedDeterminantProducts
import P.AdditionalResults.J.JacobianGrowthTransfer

set_option autoImplicit false
namespace UniformBounds2.TowerTransitivityReduction
open IntermediateField Set Filter
open DerivationHeights.Frame2 (primesAtTop upperThreshold residueImage2 Corresponds)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis)
open DerivationHeights.ModPReduction.Preliminaries12
open Coordinates4 (Qbar)

theorem boundedStrip_of_finiteType2 {K : Type} [Field K] [Algebra Qbar K] (h : FinitelyGeneratedExtension Qbar K) : boundedStrip Qbar K :=
  { charZero_of_algebra Qbar K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }

section
variable {K K' ι : Type} [Field K] [Field K'] [Algebra K K'] {O : ValuationSubring K} {O' : ValuationSubring K'} [Corresponds O O'] [Fintype ι]
  {f : ι → K'} (h : ∀ i, f i ∈ O') (l : LinearIndependent (upperThreshold O) (residueImage2 O' ∘ f))
include h
theorem reduce_sum_smul (a : ι → O) : residueImage2 O' (∑ i, (O.subtype ∘ a) i • f i) = ∑ i, limitForm O (a i) • residueImage2 O' (f i) :=
  (reduce_linear_combination (W := O) Finset.univ h fun i => (a i).2).2.trans (Finset.sum_congr rfl fun i _ => congrArg (· • residueImage2 O' (f i)) (reduce_coe2 (a i)))
include l
theorem coeff_mem_of_reduce_ne_zero {a : ι → K} (z : residueImage2 O' (∑ i, a i • f i) ≠ 0) (i : ι) : a i ∈ O :=
  (co h l (by_contra fun n => z (reduce_of_not_mem2 n))).1 i
theorem coeffValuation_eq_one_of_reduce_ne_zero {a : ι → K} (z : residueImage2 O' (∑ i, a i • f i) ≠ 0) : BoundContext.maxValuation2 O a = 1 := by
  have m := coeff_mem_of_reduce_ne_zero h l z
  refine le_antisymm (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (m i)) (not_lt.1 fun c => z ?_)
  rw [(reduce_linear_combination (W := O) Finset.univ h m).2]
  exact Finset.sum_eq_zero fun i _ => by rw [(reduce_eq_zero_iff_val_lt_one (m i)).2 ((valuation_le_maxValuation O a i).trans_lt c), zero_smul]
end

theorem exists_antisymmetrized_blockDetProduct_reduction {W : ValuationFamily Qbar} (hW : IntegralChangeOfBasis W) {U : Filter ℕ} [U.NeBot] (hU : U ≤ primesAtTop) {Ω R L Λ ρ ν : Type} [Field Ω] [Field R] [Field L] [Algebra Qbar Ω]
    [Algebra Ω R] [Algebra Ω L] [Algebra Qbar L] [IsScalarTower Qbar Ω L] [boundedStrip Qbar Qbar] [boundedStrip Qbar Ω] [boundedStrip Qbar L] [Fintype Λ] [DecidableEq Λ]
    [Fintype ρ] [DecidableEq ρ] [Fintype ν] (ψ : ν → R) (ι : Λ × ρ → R →ₐ[Ω] L) (li : LinearIndependent Ω (prodEval fun i j => ι i (ψ j)))
    {F : ℕ → Set R} (hF : ∀ᶠ p in U, ∀ g ∈ F p, ∃ a : ν → W Ω p, ∑ j, (a j : Ω) • ψ j = g) {B : ∀ p, ρ → ν → upperThreshold (W Ω p)}
    (hB : ∀ᶠ p in U, (∀ x, B p x ∈ reduce2 (limitForm (W Ω p)) ψ (F p)) ∧ reduce2 (limitForm (W Ω p)) ψ (F p) ⊆ Submodule.span (upperThreshold (W Ω p)) (range (B p)) ∧
      LinearIndependent (upperThreshold (W Ω p)) (B p)) {M : Submodule Qbar L} (fg : M.FG) (hM : ∀ g ∈ M, ∃ a, g = ev Ω (fun i j => ι i (ψ j)) a)
    (h : ∀ᶠ p in U, ∀ [Corresponds (W Ω p) (W L p)] (T : Submodule (upperThreshold (W Ω p)) (upperThreshold (W L p))),
      T = Submodule.span _ {a | ∃ g : Λ × ρ → R, (∀ i, g i ∈ F p) ∧ a = residueImage2 _ (∏ i, ι i (g i))} →
        T ≤ Submodule.span _ {a | a ∈ T ∧ a ∈ residueImage2 (W L p) '' M}) :
    ∃ (n : ℕ) (w : Fin n → (Λ × ρ → ν) → Ω) (T : ℕ → Fin n → Qbar), LinearIndependent Qbar w ∧
      (∀ i, ∃ a, ev Ω (fun i j => ι i (ψ j)) a ∈ M ∧ blockAntisymmetrize a = w i) ∧ ∀ᶠ p in U, BoundContext.maxValuation2 (W Qbar p) (T p) = 1 ∧
        ∃ (a : (Λ × ρ → ν) → W Ω p) (c : upperThreshold (W Ω p)), ∑ i, T p i • w i = (W Ω p).subtype ∘ a ∧ limitForm (W Ω p) ∘ a = fun J => c * blockDetProduct (B p) J := by
  obtain ⟨n, w, lw, hw, hSpec⟩ := exists_antisymmetrized_basis_of_fg li fg
  have main : ∀ᶠ p in U, ∃ T : Fin n → Qbar, BoundContext.maxValuation2 (W Qbar p) T = 1 ∧
      ∃ (a : (Λ × ρ → ν) → W Ω p) (c : upperThreshold (W Ω p)), ∑ i, T i • w i = (W Ω p).subtype ∘ a ∧ limitForm (W Ω p) ∘ a = fun J => c * blockDetProduct (B p) J := by
    filter_upwards [hF, hB, h, hU (eventually_nonempty_corresponds2 hW Ω L), hU (eventually_nonempty_corresponds2 hW Qbar L), hU (eventually_mem_ring hW (prodEval fun i j => ι i (ψ j))),
      hU (eventually_mem_ring hW fun i => ev Ω (fun i j => ι i (ψ j)) (w i)), hU (hW.ind Ω L _ _ li), hU (hW.ind Qbar L _ _ lw)]
      with p hF hB h hData26 hInst6 m1 hgMem10 l1 routing_lower_bound
    obtain ⟨hData26⟩ := hData26
    obtain ⟨hInst6⟩ := hInst6
    obtain ⟨a, a', c, hNonzero, z, e1, e2⟩ := exists_reduced_antisymmetric_element (limitForm (W Ω p)) ψ ι hF hB.1 hB.2.1 hB.2.2 (residueImage2 (W L p)) l1
      (fun a => by rw [ev_apply]; exact reduce_sum_smul m1 a) (fun a z => by rw [ev_apply] at z; exact coeff_mem_of_reduce_ne_zero m1 l1 z) hM h
    obtain ⟨T, hT⟩ := hSpec a hNonzero
    refine ⟨T, coeffValuation_eq_one_of_reduce_ne_zero hgMem10 routing_lower_bound ?_, a', c, hT.trans e1, e2⟩
    rw [← hT, map_sum] at z
    simpa only [LinearMap.map_smul_of_tower] using z
  obtain ⟨T, hT⟩ := main.choice
  exact ⟨n, w, T, LinearIndependent.of_comp ((ev Ω fun i j => ι i (ψ j)).restrictScalars Qbar) lw, hw, hT⟩

theorem bounds_assembly_holds : UniformBounds2.TorsionWitnessAssembly := by
  intro hLeftSupplement _ pow hComponentBounds hHeightBound Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D hBaseInput tb hD interp gt
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := DerivationHeights.ModPReduction.definingMatrixHeightBound_holds (k := Qbar)
  obtain ⟨m, m1, c, l, b, E, V, F, hFSpec, e0, hProj, top, -, hF, hM⟩ := hHeightBound Ω R τ κ t y D hBaseInput tb hD interp gt W hW
  have := charZero_of_algebra Qbar Ω
  have : boundedStrip Qbar Qbar := boundedStrip_of_finiteType2 (fg_top_iff.2 inferInstance)
  have := boundedStrip_of_finiteType2 hBaseInput
  have := boundedStrip_of_finiteType2 (hBaseInput.trans hD.fg)
  obtain ⟨ν, ψ, li, rfl⟩ := weightedColumnBlocks hFSpec
  obtain ⟨U, hU, hm⟩ := exists_ultrafilter m m1
  replace hU : (U : Filter ℕ) ≤ primesAtTop := hU
  obtain ⟨r, B, hB⟩ := exists_eventual_spanning_basis U (fun p => upperThreshold (W Ω p)) fun p => reduce2 (limitForm (W Ω p)) ψ (F p)
  have hF' : ∀ᶠ p in U, ∀ g ∈ F p, ∃ a : Fin ν → W Ω p, ∑ j, (a j : Ω) • ψ j = g := by
    filter_upwards [hU (eventually_nonempty_corresponds2 hW Ω R), hU (eventually_mem_ring hW ψ), hU (hW.ind Ω R _ _ li)] with p o m1 l1 g hg
    obtain ⟨o⟩ := o
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 ((hF p g).2 hg).1
    exact ⟨fun j => ⟨a j, (co m1 l1 ((hF p _).2 hg).2).1 j⟩, rfl⟩
  have all : ∀ N : ℕ, ∃ (n : ℕ) (w : Fin n → (Fin N × Fin r → Fin ν) → Ω) (T : ℕ → Fin n → Qbar), LinearIndependent Qbar w ∧
      (∀ (s : Fin n → Qbar) (I : Type) [Fintype I] [DecidableEq I] (e : Fin N × Fin r ≃ I), ForAllIndependentEmbeddings Qbar Ω R I fun _ _ _ _ _ ι =>
        Good Qbar t y ι m c b (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, s i • w i))) ∧ ∀ᶠ p in U, BoundContext.maxValuation2 (W Qbar p) (T p) = 1 ∧
        ∃ (a : (Fin N × Fin r → Fin ν) → W Ω p) (c : upperThreshold (W Ω p)), ∑ i, T p i • w i = (W Ω p).subtype ∘ a ∧
          limitForm (W Ω p) ∘ a = fun J => c * blockDetProduct (B p) J := by
    intro N
    obtain ⟨L, _, _, ι, scale2⟩ := pow.1 Ω R hD.fg (Fin N × Fin r)
    let _ : Algebra Qbar L := ((algebraMap Ω L).comp (algebraMap Qbar Ω)).toAlgebra
    have : IsScalarTower Qbar Ω L := .of_algebraMap_eq fun _ => rfl
    obtain ⟨fL, -, -, hPowPart, lL, -, mp⟩ := pow.2 Ω R hD.fg interp L _ ι scale2
    have := boundedStrip_of_finiteType2 (hBaseInput.trans fL)
    obtain ⟨M, hSmulFixed, hDepthCeil, sM⟩ := hM _ L ι scale2
    obtain ⟨n, w, T, lw, hw, hT⟩ := exists_antisymmetrized_blockDetProduct_reduction hW hU ψ ι (lL _ ψ li) hF' hB hSmulFixed (fun g hg => exists_coeffs_of_mem_prod_map_span ψ ι (hDepthCeil g hg).2)
      (by
        filter_upwards [hU sM, hm] with p h1 h2
        intro _ T e
        exact h1 h2 T e)
    refine ⟨n, w, T, lw, fun s I _ _ e L' _ _ _ _ ι' hIota => mem_growthSpace_iff.1 ?_, hT⟩
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨a, ha, e1⟩ := hw i
    rw [← e1, ev_antisymmetrize]
    refine sum_mem fun π _ => zsmul_mem ?_ _
    obtain ⟨α, hα⟩ := mp L' I ι' ((Equiv.prodCongrRight π).trans e).toEmbedding hIota
    have g1 := growthFunction_map hLeftSupplement (t := t) (y := y) ((Equiv.prodCongrRight π).trans e) α hα (hBaseInput.trans fL) (isTranscendenceBasis_sum_elim tb (hPowPart κ y hD.tb)) (hDepthCeil _ ha).1
    rw [algHom_ev] at g1
    simp only [hα] at g1
    exact mem_growthSpace_iff.2 g1
  choose n w T lw multivariateWronskian hT using all
  obtain ⟨T', n0, H⟩ := hComponentBounds W hW U hU n (fun p v => T v.1 p v.2) fun N => (hT N).mono fun p h => h.1
  have s0 : ∀ N, ∑ i, T' ⟨N, i⟩ • w N i ≠ 0 := fun N z =>
    (n0 N).elim fun i h => h (Fintype.linearIndependent_iff.1 (lw N) (fun i => T' ⟨N, i⟩) z i)
  obtain ⟨J₁, hJNe⟩ := Function.ne_iff.1 (s0 1)
  obtain ⟨J₀, rfl⟩ : ∃ J₀ : Fin r → Fin ν, J₁ = J₀ ∘ Prod.snd :=
    ⟨fun x => J₁ (0, x), funext fun p => congrArg J₁ (Prod.ext (Subsingleton.elim _ _) rfl)⟩
  obtain ⟨r1, r2⟩ := pass (κ := fun p => upperThreshold (W Ω p)) (O := fun p => W Ω p) (fun p => limitForm (W Ω p))
    (fun p a z => (reduce_eq_zero_iff_val_lt_one a.2).1 ((reduce_coe2 a).trans z)) B w (fun p v => T v.1 p v.2) T'
    (H Ω) (fun N => (hT N).mono fun p h => h.2) J₀
  obtain ⟨u, hUEq⟩ : ∃ u : (Fin r → Fin ν) → Ω, (fun J : Fin r → Fin ν => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) = u := ⟨_, rfl⟩
  have u0 : u J₀ ≠ 0 := fun z => hJNe ((congrFun hUEq J₀).trans z)
  rw [hUEq] at r1 r2
  have pr := fun N => exists_smul_blockDetProduct u0 (s0 N) (r1 N)
  have hLinAd := linear_independent_of_cover li (A := ad u J₀) (J := J₀) fun z => by
    obtain ⟨g, -, e⟩ := pr 1
    refine hJNe ((congrFun e _).trans ?_)
    rw [Pi.smul_apply, blockDetProduct, Fin.prod_univ_one]
    exact (congrArg (g • ·) z).trans (smul_zero g)
  obtain ⟨hSpanFirst, top'⟩ := controlledRatioField hLinAd e0 (fun g hg => by
    obtain ⟨e, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hProj hg)
    refine mem_span_of_spanDefect_eq_zero ψ u0 (r2 e ?_)
    filter_upwards [hB, hU (eventually_mem_ring hW e), hU (hW.mem R (∑ j, e j • ψ j))] with p hB m1 hgMem10
    exact ⟨fun j => ⟨e j, m1 j⟩, rfl, hB.2.1 ⟨fun j => ⟨e j, m1 j⟩, (hF p _).1 hg hgMem10, rfl⟩⟩) top
  refine ⟨m, by omega, c, l, r, b, _, ⟨hSpanFirst, hLinAd, top'⟩, fun Λ _ _ => ?_⟩
  obtain ⟨g, hG, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, hG, fun L _ _ _ _ ι scale2 => ?_⟩
  have g1 := multivariateWronskian _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι scale2
  beta_reduce at g1
  rw [e, map_smul, ev_blockDetProduct] at g1
  have e2 : commutator3 (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [commutator3, map_sum, map_smul]
  show Good Qbar t y ι m c b (g • commutator3 (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1

end UniformBounds2.TowerTransitivityReduction
