/- Reading edition
Uses an equivariant independence hypothesis on an imported height-transfer site to bound
the Gram pairing of a reduced box sum against a stabilizer-fixed filtration via an N-step
averaging error.
-/

module

public import P.Zeta.I.ImportedHeightTransferSites
public import P.Zeta.H.HeightTransferSiteEquivariance
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.PrimeCoordinates.I.IndependenceAndDeterminacy
public import P.PrimeCoordinates.B.BoxSumAndIndependenceToolkit
public import P.ZeroEstimates.F.FiltrationHeightAndDiscretization

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ImportedHeightTransferSite
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {p : Place2 L}
  (S : ImportedHeightTransferSite h c p)

theorem gram_reduce_boxAdd_le_of_indep {𝒢 : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : ∀ (g : finiteRenamingGroup CoordSlot) (y u : h.W.M.F), (y, u) ∈ 𝒢 → (g • y, g • u) ∈ 𝒢) {y u z : h.W.M.F}
    (hMemGraph : (y, u) ∈ 𝒢) (hPolarY2 : InFixedPolar y) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : SampleDomain → Γ} {T' : SampleDomain → Δ}
    (hT : Uniform2 (pair2 T T')) (hFixedY3 : Invariant2 T y) (hFixedZ3 : Invariant2 T' z) (hz : z.mean2 = 0) (v : S.R.F) (hWitness : Invariant2 T' v)
    (N : ℕ) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (hRhoLower4 : 2 * N * (norm2 y + norm2 z) ≤ ρ)
    (hStripY : NearBoundedPoint h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) y) (hStripZ : NearBoundedPoint h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) z) :
    pairing2 (S.reduce2 (y ⊞₂ z)) v ≤ pairing2 (S.reduce2 z) v + norm2 v * (norm2 y / √N + 4 * N * √(N * γ)) := by
  obtain ⟨g, I, I', hd, hI, hI'⟩ := EquivariantIndependence.exists_injective_variable_code (WeightedDigitApproximation.indep_of_nondegenerate_pair hT)
  have hy' : SupportedOn I (g • y) := (hFixedY3.smul g).supported_on_of_depends_on hI
  have hz' : SupportedOn I' (g • z) := (hFixedZ3.smul g).supported_on_of_depends_on hI'
  have hv' : SupportedOn I' (g • v) := (hWitness.smul g).supported_on_of_depends_on hI'
  have hSmulPreserves : ∀ {r o : ℝ} {x : h.W.M.F}, NearBoundedPoint h.toExt r o x → NearBoundedPoint h.toExt r o (g • x) := by
    rintro r o x ⟨x₀, h1, h2⟩
    refine ⟨g • x₀, ?_, ?_⟩
    · rw [EquivariantModel.smul_eq_actOn h.W]; exact Discretization.boundedBy_modularAction h.toExt g h1
    · rw [_root_.dist_smul]; exact h2
  have hSmulZValueZero : (g • z).mean2 = 0 := by rw [EquivariantModel.smul_eq_actOn h.W, EquivariantModel.degree_actOn]; exact hz
  have hNormSmulEq : norm2 (g • v) = norm2 v := by
    unfold norm2
    conv_lhs => rw [← action_zero (X := S.R.F) g]
    exact _root_.dist_smul g v 0
  have key := ReductionIndependence.gram_reduce_box_le_of_indep S hS h𝒢 (h𝒢 g y u hMemGraph) (hPolarY2.g g) hd hy' hz' (g • v) hv' hSmulZValueZero N hN hγ
    (by rw [DisjointCopyAveraging.norm_from_zero_smul_renaming3, DisjointCopyAveraging.norm_from_zero_smul_renaming3]; exact hRhoLower4) (hSmulPreserves hStripY) (hSmulPreserves hStripZ)
  rw [← smul_box2, reduction_smul_renaming S, reduction_smul_renaming S, inner_smul_smul2, inner_smul_smul2, hNormSmulEq, DisjointCopyAveraging.norm_from_zero_smul_renaming3] at key
  exact key

end ZetaTheory.ImportedHeightTransferSite
