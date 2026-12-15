/- Reading edition
Shows row shears and distinct-coordinate pairs preserve nondegeneracy, then bounds from
below the squared norm of a fibre interpolation after inserting a frame vector at a new
point, under interlacing profile hypotheses.
-/

module

public import P.AuxiliaryBounds.S.ShearedFieldElementsAndErrorBound
public import P.AuxiliaryBounds.P.ProjectiveFiltrationPairingBound
public import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
public import P.AuxiliaryBounds.C.ConeMixingProfilesAndEnergy
import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions
import P.AuxiliaryBounds.B.BoxSumAndNondegeneratePairLemmas
import P.Auxiliary.F.FiniteBoxSumsAndGramPairings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone LocalModels ZeroEstimates.Cone

open Classical in
private theorem fibre_interp_sq_add_pairing {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) {v : OnePoint (ZMod p)} (hWitness : v ∉ N) (u : M.F) (r : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N z r) ^ 2 + 2 * ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) u (hEval6 N z) ≤
      norm2 (fibreInterp p (insert v N) (Function.update z v u) r) ^ 2 := by
  have H := projective_filtration_supporting N z
  have H' := projective_filtration_supporting (insert v N) (Function.update z v u)
  have hs := H'.twice_score_sub_norm_sq_le H.fin
  have hsum : ∑ w ∈ insert v N, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p w) (Function.update z v u w) (hEval6 N z) =
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) u (hEval6 N z) + ∑ w ∈ N, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p w) (z w) (hEval6 N z) := by
    have hUpdatedSumEq : ∑ w ∈ N, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p w) (Function.update z v u w) (hEval6 N z) =
        ∑ w ∈ N, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p w) (z w) (hEval6 N z) :=
      Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hWitness)]
    rw [Finset.sum_insert hWitness, Function.update_self, hUpdatedSumEq]
  have he := H.eq
  unfold ProjectiveFiltration.filtrationScore at hs he
  rw [Finset.sum_map] at hs he
  simp only [ImportedGap.invFun_projective_embedding] at hs he
  rw [hsum] at hs
  have h1 : norm2 (fibreInterp p N z r) = norm2 (hEval6 N z) := by rw [← filtration_generic_fiber_eq N z r, ProjectiveFiltration.normFromZero_genericFiber]
  have h2 : norm2 (fibreInterp p (insert v N) (Function.update z v u) r) =
      norm2 (hEval6 (insert v N) (Function.update z v u)) := by
    rw [← filtration_generic_fiber_eq _ _ r, ProjectiveFiltration.normFromZero_genericFiber]
  rw [h1, h2]
  nlinarith [sq_nonneg (dist (hEval6 N z) (hEval6 (insert v N) (Function.update z v u)))]

private theorem projective_eval_congr {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))
    {z z' : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ N, z v = z' v) : hEval6 N z = hEval6 N z' := by
  have hd := (projective_filtration_supporting N z).dist_le2 (projective_filtration_supporting N z')
  rw [Finset.sum_map] at hd
  simp only [ImportedGap.invFun_projective_embedding] at hd
  rw [Finset.sum_eq_zero fun v hWitness => by rw [h v hWitness, dist_self]] at hd
  exact dist_le_zero.1 hd

private theorem nondegenerate_row_shear {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (c : ZMod (p ^ n)) :
    Uniform2 fun ω α => rowShear2 E i j c α ω := by
  let g : (σ → ZMod (p ^ n)) →+ (σ → ZMod (p ^ n)) :=
    { toFun := fun y => Function.update y i (y i + c * y j)
      map_zero' := by
        funext α
        by_cases h : α = i <;> simp [h]
      map_add' := fun y y' => by
        funext α
        by_cases h : α = i <;> (simp [h]; try ring) }
  have hg : Function.Surjective g := fun y => ⟨Function.update y i (y i - c * y j), by
    funext α
    by_cases h : α = i
    · subst h
      simp [g, Function.update_of_ne hij.symm]
    · simp [g, Function.update_of_ne h]⟩
  have h := hE.comp (uniform_fibers_surjective_add_hom g hg)
  convert h using 1
  funext ω α
  by_cases h' : α = i
  · subst h'
    simp [rowShear2, g]
  · simp [rowShear2, g, Function.update_of_ne h']

private theorem nondegenerate_pair_of_ne2 {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) :
    Uniform2 (pair2 (E i) (E j)) :=
  hE.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) i).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) j)) fun q =>
      ⟨Function.update (fun _ => q.2) i q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hij.symm])⟩)

private theorem pair_decomposition {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W}
    (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {i j : σ}
    {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, IsDecreasingProfile n (b α)) (hij : i ≠ j) {E : σ → SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 fun ω α => E α ω) (x : ZMod p) :
    extendByZeroAtInfinity2 (shearedFieldElement S n b E i j) (x : OnePoint (ZMod p)) =
      pairedCone S n (b i) (b j) (E i) (E j) (x : OnePoint (ZMod p)) ⊞₂
        coneSum2 S n (fun α : {α // ¬(α = i ∨ α = j)} => b α.1) (fun ω α => E α.1 ω) := by
  set c : ZMod (p ^ n) := ((x.val : ℤ) : ZMod (p ^ n)) with hc
  have hF := nondegenerate_row_shear hE hij c
  obtain ⟨ℒ, hFamilySpec, hmem, -, -⟩ := S.exists_flat_subcone_orthogonal_cones (E := fun α ω => rowShear2 E i j c α ω) hF
  set u : σ → W.M.F := fun α => layeredDigitSum S n (b α) fun ω => rowShear2 E i j c α ω with huDef
  have hu : ∀ α, u α ∈ ℒ := fun α => hmem α _ (layered_digit_sum_mem_cone S (hb α))
  let P : σ → Prop := fun α => ¬(α = i ∨ α = j)
  have huniv : (Finset.univ : Finset σ) =
      insert i (insert j ((Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P))) := by
    ext α
    by_cases h1 : α = i <;> by_cases h2 : α = j <;> simp [P, h1, h2]
  have hj : j ∉ (Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P) := by simp [P]
  have hi : i ∉ insert j ((Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P)) := by
    simp [P, hij]
  have hNodeValuesEq : extendByZeroAtInfinity2 (shearedFieldElement S n b E i j) (x : OnePoint (ZMod p)) = coneSum Finset.univ u := rfl
  have hui : u i = layeredDigitSum S n (b i) (projectiveForm (E i) (E j) (x : OnePoint (ZMod p))) := by
    have : (fun ω => rowShear2 E i j c i ω) = projectiveForm (E i) (E j) (x : OnePoint (ZMod p)) := by
      funext ω
      simp [rowShear2, projectiveForm, c]
    simp only [u, this]
  have huAtJ : u j = layeredDigitSum S n (b j) (E j) := by
    simp only [u, rowShear2, Function.update_of_ne hij.symm]
  have huRestrictEq : (fun a : {α // P α} => u ((Function.Embedding.subtype P) a)) = fun a : {α // P α} => layeredDigitSum S n (b a.1) fun ω => E a.1 ω := by
    funext a
    have ha : a.1 ≠ i := fun h => a.2 (Or.inl h)
    simp only [Function.Embedding.subtype_apply, u, rowShear2, Function.update_of_ne ha]
  rw [hNodeValuesEq, huniv, finset_box_sum_insert_of_flat hFamilySpec hi (fun α _ => hu α), finset_box_sum_insert_of_flat hFamilySpec hj (fun α _ => hu α),
    hFamilySpec.cone_sum_map _ (fun α _ => hu _), ← hFamilySpec.box_assoc2 (hu i) (hu j) (hFamilySpec.finsetBoxSum_mem fun α _ => hu _), huRestrictEq, hui, huAtJ]
  rfl


variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D)
  {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (i j : σ)
  (b : σ → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

open Classical in
theorem inserted_frame_norm_sq_lower_bound (hW : StandardWindowConventions) (hij : i ≠ j) (hb : ∀ α, IsDecreasingProfile n (b α))
    (hint : ∀ m, ∀ μ ∈ admissibleInterval p, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hd : ∀ m, ∀ μ ∈ admissibleInterval p, b i m μ = b j m μ ∨
      (2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ))
    (hInftyNotMem : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (E : σ → SampleDomain → ZMod (p ^ n)) (hE : Uniform2 fun ω α => E α ω)
    {v : OnePoint (ZMod p)} (hWitness : v ∉ N) {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis (E i) (E j) v L L')
    {Δ' : Type} {Z' : SampleDomain → Δ'} (hZ' : Indep L Z') (A : Finset σ) (hiNotMem2 : i ∉ A) (hjNotMem4 : j ∉ A)
    (hA : ∀ α ∈ A, ∃ (Δ : Type) (aux4 : SampleDomain → Δ), Indep (E α) aux4 ∧ determinedBy (pair2 L Z') (pair2 (E α) aux4) ∧
      determinedBy (pair2 (E α) aux4) (pair2 L Z'))
    (t : ℝ≥0) (r : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N (extendByZeroAtInfinity2 (shearedFieldElement S n b E i j)) r) ^ 2 +
            2 * (t * mass2 p n (lowerProjectiveProfile N (fun _ => b i) fun _ => b j) +
              ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => b i) - fun _ => b j) m))
                (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) +
              N.card * t * ∑ α ∈ A, mass2 p n (b α) -
              3 * t * totalDefectLogIntegral p n N (fun _ => b i) (fun _ => b j) / (N.card - 2)) ≤
      norm2 (fibreInterp p (insert v N) (Function.update (extendByZeroAtInfinity2 (shearedFieldElement S n b E i j)) v
        (t • partitionValue W (pair2 L Z'))) r) ^ 2 := by
  classical
  set P : σ → Prop := fun α => ¬(α = i ∨ α = j) with hP
  set restrictedFamily : SampleDomain → {α // P α} → ZMod (p ^ n) := fun ω α => E α.1 ω with hZRight
  set y₀ : W.M.F := coneSum2 S n (fun α : {α // P α} => b α.1) restrictedFamily with hy0Def
  have hPairNondeg : Uniform2 (pair2 (E i) (E j)) := nondegenerate_pair_of_ne2 hE hij
  have hRestrictedNondeg : Uniform2 restrictedFamily := (nondegenerate_split_family hE fun α => α = i ∨ α = j).snd
  have hind : Indep (pair2 (E i) (E j)) restrictedFamily := by
    refine indep_of_complementary_coordinates hE (fun α => α = i ∨ α = j) (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [pair2, h i (Or.inl rfl), h j (Or.inr rfl)]
    · funext a
      exact h a.1 a.2
  have hRestrictedB : ∀ α : {α // P α}, IsDecreasingProfile n (b α.1) := fun α => hb α.1
  have hy₀ : InFixedPolar y₀ ∧ Invariant2 restrictedFamily y₀ := ⟨(cone_sum_equivariant_polar S hRestrictedB).outputNode restrictedFamily hRestrictedNondeg, cone_sum_fixed_by_stabilizer S hRestrictedB hRestrictedNondeg⟩
  have hPairEstimate := (constant_mix_formula (N := N) hW (hb i) (hb j) hint hk hd).1
  have hC := localPairing_lower_bound2 S (a := fun _ => b i) (c := fun _ => b j) hW (fun _ => hb i) (fun _ => hb j)
    (fun _ => hint) hPairEstimate hk hPairNondeg hind hy₀ hWitness hF t hZ'
  have hPairExpressionEq : projectiveFiltrationOfProfiles S n N (fun _ => b i) (fun _ => b j) y₀ (E i) (E j) =
      hEval6 N (extendByZeroAtInfinity2 (shearedFieldElement S n b E i j)) := by
    refine projective_eval_congr N fun w hw => ?_
    induction w using OnePoint.rec with
    | infty => exact absurd hw hInftyNotMem
    | coe x => exact (pair_decomposition S hb hij hE x).symm
  have hNodeEstimate := fibre_interp_sq_add_pairing N (extendByZeroAtInfinity2 (shearedFieldElement S n b E i j)) hWitness (t • partitionValue W (pair2 L Z')) r
  have hip : ∑ α ∈ A, mass2 p n (b α) ≤ pairing2 (partitionValue W (pair2 L Z')) y₀ := by
    have hPairLoc : Loc (pair2 L Z') := Loc.pair2 hZ'.1 hZ'.2.1
    have hPartitionPairSpec : FixedByFiniteCoordStabilizer (partitionValue W (pair2 L Z')) := (partitionElement_fixedByStabilizer hPairLoc).fixed_by_finite_coord_stabilizer hPairLoc
    have hENondeg : ∀ α, Uniform2 (E α) := fun α => ((nondegenerate_family_iff (E := E)).1 hE).1 α
    set g : {α // P α} → ℝ := fun a => pairing2 (partitionValue W (pair2 L Z')) (layeredDigitSum S n (b a.1) fun ω => E a.1 ω) with hg
    have hg0 : ∀ a, 0 ≤ g a := fun a => by
      simp only [hg]
      rw [inner_comm]
      exact gram_layered_digit_sum_nonneg S (hb a.1) (hENondeg a.1) hPartitionPairSpec
    have hgA : ∀ a : {α // P α}, a.1 ∈ A → g a = mass2 p n (b a.1) := by
      intro a ha
      obtain ⟨Δ, aux4, hDeltaSpec, h1, h2⟩ := hA a.1 ha
      simp only [hg]
      rw [partitionElement_eq_of_refines h1 h2]
      exact gram_indep_pair_layered_sum_eq_mass S (hb a.1) (hENondeg a.1) hDeltaSpec
    have hsub : ∑ α ∈ A, mass2 p n (b α) = ∑ a ∈ A.subtype P, g a := by
      rw [Finset.sum_congr rfl fun a ha => hgA a (Finset.mem_subtype.1 ha),
        Finset.sum_subtype_eq_sum_filter (fun α => mass2 p n (b α)),
        Finset.filter_true_of_mem fun α hα => ?_]
      rintro (h | h)
      · exact hiNotMem2 (h ▸ hα)
      · exact hjNotMem4 (h ▸ hα)
    rw [hsub]
    refine (Finset.sum_le_univ_sum_of_nonneg hg0).trans ?_
    exact sum_inner_le_inner_finset_box_sum _ Finset.univ _
  rw [hPairExpressionEq] at hC
  have hCardMulTNonneg : (0 : ℝ) ≤ N.card * t := by positivity
  have := mul_le_mul_of_nonneg_left hip hCardMulTNonneg
  linarith

end ZeroEstimates
