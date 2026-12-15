/- Reading edition
Studies the limit of Frobenius-iterated support fibres, identifying it with filtration
fibres and proving continuity, norm and moment formulas, monotonicity, translation,
singleton and pair cases, and Frobenius and GL₂ equivariance.
-/

module

public import P.PrimeCoordinates.F.FrobeniusScaledSupportFibers
import P.PrimeCoordinates.E.EnumeratedFibreSupports

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels FibreLimits
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}
theorem truncatedSupportFiber_eq_filtration {k : ℕ} (D : Data2 M k) (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) (R : ℕ)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.ratio_scalar_descends v (point2 (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) (hR : ∀ v, D.R v ≤ R) (s : OnePoint K) : truncatedSupportFiber N z R s = D.supportFiltration.eval2 (point2 s) := by
  rw [Enumerates.truncatedSupportFiber_eq_filtration (nd := ⟨nd, nodes_injective_of_vanishing D hg⟩) hN]
  exact (genericFiber_eq_chartInterp _ _ _ _ D hg fun v =>
    ((D.int v).mono (hR v)).normalizeTrunc.symm.trans (congrArg (normalizeTrunc R) (hz v))).symm
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → TriBits M) (s : OnePoint K)
omit [Infinite K] in
theorem frobenius_fixes_prime_points [Algebra (ZMod p) K] (e : ℕ) (v : OnePoint (ZMod p)) :
    exists_root_of_pow_eq p e (embed2 (K := K) p v) = embed2 p v ∧ (FrobeniusData.iterateFrobenius2 K p).up e (embed2 (K := K) p v) = embed2 p v := by
  have up : (FrobeniusData.iterateFrobenius2 K p).up e (embed2 (K := K) p v) = embed2 p v := by
    cases v with
    | infty => rfl
    | coe a => exact (up_frobenius_coe p e _).trans (congrArg _ (by rw [← map_pow, ZMod.pow_card_pow]))
  exact ⟨by rw [← up, exists_root_of_pow_eq, FrobeniusData.down_up2, up], up⟩
theorem tendsto_supportFiberLimit : Tendsto (rescaledSupportFiber (FrobeniusData.iterateFrobenius2 K p) N z s) atTop (𝓝 (supportFiberLimit p N z s)) := by
  rw [(enumerates_finsetEnum N).rescaledSupportFiber_eq_approxFibre, (enumerates_finsetEnum N).supportFiberLimit_add_weighted]
  exact tendsto_fibreLimit ..
theorem supportFiberLimit_eq_truncated {R : ℕ} (hz : ∀ v ∈ N, IsIntegerStep (z v) R) : supportFiberLimit p N z s = truncatedSupportFiber N z R s := by
  rw [(enumerates_finsetEnum N).supportFiberLimit_add_weighted, (enumerates_finsetEnum N).truncatedSupportFiber_eq_filtration]
  exact fibreLimit_eq_chartInterp_of_grid _ _ _ _ fun v => hz _ ((enumerates_finsetEnum N).mem_hom_iff_intertwines v)
theorem supportFiberLimit_eq_filtration {k : ℕ} (D : Data2 M k) (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd)
    (hg : ∀ v, D.ratio_scalar_descends v (point2 (nd v)) = 0) (hz : ∀ v, D.z v = z (nd v)) : supportFiberLimit p N z s = D.supportFiltration.eval2 (point2 s) := by
  have hR : ∀ v, D.R v ≤ D.degree2 := fun v =>
    Finset.single_le_sum (f := D.R) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  rw [supportFiberLimit_eq_truncated p N z s (R := D.degree2) fun v hWitness => ?_, truncatedSupportFiber_eq_filtration D N z _ nd hN hg hz hR]
  obtain ⟨i, rfl⟩ := (hN v).1 hWitness
  exact hz i ▸ (D.int i).mono (hR i)
theorem supportFiberLimit_congr (h : ∀ v ∈ N, z v = z' v) : supportFiberLimit p N z s = supportFiberLimit p N z' s := by
  rw [(enumerates_finsetEnum N).supportFiberLimit_add_weighted, (enumerates_finsetEnum N).supportFiberLimit_add_weighted]
  exact congrArg (fibreLimit p _ · s) (funext fun v => h _ ((enumerates_finsetEnum N).mem_hom_iff_intertwines v))
theorem supportFiberLimit_subset_zero {N N' : Finset (OnePoint K)} (h : N ⊆ N') (h0 : ∀ v ∈ N', v ∉ N → z v = 0) :
    supportFiberLimit p N' z s = supportFiberLimit p N z s := by
  obtain ⟨e, he, off⟩ := (enumerates_finsetEnum N).exists_copy_index_of_tensor_ne_zero (enumerates_finsetEnum N') h
  rw [(enumerates_finsetEnum N).supportFiberLimit_add_weighted, (enumerates_finsetEnum N').supportFiberLimit_add_weighted]
  exact fibreLimit_extend_zero _ _ _ _ e he (fun v => by rw [he]) fun w hw => h0 _ ((enumerates_finsetEnum N').mem_hom_iff_intertwines w) (off w hw)
theorem dist_supportFiberLimit_le : dist (supportFiberLimit p N z s) (supportFiberLimit p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  rw [(enumerates_finsetEnum N).supportFiberLimit_add_weighted, (enumerates_finsetEnum N).supportFiberLimit_add_weighted, (enumerates_finsetEnum N).sum_eq_sum_enum]
  exact dist_fibreLimit_le ..
theorem supportFiberLimit_zero : supportFiberLimit p N (fun _ => (0 : TriBits M)) s = 0 := by
  rw [(enumerates_finsetEnum N).supportFiberLimit_add_weighted, fibreLimit_extend_zero p .ofIsEmpty Fin.elim0 s .ofIsEmpty (fun v => v.elim0) (fun v => v.elim0)
    fun _ _ => rfl, fibreLimit_zero]
theorem norm_supportFiberLimit_le : norm2 (supportFiberLimit p N z s) ≤ ∑ v ∈ N, norm2 (z v) := by
  simpa only [supportFiberLimit_zero, norm2] using dist_supportFiberLimit_le p N z (fun _ => 0) s
theorem sum_gram_le_supportFiberLimit (u : TriBits M) : ∑ v ∈ N, pairing2 (z v) u ≤ pairing2 (supportFiberLimit p N z s) u := by
  rw [(enumerates_finsetEnum N).supportFiberLimit_add_weighted, (enumerates_finsetEnum N).sum_eq_sum_enum]
  exact sum_gram_le_fibreLimit ..
theorem firstMoment_supportFiberLimit : (supportFiberLimit p N z s).mean2 = ∑ v ∈ N, (z v).mean2 := by
  rw [(enumerates_finsetEnum N).supportFiberLimit_add_weighted, (enumerates_finsetEnum N).sum_eq_sum_enum, firstMoment_fibreLimit]
theorem extendedGroupLaw_indep (s' : OnePoint K) : (supportFiberLimit p N z s).extendedGroupLaw = (supportFiberLimit p N z s').extendedGroupLaw := by
  rw [(enumerates_finsetEnum N).supportFiberLimit_add_weighted, (enumerates_finsetEnum N).supportFiberLimit_add_weighted]
  exact groupLaw_fibreLimit_indep ..
theorem norm_supportFiberLimit_indep (s' : OnePoint K) : norm2 (supportFiberLimit p N z s) = norm2 (supportFiberLimit p N z s') :=
  (sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 (by rw [Filtration2.norm_sq_eq_integral_sq, Filtration2.norm_sq_eq_integral_sq, extendedGroupLaw_indep p N z s s'])
theorem supportFiberLimit_step_mono (h : ∀ v ∈ N, ∀ a, (z v).step a ≤ (z' v).step a) (a : ℝ) :
    (supportFiberLimit p N z s).step a ≤ (supportFiberLimit p N z' s).step a := by
  rw [(enumerates_finsetEnum N).supportFiberLimit_add_weighted, (enumerates_finsetEnum N).supportFiberLimit_add_weighted]
  exact fibreLimit_mono _ _ _ _ _ (fun v => h _ ((enumerates_finsetEnum N).mem_hom_iff_intertwines v)) a
theorem supportFiberLimit_translate (c : OnePoint K → ℝ) :
    supportFiberLimit p N (fun v => (z v).translate2 (c v)) s = (supportFiberLimit p N z s).translate2 (∑ v ∈ N, c v) := by
  rw [(enumerates_finsetEnum N).supportFiberLimit_add_weighted, (enumerates_finsetEnum N).supportFiberLimit_add_weighted, (enumerates_finsetEnum N).sum_eq_sum_enum, fibreLimit_translate]
theorem supportFiberLimit_pair [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) : supportFiberLimit p {a, b} z s = z a ⊞₂ z b := by
  have inj : Function.Injective ![a, b] := fun i j e => by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [Enumerates.supportFiberLimit_add_weighted (nd := ⟨_, inj⟩) fun v => by simp [eq_comm, or_comm], fibreLimit_two]
  rfl
theorem supportFiberLimit_singleton (a : OnePoint K) : supportFiberLimit p {a} z s = z a := by
  rw [Enumerates.supportFiberLimit_add_weighted (nd := ⟨fun _ : Fin 1 => a, Function.injective_of_subsingleton _⟩) fun v => by simp [eq_comm],
    fibreLimit_one]
  rfl
theorem supportFiberLimit_frobenius [DecidableEq (OnePoint K)] (e : ℕ) :
    supportFiberLimit p (N.image (exists_root_of_pow_eq p e)) (fun v => (p : ℝ≥0) ^ e • z ((FrobeniusData.iterateFrobenius2 K p).up e v)) (exists_root_of_pow_eq p e s) =
      (p : ℝ≥0) ^ e • supportFiberLimit p N z s := by
  rw [(enumerates_finsetEnum N).supportFiberLimit_add_weighted, Enumerates.supportFiberLimit_add_weighted (N := N.image (exists_root_of_pow_eq p e)) ((enumerates_finsetEnum N).imported_height_final_tail (frobIterEmbedding _ e)),
    ← frobeniusScale_eq_pow (K := K), ← fibreLimit_frob_scale]
  simp only [Function.Embedding.trans_apply, frobIterEmbedding, Function.Embedding.coeFn_mk, FrobeniusData.up_down2]
theorem supportFiberLimit_prime_smul [Algebra (ZMod p) K] (C : Finset (OnePoint (ZMod p))) (e : ℕ) :
    supportFiberLimit p (C.map (embed2 p)) (fun v => (p : ℝ≥0) ^ e • z v) (exists_root_of_pow_eq p e s) =
      (p : ℝ≥0) ^ e • supportFiberLimit p (C.map (embed2 p)) z s := by
  classical
  have fixed : (C.map (embed2 p)).image (exists_root_of_pow_eq p e) = C.map (embed2 (K := K) p) := by
    rw [Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (frobenius_fixes_prime_points p e v).1
  rw [← supportFiberLimit_frobenius, fixed]
  refine supportFiberLimit_congr _ _ _ _ _ fun v hWitness => ?_
  obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hWitness
  rw [(frobenius_fixes_prime_points p e c).2]
theorem supportFiberLimit_GL_invariant [DecidableEq K] [DecidableEq (OnePoint K)] (γ : GL (Fin 2) K) :
    supportFiberLimit p (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s) = supportFiberLimit p N z s := by
  rw [(enumerates_finsetEnum N).supportFiberLimit_add_weighted,
    Enumerates.supportFiberLimit_add_weighted (N := N.image (γ • ·)) ((enumerates_finsetEnum N).imported_height_final_tail (MulAction.toPerm γ).toEmbedding),
    fibreLimit_gl_smul p (finsetEnum N) _ s γ fun _ => rfl]
  simp
theorem supportFiberLimit_map {M' : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M') (φ.app Unit A) = FiniteRankModel.size2 A) :
    supportFiberLimit p N (fun v => FiniteRankModel.mapFiltration φ hφ (z v)) s = FiniteRankModel.mapFiltration φ hφ (supportFiberLimit p N z s) := by
  rw [(enumerates_finsetEnum N).supportFiberLimit_add_weighted, (enumerates_finsetEnum N).supportFiberLimit_add_weighted, fibreLimit_hom_map]
end AuxiliaryTheory.PrimeCoordinates
