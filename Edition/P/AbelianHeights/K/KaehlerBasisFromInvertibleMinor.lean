/- Reading edition
Lifts frame derivations to Kähler differentials, proves injectivity when derivations
detect differentials, and uses minor identities with an invertible minor to build a basis
of differentials.
-/

module
public import P.AbelianHeights.D.DerivationAndTensorAuxiliaries

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open ArithmeticCore.VarietyChartAndMorphismExistence

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}

private theorem field_mem_torus (P : ChartDerivationData B ν g y) (hy : ∀ a, y a ≠ 0) (E : Fin g → ν)
    (i : Fin g) {f : K} (hf : f ∈ ratioAlgebra B y) : P.field E i f ∈ ratioAlgebra B y := by
  unfold ratioAlgebra at *
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨a, c⟩, rfl⟩ := hx
    exact chart_le_torus B y c (P.field_mem_chart2 hy E i (coord_div_coord_mem_chart y a c))
  | algebraMap r => simp
  | add x z _ _ hx hz =>
    rw [map_add]
    exact add_mem hx hz
  | mul x z hx' hz' hx hz =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hz) (mul_mem hz' hx)

private def frameDerivation (P : ChartDerivationData B ν g y) : Derivation B (ratioAlgebra B y) (Fin g → K) where
  toFun t j := P.deriv j t
  map_add' a b := by ext j; simp
  map_smul' r a := by ext j; simp
  map_one_eq_zero' := by ext j; simp
  leibniz' a b := by ext j; simp [Subalgebra.smul_def]

private theorem frameDerivation_apply (P : ChartDerivationData B ν g y) (t : ratioAlgebra B y) :
    frameDerivation P t = fun j => P.deriv j t :=
  rfl

private abbrev kaehlerDifferentialCoordinates (P : ChartDerivationData B ν g y) : Ω[ratioAlgebra B y⁄B] →ₗ[ratioAlgebra B y] Fin g → K :=
  (frameDerivation P).liftKaehlerDifferential

private theorem logFormValueMap_D (P : ChartDerivationData B ν g y) (t : ratioAlgebra B y) :
    kaehlerDifferentialCoordinates P (KaehlerDifferential.D B (ratioAlgebra B y) t) = fun j => P.deriv j t :=
  (frameDerivation P).liftKaehlerDifferential_comp_D t

private theorem logFormValueMap_injective (P : ChartDerivationData B ν g y) (hP : derivationsDetectTorusDifferentials P) :
    Function.Injective (kaehlerDifferentialCoordinates P) := by
  refine (injective_iff_map_eq_zero _).mpr fun ω hω => ?_
  have hmem : ω ∈ Submodule.span (ratioAlgebra B y) (Set.range (KaehlerDifferential.D B (ratioAlgebra B y))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  obtain ⟨n, u, v, rfl⟩ := Submodule.mem_span_set'.mp hmem
  choose w hw using fun i => (v i).2
  simp only [← hw] at hω ⊢
  refine hP n u w fun j => ?_
  have h := congrFun hω j
  simpa [map_sum, logFormValueMap_D, frameDerivation_apply, Subalgebra.smul_def] using h


private theorem exists_chart_preimage_of_mem_span (P : ChartDerivationData B ν g y) {c : ι} {x : Fin g → K}
    (hx : x ∈ Submodule.span (chart2 B y c) (Set.range fun a j => P.deriv j (y a / y c))) :
    ∃ (m : ℕ) (u v : Fin m → ratioAlgebra B y),
      (∀ i, (u i : K) ∈ chart2 B y c ∧ (v i : K) ∈ chart2 B y c) ∧
        kaehlerDifferentialCoordinates P (∑ i, u i • KaehlerDifferential.D B (ratioAlgebra B y) (v i)) = x := by
  obtain ⟨n, f, w, hw⟩ := Submodule.mem_span_set'.mp hx
  choose a ha using fun i => (w i).2
  refine ⟨n, fun i => ⟨f i, chart_le_torus B y c (f i).2⟩,
    fun i => ⟨y (a i) / y c, coord_ratio_mem_torus B y (a i) c⟩,
    fun i => ⟨(f i).2, coord_div_coord_mem_chart y (a i) c⟩, ?_⟩
  rw [← hw]
  ext j
  simp [map_sum, frameDerivation_apply, Subalgebra.smul_def, ← ha]

private theorem sum_field_mul_coordinates (P : ChartDerivationData B ν g y) (E : Fin g → ν) (f : K)
    (j : Fin g) :
    ∑ i, P.field E i f * P.coordinates2 (E i) j = algebraMap B K (P.minor E) * P.deriv j f := by
  have h := congrFun (P.minor_smul_eq_sum_cofactor_smul_coords E fun j => P.deriv j f) j
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ChartDerivationData.field]

private theorem minor_update_self (P : ChartDerivationData B ν g y) (E : Fin g → ν) (k i : Fin g) :
    algebraMap B K (P.minor (Function.update E k (E i))) =
      if i = k then algebraMap B K (P.minor E) else 0 := by
  split_ifs with h
  · rw [h, Function.update_eq_self]
  · rw [P.rootSpec]
    refine mul_eq_zero_of_right _ (Matrix.det_zero_of_row_eq h ?_)
    ext l
    simp [Function.update_of_ne h, Function.update_self]

private theorem deflated_sum_eq (P : ChartDerivationData B ν g y) (E : Fin g → ν) (k : Fin g)
    (c : Fin g → K) :
    ∑ j, P.scaledCofactor E k j * ∑ i, c i * P.coordinates2 (E i) j = c k * algebraMap B K (P.minor E) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm _ (c _), ← Finset.mul_sum, P.sum_cofactor_coord_eq_minor,
    minor_update_self]
  simp

private theorem firstOrScalar_mul_inv {u : B} (hu : IsUnit u) (i : Fin g) :
    firstOrScalar u i * firstOrScalar (↑hu.unit⁻¹ : B) i = 1 := by
  unfold firstOrScalar
  split_ifs <;> simp

theorem kaehlerBasisFromMinor_holds : kaehlerBasisFromMinor := by
  intro B K ι ν _ _ _ _ g y P E hy hu hP
  have hinj := logFormValueMap_injective P hP
  obtain ⟨c₀⟩ := ‹Nonempty ι›
  have hrange : ∀ e, ∃ ω, kaehlerDifferentialCoordinates P ω = P.coordinates2 e := fun e =>
    have ⟨_, _, _, _, h⟩ := exists_chart_preimage_of_mem_span P (P.coord_mem_span_ratio_gradients hy c₀ e)
    ⟨_, h⟩
  choose ω hω using hrange
  set A := algebraMap B K
  set unitInv : B := ↑hu.unit⁻¹
  let s : Fin g → B := fun i => firstOrScalar (P.minor E) i * unitInv
  let basisVec : Fin g → B := fun i => firstOrScalar unitInv i
  let e : Fin g → Ω[ratioAlgebra B y⁄B] := fun i => s i • ω (E i)
  have hImage : ∀ i, kaehlerDifferentialCoordinates P (e i) = s i • P.coordinates2 (E i) := fun i => by
    simp [e, hω]
  have hBasisMul : ∀ i, basisVec i * s i = unitInv := fun i => by
    linear_combination unitInv * firstOrScalar_mul_inv hu i
  have hMinorMul : ∀ i, s i * (P.minor E * basisVec i) = 1 := fun i => by
    linear_combination firstOrScalar (P.minor E) i * basisVec i * hu.val_inv_mul +
      firstOrScalar_mul_inv hu i
  let coeff : ratioAlgebra B y → Fin g → ratioAlgebra B y := fun v i =>
    ⟨basisVec i • P.field E i v, Subalgebra.smul_mem _ (field_mem_torus P hy E i v.2) _⟩
  have hcoeff : ∀ v i, (coeff v i : K) = A (basisVec i) * P.field E i v := fun v i =>
    Algebra.smul_def _ _
  have hD : ∀ v, KaehlerDifferential.D B (ratioAlgebra B y) v = ∑ i, coeff v i • e i := by
    intro v
    apply hinj
    rw [logFormValueMap_D]
    ext j
    simp only [map_sum, LinearMap.map_smul, hImage, Finset.sum_apply, Pi.smul_apply]
    simp only [Algebra.smul_def]
    calc P.deriv j v = ∑ i, A unitInv * (P.field E i v * P.coordinates2 (E i) j) := by
          rw [← Finset.mul_sum, sum_field_mul_coordinates, ← mul_assoc, ← map_mul, hu.val_inv_mul,
            map_one, one_mul]
      _ = _ := Finset.sum_congr rfl fun i _ => by
          change _ = (coeff v i : K) * _
          rw [hcoeff, ← hBasisMul i, map_mul]
          ring
  have hli : LinearIndependent (ratioAlgebra B y) e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h := congrArg (fun ω => ∑ j, P.scaledCofactor E k j * kaehlerDifferentialCoordinates P ω j) hc
    simp only [map_sum, LinearMap.map_smul, hImage, Finset.sum_apply, Pi.smul_apply, map_zero,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    simp only [Algebra.smul_def] at h
    have hk := deflated_sum_eq P E k fun i => algebraMap (ratioAlgebra B y) K (c i) * A (s i)
    have h2 : algebraMap (ratioAlgebra B y) K (c k) * A (s k) * A (P.minor E) = 0 := by
      rw [← hk]
      simpa only [mul_assoc] using h
    have h' := congrArg (· * A (basisVec k)) h2
    simp only [zero_mul] at h'
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, hMinorMul, map_one, mul_one] at h'
    exact Subtype.ext h'
  have hSpanTop : ⊤ ≤ Submodule.span (ratioAlgebra B y) (Set.range e) := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    rw [hD v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Module.Basis.mk hli hSpanTop, fun v i => ?_, fun c a => ?_⟩
  · have h : KaehlerDifferential.D B (ratioAlgebra B y) v =
        ∑ i, coeff v i • Module.Basis.mk hli hSpanTop i := by
      simp only [Module.Basis.mk_apply, hD v]
    rw [h, Module.Basis.repr_sum_self, hcoeff, ← mul_assoc, ← map_mul, firstOrScalar_mul_inv,
      map_one, one_mul]
  · obtain ⟨m, u, v, hmem, hEq⟩ :=
      exists_chart_preimage_of_mem_span P (Submodule.smul_of_tower_mem _ (s a) (P.coord_mem_span_ratio_gradients hy c (E a)))
    refine ⟨m, u, v, hmem, ?_⟩
    rw [Module.Basis.mk_apply]
    exact hinj (by rw [hImage, hEq])

end ArithmeticCore.AbelianHeights2.LogChartPatching
