/- Reading edition
Defines conjugation of derivations by ring and semilinear field isomorphisms and shows
that order bounds, expansion digit sequences and Laurent coefficients at places transport
compatibly under such isomorphisms.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical

namespace Transport2

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def conj (j : F ≃+* F) (a : Derivation ℤ F F) : Derivation ℤ F F :=
  Derivation.mk'
    { toFun := fun f => j (a (j.symm f))
      map_add' := fun f g => by simp only [map_add]
      map_smul' := fun c f => by simp only [map_zsmul, RingHom.id_apply] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        RingEquiv.apply_symm_apply]

theorem conj_apply2 (j : F ≃+* F) (a : Derivation ℤ F F) (f : F) : conj j a f = j (a (j.symm f)) := rfl

def conjSemilinear (j : SemilinearFieldIso k F F) (D : Derivation k F F) : Derivation k F F :=
  Derivation.mk'
    { toFun := fun f => j.σ (D (j.σ.symm f))
      map_add' := fun f g => by simp only [map_add]
      map_smul' := fun c f => by
        have hs : j.σ.symm (algebraMap k F c) = algebraMap k F (j.τ.symm c) := j.symm.comm c
        simp only [Algebra.smul_def, map_mul, hs, RingHom.id_apply]
        rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, j.comm, RingEquiv.apply_symm_apply] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        RingEquiv.apply_symm_apply]

variable [IsCurveFunctionField k F]

theorem order_ge_map_iff (hT : orderTransport) (j : SemilinearFieldIso k F F) (P : Place5 k F) (n : ℤ) (f : F) :
    (P.mapPlace j).OrderAtLeast3 n (j.σ f) ↔ P.OrderAtLeast3 n f := by
  unfold Place5.OrderAtLeast3
  rw [(hT k F F j P f).1, map_eq_zero_iff _ j.σ.injective]

theorem expansionSeq_transport (hT : orderTransport) (j : SemilinearFieldIso k F F) (P : Place5 k F) (z f : F) (m : ℕ) :
    (P.mapPlace j).normalizedTail (j.σ z) (j.σ f) m = j.σ (P.normalizedTail z f m) := by
  induction m with
  | zero => simp only [Place5.normalizedTail, map_mul, map_zpow₀, (hT k F F j P f).1]
  | succ m ih =>
    simp only [Place5.normalizedTail, ih, map_div₀, map_sub, j.comm, (hT k F F j P _).2]

theorem coeff_transport (hT : orderTransport) (j : SemilinearFieldIso k F F) (P : Place5 k F) (z f : F) (i : ℤ) :
    (P.mapPlace j).laurentCoeff (j.σ z) i (j.σ f) = j.τ (P.laurentCoeff z i f) := by
  unfold Place5.laurentCoeff
  rw [(hT k F F j P f).1]
  split_ifs
  · simp
  · rw [expansionSeq_transport hT, (hT k F F j P _).2]

end Transport2

open Transport2

theorem local_data_conj_invariant : TransportStep := by
  intro hC _ hL hS k F _ _ _ _ X j d d' a haSpec ha
  have hT := hC.inertiaBase
  have hCompat := hC.valNeZero
  obtain ⟨⟨D, N, hP⟩, hValEq⟩ := hL k F X d a ha
  set a' := conj j.σ a with haPrimeDef
  have ha' : ExtendsDerivation d' a' := fun c => by
    have hs : j.σ.symm (algebraMap k F c) = algebraMap k F (j.τ.symm c) := j.symm.comm c
    rw [haPrimeDef, conj_apply2, hs, ha, j.comm, ← haSpec, RingEquiv.apply_symm_apply]
  have hDSigma : X.D (j.σ X.x) ≠ 0 ∧ ∀ w, X.D (j.σ w) = X.D (j.σ X.x) * j.σ (X.D w) := by
    have h1 : conjSemilinear j X.D (j.σ X.x) = 1 := by
      simp [conjSemilinear, X.hD]
    have h2 := hC.valInv k F (conjSemilinear j X.D) X.D (j.σ X.x) h1
    have h3 : ∀ w, X.D (j.σ w) = X.D (j.σ X.x) * j.σ (X.D w) := fun w => by
      conv_lhs => rw [h2]
      simp [conjSemilinear]
    refine ⟨fun h0 => ?_, h3⟩
    have := congrArg (fun D : Derivation k F F => D X.x) h2
    simp [h0, X.hD] at this
  obtain ⟨hD0, hDMul⟩ := hDSigma
  set D' := D.image (Place5.mapPlace j) with hDPrimeDef
  set z' : Place5 k F → F := fun P' => j.σ (P'.mapPlace j.symm).uniformizer5 with hzPrimeDef
  have hinj : Set.InjOn (Place5.mapPlace j) (D : Set (Place5 k F)) :=
    fun P _ Q _ h => (Place5.transport_bijective j).1 h
  have hP' : DerivationLocalBound a' D' z' N := by
    refine ⟨fun P' hNotMemImage => ?_, fun P' hNotMemImage => ?_⟩
    · obtain ⟨P, hPMem, rfl⟩ := Finset.mem_image.mp hNotMemImage
      simp only [hzPrimeDef, Place5.transport_symm_transport2, haPrimeDef, conj_apply2, RingEquiv.symm_apply_apply]
      refine ⟨?_, (order_ge_map_iff hT j P _ _).2 (hP.1 P hPMem).2⟩
      rw [(hT k F F j P _).1]
      exact (hP.1 P hPMem).1
    · set P₀ := P'.mapPlace j.symm with hP₀
      have hP0NotMem : P₀ ∉ D := fun h => hNotMemImage (Finset.mem_image.mpr ⟨P₀, h, Place5.transport_transport_symm j P'⟩)
      have hw : P₀.order3 (j.σ.symm P'.uniformizer5) = 1 := by
        rw [hP₀]
        exact (hT k F F j.symm P' P'.uniformizer5).1.trans (P'.order_uniformizer hCompat)
      have hw0 : P₀.OrderAtLeast3 0 (j.σ.symm P'.uniformizer5) := Or.inr (by rw [hw]; norm_num)
      have hA := ((hValEq P₀ P₀.uniformizer5 (P₀.order_uniformizer hCompat)).2.1 (hP.2 P₀ hP0NotMem) _).1 hw0
      have h := (order_ge_map_iff hT j P₀ 0 _).2 hA
      rw [hP₀, Place5.transport_transport_symm] at h
      exact h
  refine ⟨a', ha', fun q hq hq' => ?_⟩
  rw [hS k F X d' a' D' z' N ha' hP' _ hq', hS k F X d a D (fun P => P.uniformizer5) N ha hP q hq, map_sum,
    hDPrimeDef, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [hzPrimeDef, Place5.transport_symm_transport2, haPrimeDef, conj_apply2, RingEquiv.symm_apply_apply]
  rw [hDMul P.uniformizer5, ← coeff_transport hT j P]
  congr 1
  rw [map_mul, map_div₀, map_pow, mul_pow, mul_comm (X.D (j.σ X.x) ^ 2) (j.σ (X.D P.uniformizer5) ^ 2),
    mul_div_mul_right _ _ (pow_ne_zero 2 hD0)]

end ArithmeticCore.ValuedFunctionFields.Conjugation
