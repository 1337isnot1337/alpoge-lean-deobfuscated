/- Reading edition
Builds the residue-field submodule of simultaneous reductions of a generated ring across a
family of valuations, and proves factorization and constancy results for reductions over
an irreducible cover.
-/

import P.Arithmetic.C.ChartIntegralityAndTraceBounds

namespace ArithmeticCore.Pipeline.TensorGluing
open coordinateData.V IsLocalRing Polynomial ChartIntegrality TensorProduct
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

noncomputable def residueFamily (S : Set (ResidualTranscendentalValuation L W)) (C : Subring L) (h : ∀ V ∈ S, ∀ x ∈ C, x ∈ V.V) :
    C →+ ∀ V : S, V.1.residueField4 where
  toFun x V := V.1.reduce2 x
  map_zero' := funext fun V => V.1.residue_zero
  map_add' x y := funext fun V => V.1.residue_add2 (h _ V.2 _ x.2) (h _ V.2 _ y.2)

theorem residue_algebra_map_mul (V : ResidualTranscendentalValuation L W) (a : W) {x : L} (hx : x ∈ V.V) :
    V.reduce2 (algebraMap K L a * x) = residue W a • V.reduce2 x := by
  rw [V.residue_mul2 ((V.above _).2 a.2) hx, V.reduce_algebraMap3, Algebra.smul_def]

noncomputable def residueImageSubmodule (S : Set (ResidualTranscendentalValuation L W)) (s : Set L) (h : ∀ V ∈ S, ∀ x ∈ gen W.toSubring s, x ∈ V.V) :
    Submodule (ResidueField W) (∀ V : S, V.1.residueField4) :=
  { (residueFamily S _ h).range with
    smul_mem' := by
      rintro c _ ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := residue_surjective c
      exact ⟨⟨_, mul_mem (algebraMap_mem_gen a.2) x.2⟩, funext fun V => residue_algebra_map_mul V.1 a (h _ V.2 _ x.2)⟩ }

theorem mem_residue_image_submodule_iff {S : Set (ResidualTranscendentalValuation L W)} {s : Set L} {h : ∀ V ∈ S, ∀ x ∈ gen W.toSubring s, x ∈ V.V}
    {y : ∀ V : S, V.1.residueField4} : y ∈ residueImageSubmodule S s h ↔ ∃ x ∈ gen W.toSubring s, ∀ V : S, V.1.reduce2 x = y V :=
  ⟨fun ⟨x, e⟩ => ⟨x, x.2, congrFun e⟩, fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, funext e⟩⟩

theorem exists_tensor_residue_map {R : Subring K} (hR : R ≤ W.toSubring) {Ω : Type} [Field Ω] [Algebra R Ω]
    [Algebra (ResidueField W) Ω]
    (c : ∀ a : R, algebraMap (ResidueField W) Ω (residue W ⟨a, hR a.2⟩) = algebraMap R Ω a)
    (S : Set (ResidualTranscendentalValuation L W)) (s : Set L) (h : ∀ V ∈ S, ∀ x ∈ gen R s, x ∈ V.V) :
    ∃ Φ : Ω ⊗[R] gen R s →+ Ω ⊗[ResidueField W] ∀ V : S, V.1.residueField4, ∀ ω x, Φ (ω ⊗ₜ x) = ω ⊗ₜ fun V => V.1.reduce2 x := by
  refine ⟨liftAddHom ((AddMonoidHom.compHom' (residueFamily S _ h)).comp (LinearMap.toAddMonoidHom'.comp
    (TensorProduct.mk (ResidueField W) Ω _).toAddMonoidHom)) fun r ω x => ?_, fun ω x => rfl⟩
  change (r • ω) ⊗ₜ[ResidueField W] residueFamily S _ h x = ω ⊗ₜ residueFamily S _ h (r • x)
  rw [Algebra.smul_def r ω, ← c, ← Algebra.smul_def, smul_tmul]
  exact congrArg _ (funext fun V => (residue_algebra_map_mul V.1 ⟨r, hR r.2⟩ (h _ V.2 _ x.2)).symm)

variable [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L]

theorem exists_divisor (h : HypGroupLaws) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ x : L} (hφ : Transcendental K φ)
    (hx : x ∈ hScaleBound10 W.toSubring φ) (h0 : ∀ V ∈ residualTranscendenceLocus W φ, V.reduce2 x = 0) :
    ∃ a : W, residue W a = 0 ∧ ∃ y ∈ hScaleBound10 W.toSubring φ, x = algebraMap K L a * y := by
  obtain ⟨fin, ne, -, -, c1, -⟩ := h.closure K L W hW _ hφ
  choose a ha using fun V => ((h.basic K L W hW).2.2.1 V).2.1 x
  obtain ⟨V, hV, hm⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) fin ne
  obtain ⟨h1, h2⟩ := (c1 x).1 hx
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨0, map_zero _, 0, zero_mem _, (mul_zero _).symm⟩
  have a0 : algebraMap K L (a V) ≠ 0 := fun e => x0 (by simpa [e] using ha V)
  have lt := (V.reduce_eq_zero_iff2 (h2 V hV)).1 (h0 V hV)
  rw [ha] at lt
  have mem := (V.V.valuation_le_one_iff _).1 lt.le
  refine ⟨⟨a V, (V.above _).1 mem⟩, ?_, algebraMap K L (a V)⁻¹ * x, (c1 _).2 ⟨mul_mem (algebra_map_mem_integral_closure trivial) h1,
    fun V' hV' => ?_⟩, by rw [map_inv₀, mul_inv_cancel_left₀ a0]⟩
  · apply (algebraMap (ResidueField W) V.residueField4).injective
    rw [← V.reduce_algebraMap3, map_zero]
    exact (V.reduce_eq_zero_iff2 mem).2 lt
  · rw [← V'.V.valuation_le_one_iff, map_mul, ha, ← map_mul, ← map_mul, V'.V.valuation_le_one_iff, V'.above,
      ← W.valuation_le_one_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hm V' hV') zero_le

theorem exists_common_scalar_of_residues_eq (h : HypGroupLaws) (hW : ∀ q : ℚ, (q : K) ∈ W) {f x y : L} (hf : Transcendental K f)
    (hx : x ∈ hScaleBound10 W.toSubring f) (hy : y ∈ hScaleBound10 W.toSubring f⁻¹) (e : ∀ V ∈ residualTranscendenceLocus W f, V.reduce2 x = V.reduce2 y) :
    ∃ c, ∀ V ∈ residualTranscendenceLocus W f, V.reduce2 x = algebraMap (ResidueField W) V.residueField4 c := by
  obtain ⟨-, ⟨V₀, h₀⟩, inv, -⟩ := h.closure K L W hW _ hf
  obtain ⟨_, _, hc, hb, -⟩ := h.basic K L W hW
  have key : ∀ U : ValuationSubring L, ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U ∧ ∃ z ∈ hScaleBound10 W.toSubring φ,
      ∀ V ∈ residualTranscendenceLocus W f, z ∈ V.V ∧ V.reduce2 z = V.reduce2 x := fun U => (U.mem_or_inv_mem f).elim
    (fun m => ⟨f, by simp, m, x, hx, fun V hV => ⟨mem_valuation_subring_of_mem_closure V.above hV.1 hx, rfl⟩⟩)
    fun m => ⟨f⁻¹, by simp, m, y, hy, fun V hV => ⟨mem_valuation_subring_of_mem_closure V.above (inv.ge hV).1 hy, (e V hV).symm⟩⟩
  have const : ∀ V ∈ residualTranscendenceLocus W f, ∃ c, algebraMap (ResidueField W) V.residueField4 c = V.reduce2 x := fun V hV => by
    have := (hc V).1
    by_contra c
    have tr : Transcendental (ResidueField W) (V.reduce2 x) := transcendental_iff_not_constant.2 c
    obtain ⟨P, hP⟩ := exists_place_valuation_sub_constant_lt_one (t := (V.reduce2 x)⁻¹) (fun c => tr (IsAlgebraic.inv_iff.1 c)) 0
    obtain ⟨φ, -, m, z, hz, hz'⟩ := key (GoodReductionData.ring ⟨V, P⟩)
    have le : P.1 (V.reduce2 z) ≤ 1 := (((hb ⟨V, P⟩).2 z).2.1.1 (mem_valuation_subring_of_mem_closure (hb _).1 m hz)).2
    rw [(hz' V hV).2] at le
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2
      fun e => c ⟨0, by rw [e, map_zero]⟩))] at hP
    exact hP.not_ge le
  obtain ⟨c, hc₀⟩ := const V₀ h₀
  obtain ⟨a, rfl⟩ := residue_surjective c
  have := h.connected K L W hW f hf {V ∈ residualTranscendenceLocus W f | V.reduce2 x = algebraMap (ResidueField W) V.residueField4 (residue W a)}
    (Set.sep_subset _ _) ⟨V₀, h₀, hc₀.symm⟩ fun b b' m m' l => ⟨m', ?_⟩
  · exact ⟨_, fun V hV => (this.ge hV).2⟩
  obtain ⟨φ, hφ, hPhiProp, z, hz, hz'⟩ := key b.ring
  obtain ⟨l1, -, -, -, -, -, -, hValBound, -⟩ := h.valuationBounds K L W hW f hf b.ring (hb b).1
  have r : ∀ V ∈ residualTranscendenceLocus W f, V.reduce2 (z - algebraMap K L a) = V.reduce2 x - algebraMap (ResidueField W) V.residueField4 (residue W a) :=
    fun V hV => by rw [V.reduce_sub5 (hz' V hV).1 ((V.above _).2 a.2), (hz' V hV).2, V.reduce_algebraMap3]
  have := ((hValBound _ (hb b').1).1 l (z - algebraMap K L a) ((l1 φ hφ hPhiProp _).2 ⟨1, one_mem _, map_one _, by
    rw [one_mul]; exact sub_mem hz (algebra_map_mem_integral_closure a.2)⟩)).2 (((hb b).2 _).2.2.2
      ⟨sub_mem (hz' _ m.1).1 ((b.1.above _).2 a.2), by rw [r _ m.1, m.2, sub_self, map_zero]; exact zero_lt_one⟩)
  have lt := (((hb b').2 _).2.2.1 this).2
  obtain ⟨c, hc'⟩ := const _ m'
  rw [r _ m'] at lt
  rw [← residue_representative_unique b'.2 (a := c) (by rw [hc', sub_self, map_zero]; exact zero_lt_one) lt, hc']

end ArithmeticCore.Pipeline.TensorGluing
