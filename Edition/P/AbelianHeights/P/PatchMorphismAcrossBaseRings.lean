/- Reading edition
Constructs maps of torus algebras between compatible base rings and checks fields act on
pure tensors through base derivations, assembling the patch morphism reduction.
-/

module
public import P.AbelianHeights.P.PatchMorphismAndScalingStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct SlotRelation

private theorem map_mem_of_mem_adjoin {A S A' S' : Type} [CommRing A] [CommRing S] [Algebra A S]
    [CommRing A'] [CommRing S'] [Algebra A' S'] (f : S →+* S') {s : Set S}
    {t : Subalgebra A' S'} (hA : ∀ a, f (algebraMap A S a) ∈ t) (hs : ∀ x ∈ s, f x ∈ t) {x : S}
    (hx : x ∈ Algebra.adjoin A s) : f x ∈ t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap a => exact hA a
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

section Inclusion

variable {B B' K ι : Type} [CommRing B] [CommRing B'] [Field K] [Algebra B K] [Algebra B' K]
  {β : B →+* B'}

private theorem mem_adjoin_of_mem2 (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b)
    (s : Set K) {x : K} (hx : x ∈ Algebra.adjoin B s) : x ∈ Algebra.adjoin B' s :=
  map_mem_of_mem_adjoin (RingHom.id K) (fun b => hβ b ▸ algebraMap_mem _ (β b))
    (fun _ h => Algebra.subset_adjoin h) hx

private def torusBaseMap (y : ι → K) (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b) :
    ratioAlgebra B y →+* ratioAlgebra B' y :=
  RingHom.codRestrict (ratioAlgebra B y).val.toRingHom (ratioAlgebra B' y) fun v => mem_adjoin_of_mem2 hβ _ v.2

private theorem torusBaseMap_algebraMap (y : ι → K)
    (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b) (b : B) :
    torusBaseMap y hβ (algebraMap B (ratioAlgebra B y) b) = algebraMap B' (ratioAlgebra B' y) (β b) :=
  Subtype.ext (hβ b).symm

end Inclusion

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ScaledDerivationSetup R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

omit [Algebra R B] in
private theorem field_tmul_eq_baseDeriv {𝒟 : PatchDatum F B T} (hRedTmul : ∀ v, 𝒟.red v = (1 : T) ⊗ₜ[B] v)
    (a : Fin g) (t : T) (v : ratioAlgebra B F.coord) : 𝒟.field a (t ⊗ₜ v) = t ⊗ₜ 𝒟.baseDeriv a v := by
  have h := 𝒟.field_red a v
  rw [hRedTmul, hRedTmul] at h
  rw [← mul_one t, ← smul_eq_mul, ← smul_tmul', Derivation.map_smul, h, smul_tmul', smul_eq_mul]

private theorem is_unit_loss_weight (π : PolynomialFrameModel F B) (i : Fin g) : IsUnit (π.lossWeight i) := by
  unfold PolynomialFrameModel.lossWeight firstOrScalar
  split_ifs
  exacts [isUnit_one, π.minorUnit]

private theorem field_eq_of_frame_models {B' : Type} [CommRing B'] [Algebra R B'] [Algebra B' K] (π : PolynomialFrameModel F B)
    (π' : PolynomialFrameModel F B') (E : Fin g → F.Target5) (i : Fin g) (f : K) :
    π'.polynomial2.field E i f = π.polynomial2.field E i f := by
  simp_rw [ChartDerivationData.field_apply_eq_scaled_det, π.volume_eq, π'.volume_eq, π.coordinatesEq, π'.coordinatesEq,
    π.deriv_eq, π'.deriv_eq]

theorem patchMorphismReduction_holds : patchMorphismReduction := by
  intro hI hL hC R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 hDisc β j hβ hj hs hs'
  obtain ⟨-, hRedTmul, hlc, hch, hSWeight, -, hSFinal⟩ := hs
  obtain ⟨-, hReduction, hLeadAux, hSelection, hWeight, -, hFinalCond2⟩ := hs'
  set incl := torusBaseMap F.coord (β := (β : B →+* B')) hβ
  obtain ⟨ψ, hψ⟩ := hL B T (ratioAlgebra B F.coord) (T' ⊗[B'] ratioAlgebra B' F.coord)
    ((algebraMap T' _).comp j) (Algebra.TensorProduct.includeRight.toRingHom.comp incl)
    fun b => by
      simp only [RingHom.comp_apply, hj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, incl,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [Algebra.algebraMap_eq_smul_one (A := T'), smul_tmul, ← Algebra.algebraMap_eq_smul_one]
      exact congrArg _ (torusBaseMap_algebraMap F.coord hβ b).symm
  have hψ' : ∀ t v, ψ (t ⊗ₜ v) = j t ⊗ₜ incl v := fun t v => by
    rw [hψ]
    simp [Algebra.TensorProduct.algebraMap_apply]
  have hUnitsMap : ∀ a, Units.map ψ.toMonoidHom (chartUnit F B T a) = chartUnit F B' T' a :=
    fun a => Units.ext <| (hψ' 1 _).trans (by rw [map_one]; rfl)
  have halg : ∀ r, ψ (algebraMap T _ r) = algebraMap T' _ (j r) := fun r => by
    simpa [Algebra.TensorProduct.algebraMap_apply] using hψ' r 1
  have hU : ∀ b, IsUnit (π'.lossWeight b * (β : B →+* B') (π.polynomial2.minor π.base)) :=
    fun b => (is_unit_loss_weight π' b).mul (π.minorUnit.map _)
  obtain ⟨m, hm⟩ : ∃ m : Fin g → Fin g → B', ∀ b i, m b i =
      Ring.inverse (π'.lossWeight b * (β : B →+* B') (π.polynomial2.minor π.base)) *
        (β : B →+* B') (π.weightedReplacementMinor π'.base b i) := ⟨_, fun _ _ => rfl⟩
  have hMinorEq : ∀ b a, algebraMap B' K (π'.lossWeight b * (β : B →+* B') (π.polynomial2.minor π.base)) *
      algebraMap B' K (m b a) = algebraMap B K (π.weightedReplacementMinor π'.base b a) := fun b a => by
    rw [← map_mul, hm, ← mul_assoc, Ring.mul_inverse_cancel _ (hU b), one_mul,
      AlgHom.coe_toRingHom, hβ]
  have hActionEq : ∀ b v, hDisc.baseDeriv b (incl v) = ∑ a, m b a • incl (𝒟.baseDeriv a v) := by
    intro b v
    apply Subtype.ext
    apply mul_left_cancel₀ ((hU b).map (algebraMap B' K)).ne_zero
    have hsum : algebraMap B' K (π'.lossWeight b * (β : B →+* B') (π.polynomial2.minor π.base)) *
        ((∑ a, m b a • incl (𝒟.baseDeriv a v) : ratioAlgebra B' F.coord) : K) =
          ∑ a, algebraMap B K (π.polynomial2.minor (Function.update π'.base b (π.base a))) *
            π.polynomial2.field π.base a v := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Subalgebra.coe_smul, Algebra.smul_def, ← mul_assoc, hMinorEq, PolynomialFrameModel.weightedReplacementMinor, map_mul,
        mul_assoc, ← hSFinal a v]
      rfl
    rw [hsum, ← (hI B K _ _ g F.coord π.polynomial2 π.injective).1 π.base π'.base b v, map_mul,
      mul_comm (algebraMap B' K _), mul_assoc, hFinalCond2, AlgHom.coe_toRingHom, hβ, field_eq_of_frame_models π π']
    rfl
  refine ⟨{
      onBase2 := j
      onFun := ψ
      matrix := fun b i => algebraMap B' T' (m b i)
      mapAlgebraMap := halg
      mapMem2 := fun c z hz => ?_
      mapInv := fun c => ?_
      mapScalar := fun b z => ?_
      onBase := β
      onRing := incl
      onRingAlgebraMap := torusBaseMap_algebraMap F.coord hβ
      redOnRing := fun v => by rw [hRedTmul, hReduction, hψ', map_one]
      onRingMem := fun c v hv => ?_ }, rfl, rfl, fun _ => rfl, hψ', fun b i => ?_⟩
  · rw [hch] at hz
    rw [hSelection]
    refine map_mem_of_mem_adjoin ψ (fun r => halg r ▸ algebraMap_mem _ _) ?_ hz
    rintro _ ⟨a, rfl⟩
    refine Algebra.subset_adjoin ⟨a, ?_⟩
    beta_reduce
    rw [← hUnitsMap a, ← hUnitsMap c, ← map_inv, ← map_mul]
    rfl
  · rw [hSWeight, hWeight, ← hUnitsMap c, ← map_inv]
    rfl
  · induction z with
    | tmul t v =>
      rw [hψ', field_tmul_eq_baseDeriv hReduction, hActionEq, tmul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [field_tmul_eq_baseDeriv hRedTmul, hψ', smul_tmul', smul_eq_mul, ← Algebra.smul_def, smul_tmul]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
  · rw [hlc] at hv
    rw [hLeadAux]
    exact ((hC B' K _ F.coord F.genericCoord_ne_zero F.origin).1 c _).2
      (mem_adjoin_of_mem2 hβ _ (((hC B K _ F.coord F.genericCoord_ne_zero F.origin).1 c v).1 hv))
  · dsimp only
    rw [← map_mul, hm, ← mul_assoc, Ring.mul_inverse_cancel _ (hU b), one_mul]

end ArithmeticCore.AbelianHeights2.LogChartPatching
