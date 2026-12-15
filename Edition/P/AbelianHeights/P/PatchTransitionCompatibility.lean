/- Reading edition
Shows minor ratios transform correctly between overlapping patches, using
denominator-cleared membership, differential representations of coordinates and
compatibility of reductions under transition morphisms.
-/

module
public import P.AbelianHeights.M.MinorRatioStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.atlasDataExists

open MvPolynomial SlotRelation Matrix ArithmeticCore.VarietyChartAndMorphismExistence LogChartPatching TensorProduct

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ScaledDerivationSetup R K g}

private theorem mem_coordSubring_of_base (B : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] {ι : Type} {y : ι → K} {x : K} (hx : x ∈ ratioAlgebra R y) : x ∈ ratioAlgebra B y := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact Algebra.subset_adjoin hz
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply R B K]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

private def TorusMemberAfterScaling {ι : Type} (y : ι → K) (h : R) (x : K) : Prop :=
  ∃ N : ℕ, algebraMap R K h ^ N * x ∈ ratioAlgebra R y ∧ (algebraMap R K h = 0 → N = 0)

private theorem TorusMemberAfterScaling.add {ι : Type} {y : ι → K} {h : R} {x x' : K} (hx : TorusMemberAfterScaling y h x)
    (hx' : TorusMemberAfterScaling y h x') : TorusMemberAfterScaling y h (x + x') := by
  obtain ⟨M, hM, hZeroM⟩ := hx
  obtain ⟨N, hN, hZeroN⟩ := hx'
  refine ⟨M + N, ?_, fun h0 => by rw [hZeroM h0, hZeroN h0]⟩
  have e : algebraMap R K h ^ (M + N) * (x + x') = algebraMap R K h ^ N * (algebraMap R K h ^ M * x) +
      algebraMap R K h ^ M * (algebraMap R K h ^ N * x') := by ring
  rw [e]
  exact add_mem (mul_mem (pow_mem ((ratioAlgebra R y).algebraMap_mem h) _) hM)
    (mul_mem (pow_mem ((ratioAlgebra R y).algebraMap_mem h) _) hN)

private theorem TorusMemberAfterScaling.mul {ι : Type} {y : ι → K} {h : R} {x x' : K} (hx : TorusMemberAfterScaling y h x)
    (hx' : TorusMemberAfterScaling y h x') : TorusMemberAfterScaling y h (x * x') := by
  obtain ⟨M, hM, hZeroM⟩ := hx
  obtain ⟨N, hN, hZeroN⟩ := hx'
  refine ⟨M + N, ?_, fun h0 => by rw [hZeroM h0, hZeroN h0]⟩
  have e : algebraMap R K h ^ (M + N) * (x * x') =
      (algebraMap R K h ^ M * x) * (algebraMap R K h ^ N * x') := by ring
  rw [e]
  exact mul_mem hM hN

private theorem TorusMemberAfterScaling.of_mem_torus {ι : Type} {y : ι → K} {h : R} {x : K} (hx : x ∈ ratioAlgebra R y) :
    TorusMemberAfterScaling y h x :=
  ⟨0, by rwa [pow_zero, one_mul], fun _ => rfl⟩

private theorem clearedRoot_of_mem_localized {ι : Type} (y : ι → K) (h : R) {x : K}
    (hx : x ∈ ratioAlgebra (adjoinInverse K h) y) : TorusMemberAfterScaling y h x := by
  have hbase : ∀ b ∈ adjoinInverse K h, TorusMemberAfterScaling y h b := fun b hb => by
    induction hb using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      subst hz
      by_cases h0 : algebraMap R K h = 0
      · exact TorusMemberAfterScaling.of_mem_torus (by rw [h0, _root_.inv_zero]; exact zero_mem _)
      · exact ⟨1, by rw [pow_one, _root_.mul_inv_cancel₀ h0]; exact one_mem _, fun h' => absurd h' h0⟩
    | algebraMap r => exact TorusMemberAfterScaling.of_mem_torus ((ratioAlgebra R y).algebraMap_mem r)
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hb
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨p, rfl⟩ := hz
    exact TorusMemberAfterScaling.of_mem_torus (coord_ratio_mem_torus R y p.1 p.2)
  | algebraMap b => exact hbase b b.2
  | add a b _ _ ha hb => exact ha.add hb
  | mul a b _ _ ha hb => exact ha.mul hb

private theorem exists_differential_representation {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : PolynomialFrameModel F B) (c : F.Target5) :
    ∃ (κ : Type) (_ : Fintype κ) (U V : κ → K), (∀ m, U m ∈ ratioAlgebra B F.coord) ∧
      (∀ m, V m ∈ ratioAlgebra R F.coord) ∧ ∀ j, F.coordinates2 c j = ∑ m, U m * F.deriv j (V m) := by
  have hgr := π.polynomial2.gradient F.origin c
  rw [π.coordinatesEq] at hgr
  have hy : F.coord F.origin ≠ 0 := F.genericCoord_ne_zero F.origin
  suffices H : ∃ (κ : Type) (_ : Fintype κ) (U V : κ → K), (∀ m, U m ∈ ratioAlgebra B F.coord) ∧
      (∀ m, V m ∈ ratioAlgebra R F.coord) ∧ ∀ j, (F.coord F.origin ^ 4)⁻¹ * (F.coord F.origin ^ 4 • F.coordinates2 c) j =
        ∑ m, U m * F.deriv j (V m) by
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := H
    refine ⟨κ, inferInstance, U, V, hU, hV, fun j => ?_⟩
    rw [← hrep j, Pi.smul_apply, smul_eq_mul, _root_.inv_mul_cancel_left₀ (pow_ne_zero 4 hy)]
  generalize F.coord F.origin ^ 4 • F.coordinates2 c = v at hgr ⊢
  induction hgr using Submodule.span_induction with
  | mem v hWitness =>
    obtain ⟨w, hw, a, b, rfl⟩ := hWitness
    have hw' : w / F.coord F.origin ^ 2 ∈ ratioAlgebra B F.coord := (gradedPieceToTorus B F.coord F.origin 2 ⟨w, hw⟩).2
    refine ⟨Bool, inferInstance, fun t => if t then w / F.coord F.origin ^ 2 * (F.coord b / F.coord F.origin) else -(w / F.coord F.origin ^ 2 * (F.coord a / F.coord F.origin)),
      fun t => if t then F.coord a / F.coord F.origin else F.coord b / F.coord F.origin, fun t => ?_, fun t => ?_, fun j => ?_⟩
    · cases t
      · exact neg_mem (mul_mem hw' (coord_ratio_mem_torus B _ a F.origin))
      · exact mul_mem hw' (coord_ratio_mem_torus B _ b F.origin)
    · cases t
      · exact coord_ratio_mem_torus R _ b F.origin
      · exact coord_ratio_mem_torus R _ a F.origin
    have hq : ∀ a, F.deriv j (F.coord a) = F.coord a / F.coord F.origin * F.deriv j (F.coord F.origin) + F.coord F.origin * F.deriv j (F.coord a / F.coord F.origin) :=
      fun a => by
        have := (F.deriv j).leibniz (F.coord a / F.coord F.origin) (F.coord F.origin)
        rwa [div_mul_cancel₀ _ hy, smul_eq_mul, smul_eq_mul] at this
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Pi.smul_apply, smul_eq_mul,
      π.deriv_eq, hq a, hq b]
    field_simp
    ring
  | zero =>
    exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun m => m.elim, fun m => m.elim,
      fun j => by simp⟩
  | add v v' _ _ hWitness hv' =>
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := hWitness
    obtain ⟨κ', _, U', V', hU', hV', hVProp⟩ := hv'
    refine ⟨κ ⊕ κ', inferInstance, Sum.elim U U', Sum.elim V V', fun m => ?_, fun m => ?_,
      fun j => ?_⟩
    · cases m
      · exact hU _
      · exact hU' _
    · cases m
      · exact hV _
      · exact hV' _
    rw [Fintype.sum_sum_type, Pi.add_apply, mul_add, hrep j, hVProp j]
    rfl
  | smul r v _ hWitness =>
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := hWitness
    refine ⟨κ, inferInstance, fun m => algebraMap B K r * U m, V,
      fun m => mul_mem ((ratioAlgebra B F.coord).algebraMap_mem r) (hU m), hV, fun j => ?_⟩
    rw [Pi.smul_apply, Algebra.smul_def, mul_left_comm, hrep j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring

private theorem minorRatio_eq_sum_eval {B S : Type} [CommRing B] [Algebra R B] [Algebra B K]
    (π : PolynomialFrameModel F B) (L : Fin g → ratioAlgebra B F.coord → S) (ev : S → K)
    (hf : ∀ i v, algebraMap B K (π.lossWeight i) * ev (L i v) = π.polynomial2.field π.base i v) {E : Type}
    (ι : E → F.Target5) (e : E) {κ : Type} [Fintype κ] (U : κ → K) (V : κ → ratioAlgebra B F.coord)
    (hrep : ∀ j, F.coordinates2 (ι e) j = ∑ m, U m * F.deriv j (V m)) (a : Fin g) :
    algebraMap B K (minorRatio2 π ι e a) = ∑ m, U m * ev (L a (V m)) := by
  have hw : IsUnit (π.lossWeight a) := by
    unfold PolynomialFrameModel.lossWeight firstOrScalar
    split_ifs
    · exact isUnit_one
    · exact π.minorUnit
  refine mul_left_cancel₀ (hw.map (algebraMap B K)).ne_zero ?_
  rw [← map_mul, minorRatio2, mul_left_comm, Ring.mul_inverse_cancel _ hw, mul_one, Finset.mul_sum]
  have hf' : ∀ f, π.polynomial2.field π.base a f =
      ∑ j, π.polynomial2.scaledCofactor π.base a j * F.deriv j f := fun f => by
    rw [π.polynomial2.field_apply_eq_scaled_det, ← π.polynomial2.sum_cofactor_mul_eq_scaled_det]
    simp [π.deriv_eq]
  have e₁ : ∀ m, algebraMap B K (π.lossWeight a) * (U m * ev (L a (V m))) =
      ∑ j, U m * (π.polynomial2.scaledCofactor π.base a j * F.deriv j (V m)) := fun m => by
    rw [mul_left_comm, hf a (V m), hf', Finset.mul_sum]
  simp_rw [e₁]
  rw [Finset.sum_comm]
  have hc := π.polynomial2.sum_cofactor_coord_eq_minor π.base a (ι e)
  rw [π.coordinatesEq, π.minorEq] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hrep j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem pole_eq_red_inv_of_scale_hypotheses {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T]
    [Algebra B T] {π : PolynomialFrameModel F B} {𝒟 : PatchDatum F B T} (hs : π.IsNormalized 𝒟) (c : F.Source2) :
    𝒟.pole c = 𝒟.red ↑(coordRatioUnit B F.genericCoord_ne_zero F.origin c)⁻¹ := by
  rw [hs.2.2.2.2.1 c, hs.2.1]
  rfl

variable {h h' : R} {T T' : Type} [CommRing T] [Algebra (adjoinInverse K h) T] [CommRing T']
  [Algebra (adjoinInverse K h') T']

private theorem patch_reduction_compatible {Domain3 Codomain : Type} [CommRing Domain3] [Algebra T Domain3] [CommRing Codomain]
    [Algebra T' Codomain] {n n' : ℕ}
    {𝒟 : DifferentialReductionData g n n' F.Source2 (adjoinInverse K h) (ratioAlgebra (adjoinInverse K h) F.coord) T Domain3}
    {TargetDatum : DifferentialReductionData g n n' F.Source2 (adjoinInverse K h') (ratioAlgebra (adjoinInverse K h') F.coord) T' Codomain}
    (hb : 𝒟.base = algebraMap (adjoinInverse K h) T) (hb' : TargetDatum.base = algebraMap (adjoinInverse K h') T')
    (hp : ∀ c, 𝒟.pole c = 𝒟.red ↑(coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin c)⁻¹)
    (hp' : ∀ c, TargetDatum.pole c = TargetDatum.red ↑(coordRatioUnit (adjoinInverse K h') F.genericCoord_ne_zero F.origin c)⁻¹)
    (ψ : 𝒟.Morphism2 TargetDatum)
    (hc : ∀ r, ψ.onBase2 (algebraMap (adjoinInverse K h) T (algebraMap R _ r)) =
      algebraMap (adjoinInverse K h') T' (algebraMap R _ r))
    {x : K} (hx : x ∈ ratioAlgebra R F.coord) (h₁ : x ∈ ratioAlgebra (adjoinInverse K h) F.coord)
    (h₂ : x ∈ ratioAlgebra (adjoinInverse K h') F.coord) : ψ.onFun (𝒟.red ⟨x, h₁⟩) = TargetDatum.red ⟨x, h₂⟩ := by
  have hinv : ∀ c, ψ.onFun (𝒟.red ↑(coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin c)⁻¹) =
      TargetDatum.red ↑(coordRatioUnit (adjoinInverse K h') F.genericCoord_ne_zero F.origin c)⁻¹ := fun c => by
    rw [← hp, ← hp', ψ.mapInv]
  have hdir : ∀ c, ψ.onFun (𝒟.red ↑(coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin c)) =
      TargetDatum.red ↑(coordRatioUnit (adjoinInverse K h') F.genericCoord_ne_zero F.origin c) := fun c => by
    refine left_inv_eq_right_inv (a := TargetDatum.red ↑(coordRatioUnit (adjoinInverse K h') F.genericCoord_ne_zero F.origin c)⁻¹)
      ?_ ?_
    · rw [← hinv c, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    · rw [← map_mul, Units.inv_mul, map_one]
  revert h₁ h₂
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨a, c⟩, rfl⟩ := hz
    intro h₁ h₂
    have e₁ : (⟨_, h₁⟩ : ratioAlgebra (adjoinInverse K h) F.coord) =
        ↑(coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin a) *
          ↑(coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin c)⁻¹ :=
      Subtype.ext (div_mul_div_cancel₀ (F.genericCoord_ne_zero F.origin)).symm
    have e₂ : (⟨_, h₂⟩ : ratioAlgebra (adjoinInverse K h') F.coord) =
        ↑(coordRatioUnit (adjoinInverse K h') F.genericCoord_ne_zero F.origin a) *
          ↑(coordRatioUnit (adjoinInverse K h') F.genericCoord_ne_zero F.origin c)⁻¹ :=
      Subtype.ext (div_mul_div_cancel₀ (F.genericCoord_ne_zero F.origin)).symm
    rw [e₁, e₂, map_mul, map_mul, map_mul, hdir a, hinv c]
  | algebraMap r =>
    intro h₁ h₂
    have e₁ : (⟨algebraMap R K r, h₁⟩ : ratioAlgebra (adjoinInverse K h) F.coord) =
        algebraMap (adjoinInverse K h) _ (algebraMap R _ r) := Subtype.ext rfl
    have e₂ : (⟨algebraMap R K r, h₂⟩ : ratioAlgebra (adjoinInverse K h') F.coord) =
        algebraMap (adjoinInverse K h') _ (algebraMap R _ r) := Subtype.ext rfl
    rw [e₁, e₂, 𝒟.hCompat37, TargetDatum.hCompat37, ψ.mapAlgebraMap, hb, hb', hc]
  | add x x' hx hx' ihx ihy2 =>
    intro h₁ h₂
    have e₁ : (⟨x + x', h₁⟩ : ratioAlgebra (adjoinInverse K h) F.coord) =
        ⟨x, mem_coordSubring_of_base (adjoinInverse K h) hx⟩ + ⟨x', mem_coordSubring_of_base (adjoinInverse K h) hx'⟩ := rfl
    have e₂ : (⟨x + x', h₂⟩ : ratioAlgebra (adjoinInverse K h') F.coord) =
        ⟨x, mem_coordSubring_of_base (adjoinInverse K h') hx⟩ + ⟨x', mem_coordSubring_of_base (adjoinInverse K h') hx'⟩ := rfl
    simp only [e₁, e₂, RingHom.map_add, ihx (mem_coordSubring_of_base (adjoinInverse K h) hx) (mem_coordSubring_of_base (adjoinInverse K h') hx), ihy2 (mem_coordSubring_of_base (adjoinInverse K h) hx') (mem_coordSubring_of_base (adjoinInverse K h') hx')]
  | mul x x' hx hx' ihx ihy2 =>
    intro h₁ h₂
    have e₁ : (⟨x * x', h₁⟩ : ratioAlgebra (adjoinInverse K h) F.coord) =
        ⟨x, mem_coordSubring_of_base (adjoinInverse K h) hx⟩ * ⟨x', mem_coordSubring_of_base (adjoinInverse K h) hx'⟩ := rfl
    have e₂ : (⟨x * x', h₂⟩ : ratioAlgebra (adjoinInverse K h') F.coord) =
        ⟨x, mem_coordSubring_of_base (adjoinInverse K h') hx⟩ * ⟨x', mem_coordSubring_of_base (adjoinInverse K h') hx'⟩ := rfl
    simp only [e₁, e₂, RingHom.map_mul, ihx (mem_coordSubring_of_base (adjoinInverse K h) hx) (mem_coordSubring_of_base (adjoinInverse K h') hx), ihy2 (mem_coordSubring_of_base (adjoinInverse K h) hx') (mem_coordSubring_of_base (adjoinInverse K h') hx')]

private theorem transition_mulVec_minorRatio {Domain3 Codomain : Type} [CommRing Domain3] [Algebra T Domain3] [CommRing Codomain]
    [Algebra T' Codomain] {n n' : ℕ} {π : PolynomialFrameModel F (adjoinInverse K h)} {π' : PolynomialFrameModel F (adjoinInverse K h')}
    {𝒟 : DifferentialReductionData g n n' F.Source2 (adjoinInverse K h) (ratioAlgebra (adjoinInverse K h) F.coord) T Domain3}
    {TargetDatum : DifferentialReductionData g n n' F.Source2 (adjoinInverse K h') (ratioAlgebra (adjoinInverse K h') F.coord) T' Codomain}
    (hb : 𝒟.base = algebraMap (adjoinInverse K h) T) (hb' : TargetDatum.base = algebraMap (adjoinInverse K h') T')
    (hp : ∀ c, 𝒟.pole c = 𝒟.red ↑(coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin c)⁻¹)
    (hp' : ∀ c, TargetDatum.pole c = TargetDatum.red ↑(coordRatioUnit (adjoinInverse K h') F.genericCoord_ne_zero F.origin c)⁻¹)
    (hf : ∀ i v, algebraMap (adjoinInverse K h) K (π.lossWeight i) * (𝒟.baseDeriv i v : K) =
      π.polynomial2.field π.base i v)
    (hf' : ∀ i v, algebraMap (adjoinInverse K h') K (π'.lossWeight i) * (TargetDatum.baseDeriv i v : K) =
      π'.polynomial2.field π'.base i v) (ψ : 𝒟.Morphism2 TargetDatum)
    (hc : ∀ r, ψ.onBase2 (algebraMap (adjoinInverse K h) T (algebraMap R _ r)) =
      algebraMap (adjoinInverse K h') T' (algebraMap R _ r))
    {E : Type} (ι : E → F.Target5) (e : E) :
    ψ.matrix *ᵥ (fun i => ψ.onBase2 (algebraMap (adjoinInverse K h) T (minorRatio2 π ι e i))) =
      fun i => algebraMap (adjoinInverse K h') T' (minorRatio2 π' ι e i) := by
  classical
  obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := exists_differential_representation π (ι e)
  choose N hN hZeroN using fun m => clearedRoot_of_mem_localized F.coord h (hU m)
  set H := algebraMap R K h with hH
  set M := ∑ m, N m with hM
  have hHMem : H ∈ ratioAlgebra R F.coord := (ratioAlgebra R F.coord).algebraMap_mem h
  have hPowMulMem : ∀ m, H ^ M * U m ∈ ratioAlgebra R F.coord := fun m => by
    have hle : N m ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact mul_mem (pow_mem hHMem _) (hN m)
  have hZeroM : H = 0 → M = 0 := fun h0 => Finset.sum_eq_zero fun m _ => hZeroN m h0
  let V₁ : κ → ratioAlgebra (adjoinInverse K h) F.coord := fun m => ⟨V m, mem_coordSubring_of_base _ (hV m)⟩
  let V₂ : κ → ratioAlgebra (adjoinInverse K h') F.coord := fun m => ⟨V m, mem_coordSubring_of_base _ (hV m)⟩
  have hc₁ := minorRatio_eq_sum_eval π _ _ hf ι e U V₁ hrep
  have hc₂ := minorRatio_eq_sum_eval π' _ _ hf' ι e U V₂ hrep
  let χ : ratioAlgebra (adjoinInverse K h) F.coord →+* _ := ψ.onFun.comp 𝒟.red
  let u : ratioAlgebra (adjoinInverse K h) F.coord := ⟨H ^ M, mem_coordSubring_of_base _ (pow_mem hHMem _)⟩
  have hu : IsUnit (χ u) := by
    refine IsUnit.map _ ?_
    by_cases h0 : H = 0
    · have e : u = 1 := Subtype.ext (by simp [u, hZeroM h0])
      rw [e]
      exact isUnit_one
    · have hinv : H⁻¹ ∈ ratioAlgebra (adjoinInverse K h) F.coord :=
        (ratioAlgebra (adjoinInverse K h) F.coord).algebraMap_mem ⟨H⁻¹, Algebra.subset_adjoin rfl⟩
      have e : u = (⟨H, mem_coordSubring_of_base _ hHMem⟩ : ratioAlgebra (adjoinInverse K h) F.coord) ^ M :=
        Subtype.ext (by simp [u])
      rw [e]
      exact IsUnit.pow M ⟨Units.mkOfMulEqOne _ ⟨H⁻¹, hinv⟩ (Subtype.ext (_root_.mul_inv_cancel₀ h0)), rfl⟩
  have hs₁ : ∀ a, algebraMap (adjoinInverse K h) (ratioAlgebra (adjoinInverse K h) F.coord) (minorRatio2 π ι e a) =
      ∑ m, ⟨U m, hU m⟩ * 𝒟.baseDeriv a (V₁ m) := fun a => Subtype.ext (by simpa using hc₁ a)
  have hV₂ : ∀ m, TargetDatum.red (V₂ m) = ψ.onFun (𝒟.red (V₁ m)) := fun m =>
    (patch_reduction_compatible hb hb' hp hp' ψ hc (hV m) (V₁ m).2 (V₂ m).2).symm
  funext b
  apply TargetDatum.injective
  refine hu.mul_left_cancel ?_
  have hL : algebraMap T' _ ((ψ.matrix *ᵥ fun i => ψ.onBase2 (algebraMap (adjoinInverse K h) T
      (minorRatio2 π ι e i))) b) = ∑ m, χ ⟨U m, hU m⟩ * TargetDatum.red (TargetDatum.baseDeriv b (V₂ m)) := by
    have e₁ : ∀ a, algebraMap T' _ (ψ.onBase2 (algebraMap (adjoinInverse K h) T (minorRatio2 π ι e a))) =
        ∑ m, χ ⟨U m, hU m⟩ * ψ.onFun (𝒟.field a (𝒟.red (V₁ m))) := fun a => by
      rw [← ψ.mapAlgebraMap, ← hb, ← 𝒟.hCompat37, hs₁ a, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, map_mul, 𝒟.field_red]
      rfl
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, e₁, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have k₁ := (TargetDatum.field_red b (V₂ m)).symm.trans ((congrArg (TargetDatum.field b) (hV₂ m)).trans
      (ψ.mapScalar b _))
    simp only [Algebra.smul_def] at k₁
    refine Eq.trans ?_ (congrArg (χ ⟨U m, hU m⟩ * ·) k₁).symm
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hChiU : χ u = TargetDatum.red ⟨H ^ M, mem_coordSubring_of_base _ (pow_mem hHMem _)⟩ :=
    patch_reduction_compatible hb hb' hp hp' ψ hc (pow_mem hHMem _) _ _
  have hChiMul : ∀ m, χ u * χ ⟨U m, hU m⟩ =
      TargetDatum.red ⟨H ^ M * U m, mem_coordSubring_of_base _ (hPowMulMem m)⟩ := fun m =>
    (map_mul χ u ⟨U m, hU m⟩).symm.trans (patch_reduction_compatible hb hb' hp hp' ψ hc (hPowMulMem m) _ _)
  have hChiAlg : χ u * algebraMap T' _ (algebraMap (adjoinInverse K h') T' (minorRatio2 π' ι e b)) =
      TargetDatum.red (⟨H ^ M, mem_coordSubring_of_base _ (pow_mem hHMem _)⟩ *
        algebraMap (adjoinInverse K h') (ratioAlgebra (adjoinInverse K h') F.coord) (minorRatio2 π' ι e b)) := by
    simp only [RingHom.map_mul, TargetDatum.hCompat37, hb', hChiU]
  refine (congrArg (χ u * ·) hL).trans (Eq.trans ?_ hChiAlg.symm)
  simp only [Finset.mul_sum, ← mul_assoc, hChiMul, ← RingHom.map_mul, ← map_sum]
  refine congrArg _ (Subtype.ext ?_)
  have := hc₂ b
  simp only [AddSubmonoidClass.coe_finset_sum, Subalgebra.coe_mul] at this ⊢
  rw [show ((algebraMap (adjoinInverse K h') (ratioAlgebra (adjoinInverse K h') F.coord) (minorRatio2 π' ι e b) :
    ratioAlgebra (adjoinInverse K h') F.coord) : K) = algebraMap (adjoinInverse K h') K (minorRatio2 π' ι e b) from rfl, this,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

public theorem minorRatio_transport_holds : MinorRatioTransport := by
  intro R K E _ _ _ g F ι k _ ρ h h' T T' _ _ _ _ _ _ _ _ P P' φ e
  letI := P.algebra
  letI := P'.algebra
  have hc : ∀ r, φ.onBase2 (algebraMap (adjoinInverse K h) T (algebraMap R _ r)) =
      algebraMap (adjoinInverse K h') T' (algebraMap R _ r) := fun r => by
    rw [P.algebraMap_eq, P'.algebraMap_eq]
    exact φ.coord_act (ρ.red r)
  have e₁ := P.standard.1
  have e₂ := P'.standard.1
  change φ.matrix *ᵥ (fun i => φ.onBase2 (P.dualNumberDatum.base (minorRatio2 P.patch ι e i))) =
    fun i => P'.dualNumberDatum.base (minorRatio2 P'.patch ι e i)
  rw [e₁, e₂]
  exact transition_mulVec_minorRatio P.standard.1 P'.standard.1 (pole_eq_red_inv_of_scale_hypotheses P.standard) (pole_eq_red_inv_of_scale_hypotheses P'.standard)
    P.standard.2.2.2.2.2.2 P'.standard.2.2.2.2.2.2 φ.toMorphism2 hc ι e

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.atlasDataExists
