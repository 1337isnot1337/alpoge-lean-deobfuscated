/- Reading edition
Shows derivations kill powers of two, base derivatives shift grading degree, and scaling
morphisms act on patch coordinates by explicit powers of t, giving the scaling action on
all patch coordinates.
-/

module
public import P.AbelianHeights.M.MinorRatioStatements
public import P.AbelianHeights.S.ScalingPropertiesOfChartSystems

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

open LogChartPatching atlasDataExists

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ScaledDerivationSetup R K g}

private theorem derivation_two_zpow_eq_zero {B : Type} [CommRing B] [Algebra B K] (D : Derivation B K K)
    (d : ℤ) : D ((2 : K) ^ d) = 0 := by
  have h : ∀ n : ℕ, D ((2 : K) ^ n) = 0 := fun n => by
    have := D.map_natCast (2 ^ n)
    push_cast at this
    exact this
  rcases d with n | n
  · simpa only [Int.ofNat_eq_coe, zpow_natCast] using h n
  · rw [zpow_negSucc, D.leibniz_inv, h, smul_zero]

private theorem lossWeight_scale_eigen {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K]
    (π : PolynomialFrameModel F B) (a : Fin g) :
    algebraMap B K (π.lossWeight a) ≠ 0 ∧ F.scale (algebraMap B K (π.lossWeight a)) =
      2 ^ (if (a : ℕ) = 0 then 0 else F.rank2 + g * F.dimension3) *
        algebraMap B K (π.lossWeight a) := by
  have hm : algebraMap B K (π.polynomial2.minor π.base) = algebraMap R K (F.minor π.base) := by
    rw [π.minorEq, ← IsScalarTower.algebraMap_apply]
  unfold PolynomialFrameModel.lossWeight firstOrScalar
  split_ifs with ha
  · simp
  · rw [hm]
    refine ⟨fun h0 => ?_, (systemScalingProperties_holds R K g F B π).1 π.base⟩
    have := π.minorUnit.map (algebraMap B K)
    rw [hm, h0] at this
    exact not_isUnit_zero this

private theorem two_ne_zero_of_patch {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : PolynomialFrameModel F B) (hg : 0 < g) (hc : F.dimension3 = 1) : (2 : K) ≠ 0 := by
  intro h2
  have hm := (systemScalingProperties_holds R K g F B π).1 π.base
  rw [h2, zero_pow (by rw [hc]; omega), zero_mul, map_eq_zero] at hm
  have := π.minorUnit.map (algebraMap B K)
  rw [π.minorEq, ← IsScalarTower.algebraMap_apply, hm] at this
  exact not_isUnit_zero this

private theorem baseDeriv_mem_degree {B T : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : PolynomialFrameModel F B) {𝒟 : PatchDatum F B T}
    (hs : π.IsNormalized 𝒟) {Γ : 𝒟.Grading3} (hΓ : gradingMatchesScale Γ) (hg : 0 < g)
    (hc : F.dimension3 = 1) (a : Fin g) {d : ℤ} {v : ratioAlgebra B F.coord} (hWitness : v ∈ Γ.degree d) :
    𝒟.baseDeriv a v ∈ Γ.degree (d + derivationWeight F a) := by
  rw [hΓ.2] at hWitness ⊢
  have hf := hs.2.2.2.2.2.2 a v
  have hDerivZero := (systemScalingProperties_holds R K g F B π).2 π.base a (v : K)
  rw [hWitness, Derivation.leibniz, derivation_two_zpow_eq_zero, smul_zero, add_zero, smul_eq_mul, ← hf, map_mul,
    (lossWeight_scale_eigen π a).2] at hDerivZero
  have h2 := two_ne_zero_of_patch π hg hc
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ h2) (lossWeight_scale_eigen π a).1)
  rw [hDerivZero]
  simp only [← zpow_natCast]
  have hPowEq : (2 : K) ^ ((F.rank2 + (g - 1) * F.dimension3 : ℕ) : ℤ) * 2 ^ d =
      2 ^ (((if (a : ℕ) = 0 then 0 else F.rank2 + g * F.dimension3 : ℕ)) : ℤ) *
        2 ^ (d + derivationWeight F a) := by
    rw [← zpow_add₀ h2, ← zpow_add₀ h2]
    congr 1
    unfold derivationWeight
    split_ifs <;> push_cast [Nat.cast_sub (show 1 ≤ g from hg)] <;> ring
  linear_combination (algebraMap B K (π.lossWeight a) * ((𝒟.baseDeriv a v : ratioAlgebra B F.coord) : K)) * hPowEq

private theorem map_sum_mul_eq_ite {S V : Type} [CommRing S] [CommRing V] (f : S →+* V) {m : ℕ}
    (u w : Fin m → S) (p : Prop) [Decidable p] (hw : ∑ i, u i * w i = if p then 1 else 0) :
    ∑ i, f (u i) * f (w i) = if p then 1 else 0 := by
  have := congrArg f hw
  rw [map_sum] at this
  simp only [map_mul] at this
  rw [this]
  split_ifs <;> simp

private theorem algebraMap_coeff_eq_ite_of_dual {T V : Type} [CommRing T] [CommRing V] [Algebra T V] {n m : ℕ}
    (C : Fin n → T) (y : Fin n → Fin m → V) (x : Fin m → V) (a b : Fin n)
    (hd : ∀ a', ∑ i, x i * y a' i = if a = a' then 1 else 0)
    (hk : ∀ i, y b i = ∑ a', C a' • y a' i) : algebraMap T V (C a) = if a = b then 1 else 0 := by
  have h1 := hd b
  simp only [hk, Finset.mul_sum, mul_smul_comm] at h1
  rw [Finset.sum_comm] at h1
  simp only [← Finset.smul_sum, hd, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h1
  rw [Algebra.smul_def, mul_one] at h1
  exact h1

variable {k : Type} [Field k] {ρ : F.GradedReduction2 k} {h : R}

set_option maxHeartbeats 1000000 in
private theorem patch_grading_matches_scale (P : LocalPatch ρ h (FractionRing ρ.Red)) (Γ : P.transportModel.dualNumberDatum.Grading3)
    (hΓ : letI := P.algebra; gradingMatchesScale (𝒟 := P.dualNumberDatum) Γ) (hg : 0 < g)
    (hc : F.dimension3 = 1) (t : kˣ) (φ : P.transportModel.GradedTorusAction Γ t) (b a : Fin g) :
    φ.matrix b a * algebraMap k (FractionRing ρ.Red) ((t : k) ^ derivationWeight F a) =
      if a = b then 1 else 0 := by
  have ht : (t : k) ≠ 0 := t.ne_zero
  have key : ∀ v, P.transportModel.dualNumberDatum.red (P.transportModel.dualNumberDatum.baseDeriv b v) =
      ∑ a, (φ.matrix b a * algebraMap k (FractionRing ρ.Red) ((t : k) ^ derivationWeight F a)) •
        P.transportModel.dualNumberDatum.red (P.transportModel.dualNumberDatum.baseDeriv a v) := by
    intro v
    have hWitness : v ∈ AddSubgroup.closure (⋃ d, Γ.degree d) := by rw [Γ.span_eq_top2]; trivial
    induction hWitness using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d, hx⟩ := Set.mem_iUnion.1 hx
      have e1 := φ.mapScalar b (P.transportModel.dualNumberDatum.red x)
      have hfr : ∀ a, P.transportModel.dualNumberDatum.field a (P.transportModel.dualNumberDatum.red x) =
          P.transportModel.dualNumberDatum.red (P.transportModel.dualNumberDatum.baseDeriv a x) := fun a => P.transportModel.dualNumberDatum.field_red a x
      rw [φ.onFun_degree d x hx, Derivation.map_smul] at e1
      erw [hfr] at e1
      have e2 : ∀ a ∈ Finset.univ, φ.matrix b a • φ.onFun (P.transportModel.dualNumberDatum.field a (P.transportModel.dualNumberDatum.red x)) =
          φ.matrix b a • (algebraMap k (FractionRing ρ.Red) ((t : k) ^ (d + derivationWeight F a)) •
            P.transportModel.dualNumberDatum.red (P.transportModel.dualNumberDatum.baseDeriv a x)) := fun a _ => by
        rw [hfr, φ.onFun_degree _ _ (by
          letI := P.algebra
          exact baseDeriv_mem_degree P.patch P.standard hΓ hg hc a hx)]
      erw [Finset.sum_congr rfl e2] at e1
      have hAlgMap : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-d)) *
          algebraMap k (FractionRing ρ.Red) ((t : k) ^ d) = 1 := by
        rw [← map_mul, ← zpow_add₀ ht, neg_add_cancel, zpow_zero, map_one]
      calc _ = algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-d)) •
            (algebraMap k (FractionRing ρ.Red) ((t : k) ^ d) •
              P.transportModel.dualNumberDatum.red (P.transportModel.dualNumberDatum.baseDeriv b x)) := by
            rw [smul_smul, hAlgMap, one_smul]
        _ = _ := by
            rw [e1, Finset.smul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [smul_smul, smul_smul, zpow_add₀ ht, map_mul]
            congr 1
            linear_combination (φ.matrix b a *
              algebraMap k (FractionRing ρ.Red) ((t : k) ^ derivationWeight F a)) * hAlgMap
    | zero => simp
    | add x y _ _ hx hy =>
      have ha : ∀ a : Fin g, P.transportModel.dualNumberDatum.red (P.transportModel.dualNumberDatum.baseDeriv a (x + y)) =
          P.transportModel.dualNumberDatum.red (P.transportModel.dualNumberDatum.baseDeriv a x) + P.transportModel.dualNumberDatum.red (P.transportModel.dualNumberDatum.baseDeriv a y) :=
        fun a => by
          rw [Derivation.map_add]
          exact P.transportModel.dualNumberDatum.red.map_add _ _
      simp only [ha]
      rw [hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [← smul_add]; exact congrArg _ (ha a).symm
    | neg x _ hx =>
      rw [Derivation.map_neg, P.transportModel.dualNumberDatum.red.map_neg, hx, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by
        rw [← smul_neg]
        exact congrArg _ (by rw [Derivation.map_neg]; exact (P.transportModel.dualNumberDatum.red.map_neg _).symm)
  obtain ⟨m, u, w, -, hw⟩ := P.transportModel.dualNumberDatum.dual P.transportModel.dualNumberDatum.origin a
  have hSumEq : ∀ a' : Fin g, ∑ i, P.transportModel.dualNumberDatum.red (u i) * P.transportModel.dualNumberDatum.red (P.transportModel.dualNumberDatum.baseDeriv a' (w i)) =
      if a = a' then 1 else 0 := fun a' =>
    map_sum_mul_eq_ite P.transportModel.dualNumberDatum.red u _ _ (hw a')
  apply P.transportModel.dualNumberDatum.injective
  refine (algebraMap_coeff_eq_ite_of_dual (fun a' => φ.matrix b a' *
    algebraMap k (FractionRing ρ.Red) ((t : k) ^ derivationWeight F a'))
    (fun a' i => P.transportModel.dualNumberDatum.red (P.transportModel.dualNumberDatum.baseDeriv a' (w i))) (fun i => P.transportModel.dualNumberDatum.red (u i))
    a b hSumEq fun i => key (w i)).trans ?_
  by_cases hab : a = b
  · rw [if_pos hab]
    exact (if_pos hab).trans (algebraMap (FractionRing ρ.Red) P.transportModel.Total).map_one.symm
  · rw [if_neg hab]
    exact (if_neg hab).trans (algebraMap (FractionRing ρ.Red) P.transportModel.Total).map_zero.symm

private theorem scalingMorphism_base_eigen (P : LocalPatch ρ h (FractionRing ρ.Red))
    {Γ : P.transportModel.dualNumberDatum.Grading3} {t : kˣ} (φ : P.transportModel.GradedTorusAction Γ t) {n : ℕ} {r : R}
    (hr : F.scale (algebraMap R K r) = 2 ^ n * algebraMap R K r) :
    φ.onBase2 (P.transportModel.dualNumberDatum.base (algebraMap R (adjoinInverse K h) r)) =
      algebraMap k (FractionRing ρ.Red) ((t : k) ^ n) * P.transportModel.dualNumberDatum.base (algebraMap R (adjoinInverse K h) r) := by
  letI := P.algebra
  have hb : P.transportModel.dualNumberDatum.base (algebraMap R (adjoinInverse K h) r) =
      algebraMap ρ.Red (FractionRing ρ.Red) (ρ.red r) := by
    change P.dualNumberDatum.base _ = _
    rw [P.standard.1]
    exact P.algebraMap_eq r
  rw [hb]
  have hRed := φ.coord_act (ρ.red r)
  rw [φ.act_grade n _ (ρ.good_of_mem n r hr)] at hRed
  first
  | rw [Algebra.smul_def, map_mul, AlgHom.commutes] at hRed
  | erw [AlgHom.map_smul_of_tower, Algebra.smul_def] at hRed
  | erw [map_smul, Algebra.smul_def] at hRed
  exact hRed

private theorem scalingMorphism_patch_coord {E : Type} (ι : E → F.Target5)
    (P : LocalPatch ρ h (FractionRing ρ.Red)) {Γ : P.transportModel.dualNumberDatum.Grading3} {t : kˣ}
    (φ : P.transportModel.GradedTorusAction Γ t) (e : E) (a : Fin g) :
    φ.onBase2 (P.transportModel.dualNumberDatum.base (minorRatio2 P.patch ι e a)) =
      algebraMap k (FractionRing ρ.Red)
        ((t : k) ^ (if (a : ℕ) = 0 then F.rank2 + g * F.dimension3 else 0)) *
        P.transportModel.dualNumberDatum.base (minorRatio2 P.patch ι e a) := by
  have hM := scalingMorphism_base_eigen P φ
    ((systemScalingProperties_holds R K g F (adjoinInverse K h) P.patch).1 (Function.update P.patch.base a (ι e)))
  unfold minorRatio2 PolynomialFrameModel.lossWeight firstOrScalar
  split_ifs with ha
  · rw [Ring.inverse_one, mul_one]
    exact hM
  · have hu := P.patch.minorUnit
    rw [P.patch.minorEq] at hu ⊢
    have hW := scalingMorphism_base_eigen P φ ((systemScalingProperties_holds R K g F (adjoinInverse K h) P.patch).1 P.patch.base)
    have hXY : P.transportModel.dualNumberDatum.base (Ring.inverse (algebraMap R (adjoinInverse K h) (F.minor P.patch.base))) *
        P.transportModel.dualNumberDatum.base (algebraMap R (adjoinInverse K h) (F.minor P.patch.base)) = 1 := by
      rw [← RingHom.map_mul, Ring.inverse_mul_cancel _ hu, RingHom.map_one]
    have hst : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (F.rank2 + g * F.dimension3)) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap k (FractionRing ρ.Red)).injective]
      exact pow_ne_zero _ t.ne_zero
    have hY : P.transportModel.dualNumberDatum.base (algebraMap R (adjoinInverse K h) (F.minor P.patch.base)) ≠ 0 :=
      right_ne_zero_of_mul_eq_one hXY
    have hCongr := congrArg φ.onBase2 hXY
    rw [RingHom.map_mul, RingHom.map_one, hW] at hCongr
    rw [RingHom.map_mul, RingHom.map_mul, hM, eq_inv_of_mul_eq_one_left hCongr, eq_inv_of_mul_eq_one_left hXY,
      pow_zero, RingHom.map_one, one_mul]
    field_simp

public theorem scalingActsOnPatchCoords_holds : MinorRatioScaling := by
  intro R K E _ _ _ g F ι k _ ρ h P Γ hΓ hc t φ e
  refine funext fun (i : Fin g) => ?_
  have hg : 0 < g := i.pos
  have hinv : ∀ a : Fin g, φ.matrix i a = (if a = i then 1 else 0) *
      algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-derivationWeight F a)) := fun a => by
    rw [← patch_grading_matches_scale P Γ hΓ hg hc t φ i a, mul_assoc, ← RingHom.map_mul, ← zpow_add₀ t.ne_zero,
      add_neg_cancel, zpow_zero, RingHom.map_one, mul_one]
  have hex : -derivationWeight F i +
      (((if (i : ℕ) = 0 then F.rank2 + g * F.dimension3 else 0 : ℕ)) : ℤ) = 1 := by
    unfold derivationWeight
    rw [hc]
    split_ifs <;> push_cast <;> ring
  show ∑ a : Fin g, φ.matrix i a * φ.onBase2 (P.transportModel.dualNumberDatum.base (minorRatio2 P.patch ι e a)) = _
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hinv a, if_neg ha, zero_mul, zero_mul])
    (fun hi => absurd (Finset.mem_univ i) hi)]
  rw [hinv i, if_pos rfl, one_mul, scalingMorphism_patch_coord ι P φ e i, ← mul_assoc, ← RingHom.map_mul,
    ← zpow_natCast, ← zpow_add₀ t.ne_zero, hex, zpow_one, Algebra.smul_def]

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
