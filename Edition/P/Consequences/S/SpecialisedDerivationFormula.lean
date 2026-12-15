/- Reading edition
Extends the derivation expansion from a generic point to every point in the chart obtained
by specialisation, expressing D(xₗ) as a sum of log-form values times polynomial
evaluations.
-/

module
public import P.Consequences.C.ChartDerivationExpansion
public import P.Consequences.D.DerivativeExpansionHelpers
public import P.Consequences.G.GenericPointWithFullClosure
public import P.Consequences.G.GenericSumCompositumConstruction
public import P.Consequences.D.DerivationExtensionAndCompatibleSteps

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DerivePolynomialDerivativeExpansion
open MvPolynomial importedLogForms

variable (S : ProductCompatibility) {K : Type} [Field K] [Algebra S.k K] {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K}

theorem derivation_coord_eq_sum_of_specialisation (hgen : S.ω.IsGenericPoint2 o ζ) (Φ : S.ω.GenericFrame o ζ)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (hzetaNe : ζ b ≠ 0)
    (d : Fin S.ω.g → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hd : ∀ i l, ∑ a, algebraMap S.k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] {Z : S.G.RationalPoint2 K₀}
    (hDataZ : S.specialisations Z = Set.univ) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (x : Fin (S.r + 1) → L) (hx : S.ω.InChart2 b x) (D : Derivation S.E L L) (l : Fin (S.r + 1)) :
    D (x l) = ∑ a, S.ω.value2 a b x D * aeval x (d a l) := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let N := Finset.univ.sup fun p : Fin S.ω.g × Fin (S.r + 1) => (d p.1 p.2).totalDegree
  choose homog hHomogSpec2 using fun a m => exists_homogeneous_chart_extension (d a m) b N
    (Finset.le_sup (f := fun p : Fin S.ω.g × Fin (S.r + 1) => (d p.1 p.2).totalDegree) (Finset.mem_univ (a, m)))
  obtain ⟨point, hxP⟩ : ∃ P : S.G.RationalPoint2 L, P.Has2 x :=
    RationalPoint2.exists_point_of_equations S.homogeneous hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨o₁, e, he, hZeroHas2⟩ : ∃ o₁ e, S.ω.InChart2 o₁ e ∧ (0 : S.G.RationalPoint2 S.E).Has2 e :=
    RationalPoint2.exists_normalized_rep S.homogeneous _
  have hHolds : Z.Specialises2 S.E (0 : S.G.RationalPoint2 S.E) := by
    have : (0 : S.G.RationalPoint2 S.E) ∈ S.specialisations Z := by rw [hDataZ]; trivial
    exact this
  have hRepNeZero : Z.1.rep o₁ ≠ 0 := hHolds.ne_zero_of_ne_zero (RationalPoint2.has_rep Z) hZeroHas2 (by rw [he.2.1]; exact one_ne_zero)
  obtain ⟨w, hwDef⟩ : ∃ w, w = (Z.1.rep o₁)⁻¹ • Z.1.rep := ⟨_, rfl⟩
  have hHasW : Z.Has2 w := hwDef ▸ (RationalPoint2.has_rep Z).smul (inv_ne_zero hRepNeZero)
  have hwo : w o₁ = 1 := by simp [hwDef, hRepNeZero]
  have hwc : S.ω.InChart2 o₁ w := ⟨he.1, hwo, fun i => hHasW.satisfies_equations S.homogeneous i⟩
  have hwe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval w q = 0 → aeval e q = 0 :=
    (RationalPoint2.specialises_iff_normalized_aeval hHasW hZeroHas2 hwo he.2.1).1 hHolds
  obtain ⟨M, _, _, _, _, i₀, i₁, hi⟩ := SpecialisationsClosedUnderSubAdd.exists_compositum_injective S.k S.E K₀ L
  have hswap : Function.Injective (Algebra.TensorProduct.productMap i₁ i₀) := by
    have e' : Algebra.TensorProduct.productMap i₁ i₀ =
        (Algebra.TensorProduct.productMap i₀ i₁).comp (Algebra.TensorProduct.comm S.E L K₀).toAlgHom :=
      Algebra.TensorProduct.ext' fun a c => by simp [mul_comm]
    rw [e']
    exact hi.comp (Algebra.TensorProduct.comm S.E L K₀).injective
  obtain ⟨blockPart, hNonneg5, hIndexSpec5⟩ := UsesStepsOfStabilizerClosure.exists_common_derivation_extension i₀ i₁ hi 0 D
  have hX : (S.G.map S.homogeneous (i₁.restrictScalars S.k) point).Has2 fun m => i₁ (x m) :=
    S.G.map_has_coords S.homogeneous _ hxP
  have hW : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).Has2 fun m => i₀ (w m) :=
    S.G.map_has_coords S.homogeneous _ hHasW
  generalize hLiftMap8 : S.G.map S.homogeneous (i₁.restrictScalars S.k) point = liftPoint2 at hX
  generalize hBaseMap5 : S.G.map S.homogeneous (i₀.restrictScalars S.k) Z = basePoint41 at hW
  have hSetUniv : S.specialisations (liftPoint2 - basePoint41) = Set.univ := by
    obtain ⟨ex, hex⟩ := DifferenceEquationsReduction.exists_base_specialization S point
    refine Set.eq_univ_of_forall fun p => ?_
    have h1 : Z.Specialises2 S.E (ex - p) := by
      have : ex - p ∈ S.specialisations Z := by rw [hDataZ]; trivial
      exact this
    have := importedLogForms.importedGroupLaw.specialises_sub_map S.G S.homogeneous i₁ i₀ hswap hex h1
    rw [hLiftMap8, hBaseMap5, sub_sub_cancel] at this
    exact this
  let algClosure := AlgebraicClosure K
  let liftHom : S.E →ₐ[S.k] algClosure := IsAlgClosed.lift
  letI : Algebra S.E algClosure := liftHom.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E algClosure := IsScalarTower.of_algebraMap_eq fun c => (liftHom.commutes c).symm
  have hAevalMap : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap K algClosure (ζ m)) q = algebraMap K algClosure (aeval ζ q) := fun q =>
    SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (IsScalarTower.toAlgHom S.k K algClosure) ζ q
  have hInChartMap : S.ω.InChart2 o fun m => algebraMap K algClosure (ζ m) :=
    ⟨hgen.1.1, show algebraMap K algClosure (ζ o) = 1 by rw [hgen.1.2.1, map_one], fun i => by rw [hAevalMap, hgen.1.2.2 i, map_zero]⟩
  obtain ⟨Z₁, hHasZ1⟩ : ∃ P : S.G.RationalPoint2 algClosure, P.Has2 fun m => algebraMap K algClosure (ζ m) :=
    RationalPoint2.exists_point_of_equations S.homogeneous hInChartMap.2.2 ⟨o, hInChartMap.1, by simp [hgen.1.2.1]⟩
  have hHoldsZ1 : (liftPoint2 - basePoint41).Specialises2 S.E Z₁ := DifferenceEquationsReduction.specialises_of_witt_subst_family_eq_univ S hSetUniv algClosure Z₁
  have hRepNe : (liftPoint2 - basePoint41).1.rep o ≠ 0 :=
    hHoldsZ1.ne_zero_of_ne_zero (RationalPoint2.has_rep _) hHasZ1 (by simp [hgen.1.2.1])
  obtain ⟨y, hyDef⟩ : ∃ y, y = ((liftPoint2 - basePoint41).1.rep o)⁻¹ • (liftPoint2 - basePoint41).1.rep := ⟨_, rfl⟩
  have hHasY : (liftPoint2 - basePoint41).Has2 y := hyDef ▸ (RationalPoint2.has_rep _).smul (inv_ne_zero hRepNe)
  have hyo : y o = 1 := by simp [hyDef, hRepNe]
  have h2 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval y q = 0 → aeval ζ q = 0 := by
    intro q hq
    have h := (RationalPoint2.specialises_iff_normalized_aeval hHasY hHasZ1 hyo hInChartMap.2.1).1 hHoldsZ1 (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rw [aeval_map_algebraMap, hAevalMap] at h
    exact (map_eq_zero_iff _ (algebraMap K algClosure).injective).1 h
  have h1 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval ζ q = 0 → aeval y q = 0 := by
    intro q hq
    obtain ⟨q', hq', hqEq⟩ := exists_homogeneous_chart_extension q o _ le_rfl
    have h0 : aeval ζ q' = 0 := by rw [hqEq K ζ hgen.1.2.1, hq]
    have h3 := hgen.2.2 M (liftPoint2 - basePoint41) q' _ hq' h0
    rw [← hqEq M y hyo, hyDef, SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hq', h3, mul_zero]
  obtain ⟨κ, hκ⟩ := exists_algHom_of_same_relations ζ hgen.2.1 y h1 h2
  have hyb : y b ≠ 0 := by
    rw [← hκ b]
    exact (map_ne_zero κ).2 hzetaNe
  have hyc : ∀ m, y m / y b = κ (ζ m / ζ b) := fun m => by rw [map_div₀, hκ, hκ]
  have hHasKappa : (liftPoint2 - basePoint41).Has2 fun m => κ (ζ m / ζ b) := by
    have : (fun m => κ (ζ m / ζ b)) = (y b)⁻¹ • y := funext fun m => by
      rw [← hyc]
      simp [div_eq_inv_mul]
    rw [this]
    exact hHasY.smul (inv_ne_zero hyb)
  have hNormalizedChart2 : S.ω.InChart2 b fun m => κ (ζ m / ζ b) :=
    ⟨hb, show κ (ζ b / ζ b) = 1 by rw [div_self hzetaNe, map_one], fun i => hHasKappa.satisfies_equations S.homogeneous i⟩
  have hValueEq : ∀ a, S.ω.value2 a b (fun m => κ (ζ m / ζ b)) (blockPart.restrictScalars S.k) =
      i₁ (S.ω.value2 a b x D) := by
    intro a
    have e1 := S.G.sum_term_eq_triple_form S.homogeneous a (blockPart.restrictScalars S.k) hHasKappa hNormalizedChart2
    have e2 := S.G.invariant_form_map S.homogeneous (i₁.restrictScalars S.k) a (D.restrictScalars S.k)
      (blockPart.restrictScalars S.k) (fun t => hIndexSpec5 t) point
    have hHomog := S.G.invariant_form_map S.homogeneous (i₀.restrictScalars S.k) a 0 (blockPart.restrictScalars S.k)
      (fun t => by simpa using hNonneg5 t) Z
    have hZeroDeriv : S.G.tripleForm S.homogeneous a (0 : Derivation S.k K₀ K₀) Z = 0 := by
      rw [S.G.sum_term_eq_triple_form S.homogeneous a _ hHasW hwc]
      simp [importedLogForms.value2]
    rw [hLiftMap8] at e2
    rw [hBaseMap5, hZeroDeriv, map_zero] at hHomog
    rw [← e1, map_sub, e2, hHomog, sub_zero, S.G.sum_term_eq_triple_form S.homogeneous a _ hxP hx]
    rfl
  have hHasZero : (0 : S.G.RationalPoint2 L).Has2 fun m => algebraMap S.E L (e m) := by
    have := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) hZeroHas2
    rw [map_zero] at this
    exact this
  obtain ⟨j, l₀, hjl⟩ := S.G.complete L point (0 : S.G.RationalPoint2 L) x _ hxP hHasZero
  have hu : point.Has2 fun m => aeval (Sum.elim x fun m => algebraMap S.E L (e m)) (S.G.law j m) := by
    have h := S.G.sound L point (0 : S.G.RationalPoint2 L) x _ hxP hHasZero j l₀ hjl
    have h' : (point - 0).Has2 _ := h
    rw [sub_zero] at h'
    exact h'
  obtain ⟨c, hc, hcProp⟩ := hxP.exists_finite_approx_smul hu
  let Λ : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m)
  let J : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    ∑ t, C (D (x t)) * aeval (Sum.elim (fun t => C (x t)) X) (pderiv (Sum.inl t) (S.G.law j m))
  let v : Fin S.ω.g → L := fun a => S.ω.value2 a b x D
  let Q : MvPolynomial (Fin (S.r + 1)) L :=
    (J l * Λ b - Λ l * J b) * Λ b ^ N - Λ b ^ 2 * ∑ a, C (v a) * aeval Λ (homog a l)
  have hUniversal : ∀ (A : Type) [CommRing A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (fun s => φ (Sum.elim (fun t => C (x t)) X s)) = Sum.elim (fun t => φ (C (x t))) fun s => φ (X s) :=
    fun A _ φ => funext fun s => by cases s <;> rfl
  have hΛ : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (Λ m) = aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (S.G.law j m) := by
    intro A _ _ φ hφ m
    rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl, map_aeval_of_map_algebra_map φ hφ, hUniversal]
  have key : ∀ (A : Type) [Field A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ Δ : Derivation S.k A A,
      (∀ t, Δ (φ (C t)) = φ (C (D t))) → (∀ s, Δ (φ (X s)) = 0) → φ (Λ b) ≠ 0 →
      φ Q = φ (Λ b) ^ (N + 2) * (Δ (φ (Λ l) / φ (Λ b)) -
        ∑ a, φ (C (v a)) * aeval (fun m => φ (Λ m) / φ (Λ b)) (d a l)) := by
    intro A _ _ φ hφ Δ hDelta hDerivX3 hBaseNe
    have hJComp : ∀ m, φ (J m) = Δ (φ (Λ m)) := by
      intro m
      rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl,
        derivation_aeval_chain_rule4 φ hφ Δ D hDelta hDerivX3 x]
      simp only [J, map_sum, map_mul]
    have hq := deriv_quotient_homogenized_identity Δ (fun m => φ (Λ m)) hBaseNe N (fun a => d a l) (fun a => homog a l)
      (fun a => hHomogSpec2 a l) (fun a => φ (C (v a))) l
    beta_reduce at hq
    rw [← hq]
    simp only [Q, map_sub, map_mul, map_pow, map_sum, hJComp, map_aeval_of_map_algebra_map φ hφ]
  let evalHom : MvPolynomial (Fin (S.r + 1)) L →+* M := eval₂Hom (i₁ : L →+* M) fun s => i₀ (w s)
  let inducedMap : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (e s)
  have hEvalC : ∀ c : S.k, evalHom (C (algebraMap S.k L c)) = algebraMap S.k M c := fun c => by
    simp [evalHom, IsScalarTower.algebraMap_apply S.k S.E L, IsScalarTower.algebraMap_apply S.k S.E M]
  have hInducedC : ∀ c : S.k, inducedMap (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [inducedMap]
  have hKerSub : ∀ P : MvPolynomial (Fin (S.r + 1)) L, evalHom P = 0 → inducedMap P = 0 := fun P hP =>
    eval_eq_zero_of_specialises3 i₁ i₀ hi w e hwe P hP
  have hLambda : ∀ m, inducedMap (Λ m) = c * x m := by
    intro m
    rw [hΛ L inducedMap hInducedC]
    have := congrFun hcProp m
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    have hElimEq2 : (Sum.elim (fun t => inducedMap (C (x t))) fun s => inducedMap (X s)) =
        Sum.elim x fun m => algebraMap S.E L (e m) := by
      funext s
      cases s <;> simp [inducedMap]
    rw [hElimEq2]
  have hEvalLambda : ∀ m, evalHom (Λ m) = aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := by
    intro m
    rw [hΛ M evalHom hEvalC]
    have hElimEq2 : (Sum.elim (fun t => evalHom (C (x t))) fun s => evalHom (X s)) =
        Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s) := by
      funext s
      cases s <;> simp [evalHom]
    rw [hElimEq2]
  have hcb : inducedMap (Λ b) = c := by rw [hLambda, hx.2.1, mul_one]
  have hMb : evalHom (Λ b) ≠ 0 := fun h0 => hc (hcb ▸ hKerSub _ h0)
  have hLambdaNe : evalHom (Λ l₀) ≠ 0 := by
    intro h0
    apply hjl
    have := hKerSub _ h0
    rw [hΛ L inducedMap hInducedC] at this
    rw [← this]
    have hElimEq2 : (Sum.elim (fun t => inducedMap (C (x t))) fun s => inducedMap (X s)) =
        Sum.elim x fun m => algebraMap S.E L (e m) := by
      funext s
      cases s <;> simp [inducedMap]
    rw [hElimEq2]
  have hHasEval : (liftPoint2 - basePoint41).Has2 fun m => evalHom (Λ m) := by
    have h := S.G.sound M liftPoint2 basePoint41 _ _ hX hW j l₀ (by rw [← hEvalLambda]; exact hLambdaNe)
    have e' : (fun m => evalHom (Λ m)) =
        fun m => aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := funext hEvalLambda
    rw [e']
    exact h
  obtain ⟨c', hc', hUy⟩ := hHasY.exists_finite_approx_smul hHasEval
  have hRatio : ∀ m, evalHom (Λ m) / evalHom (Λ b) = κ (ζ m / ζ b) := fun m => by
    rw [← hyc, congrFun hUy m, congrFun hUy b]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hc']
  have hEvalQ : evalHom Q = 0 := by
    rw [key M evalHom hEvalC (blockPart.restrictScalars S.k) (fun t => by simpa [evalHom] using hIndexSpec5 t)
      (fun s => by simpa [evalHom] using hNonneg5 (w s)) hMb]
    simp only [hRatio]
    have hEvalCoeff : ∀ a, evalHom (C (v a)) = S.ω.value2 a b (fun m => κ (ζ m / ζ b)) (blockPart.restrictScalars S.k) :=
      fun a => by rw [hValueEq a]; simp [evalHom, v]
    simp only [hEvalCoeff]
    rw [← derivation_chart_coord_eq_sum_of_algHom S.homogeneous Φ hb hzetaNe d hd κ (blockPart.restrictScalars S.k) l, sub_self, mul_zero]
  have hRoot := hKerSub Q hEvalQ
  rw [key L inducedMap hInducedC (D.restrictScalars S.k) (fun t => by simp [inducedMap]) (fun s => by simp [inducedMap])
    (by rw [hcb]; exact hc)] at hRoot
  have hxq : ∀ m, inducedMap (Λ m) / inducedMap (Λ b) = x m := fun m => by
    rw [hLambda, hcb, mul_div_cancel_left₀ _ hc]
  simp only [hxq] at hRoot
  rcases mul_eq_zero.1 hRoot with h | h
  · exact absurd ((pow_eq_zero_iff (by omega)).1 h) (by rw [hcb]; exact hc)
  · rw [sub_eq_zero] at h
    simpa [inducedMap, v] using h

end ArithmeticResults.LogCotangent2.DerivePolynomialDerivativeExpansion
