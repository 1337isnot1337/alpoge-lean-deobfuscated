/- Reading edition
Combines transcendence facts, simple root integrality, weighted homogeneity and size
bounds of minimal polynomials to construct a cone for bounded parameters over a
transcendental extension.
-/

module

public import P.AbelianHeights.C.ConeConstructionIngredients
public import P.AbelianHeights.S.SimpleRootToMonicRelation
public import P.AbelianHeights.W.WeightedHomogeneityOfMinimalPolys
public import P.AbelianHeights.T.TranscendenceRankFacts
public import P.AbelianHeights.M.MinimalPolynomialSizeBound
public import P.Arithmetic.B.BoundedModelFromDifferentialData
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primalityImpliesLift

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 Fintype

namespace ConeExists

theorem algOfSize_map_option2 {τ K L : Type} [CommRing K] [CommRing L] [Algebra K L] {y : τ → K} {x : K}
    {g : ℕ} (Z : L) (hx : AlgOfSize2 g y x) :
    AlgOfSize2 g (fun o : Option τ => o.elim Z fun i => algebraMap K L (y i)) (algebraMap K L x) := by
  obtain ⟨H, hH, hb, hWitness⟩ := hx
  refine ⟨rename (Option.map some) H, fun h => hH ?_, (polynomial_bound_properties2 _ _ g g H H).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
  · exact rename_injective _ (Option.map_injective (Option.some_injective _)) (by simpa using h)
  · rw [aeval_rename]
    have hc : ((fun o : Option (Option τ) => o.elim (algebraMap K L x) fun o =>
        o.elim Z fun i => algebraMap K L (y i)) ∘ Option.map some) =
        (algebraMap K L) ∘ (fun o : Option τ => o.elim x y) := by
      funext o; cases o <;> rfl
    rw [hc]
    have h1 := MvPolynomial.eval₂_comp_left (algebraMap K L) (algebraMap ℤ K) (fun o : Option τ => o.elim x y) H
    have h2 : (algebraMap K L).comp (algebraMap ℤ K) = algebraMap ℤ L := RingHom.ext_int _ _
    rw [h2] at h1
    change eval₂ (algebraMap ℤ L) _ H = 0
    rw [← h1]
    change algebraMap K L (aeval (fun o : Option τ => o.elim x y) H) = 0
    rw [hWitness, map_zero]

theorem is_integral_of_monic_eval {L : Type} [Field L] [CharZero L] {r : ℕ} (t : Fin r → L)
    (W : Polynomial (MvPolynomial (Fin r) ℤ)) (hW : W.Monic) (z : L) (hz : W.eval₂ (aeval t).toRingHom z = 0) :
    IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t)) z := by
  let S := Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t)
  let φ : MvPolynomial (Fin r) ℤ →+* S :=
    (aeval fun j => (⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S)).toRingHom
  have hφ : (algebraMap S L).comp φ = (aeval t).toRingHom := MvPolynomial.ringHom_ext (fun _ => by simp)
    (fun j => by simp [φ])
  refine ⟨W.map φ, hW.map φ, ?_⟩
  rw [Polynomial.eval₂_map, hφ, hz]

theorem algOfSize_aeval5 {G : ℕ → ℕ} (hIndepSections : Size2.QuotientClosure G) (E : IndependentParameterField) {ι : Type} (v : ι → E.K) {g : ℕ}
    (hWitness : ∀ o, AlgOfSize2 g E.y (v o)) (p : MvPolynomial ι ℤ) (hp : Bounded2 g p) :
    AlgOfSize2 (G g) E.y (aeval v p) := by
  refine (hIndepSections E g ι).1 v _ hWitness ⟨p, 1, hp, ?_, by simp, by simp⟩
  simpa using bounded_C2 (σ := ι) (g := g) 1 (by simp [Nat.one_le_two_pow])

theorem exists_cone_of_parts (hA : TranscendenceRankInput) (hB : SimpleRootIntegrality) (hC : MinimalPolyWeightedHomogeneous)
    (hD : MinimalPolyBounded) {G : ℕ → ℕ} (hG : Good G) (hT : ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.QuantitativeInputs G) (E : IndependentParameterField) (s ρ : ℕ)
    {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι)
    (T : E.τ → α) (hw : E.StructuralData s w) (hcard : card α + card β + ρ ≤ s) (hCompEq20 : w ∘ θ ∘ T = E.y)
    (hExistsOne : ∃ a, w (θ a) = 1) (hu : w ∘ u ≠ 0) (L : Type) [Field L] [CharZero L] [Algebra E.K L] (Z : L)
    (hDataZ : Transcendental E.K Z) : ∃ n, Nonempty (Cone (G^[99 ^ 2] s) ρ w θ u Z n) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hExistsOne
  obtain ⟨⟨⟨-, hIndepSections, -, hStandard, hQuot, -, -, -, -, -, hInt, -⟩, -⟩, -, -, hNLe, hPL, -⟩ := id hT
  obtain ⟨i₀, hi₀⟩ : ∃ i, w (u i) ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  obtain ⟨hind, hbasis⟩ := hA E L Z hDataZ
  let E' : IndependentParameterField := IndependentParameterField.mk L (Option E.τ) (fun o => o.elim Z fun i => algebraMap E.K L (E.y i)) hind
  set lt : Option ι → L := transcendentalExtension Z w with hlt
  have hs1 : 1 ≤ s := by have := Fintype.card_pos_iff.mpr ⟨a₀⟩; omega
  have hAlgLt : ∀ o, AlgOfSize2 s E'.y (lt o) := by
    rintro (_ | l)
    · exact alg_of_size_mono2 hs1 (alg_of_size_one_parameter E'.y none)
    · exact algOfSize_map_option2 Z (hw.2.2 l)
  have hX1 : ∀ o : Option ι, Bounded2 1 (X o : MvPolynomial (Option ι) ℤ) := fun o =>
    (polynomial_bound_properties2 (Option ι) (Option ι) 1 1 0 0).2.2.1 o
  have hOneBounded : ∀ g : ℕ, Bounded2 g (1 : MvPolynomial (Option ι) ℤ) := fun g => by
    simpa using bounded_C2 (σ := Option ι) (g := g) 1 (by simp [Nat.one_le_two_pow])
  set pr : β × α × α → L := weightedTripleMonomial ρ θ u lt with hpr
  set sp : β × α × α → MvPolynomial (Option ι) ℤ := weightedTripleMonomial ρ θ u (X : Option ι → MvPolynomial (Option ι) ℤ)
    with hSpDef
  have hSpBounded : ∀ q, Bounded2 (s + 3) (sp q) := fun q =>
    bounded_of_le6 (by omega) (bounded_mul7 (bounded_mul7 (bounded_mul7 (hX1 _) (hX1 _))
      (bounded_pow4 (hX1 _) ρ)) (hX1 _))
  have hSpEval : ∀ q, aeval lt (sp q) = pr q := fun q => by simp [hSpDef, hpr, weightedTripleMonomial]
  set liftGens : Option ι → MvPolynomial (Option ι) ℤ := fun o => o.elim (X none) fun l => X none * X (some l)
    with hMonomialDef
  have hMonomialBounded : ∀ o, Bounded2 (s + 3) (liftGens o) := by
    rintro (_ | l)
    · exact bounded_of_le6 (by omega) (hX1 none)
    · exact bounded_of_le6 (by omega) (bounded_mul7 (hX1 none) (hX1 (some l)))
  set c : Option ι → E.K := fun o => o.elim 1 w with hcDef
  set xs : Option ι → L := fun o => Z * algebraMap E.K (L) (c o) with hXsDef
  have hMonomialEval : ∀ o, aeval lt (liftGens o) = xs o := by
    rintro (_ | l) <;> simp [hMonomialDef, hXsDef, hcDef, hlt, transcendentalExtension]
  have hLtAlgSize : ∀ o, AlgOfSize2 (s + 3) E'.y (lt o) := fun o => alg_of_size_mono2 (by omega) (hAlgLt o)
  have hquot : ∀ (p : MvPolynomial (Option ι) ℤ), Bounded2 (s + 3) p → AlgOfSize2 (G (s + 3)) E'.y (aeval lt p) :=
    fun p hp => algOfSize_aeval5 hIndepSections E' lt hLtAlgSize p hp
  set g1 := G^[4] s with hg1
  have hGrowthLe5 : G (s + 3) ≤ g1 := Good.growth_le_step hG (i := 3) (Good.add_le_iterate hG 3 s)
  have hsLe : s ≤ g1 := Good.le_growth_iterate hG 4 s
  have hIndexCard2 : Fintype.card E'.τ ≤ g1 := by
    change Fintype.card (Option E.τ) ≤ g1
    rw [Fintype.card_option]
    exact (Nat.succ_le_succ hw.1).trans ((Good.add_le_iterate hG 1 s).trans (Good.iterate_growth_le_tower hG (by norm_num) le_rfl))
  have hProdCard : Fintype.card (β × α × α) ≤ g1 := by
    rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
    have h1 : Fintype.card β * Fintype.card α ≤ G^[1] s :=
      Good.val_prod_le_add hG (i := 0) (by simp; omega) (by simp; omega)
    have h2 : Fintype.card β * Fintype.card α * Fintype.card α ≤ G^[2] s :=
      Good.val_prod_le_add hG h1 (by have := Good.le_growth_iterate hG 1 s; omega)
    exact h2.trans (Good.iterate_growth_le_tower hG (by norm_num) le_rfl)
  have hOptionCard : Fintype.card (Option ι) ≤ g1 := by
    rw [Fintype.card_option]
    exact (Nat.succ_le_succ hw.2.1).trans ((Good.add_le_iterate hG 1 s).trans (Good.iterate_growth_le_tower hG (by norm_num) le_rfl))
  have hGradedPr : E'.StructuralData g1 pr := ⟨hIndexCard2, hProdCard, fun q => alg_of_size_mono2 hGrowthLe5 (by rw [← hSpEval]; exact hquot _ (hSpBounded q))⟩
  have hXsGraded : ∀ k, g1 ≤ k → E'.StructuralData k xs := fun k hk => ⟨hIndexCard2.trans hk, hOptionCard.trans hk, fun o =>
    alg_of_size_mono2 (hGrowthLe5.trans hk) (by rw [← hMonomialEval]; exact hquot _ (hMonomialBounded o))⟩
  obtain ⟨r, ℓ, hℓ, hEll, hEllBound4, hEllSpec5⟩ := hNLe E' g1 Empty (β × α × α) Empty.elim pr
    ⟨hIndexCard2, by simp, fun e => e.elim⟩ hGradedPr
  set t : Fin r → L := fun k => ∑ q, (ℓ k q : L) * pr q with ht
  have htAlgIndep : AlgebraicIndependent ℚ t := independent_rat_of_gen_empty2 hEllBound4
  have hPrDiag : pr (i₀, a₀, a₀) = Z * algebraMap E.K (L) (w (u i₀)) := by
    simp [hpr, weightedTripleMonomial, hlt, transcendentalExtension, ha₀]
  have hPrRow : ∀ i, pr (i₀, a₀, T i) =
      Z * algebraMap E.K (L) (w (u i₀)) * algebraMap E.K (L) (E.y i) := by
    intro i
    have h : w (θ (T i)) = E.y i := congrFun hCompEq20 i
    simp [hpr, weightedTripleMonomial, hlt, transcendentalExtension, ha₀, h]
  obtain ⟨basisCoeffs, hBasisBound2, hBasisEq⟩ := hbasis s ι w (u i₀) r t (fun l => hw.2.2 l) hi₀ htAlgIndep
    (by rw [← hPrDiag]; exact hEllSpec5 _) (fun i => by rw [← hPrRow]; exact hEllSpec5 _)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  set a : Fin (n + 2) → E.K := fun j => ∑ q, (ℓ j q : E.K) * (w (u q.1) * w (θ q.2.1) ^ ρ * w (θ q.2.2))
    with haDef
  have htEq : t = fun j => Z * algebraMap E.K L (a j) := by
    funext j
    simp only [ht, haDef, hpr, weightedTripleMonomial, hlt, transcendentalExtension, map_sum, map_mul, map_pow, map_intCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Option.elim]
    ring
  have hScaledAlgIndep : AlgebraicIndependent ℚ (fun j => Z * algebraMap E.K L (a j)) := htEq ▸ htAlgIndep
  have hAlgXs : ∀ o, IsAlgebraic (gen t) (xs o) := by
    rintro (_ | l)
    · simpa [hXsDef, hcDef] using hBasisBound2
    · exact hBasisEq l
  have hExistsPoly : ∀ o, ∃ (e : ℕ) (h : MvPolynomial (Fin (n + 2)) ℤ) (W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      e ≤ G (G g1) ∧ h.IsHomogeneous e ∧ Bounded2 (G (G g1)) h ∧ aeval t h ≠ 0 ∧ W.Monic ∧
        UnivariateCoefficientBound ((G (G g1) + 1) ^ 2) W ∧ W.eval₂ (aeval t).toRingHom (aeval t h * xs o) = 0 := by
    intro o
    have hnot : ¬ AlgebraicIndependent (gen t) fun _ : Unit => xs o := by
      rw [algebraicIndependent_unique_type_iff]
      exact fun h => h (hAlgXs o)
    obtain ⟨P, hPb, hP0, i, hPi⟩ := hStandard E' (G g1) (Fin (n + 2)) Unit t (fun _ => xs o) hEll
      ⟨hEll.1, by rw [Fintype.card_unit]; have := Good.lowerTail hG g1; omega, fun _ => ((hXsGraded (G g1) (Good.lowerTail hG g1).le).2.2 o)⟩ hnot
    cases i
    rw [htEq] at hP0 hPi ⊢
    exact hB E.K L Z hDataZ (n + 2) (G (G g1)) a (c o) P hScaledAlgIndep hPb hP0 hPi
  choose e h W he hhom hhDeg hhNe2 hWMonic5 hFrame hWr using hExistsPoly
  set d : MvPolynomial (Fin (n + 2)) ℤ := ∏ o, h o with hdDef
  set totalDeg : ℕ := ∑ o, e o with hGrowthEq2
  have hDHomogeneous : d.IsHomogeneous totalDeg := IsHomogeneous.prod _ _ _ fun o _ => hhom o
  have hdNe : aeval t d ≠ 0 := by
    rw [hdDef, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun o _ => hhNe2 o
  set cof : Option ι → MvPolynomial (Fin (n + 2)) ℤ := fun o => ∏ o' ∈ Finset.univ.erase o, h o' with hKappaBound
  have hCofMul : ∀ o, d = cof o * h o := fun o => (Finset.prod_erase_mul _ _ (Finset.mem_univ o)).symm
  set x' : Option ι → L := fun o => aeval t d * xs o with hx'
  have hQ : ∀ o, ((W o).scaleRoots (cof o)).Monic ∧
      ((W o).scaleRoots (cof o)).eval₂ (aeval t).toRingHom (x' o) = 0 := by
    intro o
    refine ⟨(Polynomial.monic_scaleRoots_iff _).2 (hWMonic5 o), ?_⟩
    have h1 := Polynomial.scaleRoots_eval₂_mul (p := W o) (aeval t).toRingHom (aeval t (h o) * xs o) (cof o)
    rw [hWr o, mul_zero] at h1
    have h2 : x' o = (aeval t).toRingHom (cof o) * (aeval t (h o) * xs o) := by
      simp only [hx', AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hCofMul o, map_mul, mul_assoc]
    rw [h2, h1]
  obtain ⟨nn, hnn, hprim⟩ := hPL E' (G g1) (Fin (n + 2)) (Option ι) t xs hEll
    (hXsGraded (G g1) (Good.lowerTail hG g1).le) hAlgXs
  obtain ⟨F, hFAux, hFSpec7⟩ := exists_monic_dvd_iff_sum_is_root htAlgIndep x' nn (fun o => (W o).scaleRoots (cof o))
    (fun o => (hQ o).1) (fun o => (hQ o).2)
  set y : L := ∑ o, (nn o : L) * x' o with hy
  have hYEq4 : y = aeval t d * ∑ o, (nn o : L) * xs o := by
    rw [hy, Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ => ?_; simp only [hx']; ring
  set b : E.K := aeval a d * ∑ o, (nn o : E.K) * c o with hb
  have hyb : y = Z ^ (totalDeg + 1) * algebraMap E.K L b := by
    rw [hYEq4, htEq, SimpleRootIntegrality.aeval_mul_algebraMap_of_isHomogeneous3 hDHomogeneous Z a, hb, map_mul, map_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [hXsDef, map_mul, map_intCast]
    ring
  have hRoot := hC E.K L Z hDataZ (n + 2) (totalDeg + 1) a b F hFAux (by intro P; rw [← hyb, ← htEq]; exact hFSpec7 P)
  obtain ⟨N, hNProp, hNBound, hNLeMul, hGenerated⟩ := exists_monic_integral_relations hG hInt hQuot E' (G g1) (n + 2) t hEll pr
    (hProdCard.trans (Good.lowerTail hG g1).le) (fun q => alg_of_size_mono2 (Good.lowerTail hG g1).le (hGradedPr.2.2 q)) hEllSpec5
  set linCombs : Fin (n + 2) → MvPolynomial (Option ι) ℤ := fun j => ∑ q, C (ℓ j q) * sp q with hfp
  have hEvalT : ∀ j, aeval lt (linCombs j) = t j := fun j => by simp [hfp, ht, hSpEval, map_sum]
  set Y : MvPolynomial (Option ι) ℤ := aeval linCombs d * ∑ o, C (nn o : ℤ) * liftGens o with hY
  have hcomp : ∀ p : MvPolynomial (Fin (n + 2)) ℤ, aeval lt (aeval linCombs p) = aeval t p := fun p => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      show (fun i => aeval lt (linCombs i)) = t from funext hEvalT]
  have hEvalY : aeval lt Y = y := by
    rw [hY, map_mul, hcomp, hYEq4, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [map_mul, hMonomialEval]
    simp
  have hgen : ∀ p : MvPolynomial (Fin (n + 2)) ℤ, aeval t p ∈ gen t := fun p => by
    induction p using MvPolynomial.induction_on with
    | C m => simpa using intCast_mem (gen t) m
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)
  have hLtMemAdjoin : ∀ o, lt o ∈ IntermediateField.adjoin (gen t) {y} := by
    have hdm : aeval t d ∈ IntermediateField.adjoin (gen t) {y} :=
      IntermediateField.algebraMap_mem _ (⟨aeval t d, hgen d⟩ : gen t)
    have hSumMem : ∑ o, (nn o : L) * xs o ∈ IntermediateField.adjoin (gen t) {y} := by
      have : ∑ o, (nn o : L) * xs o = y / aeval t d := by rw [hYEq4]; field_simp
      rw [this]
      exact div_mem (IntermediateField.mem_adjoin_simple_self _ _) hdm
    have hle := (IntermediateField.adjoin_simple_le_iff).2 hSumMem
    have hXsMemAdjoin : ∀ o, xs o ∈ IntermediateField.adjoin (gen t) {y} := fun o => hle (hprim o)
    rintro (_ | l)
    · simpa [hXsDef, hcDef, hlt, transcendentalExtension] using hXsMemAdjoin none
    · have : lt (some l) = xs (some l) / xs none := by
        simp only [hXsDef, hcDef, hlt, transcendentalExtension, Option.elim, map_one, mul_one]
        field_simp [hDataZ.ne_zero]
      rw [this]
      exact div_mem (hXsMemAdjoin _) (hXsMemAdjoin _)
  have it : ∀ k, G (G^[k] s) = G^[k + 1] s := fun k => (Function.iterate_succ_apply' G k s).symm
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] s → i ≤ j → x ≤ G^[j] s := fun hx hij => Good.up hG hx hij
  have hIterGe : ∀ k, s ≤ G^[k] s := fun k => Good.le_growth_iterate hG k s
  have hThreeLe : s + 3 ≤ G^[3] s := Good.add_le_iterate hG 3 s
  have hGOne : G g1 = G^[5] s := it 4
  have hGTwo : G (G g1) = G^[6] s := by rw [hGOne, it]
  have hFBounded2 : ∀ j, Bounded2 (G^[7] s) (linCombs j) := fun j => by
    have hValLe7 : ∀ q ∈ (Finset.univ : Finset (β × α × α)), Bounded2 (G^[5] s + (s + 3)) (C (ℓ j q) * sp q) :=
      fun q _ => bounded_mul7 (bounded_C2 _ ((hℓ j q).trans (by rw [hGOne]; exact Nat.lt_two_pow_self.le))) (hSpBounded q)
    refine bounded_of_le6 ?_ (bounded_sum_and_prod3 Finset.univ _ hValLe7).1
    rw [Finset.card_univ]
    exact Good.val_add_le hG (Good.val_add_le hG (i := 5) le_rfl (up hThreeLe (by norm_num))) (up hProdCard (by norm_num))
  have hdb : Bounded2 (G^[7] s) d := by
    refine bounded_of_le6 ?_ (bounded_sum_and_prod3 Finset.univ h fun o _ => hhDeg o).2
    rw [Finset.card_univ, hGTwo]
    exact Good.val_prod_le_add hG (up hOptionCard (by norm_num)) le_rfl
  have hdEvalBounded : Bounded2 (G^[9] s) (aeval linCombs d) := by
    refine bounded_of_le6 ?_ ((polynomial_bound_properties2 (Fin (n + 2)) (Option ι) (G^[7] s) (G^[7] s) d 0).2.2.2.2.2.2.2.2.2.2.2.1
      hdb linCombs hFBounded2)
    exact Good.val_add_le hG (i := 8) (up le_rfl (by norm_num)) (Good.val_prod_le_add hG le_rfl le_rfl)
  have hSumBounded : Bounded2 (G^[8] s) (∑ o, C (nn o : ℤ) * liftGens o) := by
    have hValLe7 : ∀ o ∈ (Finset.univ : Finset (Option ι)), Bounded2 (G^[6] s + (s + 3)) (C (nn o : ℤ) * liftGens o) :=
      fun o _ => bounded_mul7 (bounded_C2 _ ((hnn o).trans (by rw [hGTwo]; exact Nat.lt_two_pow_self.le))) (hMonomialBounded o)
    refine bounded_of_le6 ?_ (bounded_sum_and_prod3 Finset.univ _ hValLe7).1
    rw [Finset.card_univ]
    exact Good.val_add_le hG (Good.val_add_le hG (i := 6) le_rfl (up hThreeLe (by norm_num))) (up hOptionCard (by norm_num))
  have hYBounded : Bounded2 (G^[10] s) Y :=
    bounded_of_le6 (Good.val_add_le hG (i := 9) le_rfl (up le_rfl (by norm_num))) (bounded_mul7 hdEvalBounded hSumBounded)
  have hYAlg : AlgOfSize2 (G^[11] s) E'.y y := by
    rw [← hEvalY, ← it]
    exact algOfSize_aeval5 hIndepSections E' lt (fun o => alg_of_size_mono2 (hIterGe 10) (hAlgLt o)) Y hYBounded
  have hTGraded2 : E'.StructuralData (G^[11] s) t := IndependentParameterField.StructuralData.mono' hEll (by rw [hGOne]; exact up le_rfl (by norm_num))
  have hFRoot := is_integral_of_monic_eval t F hFAux y ((hFSpec7 F).2 dvd_rfl)
  have hFCoeff : UnivariateCoefficientBound (G^[51] s) F := by
    have := hD G hG hT E' (G^[11] s) (n + 2) t y hTGraded2 htAlgIndep hYAlg hFRoot F hFAux hFSpec7
    rwa [← Function.iterate_add_apply] at this
  have hn : n + 2 ≤ G^[5] s := by have := hEll.2.1; simp only [Fintype.card_fin] at this; rwa [hGOne] at this
  have hed : totalDeg + 1 ≤ G^[8] s := by
    have h1 : totalDeg ≤ Fintype.card (Option ι) * G^[6] s := by
      rw [hGrowthEq2, ← hGTwo]
      simpa [Finset.card_univ] using Finset.sum_le_card_nsmul Finset.univ e _ fun o _ => he o
    exact Good.val_add_le hG (h1.trans (Good.val_prod_le_add hG (up hOptionCard (by norm_num)) le_rfl))
      (up (hs1.trans (hIterGe 0)) (by norm_num))
  have hN : N ≤ G^[14] s := by have := hNLeMul; rwa [hGOne, ← Function.iterate_add_apply] at this
  have hConstraintBound : ∀ q, UnivariateCoefficientBound (G^[14] s) (hNProp q) := fun q => by
    have := (hGenerated q).2.1; rwa [hGOne, ← Function.iterate_add_apply] at this
  have toS : ∀ {x k : ℕ}, x ≤ G^[k] s → k ≤ 99 ^ 2 → x ≤ G^[99 ^ 2] s := fun hx hk => up hx hk
  have hsize : n + (totalDeg + 1) + N ≤ G^[99 ^ 2] s :=
    toS (Good.val_add_le hG (i := 14) (Good.val_add_le hG (i := 13) (up (i := 5) (by omega) (by norm_num))
      (up hed (by norm_num))) hN) (by norm_num)
  refine ⟨n, ⟨⟨totalDeg + 1, F, ℓ, N, y, Y, 1,
    ⟨hsize, univariate_bound_mono (toS le_rfl (by norm_num)) hFCoeff,
      fun j q => (hℓ j q).trans (toS (le_of_eq hGOne) (by norm_num)),
      bounded_of_le6 (toS le_rfl (by norm_num)) hYBounded, bounded_C2 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)⟩,
    ⟨Nat.succ_pos _, hNBound, by rw [map_one]; exact one_ne_zero⟩, hFAux, hRoot, htAlgIndep, hFSpec7,
    fun q => ⟨hNProp q, (hGenerated q).1, univariate_bound_mono (toS le_rfl (by norm_num)) (hConstraintBound q), (hGenerated q).2.2⟩,
    ⟨by rw [map_one, map_one, one_mul]; exact hEvalY.symm, hLtMemAdjoin⟩⟩⟩⟩

public theorem coneExists_of_components (hA : TranscendenceRankInput) (hB : SimpleRootIntegrality) (hC : MinimalPolyWeightedHomogeneous)
    (hD : MinimalPolyBounded) : ConeExists := by
  intro G hG hT E s ρ ι α β _ _ _ _ w θ u T hw hcard hCompEq20 hExistsOne hu
  obtain ⟨n, hn⟩ := exists_cone_of_parts hA hB hC hD hG hT E s ρ w θ u T hw hcard hCompEq20 hExistsOne hu
    (RatFunc E.K) RatFunc.X RatFunc.transcendental_X
  exact ⟨RatFunc E.K, inferInstance, inferInstance, inferInstance, RatFunc.X, n, RatFunc.transcendental_X, hn⟩


end ConeExists

open ConeExists in
public theorem cone_datum_exists : ConeExists :=
  coneExists_of_components transcendence_rank_facts integral_relation_from_simple_root minimal_poly_weighted_homogeneous minimal_poly_bounded

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primalityImpliesLift
