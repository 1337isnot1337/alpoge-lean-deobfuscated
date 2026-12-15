/- Reading edition
Characterizes injectivity of a tuple by a nonvanishing product of differences and finds
integer shift coefficients making marked point values injective, yielding the integral
generic shift step.
-/

import P.GeometricBounds.P.PresentationStepStatements
import P.GeometricBounds.I.IntegralParametersGrowthFunction

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
open Genus2 (SaturatedFiltration IsMonicPole)
open LaurentBasics (residualTerm HasGapCount IsPlaneModel2 periodPoints2 shift monicPolynomial_monic natDegree_monicPolynomial)

private lemma coe_smul_subalgebra3 {R : Type} [CommRing R] (S : Subalgebra R R⸨X⸩) (r : R) (y : S) :
    ((r • y : S) : R⸨X⸩) = r • (y : R⸨X⸩) := by
  ext n
  simp [Algebra.smul_def, HahnSeries.algebraMap_apply']

private lemma value_shift2 (pl : PointEvaluationProperties2) {R : Type} [CommRing R] {g m : ℕ} {C : SaturatedFiltration R g} (hC : C.IsStandard)
    {p : ℕ → R} (hp : IsPoint2 C p) (a : Fin m → R) : nonpositiveCoeffPairing p (shift C m a) = p m + ∑ j, a j * p j := by
  obtain ⟨⟨χ, hχ⟩, hf, -⟩ := (pl R g C hC).2 p hp
  have hmem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hs : shift C m a = ((⟨C.f m, hmem m⟩ + ∑ j, a j • ⟨C.f j, hmem j⟩ : C.ring) : R⸨X⸩) := by
    simp only [shift, Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, coe_smul_subalgebra3]
  rw [hs, ← hχ, map_add, map_sum]
  simp only [map_smul]
  simp only [hχ, hf, smul_eq_mul]

private lemma injective_iff_prod_diff_ne_zero {n : ℕ} (x : Fin n → ℂ) : Function.Injective x ↔
    ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (x q.1 - x q.2) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_ne_zero, Prod.forall]
  exact ⟨fun h a b hab => h.ne hab, fun h a b hab => by_contra fun hNonzero => h a b hNonzero hab⟩

private lemma exists_integer_shift_injective (e : FieldArithmeticInputs) (sp : IsVanishingSet) {g n k : ℕ} {M : PointedFiltration ℂ g n} (hM : M.IsStandard)
    (hinj : Function.Injective M.val) (hg : 2 * g + 2 ≤ k) : ∃ a' : Fin (k + 1) → ℤ,
      Function.Injective fun i => nonpositiveCoeffPairing (M.val i) (shift M.toSaturatedFiltration (k + 1) fun j => (a' j : ℂ)) := by
  let L : Fin n → Fin n → MvPolynomial (Fin (k + 1)) ℂ := fun i j =>
    MvPolynomial.C (M.val i (k + 1) - M.val j (k + 1)) +
      ∑ l : Fin (k + 1), MvPolynomial.C (M.val i l - M.val j l) * MvPolynomial.X l
  have hL : ∀ x i j, MvPolynomial.eval x (L i j) =
      (M.val i (k + 1) - M.val j (k + 1)) + ∑ l : Fin (k + 1), (M.val i l - M.val j l) * x l := by
    intro x i j
    simp [L]
  have hShiftEval : ∀ (x : Fin (k + 1) → ℂ) i,
      nonpositiveCoeffPairing (M.val i) (shift M.toSaturatedFiltration (k + 1) x) = M.val i (k + 1) + ∑ l, x l * M.val i l :=
    fun x i => value_shift2 e.points hM.1 (hM.2 i) x
  have hNonzero : ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), L q.1 q.2 ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    rintro ⟨i, j⟩ hq hPairMem
    have hij : i ≠ j := (Finset.mem_filter.1 hq).2
    have h0 : M.val i (k + 1) - M.val j (k + 1) = 0 := by
      have := hL 0 i j
      simp only [hPairMem, map_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at this
      exact this.symm
    have hl : ∀ l : Fin (k + 1), M.val i l = M.val j l := by
      intro l
      have := hL (Pi.single l 1) i j
      simp only [hPairMem, map_zero, h0, zero_add, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
      exact (sub_eq_zero.1 this.symm)
    have hp := (e.points ℂ g M.toSaturatedFiltration hM.1).2
    obtain ⟨χ, hχ⟩ := (hp _ (hM.2 i)).1
    obtain ⟨χ', hχ'⟩ := (hp _ (hM.2 j)).1
    have hf := (hp _ (hM.2 i)).2.1
    have hf' := (hp _ (hM.2 j)).2.1
    have hChiEq4 : χ = χ' := (sp g k M.toSaturatedFiltration hM.1 hg).1 χ χ' fun l y hy => by
      rw [hχ, hχ', hy, hf, hf']
      exact hl ⟨l, by omega⟩
    refine hij (hinj (funext fun l => ?_))
    have hmem : M.f l ∈ M.ring := Algebra.subset_adjoin ⟨l, rfl⟩
    rw [← hf, ← hf']
    exact (hχ ⟨_, hmem⟩).symm.trans ((congrArg (fun χ₀ => χ₀ ⟨_, hmem⟩) hChiEq4).trans (hχ' ⟨_, hmem⟩))
  obtain ⟨a', ha'⟩ := LaurentBasics.exists_integer_eval_ne_zero hNonzero
  refine ⟨a', (injective_iff_prod_diff_ne_zero _).2 ?_⟩
  rw [MvPolynomial.eval_prod] at ha'
  convert ha' using 2 with q
  rw [hL, hShiftEval, hShiftEval, add_sub_add_comm, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)

theorem integral_shift_step_holds : IntegralShiftStep := by
  intro e detBound logDetDefect sp weightedBoundMulPow g n k d R _ _ _ _ M hM hS hinj hg hd
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hEmbedProp : ∀ i (ρ : R →+* ℂ), IsPoint2 (M.toSaturatedFiltration.map ρ) (ρ ∘ M.val i) ∧
      ∀ y, nonpositiveCoeffPairing (ρ ∘ M.val i) (y.map ρ) = ρ (nonpositiveCoeffPairing (M.val i) y) :=
    fun i ρ => ((e.points R g M.toSaturatedFiltration hM.1).2 _ (hM.2 i)).2.2.2.2.1 ℂ ρ
  have hV : ∀ ρ : R →+* ℂ, (M.map ρ).IsStandard :=
    fun ρ => ⟨((e.coordinateData3 g R M.toSaturatedFiltration hM.1).2.2.2.2 ℂ ρ).1, fun i => (hEmbedProp i ρ).1⟩
  have hEmbedBound : ∀ (ρ : R →+* ℂ) (m : ℕ) (b : Fin m → ℤ),
      shift (M.map ρ).toSaturatedFiltration m (fun j => (b j : ℂ)) = (shift M.toSaturatedFiltration m fun j => (b j : R)).map ρ := by
    intro ρ m b
    show shift (M.toSaturatedFiltration.map ρ) m _ = _
    rw [← LaurentBasics.shift_mul]
    simp only [map_intCast]
  have hEmbedBoundAt : ∀ (ρ : R →+* ℂ) (m : ℕ) (b : Fin m → ℤ) i,
      nonpositiveCoeffPairing ((M.map ρ).val i) (shift (M.map ρ).toSaturatedFiltration m (fun j => (b j : ℂ))) =
        ρ (nonpositiveCoeffPairing (M.val i) (shift M.toSaturatedFiltration m fun j => (b j : R))) := by
    intro ρ m b i
    rw [hEmbedBound]
    exact (hEmbedProp i ρ).2 _
  obtain ⟨ι, hι⟩ := LaurentBasics.exists_embedding_into_complex R
  have hMapInj : Function.Injective (M.map ι).val := fun i j h => hinj (funext fun l => hι (congrFun h l))
  obtain ⟨a', ha'⟩ := exists_integer_shift_injective (k := k) e sp (hV ι) hMapInj (by omega)
  obtain ⟨Q, hQProp, hQ⟩ := weightedBoundMulPow g n k d (M.map ι) (fun j => (a' j : ℂ)) (hV ι) hg hd
  obtain ⟨a, ha⟩ := LaurentBasics.exists_integer_eval_ne_zero hQProp
  have hWitness2 : ∀ ρ : R →+* ℂ, ∃ w : MarkedPlanePresentation k d n,
      IsShiftPresentation (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) w ∧
      (∀ v, IsShiftPresentation (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) v → v = w) ∧
      ∀ i, (w.1.F (w.2 i).1).IsRoot (w.2 i).2 := by
    intro ρ
    obtain ⟨w, hwSpec5, hWBound, hw₁, hw₂, hw₃, hw⟩ := logDetDefect g n k d Unit ⊤ (M.map ρ).order_nonpos_and_gap_encard_eq (fun _ => M.map ρ) (fun _ j => (a j : ℂ))
      (fun _ j => (a' j : ℂ)) hk hg' hd (fun _ => ⟨hV ρ, rfl⟩) (fun _ => Algebra.mem_top)
      (fun _ => Algebra.mem_top) (fun _ => Algebra.mem_top)
    exact ⟨w (), ((hw ()).1 _).2 rfl, fun v hWitness => ((hw ()).1 v).1 hWitness, fun i => ((hw ()).2.2 i).1⟩
  obtain ⟨c, hc, H⟩ := e.leadingTerms g k d hk hd
  obtain ⟨φ, hφ, hPhiProp⟩ := e.coordinateData3.exists_shift_weighted_dist_le hM.1 hg' fun j => (a j : R)
  obtain ⟨f, hf, hfm⟩ := e.coordinateData3.exists_shift_weighted_dist_le hM.1 (hg'.trans k.le_succ) fun j => (a' j : R)
  obtain ⟨hMain, D, hD⟩ := H R M.toSaturatedFiltration φ.1 f.1 hM.1 φ.2 f.2 hPhiProp hfm
  obtain ⟨hsep, hSepAux2⟩ := LaurentBasics.exists_separability_detector D d
  obtain ⟨Θ, hΘ⟩ := detBound k hk
  obtain ⟨T, hT⟩ : ∃ T : Fin n → R, T = fun i => nonpositiveCoeffPairing (M.val i) (shift M.toSaturatedFiltration k fun j => (a j : R)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Fin n → R, Y = fun i => nonpositiveCoeffPairing (M.val i) (shift M.toSaturatedFiltration (k + 1) fun j => (a' j : R)) :=
    ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : R, h = hsep * (∏ i, MvPolynomial.aeval (fun o : Option (BelowDiagonalPairs k) => o.elim (T i) hMain) Θ) *
      (∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (T q.1 - T q.2)) *
      ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (Y q.1 - Y q.2) := ⟨_, rfl⟩
  have key : ∀ (ρ : R →+* ℂ) (u : MarkedPlanePresentation k d n), IsShiftPresentation (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) u →
      (ρ h ≠ 0 ↔ (monicPolyOfCoeffs u.1.2).Separable ∧ (∀ i, (u.1.F (u.2 i).1).Separable) ∧
        Function.Injective (fun i => (u.2 i).1) ∧ Function.Injective (fun i => (u.2 i).2)) := by
    intro ρ u hu
    have hfst : (fun i => (u.2 i).1) = fun i => ρ (T i) := funext fun i => by
      rw [hu.2 i, hT]
      exact hEmbedBoundAt ρ k a i
    have hsnd : (fun i => (u.2 i).2) = fun i => ρ (Y i) := funext fun i => by
      rw [hu.2 i, hY]
      exact hEmbedBoundAt ρ (k + 1) a' i
    obtain ⟨φ', hφ', hShiftBound4⟩ := e.coordinateData3.exists_shift_weighted_dist_le (hV ρ).1 hg' fun j => (a j : ℂ)
    obtain ⟨f', hf', hFPrimeProp⟩ := e.coordinateData3.exists_shift_weighted_dist_le (hV ρ).1 (hg'.trans k.le_succ) fun j => (a' j : ℂ)
    have huApply := hu.1 φ' f' hφ' hf'
    obtain ⟨v, hWitness, hVBound, hVEq⟩ := hD ρ φ' f' (by rw [hφ', hEmbedBound, hφ]) (by rw [hf', hEmbedBound, hf])
    have hA := e.coordinates3.1 g _ (hV ρ).1
    have h1 : u.1.1 = ρ ∘ hMain :=
      ((e.equationData _ g k φ' f' hA hk hShiftBound4 hFPrimeProp).2.1.unique huApply.2.2.1 hWitness.2.2.1).trans hVBound
    have h2 : monicPolyOfCoeffs u.1.2 = monicPolyOfCoeffs v.2 := (e.equations2 _ g k φ' f' hA hk hShiftBound4 hFPrimeProp).1.unique
      ⟨monicPolynomial_monic _, huApply.2.2.2⟩ ⟨monicPolynomial_monic _, hWitness.2.2.2⟩
    have hs : (monicPolyOfCoeffs u.1.2).Separable ↔ ρ hsep ≠ 0 := by
      rw [h2]
      exact hSepAux2 ρ c _ (Int.cast_ne_zero.2 hc) (monicPolynomial_monic _) (natDegree_monicPolynomial _) hVEq
    have hθ : (∀ i, (u.1.F (u.2 i).1).Separable) ↔
        ∏ i, ρ (MvPolynomial.aeval (fun o : Option (BelowDiagonalPairs k) => o.elim (T i) hMain) Θ) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      refine forall_congr' fun i => ?_
      have hRhoEval : ρ (MvPolynomial.aeval (fun o : Option (BelowDiagonalPairs k) => o.elim (T i) hMain) Θ) =
          MvPolynomial.aeval (fun o : Option (BelowDiagonalPairs k) => o.elim (ρ (T i)) (ρ ∘ hMain)) Θ := by
        refine (MvPolynomial.comp_aeval_apply _ ρ.toIntAlgHom Θ).trans (congrArg (MvPolynomial.aeval · Θ) ?_)
        funext o
        cases o <;> rfl
      rw [← hΘ d u.1 (u.2 i).1, congrFun hfst i, h1, hRhoEval]
      simp
    rw [hfst, hsnd, injective_iff_prod_diff_ne_zero, injective_iff_prod_diff_ne_zero, hs, hθ, hh]
    simp only [map_mul, map_prod, map_sub, mul_ne_zero_iff, and_assoc]
  have hIotaNe : ι h ≠ 0 := by
    obtain ⟨w, hw, -, -⟩ := hWitness2 ι
    have hQEval := (hQ (fun j => (a j : ℂ)) w ha hw).2.2 ⟨hS ℂ ι hι, hMapInj⟩
    have hY' : (fun i => (w.2 i).2) = fun i =>
        nonpositiveCoeffPairing ((M.map ι).val i) (shift (M.map ι).toSaturatedFiltration (k + 1) fun j => (a' j : ℂ)) :=
      funext fun i => by rw [hw.2 i]
    exact (key ι w hw).2 ⟨hQEval.1.2, fun i => (hQEval.2.1 i).2.1, hQEval.2.2, hY' ▸ ha'⟩
  refine ⟨a, a', h, fun h0 => hIotaNe (by rw [h0, map_zero]), fun ρ u hρ hu => ?_⟩
  obtain ⟨hs, hF, h1, h2⟩ := (key ρ u hu).1 hρ
  obtain ⟨w, -, hwu, hWProp⟩ := hWitness2 ρ
  obtain rfl := hwu u hu
  obtain ⟨φ', hφ', hShiftBound4⟩ := e.coordinateData3.exists_shift_weighted_dist_le (hV ρ).1 hg' fun j => (a j : ℂ)
  obtain ⟨f', hf', -⟩ := e.coordinateData3.exists_shift_weighted_dist_le (hV ρ).1 (hg'.trans k.le_succ) fun j => (a' j : ℂ)
  have huApply := hu.1 φ' f' hφ' hf'
  have hA := e.coordinates3.1 g _ (hV ρ).1
  exact ⟨⟨(e.coordinateRelations _ g k d φ' f' u.1 hA hk huApply).2.1 hs, fun i => ⟨mem_univ _, hF i, hWProp i⟩, h1⟩, h2⟩

end ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
