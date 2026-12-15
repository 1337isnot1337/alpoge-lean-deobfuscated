/- Reading edition
Builds ultrafilter limits of bounded-degree sequences of binary maps and subfields of
germs, shows these limit subfields keep a closure property, and proves a parametrized
curve divides forms meeting invariant relations.
-/

import P.AdditionalResults.U.UltrapowerGermsAndPolynomialLimits
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.TraceForms
open MvPolynomial Filter ArithmeticBackground Matrix PairConsistency
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 SpecializationProperty)
noncomputable section
variable {κ : Type} [Field κ]

theorem PairConsistency.degree_pos8 {m : ℕ} {ι : Fin 3 → ArithmeticCompatibleForms κ 1} {q : ArithmeticCompatibleForms κ 2} (h : pairConsistencyIndicator m ι q) : 0 < m := Nat.pos_of_ne_zero fun e =>
  h.prime.not_unit (isUnit_iff_ne_zero_and_totalDegree_eq_zero.2 ⟨h.prime.ne_zero, (h.hom.2.totalDegree h.prime.ne_zero).trans e⟩)
theorem PairConsistency.chain_degree_le_mul {f : HomogeneousSelfMap κ 2} {b m ι q} {φ : ℕ → HomogeneousSelfMap κ 1} (h : BoundedCurveChain f b m ι q φ) (j : ℕ) : (φ j).d ≤ b * f.d := by
  obtain ⟨c, hc⟩ := h.step j
  have p := (h.pr (j + 1)).2
  obtain ⟨i, hi⟩ : ∃ i, (φ j).pull (ι (j + 1) i) ≠ 0 := by
    by_contra! n
    refine one_ne_zero ((φ j).hSolutions 1 (congrFun (p.nz (fun l => eval 1 ((φ j).F l)) fun i => ?_)))
    rw [← eval_compose]
    exact (congrArg (eval 1) (n i)).trans (map_zero _)
  have h1 : ((φ j).pull (ι (j + 1) i)).IsHomogeneous ((φ j).d * m (j + 1)) := (p.hom.1 i).aeval _ (φ j).hom
  have h2 : ((φ j).pull (ι (j + 1) i)).IsHomogeneous (m j * f.d) := by
    rw [hc]; exact (((f.hom i).map _).aeval _ (h.pr j).2.hom.1).C_mul _
  exact ((Nat.le_mul_of_pos_right _ (degree_pos8 p)).trans_eq (h1.inj_right h2 hi)).trans (Nat.mul_le_mul_right _ (h.pr j).1)
theorem PairConsistency.exists_germ_limit_of_bounded_degree {φ : ℕ → HomogeneousSelfMap κ 1} {b : ℕ} (h : ∀ n, (φ n).d ≤ b) :
    ∃ φ' : HomogeneousSelfMap (Ultrapower2 κ) 1, ∀ i, IsUltraLimit (fun n => (φ n).F i) (φ'.F i) := by
  obtain ⟨d, -, hd⟩ := exists_eventually_eq_of_eventually_le (.of_forall h)
  choose F a using fun i => exists_limit_of_bounded_degree (.of_forall fun n => ((φ n).hom i).totalDegree_le.trans (h n))
  exact ⟨⟨F, d, let ⟨n, e⟩ := hd.exists; e ▸ (φ n).d_pos, fun i => ((a i).hom d).2 (hd.mono fun n e => e ▸ (φ n).hom i),
    (trivial_common_zero_iff_eventually a).2 (.of_forall fun n => (φ n).hSolutions)⟩, a⟩
def PairConsistency.germSubfield2 (kt : Subfield κ) : Subfield (Ultrapower2 κ) :=
  { (π.comp (kt.subtype.compLeft ℕ)).range with
    inv_mem' := by
      rintro _ ⟨s, rfl⟩
      exact ⟨s⁻¹, Germ.coe_inv (fun n => (s n : κ))⟩ }
theorem PairConsistency.germ_mem_subfield_of_eventually_mem {kt : Subfield κ} {s : ℕ → κ} (h : ∀ᶠ n in hyperNat, s n ∈ kt) : π s ∈ germSubfield2 kt := by
  obtain ⟨r, hr⟩ := (h.mono fun n e => (⟨⟨s n, e⟩, rfl⟩ : ∃ r : kt, (r : κ) = s n)).choice
  exact ⟨r, germ_eq_iff.2 hr⟩
theorem PairConsistency.germSubfield_preserves_closure {kt : Subfield κ} (h : IsRelAlgClosed2 kt) : IsRelAlgClosed2 (germSubfield2 kt) := by
  rintro c ⟨p, p0, p1⟩
  obtain ⟨s, rfl⟩ := germ_surjective c
  obtain ⟨P, hP⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := π.comp (kt.subtype.compLeft ℕ))
    (p.map (algebraMap _ (Ultrapower2 κ)))).2 fun i => by rw [Polynomial.coeff_map]; exact (p.coeff i).2)
  have a : π (kt.subtype.compLeft ℕ (P.coeff p.natDegree)) ≠ 0 := fun e => Polynomial.leadingCoeff_ne_zero.2 p0 (Subtype.ext (by
    have := congrArg (fun r : Polynomial (Ultrapower2 κ) => r.coeff p.natDegree) hP
    simp only [Polynomial.coeff_map] at this
    exact this.symm.trans e))
  have b : π (P.eval₂ (kt.subtype.compLeft ℕ) s) = 0 := by
    rw [Polynomial.hom_eval₂, ← Polynomial.eval_map, hP, Polynomial.eval_map_algebraMap, p1]
  refine germ_mem_subfield_of_eventually_mem (((germ_ne_zero_iff.1 a).and (germ_eq_zero_iff.1 b)).mono fun n e => h _ ⟨P.map (ev kt n), fun z => e.1 ?_, ?_⟩)
  · have := congrArg (fun r : Polynomial kt => ((r.coeff p.natDegree : kt) : κ)) z
    simp only [Polynomial.coeff_map] at this
    exact this
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ P _ (ev κ n) s).symm.trans e.2
theorem PairConsistency.param_apply (ι : Fin 3 → ArithmeticCompatibleForms κ 1) (t : Fin 2 → κ) : point2 ι t = fun i => eval t (ι i) := by
  funext i
  rw [point2, aeval_eq_eval]
theorem PairConsistency.curve_dvd_of_invariant_relations [IsAlgClosed κ] [CharZero κ] (ratio_mem_adjoin : CurveParamFacts) {f : HomogeneousSelfMap κ 2} {m} {ι : Fin 3 → ArithmeticCompatibleForms κ 1} {q} {Y : Set (PointParamIndex → κ)}
    (p : pairConsistencyIndicator m ι q) (one_le_y : ∀ z ∈ Y, z ∘ .inl = point2 ι (z ∘ .inr)) (y2 : ∀ G : ArithmeticCompatibleForms κ 1, CoordDual G → ∃ z ∈ Y, eval (z ∘ .inr) G ≠ 0)
    (fx : ExtendedDegreeCondition f Y) {l : ℕ} {ψ : HomogeneousSelfMap κ 1} {R : Finset (MvPolynomial PointParamIndex κ)} {M : Matrix (Fin 2) (Fin 2) κ}
    (hc : SemiconjugacySystem f l ψ R) (hM : M.det ≠ 0) (h : ∀ t, SystemVanishes R (point2 ι t) (M *ᵥ t)) {P : MvPolynomial PointParamIndex κ} (hP : P ∈ R)
    {G : ArithmeticCompatibleForms κ 2} (g1 : CoordDual G) {s : Fin 2 → κ} (g2 : ∀ y, eval y G = eval (Sum.elim y s) P) : q ∣ G := by
  obtain ⟨A, hA, eA⟩ : ∃ A : Fin 2 → MvPolynomial PointParamIndex κ, (∀ i, isBihomogeneous (A i) (0, 1)) ∧
      ∀ (z : PointParamIndex → κ) i, eval z (A i) = (M *ᵥ (z ∘ .inr)) i := by
    refine ⟨fun i => ∑ k : Fin 2, C (M i k) * X (.inr k), fun i => ?_, fun z i => by simp [mulVec, dotProduct]⟩
    refine IsWeightedHomogeneous.sum _ _ _ fun k _ => IsWeightedHomogeneous.C_mul ?_ _
    exact isWeightedHomogeneous_X κ _ (Sum.inr k : PointParamIndex)
  have h3 : ∀ z ∈ Y, SystemVanishes R (z ∘ .inl) fun i => eval z (A i) := fun z hz => by
    rw [show (fun i => eval z (A i)) = M *ᵥ (z ∘ .inr) from funext (eA z), one_le_y z hz]
    exact h _
  rcases fx l ψ R A (0, 1) hc hA h3 with a | ⟨c, c0, a⟩
  · refine ((ratio_mem_adjoin κ m ι q p).1 G g1).1 (by_contra fun ne => ?_)
    have hh : (bind₁ ι G).IsHomogeneous (m * G.totalDegree) := g1.2.aeval ι p.hom.1
    obtain ⟨z, hz, u⟩ := y2 _ (CoordDual.of_homogeneous_ne_zero hh ne).1
    have w := a z hz s P hP
    rw [one_le_y z hz, param_apply, aeval_eq_eval] at w
    rw [eval_compose, g2] at u
    exact u w
  · obtain ⟨H, hH, hHEval⟩ : ∃ H : ArithmeticCompatibleForms κ 1, H.IsHomogeneous 1 ∧ ∀ t : Fin 2 → κ, eval t H = (c ᵥ* M) ⬝ᵥ t := by
      generalize c ᵥ* M = v
      exact ⟨∑ k : Fin 2, C (v k) * X k, IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_C_mul_X (v k) k,
        fun t => by simp [dotProduct]⟩
    have H0 : H ≠ 0 := fun z => c0 (eq_zero_of_vecMul_eq_zero hM (dotProduct_eq_zero _ fun t => by rw [← hHEval, z, map_zero]))
    obtain ⟨z, hz, u⟩ := y2 H (CoordDual.of_homogeneous_ne_zero hH H0).1
    have w := a z hz
    simp only [eA] at w
    rw [hHEval, ← dotProduct_mulVec] at u
    exact (u w).elim

theorem facts_imply_bounded_representation : FactsImplyBoundedRepresentation := by
  intro ratio_mem_adjoin κ _ _ _ f _ kt b m ι q φ Y hc h
  let _ : Algebra κ (Ultrapower2 κ) := (π.comp (Pi.constRingHom ℕ κ)).toAlgebra
  have hConstLift : ∀ {τ : Type} (G : MvPolynomial τ κ), IsUltraLimit (fun _ => G) (map (algebraMap κ (Ultrapower2 κ)) G) := IsUltraLimit.const
  have aeval_mem_of_total_degree_le : ∀ {τ : Type} (y : ℕ → τ → κ) (G : MvPolynomial τ κ),
      aeval (fun i => π fun n => y n i) G = π fun n => eval (y n) G := fun y G => by
    rw [aeval_def, ← eval_map]; exact (hConstLift G).eval y
  choose m' m1 rho_inv_mul_rho using fun j => exists_eventually_eq_of_eventually_le (m := fun n => m (n + j)) (.of_forall fun n => (h.familySpec.pr _).1)
  choose ι' q' p1 p2 dyadic_theta_dependence_of_components using fun j => exists_limit_of_eventually_pairConsistent (m := m' j) (ι := fun n => ι (n + j)) (q := fun n => q (n + j))
    ((rho_inv_mul_rho j).mono fun n e => e ▸ (h.familySpec.pr _).2)
  choose φ' f1 using fun j => exists_germ_limit_of_bounded_degree (φ := fun n => φ (n + j)) fun n => chain_degree_le_mul h.familySpec _
  have fin : ∀ G : ArithmeticCompatibleForms κ 2, (∀ᶠ n in hyperNat, q n ∣ G) → G = 0 := fun G d => by_contra fun ne =>
    notMem_hyperfilter_of_finite (finite_prime_divisors_of_ne_zero (fun n => (h.familySpec.pr n).2.prime) h.ne ne) d
  have hPointToModelPi : ∀ t : ℕ → Fin 2 → κ, point2 (ι' 0) (fun i => π fun n => t n i) = fun i => π fun n => point2 (ι n) (t n) i :=
    fun t => by simp only [param_apply]; exact funext fun i => (p2 0 i).eval t
  refine ⟨Ultrapower2 κ, _, isAlgClosed_germ, _, germSubfield2 kt, m', ι', q', φ', ⟨fun j => ⟨m1 j, p1 j⟩, fun j => ?_⟩, germSubfield_preserves_closure hc,
    fun j i α => ?_, fun P Q a c => ?_, fun G d => fin G ((dyadic_theta_dependence_of_components 0).eventually_dvd (hConstLift G) d), fun l Z hZ z0 hZBound hZAux t t' t0 a => ?_,
    fun l ψ R M hR2 hM a P hP => by_contra fun ne => ?_⟩
  · choose c hc using h.familySpec.step
    exact ⟨π fun n => c (n + j), fun i => ((IsUltraLimit.bind2 (f1 j) (p2 (j + 1) i)).eq ((IsUltraLimit.C _).mul (IsUltraLimit.bind2 (p2 j)
      (hConstLift (f.F i))))).2 (.of_forall fun n => (hc (n + j) i).trans (by rw [Algebra.algebraMap_self, MvPolynomial.map_id]))⟩
  · rw [(f1 j i).coeff]
    exact germ_mem_subfield_of_eventually_mem (.of_forall fun n => h.exists_smul_bounded_of_eventually_height_le _ i α)
  · choose r hr using fun x : germSubfield2 kt => x.2
    rw [show (Subtype.val : germSubfield2 kt → Ultrapower2 κ) = fun x => π fun n => (r x n : κ) from funext fun x => (hr x).symm,
      aeval_mem_of_total_degree_le fun n x => (r x n : κ)] at a c
    obtain ⟨n, u⟩ := ((germ_eq_zero_iff.1 a).and (germ_ne_zero_iff.1 c)).exists
    exact ⟨_, fun x => (r x n).2, u⟩
  · obtain ⟨t, rfl⟩ := exists_coordinate_representatives t
    obtain ⟨t', rfl⟩ := exists_coordinate_representatives t'
    simp only [hPointToModelPi, aeval_mem_of_total_degree_le, germ_eq_zero_iff, ← eventually_and, ← eventually_all_finset] at a
    obtain ⟨c, hc⟩ := ((a.and (Ultrafilter.eventually_not.2 (germ_eq_zero_iff_eventually2.not.1 t0))).mono fun n u =>
      h.one n l Z hZ z0 hZBound hZAux (t n) (t' n) u.2 (by simpa only [aeval_eq_eval] using u.1)).choice
    exact ⟨π c, funext fun i => (germ_eq_iff.2 (hc.mono fun n e => congrFun e i)).trans (map_mul π c fun n => t n i)⟩
  · obtain ⟨e, hR⟩ := hR2.existsDegree P hP
    choose N hN using fun i k => germ_surjective (M i k)
    obtain rfl : π.mapMatrix (Matrix.of N) = M := Matrix.ext hN
    generalize Matrix.of N = N at hM a
    rw [← RingHom.map_det, germ_ne_zero_iff] at hM
    obtain ⟨z, hz⟩ : ∃ z, eval z P ≠ 0 := not_forall.1 fun u => ne (MvPolynomial.funext fun z => (u z).trans (map_zero _).symm)
    have g2 : ∀ y : Fin 3 → κ, eval y (bind₁ (Sum.elim X fun k => C (z (.inr k))) P : ArithmeticCompatibleForms κ 2) =
        eval (Sum.elim y (z ∘ .inr)) P := fun y => by
      rw [eval_compose]
      congr 2
      funext i
      cases i <;> simp
    have hBindNe : (bind₁ (Sum.elim X fun k => C (z (.inr k))) P : ArithmeticCompatibleForms κ 2) ≠ 0 := fun u => hz (by
      rw [← Sum.elim_comp_inl_inr z, ← g2, u, map_zero])
    have g1 := (CoordDual.of_homogeneous_ne_zero (isHomogeneous_bind_of_weighted hR (AddMonoidHom.fst ℕ ℕ) (by
      rintro (i | k)
      exacts [isHomogeneous_X κ i, isHomogeneous_C _ _])) hBindNe).1
    have a' : ∀ᶠ n in hyperNat, ∀ t, ∀ P' ∈ R, eval (Sum.elim (point2 (ι n) t) ((ev κ n).mapMatrix N *ᵥ t)) P' = 0 :=
      eventually_forall_of_forall_eventually2 fun t => (eventually_all_finset R).2 fun P' hP' => by
      rw [← germ_eq_zero_iff, ← aeval_mem_of_total_degree_le fun n => Sum.elim (point2 (ι n) (t n)) ((ev κ n).mapMatrix N *ᵥ t n),
        ← a (fun i => π fun n => t n i) P' hP', hPointToModelPi]
      congr 2
      funext i
      cases i with
      | inl i => rfl
      | inr i =>
        refine Eq.trans (congrArg π (funext fun n => ?_)) (π.map_mulVec N (fun i n => t n i) i)
        exact ((ev κ n).map_mulVec N (fun i n => t n i) i).symm
    exact hBindNe (fin _ ((hM.and a').mono fun n u => curve_dvd_of_invariant_relations ratio_mem_adjoin (h.familySpec.pr n).2 (h.fiberCover n).1 (h.fiberCover n).2 (h.fx n) hR2
      (fun w => u.1 (((ev κ n).map_det N).trans w)) (fun t P' hP' => by simpa only [aeval_eq_eval] using u.2 t P' hP')
      hP g1 g2))

end
end SupplementaryConditions.TraceForms
