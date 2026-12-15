/- Reading edition
Builds valuation subrings from nonarchimedean absolute values, shows their residue fields
have characteristic p, are algebraically closed with continuum size, and proves
specializations lift to automorphisms of ℂ.
-/

import P.PureShimura.C.CompleteAlgebraicClosureEmbeddings
import P.PureShimura.P.PadicTransferInputStatements
import P.PureShimura.F.FrobeniusChartTransportStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.AdicBranch.U
open Cardinal Polynomial Filter Function Topology IsLocalRing
open scoped PowerSeries
open Transfer4 (RulePiece)
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝕎" => WittVector p

def V (v : RulePiece p) : ValuationSubring ℂ where
  carrier := {x | v.ν x ≤ 1}
  mul_mem' a b := (map_mul _ _ _).trans_le (mul_le_one₀ a (v.ν.nonneg _) b)
  one_mem' := (map_one v.ν).le
  add_mem' a b := (v.add7 _ _).trans (max_le a b)
  zero_mem' := (map_zero v.ν).trans_le zero_le_one
  neg_mem' a := (v.ν.map_neg _).trans_le a
  mem_or_inv_mem' x := (le_total (v.ν x) 1).imp_right fun c => (map_inv₀ v.ν x).trans_le (inv_le_one_of_one_le₀ c)
abbrev residueFieldOf (v : RulePiece p) := ResidueField (V v)
variable {v : RulePiece p}
theorem residue_eq_zero_iff7 (x : V v) : residue (V v) x = 0 ↔ v.ν x < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
  refine ⟨fun n => not_le.1 fun c => n (IsUnit.of_mul_eq_one ⟨(x : ℂ)⁻¹, (map_inv₀ v.ν _).trans_le (inv_le_one_of_one_le₀ c)⟩
    (Subtype.ext (mul_inv_cancel₀ (v.ν.pos_iff.1 (one_pos.trans_le c))))), fun c u => ?_⟩
  obtain ⟨y, e⟩ := u.exists_right_inv
  exact ((mul_le_of_le_one_right (v.ν.nonneg _) y.2).trans_lt c).ne
    ((map_mul _ _ _).symm.trans ((congrArg v.ν (congrArg Subtype.val e)).trans (map_one _)))
theorem trace_duality_and_real_span (x y : V v) : residue (V v) x = residue (V v) y ↔ v.ν (x - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff7]; rfl
theorem shifted_power_root_bound : residue (V v) p = 0 := (residue_eq_zero_iff7 _).2 ((congrArg v.ν (map_natCast (V v).subtype p)).trans_lt (v.hp.2.trans_lt inv_prime_lt_one2))
instance instCharPResidue : CharP (residueFieldOf v) p := (CharP.charP_iff_prime_eq_zero hp.out).2 ((map_natCast _ p).symm.trans shifted_power_root_bound)
instance instIsAlgClosedResidueField : IsAlgClosed (residueFieldOf v) := .of_exists_root _ fun q m i => by
  obtain ⟨q, rfl, d, m'⟩ := lifts_and_degree_eq_and_monic (mem_lifts_of_surjective residue_surjective q) m
  obtain ⟨a, e⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (algebraMap (V v) ℂ) Subtype.val_injective q
    (d.trans_ne (degree_pos_of_irreducible i).ne')
  obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V v) (K := ℂ)).1 ⟨q, m', e⟩
  rw [eval₂_at_apply] at e
  exact ⟨residue _ a, by rw [eval_map, eval₂_at_apply, show q.eval a = 0 from Subtype.ext e, map_zero]⟩
theorem resultant_bound2 (O : ValuationSubring ℂ) : #(ResidueField O) ≤ 𝔠 :=
  (mk_le_of_surjective residue_surjective).trans ((mk_subtype_le _).trans_eq mk_complex)
variable (u : Upper p)
theorem mem_range_iff (a : ℂ) : (∃ x, u.W.subtype x = a) ↔ a ∈ u.K ∧ u.v.ν a ≤ 1 :=
  Iff.trans ⟨fun ⟨x, e⟩ => e ▸ x.2, fun c => ⟨⟨a, c⟩, rfl⟩⟩ (u.hW a)
theorem lt_one_iff_dvd (a : u.W) : u.v.ν a < 1 ↔ (p : u.W) ∣ a := by
  have := pow_dvd_iff_abs_le u.W.subtype_injective u.v.hp.2 (mem_range_iff u) 1 a
  rw [pow_one, pow_one] at this
  exact ⟨fun c => this.2 (u.exists_poly_derivation_extends.1 _ ((u.hW _).1 a.2).1 c), fun c => (this.1 c).trans_lt inv_prime_lt_one2⟩
theorem exists_witt_lift : ∃ θ : 𝕎 (residueFieldOf u.v) →+* V u.v, (∀ x, residue _ (θ x) = x.coeff 0) ∧ ∀ a, (∃ x, (θ x : ℂ) = a) ↔ a ∈ u.W := by
  have := isAdicComplete_of_complete u.W.subtype_injective u.v.hp.2 (mem_range_iff u) u.v.add7 fun x a b => (u.torsion_bound_of_projection_inputs x b).imp fun _ c => ⟨c.2 a, c.1⟩
  let i : u.W →+* V u.v := u.W.subtype.codRestrict (V u.v) fun a => ((u.hW _).1 a.2).2
  obtain ⟨θ, a, b⟩ := exists_witt_surjection (p := p) ((residue _).comp i) (fun b => by
    obtain ⟨x, rfl⟩ := residue_surjective b
    obtain ⟨c, c1, c2⟩ := u.exists_poly_derivation_extends.2 x x.2
    exact ⟨⟨c, (u.hW c).2 ⟨c1, sub_sub_cancel x.1 c ▸ sub_mem x.2 (show x.1 - c ∈ V u.v from c2.le)⟩⟩,
      ((trace_duality_and_real_span _ _).2 c2).symm⟩) fun a => (residue_eq_zero_iff7 _).trans (lt_one_iff_dvd u a)
  exact ⟨i.comp θ, b, fun c => ⟨fun ⟨x, e⟩ => e ▸ (θ x).2, fun d => (a ⟨c, d⟩).imp fun _ => congrArg Subtype.val⟩⟩
variable {k K : Type} [Field k] [CharP k p] [PerfectRing k p] [NontriviallyNormedField K]
theorem kerFixedField [Algebra (𝕎 k) K] [IsFractionRing (𝕎 k) K] (h : LaurentPoly p (normAbsoluteValue K) (algebraMap (𝕎 k) K)) (θ : 𝕎 k →+* ℂ)
    (t : ∀ a, (∃ x, θ x = a) ↔ a ∈ u.W) : ∃ f : K →+* ℂ, (∀ x, f (algebraMap _ K x) = θ x) ∧ (∀ a, u.v.ν (f a) = ‖a‖) ∧
      ∀ a, (∃ b, f b = a) ↔ a ∈ u.K := by
  have m := fun x => (u.hW _).1 ((t _).1 ⟨x, rfl⟩)
  obtain ⟨f, a, b⟩ := exists_isometric_fraction_extension (normAbsoluteValue K) u.v.ν θ (LaurentPoly.eq ⟨u.v.hp.2, fun x => (m x).2⟩ h)
  refine ⟨f, a, b, fun c => ⟨?_, fun d => ((V u.v).mem_or_inv_mem c).elim (fun e => ((t c).2 ((u.hW c).2 ⟨d, e⟩)).elim
    fun x w => ⟨_, (a x).trans w⟩) fun e => ((t _).2 ((u.hW _).2 ⟨inv_mem d, e⟩)).elim fun x w =>
      ⟨(algebraMap _ K x)⁻¹, by rw [map_inv₀, a, w, inv_inv]⟩⟩⟩
  rintro ⟨c, rfl⟩
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝕎 k) c
  rw [map_div₀, a, a]
  exact div_mem (m x).1 (m y).1
theorem exists_compatible_auto_extension [IsUltrametricDist K] [CompleteSpace K] (u' : Upper p) {f g : K →+* ℂ} (f1 : ∀ a, u.v.ν (f a) = ‖a‖)
    (f2 : ∀ a, (∃ b, f b = a) ↔ a ∈ u.K) (g1 : ∀ a, u'.v.ν (g a) = ‖a‖) (g2 : ∀ a, (∃ b, g b = a) ↔ a ∈ u'.K) :
    ∃ τ, EquivariantBasisChanges u u' τ ∧ ∀ a, τ (f a) = g a := by
  have hFieldTransfer : ∀ (u : Upper p) (f : K →+* ℂ), (∀ a, (∃ b, f b = a) ↔ a ∈ u.K) → ∀ (C : Type) [NormedField C] (J : ℂ ≃+* C),
      (∀ a, ‖J a‖ = u.v.ν a) → Dense (algebraicElements (J.toRingHom.comp f)) := fun u f c C _ J e a => Metric.mem_closure_iff.2 fun ε l => by
    obtain ⟨a, rfl⟩ := J.surjective a
    obtain ⟨b, hScaledLe, hCapacityLe⟩ := u.den a ε l
    exact ⟨J b, algebraicElements.map (algebraicElements.of_dist_le2 hScaledLe fun x => (c x).2) J.toRingHom, by rwa [dist_eq_norm, ← map_sub, e]⟩
  obtain ⟨C, _, _, _, J, e⟩ := transportModel u.v.ν fun x c => (u.torsion_bound_of_projection_inputs x c).imp fun _ => And.left
  obtain ⟨C', _, _, _, J', e'⟩ := transportModel u'.v.ν fun x c => (u'.torsion_bound_of_projection_inputs x c).imp fun _ => And.left
  obtain ⟨T, a, b⟩ := ext (J.toRingHom.comp f) (J'.toRingHom.comp g) (fun x => (e _).trans (f1 x)) (fun x => (e' _).trans (g1 x))
    (hFieldTransfer u f f2 C J e) (hFieldTransfer u' g g2 C' J' e')
  obtain ⟨τ, c, d⟩ : ∃ τ : IsIntegralAutomorph, (∀ x, u'.v.ν (τ x) = u.v.ν x) ∧ ∀ x, τ (f x) = g x := ⟨J.trans (T.trans J'.symm), fun x =>
    (e' _).symm.trans ((congrArg norm (J'.apply_symm_apply _)).trans ((a _).trans (e x))), fun x => J'.symm_apply_eq.2 (b x)⟩
  exact ⟨τ, ⟨c, fun x => (g2 _).symm.trans (Iff.trans (exists_congr fun y => by rw [← d, τ.injective.eq_iff]) (f2 x))⟩, d⟩
theorem dvd_iff_coeff_dvd {R : Type} [CommRing R] (f : R⟦X⟧) : (p : R⟦X⟧) ∣ f ↔ ∀ n, (p : R) ∣ PowerSeries.coeff n f := by
  rw [← map_natCast (PowerSeries.C (R := R))]
  refine ⟨fun ⟨g, e⟩ n => ⟨_, by rw [e, PowerSeries.coeff_C_mul]⟩, fun h => ?_⟩
  choose g e using h
  exact ⟨.mk g, PowerSeries.ext fun n => by rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, e]⟩
theorem card {e : u.W⟦X⟧ →+* ℂ} {u' : Upper p} {s : ℂ →+* ℂ} (h : ReductionCompatible2 u e u' s) : #(residueFieldOf u'.v) = 𝔠 := by
  classical
  refine (resultant_bound2 _).antisymm (mk_set_nat.ge.trans (mk_le_of_injective (f := fun T : Set ℕ => residue (V u'.v)
    ⟨s (e (.mk fun n => if n ∈ T then 1 else 0)), ((u'.hW _).1 (h _).1).2⟩) fun T T' c => Set.ext fun n => ?_))
  have := (lt_one_iff_dvd u _).2 ((dvd_iff_coeff_dvd _).1 ((h _).2.1 ((congrArg u'.v.ν (map_sub (s.comp e) _ _)).trans_lt ((trace_duality_and_real_span _ _).1 c))) n)
  rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
  by_cases a : n ∈ T <;> by_cases b : n ∈ T' <;> simp [a, b] at this ⊢
theorem specialization_lifts_to_automorphism_holds : specializationLiftsToAutomorphism := fun p _ u e u' u'' s' s'' κ _ a b g' g'' l h => by
  have : Countable (MvPolynomial κ ℤ) := inferInstanceAs (Countable (AddMonoidAlgebra ℤ (κ →₀ ℕ)))
  have hResidueAeval : ∀ (v : RulePiece p) (a : κ → V v) (G : MvPolynomial κ ℤ), ((residue (V v)).comp (MvPolynomial.aeval a).toRingHom) G = 0 ↔
      v.ν (MvPolynomial.aeval (fun i => (a i : ℂ)) G) < 1 := fun v a G => (residue_eq_zero_iff7 _).trans (iff_of_eq (congrArg (v.ν · < 1)
        (MvPolynomial.comp_aeval_apply a (V v).subtype.toIntAlgHom G)))
  obtain ⟨a, rfl⟩ : ∃ x : κ → V u'.v, (fun i => (x i : ℂ)) = a := ⟨fun i => ⟨_, (l i).1⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ x : κ → V u''.v, (fun i => (x i : ℂ)) = b := ⟨fun i => ⟨_, (l i).2⟩, rfl⟩
  obtain ⟨ρ, hρ⟩ := first_joint_of_inputs (card u g') (card u g'') _ _ fun G => (hResidueAeval _ a G).trans ((h G).trans (hResidueAeval _ b G).symm)
  obtain ⟨θ, t1, t2⟩ := exists_witt_lift u'
  obtain ⟨θ', hTripleZero, hBoundedData⟩ := exists_witt_lift u''
  obtain ⟨K, _, _, _, _, _, w⟩ := exists_complete_fraction_field p (residueFieldOf u'.v)
  obtain ⟨f, hKerFixed, f1, f2⟩ := kerFixedField u' w ((V u'.v).subtype.comp θ) t2
  obtain ⟨g, hKerFixed2, g1, g2⟩ := kerFixedField u'' w (((V u''.v).subtype.comp θ').comp (WittVector.map ρ.toRingHom)) fun c =>
    ((WittVector.map_surjective ρ.toRingHom ρ.surjective).exists (p := fun x => (θ' x : ℂ) = c)).symm.trans (hBoundedData c)
  obtain ⟨τ, c, d⟩ := exists_compatible_auto_extension u' u'' f1 f2 g1 g2
  refine ⟨τ, c, fun i => ?_⟩
  have x1 := (trace_duality_and_real_span _ _).1 (t1 (WittVector.teichmuller p (residue _ (a i)))).symm
  have hTeichmuller := (trace_duality_and_real_span _ (b i)).1 ((hTripleZero (WittVector.map ρ.toRingHom (WittVector.teichmuller p (residue _ (a i))))).trans
    ((congrArg (fun z => ρ (residue _ z)) (MvPolynomial.aeval_X a i)).symm.trans ((hρ (.X i)).trans
      (congrArg (residue _) (MvPolynomial.aeval_X b i)))))
  rw [← c.1, map_sub, show τ (θ _) = _ from (congrArg τ (hKerFixed _)).symm.trans ((d _).trans (hKerFixed2 _))] at x1
  exact (congrArg u''.v.ν (sub_add_sub_cancel _ _ _)).symm.trans_lt ((u''.v.add7 _ _).trans_lt (max_lt x1 hTeichmuller))

def pull (τ : IsIntegralAutomorph) : Upper p where
  v := ⟨u.v.ν.comp (f := τ.toRingHom) τ.injective, τ.trans (u.v.σ.trans τ.symm), fun a b => (congrArg u.v.ν (map_add τ a b)).trans_le
    (u.v.add7 _ _), ⟨hp.out, (congrArg u.v.ν (map_natCast τ p)).trans u.v.hp.2⟩, fun a => ⟨(congrArg u.v.ν
      (τ.apply_symm_apply _)).trans (u.v.fr _).1, fun c => (congrArg u.v.ν (by simp)).trans_lt ((u.v.fr (τ a)).2 c)⟩⟩
  K := u.K.comap τ.toRingHom
  W := u.W.comap τ.toRingHom
  j := τ.symm.toRingHom.comp u.j
  hW a := u.hW (τ a)
  hj a := ⟨(congrArg (· ∈ u.K) (τ.apply_symm_apply _)).mpr (u.hj a).1, (congrArg u.v.ν (τ.apply_symm_apply _)).trans (u.hj a).2⟩
  torsion_bound_of_projection_inputs x c := (τ.surjective.exists.1 (u.torsion_bound_of_projection_inputs (fun i => τ (x i)) (c.congr fun _ => congrArg u.v.ν (map_sub τ _ _)))).imp fun _ d =>
    ⟨d.1.congr fun _ => congrArg u.v.ν (map_sub τ _ _).symm, d.2⟩
  exists_poly_derivation_extends := ⟨fun a => u.exists_poly_derivation_extends.1 (τ a), fun a c => (τ.surjective.exists.1 (u.exists_poly_derivation_extends.2 (τ a) c)).imp fun b d =>
    ⟨d.1, (congrArg u.v.ν (map_sub τ a b)).trans_lt d.2⟩⟩
  den a ε l := (u.den (τ a) ε l).elim fun b d => ⟨τ.symm b, algebraicElements.to (algebraicElements.map (algebraicElements.of_dist_le2 (f := u.K.subtype) d.1 fun x m => ⟨⟨x, m⟩, rfl⟩)
    τ.symm.toRingHom) fun x => (congrArg (· ∈ u.K) (τ.apply_symm_apply _)).mpr x.2, (congrArg u.v.ν (by simp)).trans_lt d.2⟩
  hTransfer5 a := (iff_of_eq (congrArg (· ∈ u.K) (τ.apply_symm_apply _))).trans (u.hTransfer5 (τ a))
theorem compare_of_coordinate_dependence (output : LatticeModel.boundedFiberWitnesses) (e : LatticeModel.Loc p) : ∃ u : Upper p, u.v = e.v ∧ u.K = e.K := by
  obtain ⟨_, J, hCharPoly⟩ := e.cp
  obtain ⟨⟨-, m, d⟩, -, -, -, -, -, r, -⟩ := output.2 p e
  obtain ⟨j, hj⟩ : ∃ j : ℚ_[p] →+* ℂ, j = (J.symm.toRingHom.comp (algebraMap (PadicAlgCl p) ℂ_[p])).comp (algebraMap ℚ_[p] _) :=
    ⟨_, rfl⟩
  have n : ∀ a, e.v.ν (j a) = ‖a‖ := fun a => by
    rw [hCharPoly, hj]; exact (congrArg norm (J.apply_symm_apply _)).trans (PadicComplex.norm_extends' p a)
  have hMemK : ∀ a, j a ∈ e.K := fun a => (e.hK.2 _).2 fun ε l => (Padic.rat_dense p a l).elim fun q c =>
    ⟨q, SubfieldClass.ratCast_mem _ q, by rwa [← map_ratCast j, ← map_sub, n]⟩
  refine ⟨⟨e.v, e.K, e.K.toSubring ⊓ (V e.v).toSubring, j, fun _ => Iff.rfl, fun a => ⟨hMemK a, n a⟩, fun x c => ?_, ⟨fun a b c => ?_,
    fun a c => (r ⟨a, (e.hMemIff14 a).2 c⟩).elim fun b l => ⟨b.1, b.1.2, l⟩⟩, fun a ε l => ?_, fun a => ⟨fun c => ?_, fun c =>
      (congrArg (· ∈ e.K) (e.hK.1 ⟨a, c⟩)).mp (e.σ _).2⟩⟩, rfl, rfl⟩
  · obtain ⟨a, t, -⟩ := exists_limit_of_cauchy_transport J (c.congr fun _ => hCharPoly _)
    replace t := t.congr fun _ => (hCharPoly _).symm
    refine ⟨a, t, fun b => (e.hK.2 _).2 fun ε l => ?_⟩
    obtain ⟨i, w⟩ := (t.eventually_lt_const l).exists
    exact ((e.hK.2 _).1 (b i) ε l).imp fun y z => ⟨z.1, (congrArg e.v.ν (sub_add_sub_cancel a (x i) y)).symm.trans_lt
      ((e.v.add7 _ _).trans_lt (max_lt ((e.v.ν.map_sub _ _).trans_lt w) z.2))⟩
  · obtain ⟨y, w⟩ := Ideal.mem_span_singleton.1 (d.le (show (⟨⟨a, b⟩, (e.hMemIff14 a).2 c.le⟩ : e.W) ∈ maximalIdeal e.W from fun u =>
      u.exists_right_inv.elim fun y z => ((mul_le_of_le_one_right (e.v.ν.nonneg a) ((e.hMemIff14 _).1 y.2)).trans_lt c).ne
        ((map_mul _ _ _).symm.trans ((congrArg (fun t : e.W => e.v.ν t.1.1) z).trans (map_one _)))))
    rw [show a = (e.ϖ.1 : ℂ) * y.1.1 from congrArg (·.1.1) w, e.hϖ, map_mul, show ((p : e.K) : ℂ) = p from map_natCast e.K.subtype p,
      e.v.hp.2]
    exact mul_le_of_le_one_right (by positivity) ((e.hMemIff14 _).1 y.2)
  · obtain ⟨b, c⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt (J a) l
    exact ⟨J.symm b, algebraicElements.to (algebraicElements.map (f := algebraMap ℚ_[p] (PadicAlgCl p)) (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) b)
      (J.symm.toRingHom.comp (algebraMap (PadicAlgCl p) ℂ_[p]))) (fun x => by rw [← hj]; exact hMemK x), by
        rwa [hCharPoly, map_sub, J.apply_symm_apply, ← dist_eq_norm]⟩
  exact (congrArg (· ∈ e.K) (e.v.σ.injective ((e.hK.1 _).symm.trans
    (congrArg Subtype.val (e.σ.apply_symm_apply ⟨_, c⟩))))).mp (e.σ.symm ⟨_, c⟩).2
theorem main_of_countable_algebraicClosure (output : LatticeModel.boundedFiberWitnesses) : universeConstructionInputs := by
  have hCountableClosure : Countable (algebraicClosure ℚ ℂ) := ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1).to_subtype
  refine ⟨fun _ _ => compare_of_coordinate_dependence output, fun p _ u => ⟨fun τ => ⟨pull u τ, fun _ => rfl, fun _ => Iff.rfl⟩, ⟨V u.v, (congrArg _
    (map_natCast (V u.v).subtype p)).symm.trans_lt (((V u.v).valuation_lt_one_iff p).1 ((residue_eq_zero_iff _).1 shifted_power_root_bound))⟩,
    fun _ => Iff.rfl, isAdicComplete_of_complete (K := ⊤) (V u.v).subtype_injective u.v.hp.2 (fun a => ⟨fun ⟨x, e⟩ => ⟨trivial, e ▸ x.2⟩,
      fun c => ⟨⟨a, c.2⟩, rfl⟩⟩) u.v.add7 fun x _ c => (u.torsion_bound_of_projection_inputs x c).imp fun _ d => ⟨trivial, d.1⟩⟩, fun s =>
    (first_joint_of_inputs mk_complex mk_complex (algebraMap (algebraicClosure ℚ ℂ) ℂ) (s.comp (algebraMap _ ℂ)) fun a =>
      (_root_.map_eq_zero s).symm).imp fun τ e a c => e ⟨a, mem_algebraicClosure_iff.2 c⟩, fun O h => ?_⟩
  obtain ⟨s, e⟩ := copyIndex (resultant_bound2 O) ((residue O).comp ((algebraMap (algebraicClosure ℚ ℂ) ℂ).codRestrict O fun a =>
    ((IsIntegrallyClosed.isIntegral_iff (R := O) (K := ℂ)).1 (IsIntegral.map_of_comp_eq ((Rat.castHom ℂ).codRestrict O h)
      (RingHom.id ℂ) (Subsingleton.elim _ _) (mem_algebraicClosure_iff.1 a.2).isIntegral)).elim fun y w =>
        (congrArg (· ∈ O) w).mp y.2)) (algebraMap _ ℂ) fun a => (_root_.map_eq_zero _).trans (_root_.map_eq_zero _).symm
  exact ⟨s.comp (residue O), fun a c => e ⟨a, mem_algebraicClosure_iff.2 c⟩, fun a =>
    (_root_.map_eq_zero s).trans ((residue_eq_zero_iff (R := O) a).trans (O.valuation_lt_one_iff a))⟩

end PureShimura2.AdicBranch.U
